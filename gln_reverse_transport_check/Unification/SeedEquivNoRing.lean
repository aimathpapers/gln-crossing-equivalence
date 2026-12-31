import Unification.CollapseRatedCrossing
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.NormNum

/-!
# Live `gln` Transport: `Seed.Claim ↔ NoRingIdentity`

This module imports `constantterm/gln`'s live declarations directly (zero copied definitions)
via `GaussianModel.Foundations.PlanarCrossing.Defs`,
`GaussianModel.Foundations.PlanarCrossing.ApproximateSpans`,
`AbcConjecture.Foundations.Statement.RingIdentity`, and
`AbcConjecture.Foundations.DiagonalArgument.RatedStatements`, and provides a complete,
sorry-free Mathlib-only proof of:
  `seedClaim_iff_noRingIdentity : GaussianFoundations.Seed.Claim ↔ AbcFoundations.NoRingIdentity`
(together with the companion bridge `not_ratedCrossingExpansion_of_seedClaim` imported from
`Unification.CollapseRatedCrossing`).
-/

namespace Unification

open Finset Filter GaussianFoundations.Seed AbcFoundations

/-! ## Section 1: Elementary Growth, Division-Sum, and Binary-Expansion Helpers -/

/-- Any polynomial `B * N ^ d` is eventually dominated by `2 ^ (γ * N)` for every `γ > 0`. -/
lemma poly_le_two_rpow_eventually (B : ℝ) (d : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ N : ℕ in atTop, B * (N : ℝ) ^ d ≤ (2 : ℝ) ^ (γ * (N : ℝ)) := by
  have hr : (1 : ℝ) < (2 : ℝ) ^ γ := Real.one_lt_rpow (by norm_num) hγ
  have htend := tendsto_pow_const_div_const_pow_of_one_lt d hr
  let M : ℝ := max B 1
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hBM : B ≤ M := le_max_left _ _
  have hev : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ d / ((2 : ℝ) ^ γ) ^ N < M⁻¹ := by
    have hmem : Set.Iio (M⁻¹) ∈ nhds (0 : ℝ) := Iio_mem_nhds (inv_pos.2 hMpos)
    exact htend.eventually hmem
  filter_upwards [hev] with N hN
  have hpow : ((2 : ℝ) ^ γ) ^ N = (2 : ℝ) ^ (γ * (N : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  rw [hpow] at hN
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (γ * (N : ℝ)) := by positivity
  have h1 : (N : ℝ) ^ d < M⁻¹ * (2 : ℝ) ^ (γ * (N : ℝ)) := (div_lt_iff₀ hpos).1 hN
  have h2 : M * (N : ℝ) ^ d ≤ (2 : ℝ) ^ (γ * (N : ℝ)) := by
    have := mul_le_mul_of_nonneg_left h1.le hMpos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hMpos.ne', one_mul] at this
  exact (mul_le_mul_of_nonneg_right hBM (by positivity)).trans h2

/-- Binary expansion of any natural number `k < 2 ^ L`. -/
lemma nat_eq_sum_testBit (L : ℕ) :
    ∀ k < 2 ^ L, k = ∑ b ∈ Finset.range L, (if k.testBit b then 1 else 0) * 2 ^ b := by
  induction L with
  | zero =>
    intro k hk
    have hk0 : k = 0 := Nat.lt_one_iff.1 hk
    simp [hk0]
  | succ L ih =>
    intro k hk
    have hdiv_lt : k / 2 < 2 ^ L := by
      rw [pow_succ'] at hk
      exact Nat.div_lt_of_lt_mul hk
    rw [Finset.sum_range_succ']
    simp only [pow_zero, mul_one, Nat.testBit_zero, Nat.testBit_succ, pow_succ']
    have hsum : (∑ b ∈ Finset.range L, (if (k / 2).testBit b = true then 1 else 0) * (2 * 2 ^ b)) =
        2 * (k / 2) := by
      calc (∑ b ∈ Finset.range L, (if (k / 2).testBit b = true then 1 else 0) * (2 * 2 ^ b))
          = ∑ b ∈ Finset.range L, 2 * ((if (k / 2).testBit b = true then 1 else 0) * 2 ^ b) := by
              refine Finset.sum_congr rfl fun b _ => ?_; ring
        _ = 2 * ∑ b ∈ Finset.range L, (if (k / 2).testBit b = true then 1 else 0) * 2 ^ b :=
              (Finset.mul_sum ..).symm
        _ = 2 * (k / 2) := by rw [← ih (k / 2) hdiv_lt]
    rw [hsum]
    have hmod : (if decide (k % 2 = 1) = true then 1 else 0) = k % 2 := by
      have := Nat.mod_lt k two_pos
      interval_cases (k % 2) <;> decide
    rw [hmod, Nat.div_add_mod]

/-- Signed binary bit extraction for integers `k` with `k.natAbs < 2 ^ (2 * H + 1)`. -/
def intSignedBit {H : ℕ} (k : ℤ) (s : Bool × Fin (2 * H + 1)) : Bool :=
  decide (s.1 = decide (k < 0)) && k.natAbs.testBit s.2.val

lemma int_div_two_pow_eq_sum_signedBit {H : ℕ} (k : ℤ) (hk : k.natAbs < 2 ^ (2 * H + 1)) :
    (k : ℚ) / (2 : ℚ) ^ H =
      ∑ s : Bool × Fin (2 * H + 1),
        ((if s.1 then (-1 : ℚ) else 1) * ((2 : ℚ) ^ s.2.val / (2 : ℚ) ^ H)) *
          (if intSignedBit k s then 1 else 0) := by
  have hnat : (k.natAbs : ℚ) =
      ∑ t : Fin (2 * H + 1), (2 : ℚ) ^ t.val * (if k.natAbs.testBit t.val then 1 else 0) := by
    have h1 := nat_eq_sum_testBit (2 * H + 1) k.natAbs hk
    rw [← Fin.sum_univ_eq_sum_range (fun b => (if k.natAbs.testBit b then 1 else 0) * 2 ^ b)] at h1
    have hcast : ((k.natAbs : ℕ) : ℚ) =
        ∑ t : Fin (2 * H + 1), (((if k.natAbs.testBit t.val then (1 : ℕ) else 0) * 2 ^ t.val : ℕ) : ℚ) := by
      exact_mod_cast h1
    rw [hcast]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs <;> simp [mul_comm]
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  by_cases hneg : k < 0
  · have hzero : (∑ t : Fin (2 * H + 1),
        ((1 : ℚ) * ((2 : ℚ) ^ t.val / (2 : ℚ) ^ H)) *
          (if intSignedBit k (false, t) then 1 else 0)) = 0 := by
      refine Finset.sum_eq_zero fun t _ => ?_
      simp [intSignedBit, hneg]
    have hone : (∑ t : Fin (2 * H + 1),
        ((-1 : ℚ) * ((2 : ℚ) ^ t.val / (2 : ℚ) ^ H)) *
          (if intSignedBit k (true, t) then 1 else 0)) = -(k.natAbs : ℚ) / (2 : ℚ) ^ H := by
      have hsub : ∀ t : Fin (2 * H + 1),
          ((-1 : ℚ) * ((2 : ℚ) ^ t.val / (2 : ℚ) ^ H)) *
            (if intSignedBit k (true, t) then 1 else 0) =
          (-1 / (2 : ℚ) ^ H) * ((2 : ℚ) ^ t.val * (if k.natAbs.testBit t.val then 1 else 0)) := by
        intro t
        have hb : intSignedBit k (true, t) = k.natAbs.testBit t.val := by simp [intSignedBit, hneg]
        rw [hb]
        split_ifs <;> ring
      simp_rw [hsub, ← Finset.mul_sum, ← hnat]
      ring
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [hzero, hone, add_zero]
    have hk_eq : (k : ℚ) = -(k.natAbs : ℚ) := by
      have : k = -(k.natAbs : ℤ) := by omega
      exact_mod_cast this
    rw [hk_eq]
  · have hzero : (∑ t : Fin (2 * H + 1),
        ((-1 : ℚ) * ((2 : ℚ) ^ t.val / (2 : ℚ) ^ H)) *
          (if intSignedBit k (true, t) then 1 else 0)) = 0 := by
      refine Finset.sum_eq_zero fun t _ => ?_
      simp [intSignedBit, hneg]
    have hone : (∑ t : Fin (2 * H + 1),
        ((1 : ℚ) * ((2 : ℚ) ^ t.val / (2 : ℚ) ^ H)) *
          (if intSignedBit k (false, t) then 1 else 0)) = (k.natAbs : ℚ) / (2 : ℚ) ^ H := by
      have hsub : ∀ t : Fin (2 * H + 1),
          ((1 : ℚ) * ((2 : ℚ) ^ t.val / (2 : ℚ) ^ H)) *
            (if intSignedBit k (false, t) then 1 else 0) =
          (1 / (2 : ℚ) ^ H) * ((2 : ℚ) ^ t.val * (if k.natAbs.testBit t.val then 1 else 0)) := by
        intro t
        have hb : intSignedBit k (false, t) = k.natAbs.testBit t.val := by simp [intSignedBit, hneg]
        rw [hb]
        split_ifs <;> ring
      simp_rw [hsub, ← Finset.mul_sum, ← hnat]
      ring
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [hzero, hone, zero_add]
    have hk_eq : (k : ℚ) = (k.natAbs : ℚ) := by
      have : k = (k.natAbs : ℤ) := (Int.natAbs_of_nonneg (not_lt.1 hneg)).symm
      exact congrArg (Int.cast (R := ℚ)) this
    rw [hk_eq]

/-- Euclidean division reindexing of a sum over `Fin m` into `Fin R × Fin d` when `m ≤ R * d`. -/
lemma sum_fin_eq_sum_prod_div_mod {m d R : ℕ} {α : Type*} [AddCommMonoid α]
    (hd : 0 < d) (hm : m ≤ R * d) (f : Fin m → α) :
    ∑ x : Fin m, f x =
      ∑ q : Fin R, ∑ r : Fin d,
        if h : q.val * d + r.val < m then f ⟨q.val * d + r.val, h⟩ else 0 := by
  symm
  rw [← Fintype.sum_prod_type (fun p : Fin R × Fin d =>
    if h : p.1.val * d + p.2.val < m then f ⟨p.1.val * d + p.2.val, h⟩ else 0)]
  rw [Finset.sum_dite, Finset.sum_const_zero, add_zero]
  refine Finset.sum_bij'
    (fun p _ => (⟨p.1.1.val * d + p.1.2.val, (Finset.mem_filter.1 p.2).2⟩ : Fin m))
    (fun x _ => ⟨(⟨x.val / d, Nat.div_lt_of_lt_mul (lt_of_lt_of_le x.isLt (by rw [mul_comm]; exact hm))⟩,
                  ⟨x.val % d, Nat.mod_lt _ hd⟩),
      Finset.mem_filter.2 ⟨Finset.mem_univ _, by
        change (x.val / d) * d + x.val % d < m
        rw [Nat.div_add_mod']
        exact x.isLt⟩⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ => Finset.mem_attach _ _)
    (fun p _ => by
      apply Subtype.ext
      ext
      · change (p.1.1.val * d + p.1.2.val) / d = p.1.1.val
        rw [add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt p.1.2.isLt, zero_add]
      · change (p.1.1.val * d + p.1.2.val) % d = p.1.2.val
        rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.1.2.isLt])
    (fun x _ => by
      ext
      change (x.val / d) * d + x.val % d = x.val
      exact Nat.div_add_mod' x.val d)
    (fun _ _ => rfl)

lemma sum_fin_eq_sum_fin_le {m R : ℕ} {α : Type*} [AddCommMonoid α]
    (hm : m ≤ R) (f : Fin m → α) :
    ∑ x : Fin m, f x = ∑ q : Fin R, if h : q.val < m then f ⟨q.val, h⟩ else 0 := by
  symm
  rw [Finset.sum_dite, Finset.sum_const_zero, add_zero]
  refine Finset.sum_bij'
    (fun q _ => (⟨q.1.val, (Finset.mem_filter.1 q.2).2⟩ : Fin m))
    (fun x _ => ⟨⟨x.val, lt_of_lt_of_le x.isLt hm⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, x.isLt⟩⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ => Finset.mem_attach _ _)
    (fun _ _ => by apply Subtype.ext; ext; rfl)
    (fun _ _ => by ext; rfl)
    (fun _ _ => rfl)

/-! ## Section 2: `GaussianFoundations.Seed.Claim ↔ AbcFoundations.NoRingIdentity` -/

/-- The unscaled integer contraction underlying a `RingTerm N`. -/
def ringTermInt {N : ℕ} (t : RingTerm N) : (Fin 4 → Fin (2 ^ N)) → ℤ :=
  signSquare (2 ^ t.p) (2 ^ (N - t.p)) (2 ^ t.p) (2 ^ (N - t.p))
    (fun x l i => t.table 0 x i l)
    (fun x i j => t.table 1 x i j)
    (fun x j k => t.table 2 x k j)
    (fun x k l => t.table 3 x k l)

lemma ringTerm_value_eq_int_div {N : ℕ} (t : RingTerm N) (x : Fin 4 → Fin (2 ^ N)) :
    t.value x = (ringTermInt t x : ℝ) / (2 : ℝ) ^ t.h := by
  unfold RingTerm.value ringTermInt signSquare
  congr 1
  have hsign : ∀ s : SignType, (s : ℝ) = ((s : ℤ) : ℝ) := fun s => by cases s <;> norm_num
  simp only [Int.cast_sum, Int.cast_mul, hsign]
  refine Finset.sum_congr rfl fun i₀₁ _ => ?_
  trans (∑ i₂₃ : Fin (2 ^ t.p), ∑ k₁₂ : Fin (2 ^ (N - t.p)), ∑ k₀₃ : Fin (2 ^ (N - t.p)),
      ((t.table 0 (x 0) i₀₁ k₀₃ : ℤ) : ℝ) * ((t.table 1 (x 1) i₀₁ k₁₂ : ℤ) : ℝ) *
      ((t.table 2 (x 2) i₂₃ k₁₂ : ℤ) : ℝ) * ((t.table 3 (x 3) i₂₃ k₀₃ : ℤ) : ℝ))
  · refine Finset.sum_congr rfl fun i₂₃ _ => Finset.sum_comm
  · exact Finset.sum_comm

lemma abs_ringTermInt_le {N : ℕ} (t : RingTerm N) (x : Fin 4 → Fin (2 ^ N)) :
    |(ringTermInt t x : ℝ)| ≤ (2 : ℝ) ^ (2 * N) := by
  unfold ringTermInt signSquare
  simp only [Int.cast_sum, Int.cast_mul]
  have hmul2 : ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → a * b ≤ 1 := fun a b ha ha1 hb hb1 => by
    nlinarith
  have hterm : ∀ (i : Fin (2 ^ t.p)) (j : Fin (2 ^ (N - t.p)))
      (k : Fin (2 ^ t.p)) (l : Fin (2 ^ (N - t.p))),
      |((t.table 0 (x 0) i l : ℤ) : ℝ) * ((t.table 1 (x 1) i j : ℤ) : ℝ) *
       ((t.table 2 (x 2) k j : ℤ) : ℝ) * ((t.table 3 (x 3) k l : ℤ) : ℝ)| ≤ 1 := by
    intro i j k l
    have habs : ∀ s : SignType, |((s : ℤ) : ℝ)| ≤ 1 := fun s => by cases s <;> norm_num
    simp only [abs_mul]
    have h01 := hmul2 _ _ (abs_nonneg _) (habs (t.table 0 (x 0) i l)) (abs_nonneg _) (habs (t.table 1 (x 1) i j))
    have h012 := hmul2 _ _ (by positivity) h01 (abs_nonneg _) (habs (t.table 2 (x 2) k j))
    exact hmul2 _ _ (by positivity) h012 (abs_nonneg _) (habs (t.table 3 (x 3) k l))
  have hsum : ∀ i : Fin (2 ^ t.p), ∀ j : Fin (2 ^ (N - t.p)), ∀ k : Fin (2 ^ t.p),
      |∑ l : Fin (2 ^ (N - t.p)),
        ((t.table 0 (x 0) i l : ℤ) : ℝ) * ((t.table 1 (x 1) i j : ℤ) : ℝ) *
        ((t.table 2 (x 2) k j : ℤ) : ℝ) * ((t.table 3 (x 3) k l : ℤ) : ℝ)| ≤
        (2 : ℝ) ^ (N - t.p) := by
    intro i j k
    calc _ ≤ ∑ _l : Fin (2 ^ (N - t.p)), (1 : ℝ) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => hterm i j k l)
      _ = (2 : ℝ) ^ (N - t.p) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
              Nat.cast_pow, Nat.cast_ofNat]
  have hsum2 : ∀ i : Fin (2 ^ t.p), ∀ j : Fin (2 ^ (N - t.p)),
      |∑ k : Fin (2 ^ t.p), ∑ l : Fin (2 ^ (N - t.p)),
        ((t.table 0 (x 0) i l : ℤ) : ℝ) * ((t.table 1 (x 1) i j : ℤ) : ℝ) *
        ((t.table 2 (x 2) k j : ℤ) : ℝ) * ((t.table 3 (x 3) k l : ℤ) : ℝ)| ≤
        (2 : ℝ) ^ t.p * (2 : ℝ) ^ (N - t.p) := by
    intro i j
    calc _ ≤ ∑ _k : Fin (2 ^ t.p), (2 : ℝ) ^ (N - t.p) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => hsum i j k)
      _ = (2 : ℝ) ^ t.p * (2 : ℝ) ^ (N - t.p) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_pow, Nat.cast_ofNat]
  have hsum3 : ∀ i : Fin (2 ^ t.p),
      |∑ j : Fin (2 ^ (N - t.p)), ∑ k : Fin (2 ^ t.p), ∑ l : Fin (2 ^ (N - t.p)),
        ((t.table 0 (x 0) i l : ℤ) : ℝ) * ((t.table 1 (x 1) i j : ℤ) : ℝ) *
        ((t.table 2 (x 2) k j : ℤ) : ℝ) * ((t.table 3 (x 3) k l : ℤ) : ℝ)| ≤
        (2 : ℝ) ^ (N - t.p) * ((2 : ℝ) ^ t.p * (2 : ℝ) ^ (N - t.p)) := by
    intro i
    calc _ ≤ ∑ _j : Fin (2 ^ (N - t.p)), ((2 : ℝ) ^ t.p * (2 : ℝ) ^ (N - t.p)) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hsum2 i j)
      _ = (2 : ℝ) ^ (N - t.p) * ((2 : ℝ) ^ t.p * (2 : ℝ) ^ (N - t.p)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_pow, Nat.cast_ofNat]
  calc _ ≤ ∑ _i : Fin (2 ^ t.p), ((2 : ℝ) ^ (N - t.p) * ((2 : ℝ) ^ t.p * (2 : ℝ) ^ (N - t.p))) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hsum3 i)
    _ = (2 : ℝ) ^ t.p * ((2 : ℝ) ^ (N - t.p) * ((2 : ℝ) ^ t.p * (2 : ℝ) ^ (N - t.p))) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_pow, Nat.cast_ofNat]
    _ = (2 : ℝ) ^ (t.p + (N - t.p) + (t.p + (N - t.p))) := by
        simp only [pow_add]; ring
    _ = (2 : ℝ) ^ (2 * N) := by
        have hadd : t.p + (N - t.p) = N := Nat.add_sub_of_le t.hp
        rw [hadd, two_mul]

/-- Direction 1: `¬ AbcFoundations.NoRingIdentity → CrossingBuilt`
(equivalently `GaussianFoundations.Seed.Claim → AbcFoundations.NoRingIdentity`). -/
theorem crossingBuilt_of_not_noRingIdentity (hnot : ¬ NoRingIdentity) : CrossingBuilt := by
  intro δ hδ C_seed
  have hno : ∀ δ' : ℝ, 0 < δ' → ∀ C : ℕ, ∀ᶠ N : ℕ in atTop,
      ∃ J : ℕ, (J : ℝ) ≤ (2 : ℝ) ^ (δ' * N) ∧
        RingIdentity N J (1 / 2 ^ (C * N)) (1 / 2 ^ (2 * C * N)) := by
    intro δ' hδ' C
    by_contra h
    apply hnot
    refine ⟨δ', C, hδ', ?_⟩
    rw [Filter.Frequently]
    intro hev
    apply h
    filter_upwards [hev] with N hN
    push Not at hN
    exact hN
  let C₁ : ℕ := max 1 (Nat.ceil C_seed + 3)
  have hC₁_bound : C_seed + 3 ≤ (C₁ : ℝ) := by
    have h1 : (Nat.ceil C_seed + 3 : ℕ) ≤ C₁ := le_max_right _ _
    have h2 : C_seed ≤ (Nat.ceil C_seed : ℝ) := Nat.le_ceil C_seed
    have h3 : ((Nat.ceil C_seed + 3 : ℕ) : ℝ) ≤ (C₁ : ℝ) := by exact_mod_cast h1
    push_cast at h3; linarith
  filter_upwards [hno (δ / 2) (by positivity) C₁,
    Filter.eventually_ge_atTop (max (Nat.ceil (8 / δ) + 1) 1)] with N hRI hN
  obtain ⟨J, hJcard, t, Z, happrox⟩ := hRI
  have hN_delta : Nat.ceil (8 / δ) + 1 ≤ N := (le_max_left _ _).trans hN
  have hN_pos : 1 ≤ N := (le_max_right _ _).trans hN
  let S : Fin J → Finset ((Fin 4 → Fin (2 ^ N)) → ℤ) := fun j =>
    Finset.univ.image
      (signSquareBool (2 ^ (t j).p) (2 ^ (N - (t j).p)) (2 ^ (t j).p) (2 ^ (N - (t j).p))
        (fun x l i => (t j).table 0 x i l) (fun x i j' => (t j).table 1 x i j')
        (fun x j' k => (t j).table 2 x k j') (fun x k l => (t j).table 3 x k l))
  let 𝓕 : Finset ((Fin 4 → Fin (2 ^ N)) → ℤ) := Finset.univ.biUnion S
  refine ⟨𝓕, ?_, ?_, ?_⟩
  · -- Cardinality bound `|𝓕| ≤ 16 * J ≤ 2 ^ (δ * N)`
    have hScard : ∀ j : Fin J, (S j).card ≤ 16 := fun j =>
      (Finset.card_image_le).trans (by decide)
    have hcard_nat : 𝓕.card ≤ J * 16 := by
      calc 𝓕.card ≤ ∑ j : Fin J, (S j).card := Finset.card_biUnion_le
        _ ≤ ∑ _j : Fin J, 16 := Finset.sum_le_sum fun j _ => hScard j
        _ = J * 16 := by simp
    have hcard_real : (𝓕.card : ℝ) ≤ (2 : ℝ) ^ (δ / 2 * N) * (2 : ℝ) ^ (4 : ℝ) := by
      have h1 : (𝓕.card : ℝ) ≤ (J : ℝ) * 16 := by exact_mod_cast hcard_nat
      calc (𝓕.card : ℝ) ≤ (J : ℝ) * 16 := h1
        _ ≤ (2 : ℝ) ^ (δ / 2 * N) * 16 := by gcongr
        _ = (2 : ℝ) ^ (δ / 2 * N) * (2 : ℝ) ^ (4 : ℝ) := by norm_num
    rw [← Real.rpow_add two_pos] at hcard_real
    refine hcard_real.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    have h8 : 8 / δ ≤ (N : ℝ) := by
      have h1 : 8 / δ ≤ (Nat.ceil (8 / δ) : ℝ) := Nat.le_ceil (8 / δ)
      have h2 : ((Nat.ceil (8 / δ) + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_delta
      push_cast at h2; linarith
    have : 8 ≤ (N : ℝ) * δ := (div_le_iff₀ hδ).1 h8
    linarith
  · -- Thinness of every element in `𝓕`
    intro F hF
    obtain ⟨j, -, hFj⟩ := Finset.mem_biUnion.1 hF
    obtain ⟨σ, -, rfl⟩ := Finset.mem_image.1 hFj
    exact signSquareBool_isThin (t j).hp hδ _ _ _ _ σ
  · -- Membership in `nearSpan ℚ (2 ^ (-(C_seed * N))) 𝓕`
    let u : (Fin 4 → Fin (2 ^ N)) → ℝ :=
      ∑ j : Fin J, ((2 : ℝ) ^ (C₁ * N) / (2 : ℝ) ^ (t j).h) • ofInt ℝ (ringTermInt (t j))
    have hu_mem : u ∈ Submodule.span ℝ (ofInt ℝ '' (𝓕 : Set ((Fin 4 → Fin (2 ^ N)) → ℤ))) := by
      refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
      exact ofInt_signSquare_mem_span _ _ _ _ _ _ _ _ fun σ =>
        Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, Finset.mem_image_of_mem _ (Finset.mem_univ σ)⟩
    have htwo : ofInt ℚ (GaussianFoundations.Seed.crossing (2 ^ N)) ∈
        nearSpan ℚ (3 * (((2 : ℝ) ^ (C₁ * N))⁻¹ + ((2 ^ (C₁ * N) : ℕ) : ℝ)⁻¹)) 𝓕 := by
      refine ofInt_mem_nearSpan_of_twoError (abs_crossing_le_one (2 ^ N))
        (Nat.two_pow_pos (C₁ * N)) (by positivity) ⟨u, hu_mem, Z, fun x => ?_⟩
      have hx := happrox x
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (C₁ * N) := by positivity
      have hmul : |(2 : ℝ) ^ (C₁ * N) *
          (1 / (2 : ℝ) ^ (C₁ * N) * (AbcFoundations.crossing N x : ℝ) -
            ∑ j : Fin J, (t j).value x - (Z x : ℝ))| ≤
          (2 : ℝ) ^ (C₁ * N) * (1 / (2 : ℝ) ^ (2 * C₁ * N)) := by
        rw [abs_mul, abs_of_pos hpos]
        exact mul_le_mul_of_nonneg_left hx hpos.le
      have hlhs : (2 : ℝ) ^ (C₁ * N) *
          (1 / (2 : ℝ) ^ (C₁ * N) * (AbcFoundations.crossing N x : ℝ) -
            ∑ j : Fin J, (t j).value x - (Z x : ℝ)) =
          (GaussianFoundations.Seed.crossing (2 ^ N) x : ℝ) - u x -
            ((2 ^ (C₁ * N) : ℕ) : ℝ) * (Z x : ℝ) := by
        have hcr : AbcFoundations.crossing N x = GaussianFoundations.Seed.crossing (2 ^ N) x := rfl
        rw [hcr]
        simp only [u, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ofInt_apply,
          ringTerm_value_eq_int_div, Nat.cast_pow, Nat.cast_ofNat]
        rw [mul_sub, mul_sub, Finset.mul_sum]
        have hc : (2 : ℝ) ^ (C₁ * N) * (1 / (2 : ℝ) ^ (C₁ * N) *
            (GaussianFoundations.Seed.crossing (2 ^ N) x : ℝ)) =
            (GaussianFoundations.Seed.crossing (2 ^ N) x : ℝ) := by field_simp
        rw [hc]
        have hsum_eq : ∑ j : Fin J, (2 : ℝ) ^ (C₁ * N) * ((ringTermInt (t j) x : ℝ) / (2 : ℝ) ^ (t j).h) =
            ∑ j : Fin J, (2 : ℝ) ^ (C₁ * N) / (2 : ℝ) ^ (t j).h * (ringTermInt (t j) x : ℝ) :=
          Finset.sum_congr rfl fun j _ => by ring
        rw [hsum_eq]
      have hrhs : (2 : ℝ) ^ (C₁ * N) * (1 / (2 : ℝ) ^ (2 * C₁ * N)) = ((2 : ℝ) ^ (C₁ * N))⁻¹ := by
        have h2 : 2 * C₁ * N = C₁ * N + C₁ * N := by ring
        rw [h2, pow_add]
        field_simp
      rw [hlhs, hrhs] at hmul
      exact hmul
    refine nearSpan_mono ?_ subset_rfl htwo
    have hpow_le : (6 : ℝ) * (2 : ℝ) ^ (C_seed * (N : ℝ)) ≤ (2 : ℝ) ^ (C₁ * N) := by
      have h6 : (6 : ℝ) ≤ (2 : ℝ) ^ (3 : ℝ) := by norm_num
      calc (6 : ℝ) * (2 : ℝ) ^ (C_seed * (N : ℝ))
          ≤ (2 : ℝ) ^ (3 : ℝ) * (2 : ℝ) ^ (C_seed * (N : ℝ)) := by gcongr
        _ = (2 : ℝ) ^ (3 + C_seed * (N : ℝ)) := (Real.rpow_add two_pos _ _).symm
        _ ≤ (2 : ℝ) ^ (((C₁ * N : ℕ) : ℝ)) := by
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            push_cast
            have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos
            nlinarith
        _ = (2 : ℝ) ^ (C₁ * N) := Real.rpow_natCast 2 (C₁ * N)
    have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (C₁ * N) := by positivity
    rw [Real.rpow_neg (by norm_num), Nat.cast_pow, Nat.cast_ofNat]
    have hlhs : 3 * (((2 : ℝ) ^ (C₁ * N))⁻¹ + ((2 : ℝ) ^ (C₁ * N))⁻¹) =
        6 / (2 : ℝ) ^ (C₁ * N) := by ring
    rw [hlhs, inv_eq_one_div, div_le_div_iff₀ hpos2 (by positivity)]
    linarith

/-- Splitting any `IsSquare` with bounded bond dimensions into `R ^ 6` zero-shift `RingTerm N`s. -/
lemma split_isSquare_into_ringTerms {N ab bc cd da ac bd p R : ℕ}
    {F : (Fin 4 → Fin (2 ^ N)) → ℤ}
    (hp : p ≤ N) (hF : IsSquare ab bc cd da ac bd F)
    (hab : ab ≤ R * 2 ^ p) (hbc : bc ≤ R * 2 ^ (N - p))
    (hcd : cd ≤ R * 2 ^ p) (hda : da ≤ R * 2 ^ (N - p))
    (hac : ac ≤ R) (hbd : bd ≤ R) :
    ∃ g : (Fin R × Fin R × Fin R × Fin R × Fin R × Fin R) → RingTerm N,
      (∀ ρ, (g ρ).h = 0) ∧
      ∀ x, (F x : ℝ) = ∑ ρ, (g ρ).value x := by
  classical
  obtain ⟨A, B, C, D, hFval⟩ := hF
  let mkTerm (ρ : Fin R × Fin R × Fin R × Fin R × Fin R × Fin R) : RingTerm N :=
    let r_ab := ρ.1
    let r_bc := ρ.2.1
    let r_cd := ρ.2.2.1
    let r_da := ρ.2.2.2.1
    let r_ac := ρ.2.2.2.2.1
    let r_bd := ρ.2.2.2.2.2
    { p := p
      hp := hp
      h := 0
      table := fun v x i k =>
        match v with
        | ⟨0, _⟩ =>
          if h : r_ab.val * 2 ^ p + i.val < ab ∧ r_da.val * 2 ^ (N - p) + k.val < da ∧ r_ac.val < ac
          then if A x ⟨_, h.2.1⟩ ⟨_, h.1⟩ ⟨_, h.2.2⟩ then SignType.pos else SignType.zero
          else SignType.zero
        | ⟨1, _⟩ =>
          if h : r_ab.val * 2 ^ p + i.val < ab ∧ r_bc.val * 2 ^ (N - p) + k.val < bc ∧ r_bd.val < bd
          then if B x ⟨_, h.1⟩ ⟨_, h.2.1⟩ ⟨_, h.2.2⟩ then SignType.pos else SignType.zero
          else SignType.zero
        | ⟨2, _⟩ =>
          if h : r_bc.val * 2 ^ (N - p) + k.val < bc ∧ r_cd.val * 2 ^ p + i.val < cd ∧ r_ac.val < ac
          then if C x ⟨_, h.1⟩ ⟨_, h.2.1⟩ ⟨_, h.2.2⟩ then SignType.pos else SignType.zero
          else SignType.zero
        | ⟨3, _⟩ =>
          if h : r_cd.val * 2 ^ p + i.val < cd ∧ r_da.val * 2 ^ (N - p) + k.val < da ∧ r_bd.val < bd
          then if D x ⟨_, h.1⟩ ⟨_, h.2.1⟩ ⟨_, h.2.2⟩ then SignType.pos else SignType.zero
          else SignType.zero }
  refine ⟨mkTerm, fun _ => rfl, fun x => ?_⟩
  have hterm_eq : ∀ (r_ab r_bc r_cd r_da r_ac r_bd : Fin R)
      (i₀₁ : Fin (2 ^ p)) (i₂₃ : Fin (2 ^ p))
      (k₀₃ : Fin (2 ^ (N - p))) (k₁₂ : Fin (2 ^ (N - p))),
      ((mkTerm (r_ab, r_bc, r_cd, r_da, r_ac, r_bd)).table 0 (x 0) i₀₁ k₀₃ : ℝ) *
      ((mkTerm (r_ab, r_bc, r_cd, r_da, r_ac, r_bd)).table 1 (x 1) i₀₁ k₁₂ : ℝ) *
      ((mkTerm (r_ab, r_bc, r_cd, r_da, r_ac, r_bd)).table 2 (x 2) i₂₃ k₁₂ : ℝ) *
      ((mkTerm (r_ab, r_bc, r_cd, r_da, r_ac, r_bd)).table 3 (x 3) i₂₃ k₀₃ : ℝ) =
      if hi : r_ab.val * 2 ^ p + i₀₁.val < ab then
        if hj : r_bc.val * 2 ^ (N - p) + k₁₂.val < bc then
          if hk : r_cd.val * 2 ^ p + i₂₃.val < cd then
            if hl : r_da.val * 2 ^ (N - p) + k₀₃.val < da then
              if hp' : r_ac.val < ac then
                if hq' : r_bd.val < bd then
                  if A (x 0) ⟨_, hl⟩ ⟨_, hi⟩ ⟨_, hp'⟩ ∧ B (x 1) ⟨_, hi⟩ ⟨_, hj⟩ ⟨_, hq'⟩ ∧
                     C (x 2) ⟨_, hj⟩ ⟨_, hk⟩ ⟨_, hp'⟩ ∧ D (x 3) ⟨_, hk⟩ ⟨_, hl⟩ ⟨_, hq'⟩
                  then (1 : ℝ) else 0
                else 0
              else 0
            else 0
          else 0
        else 0
      else 0 := by
    intro r_ab r_bc r_cd r_da r_ac r_bd i₀₁ i₂₃ k₀₃ k₁₂
    dsimp only [mkTerm]
    by_cases hi : r_ab.val * 2 ^ p + i₀₁.val < ab
    · by_cases hj : r_bc.val * 2 ^ (N - p) + k₁₂.val < bc
      · by_cases hk : r_cd.val * 2 ^ p + i₂₃.val < cd
        · by_cases hl : r_da.val * 2 ^ (N - p) + k₀₃.val < da
          · by_cases hp' : r_ac.val < ac
            · by_cases hq' : r_bd.val < bd
              · simp only [hi, hj, hk, hl, hp', hq', and_self, ↓reduceDIte]
                cases A (x 0) ⟨_, hl⟩ ⟨_, hi⟩ ⟨_, hp'⟩ <;>
                cases B (x 1) ⟨_, hi⟩ ⟨_, hj⟩ ⟨_, hq'⟩ <;>
                cases C (x 2) ⟨_, hj⟩ ⟨_, hk⟩ ⟨_, hp'⟩ <;>
                cases D (x 3) ⟨_, hk⟩ ⟨_, hl⟩ ⟨_, hq'⟩ <;>
                norm_num
              · simp [hi, hj, hk, hl, hp', hq']
            · simp [hi, hj, hk, hl, hp']
          · simp [hi, hj, hk, hl]
        · simp [hi, hj, hk]
      · simp [hi, hj]
    · simp [hi]
  have hFreal : (F x : ℝ) =
      ∑ i : Fin ab, ∑ j : Fin bc, ∑ k : Fin cd, ∑ l : Fin da, ∑ p' : Fin ac, ∑ q' : Fin bd,
        if A (x 0) l i p' ∧ B (x 1) i j q' ∧ C (x 2) j k p' ∧ D (x 3) k l q'
        then (1 : ℝ) else 0 := by
    rw [hFval x]
    push_cast
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun p' _ => Finset.sum_congr rfl fun q' _ => ?_
    split_ifs <;> norm_num
  rw [hFreal]
  rw [sum_fin_eq_sum_prod_div_mod (Nat.two_pow_pos p) hab]
  have hreidx :
      (∑ r_ab : Fin R, ∑ i₀₁ : Fin (2 ^ p),
        if hi : r_ab.val * 2 ^ p + i₀₁.val < ab then
          ∑ j : Fin bc, ∑ k : Fin cd, ∑ l : Fin da, ∑ p' : Fin ac, ∑ q' : Fin bd,
            if A (x 0) l ⟨_, hi⟩ p' ∧ B (x 1) ⟨_, hi⟩ j q' ∧
               C (x 2) j k p' ∧ D (x 3) k l q' then (1 : ℝ) else 0
        else 0) =
      ∑ r_ab : Fin R, ∑ i₀₁ : Fin (2 ^ p),
      ∑ r_bc : Fin R, ∑ k₁₂ : Fin (2 ^ (N - p)),
      ∑ r_cd : Fin R, ∑ i₂₃ : Fin (2 ^ p),
      ∑ r_da : Fin R, ∑ k₀₃ : Fin (2 ^ (N - p)),
      ∑ r_ac : Fin R, ∑ r_bd : Fin R,
        ((mkTerm (r_ab, r_bc, r_cd, r_da, r_ac, r_bd)).table 0 (x 0) i₀₁ k₀₃ : ℝ) *
        ((mkTerm (r_ab, r_bc, r_cd, r_da, r_ac, r_bd)).table 1 (x 1) i₀₁ k₁₂ : ℝ) *
        ((mkTerm (r_ab, r_bc, r_cd, r_da, r_ac, r_bd)).table 2 (x 2) i₂₃ k₁₂ : ℝ) *
        ((mkTerm (r_ab, r_bc, r_cd, r_da, r_ac, r_bd)).table 3 (x 3) i₂₃ k₀₃ : ℝ) := by
    refine Finset.sum_congr rfl fun r_ab _ => Finset.sum_congr rfl fun i₀₁ _ => ?_
    split_ifs with hi
    · rw [sum_fin_eq_sum_prod_div_mod (Nat.two_pow_pos (N - p)) hbc]
      refine Finset.sum_congr rfl fun r_bc _ => Finset.sum_congr rfl fun k₁₂ _ => ?_
      split_ifs with hj
      · rw [sum_fin_eq_sum_prod_div_mod (Nat.two_pow_pos p) hcd]
        refine Finset.sum_congr rfl fun r_cd _ => Finset.sum_congr rfl fun i₂₃ _ => ?_
        split_ifs with hk
        · rw [sum_fin_eq_sum_prod_div_mod (Nat.two_pow_pos (N - p)) hda]
          refine Finset.sum_congr rfl fun r_da _ => Finset.sum_congr rfl fun k₀₃ _ => ?_
          split_ifs with hl
          · rw [sum_fin_eq_sum_fin_le hac]
            refine Finset.sum_congr rfl fun r_ac _ => ?_
            split_ifs with hp'
            · rw [sum_fin_eq_sum_fin_le hbd]
              refine Finset.sum_congr rfl fun r_bd _ => ?_
              rw [hterm_eq, dif_pos hi, dif_pos hj, dif_pos hk, dif_pos hl, dif_pos hp']
            · symm; refine Finset.sum_eq_zero fun r_bd _ => ?_
              rw [hterm_eq, dif_pos hi, dif_pos hj, dif_pos hk, dif_pos hl, dif_neg hp']
          · symm; refine Finset.sum_eq_zero fun r_ac _ => Finset.sum_eq_zero fun r_bd _ => ?_
            rw [hterm_eq, dif_pos hi, dif_pos hj, dif_pos hk, dif_neg hl]
        · symm; refine Finset.sum_eq_zero fun r_da _ => Finset.sum_eq_zero fun k₀₃ _ =>
            Finset.sum_eq_zero fun r_ac _ => Finset.sum_eq_zero fun r_bd _ => ?_
          rw [hterm_eq, dif_pos hi, dif_pos hj, dif_neg hk]
      · symm; refine Finset.sum_eq_zero fun r_cd _ => Finset.sum_eq_zero fun i₂₃ _ =>
          Finset.sum_eq_zero fun r_da _ => Finset.sum_eq_zero fun k₀₃ _ =>
          Finset.sum_eq_zero fun r_ac _ => Finset.sum_eq_zero fun r_bd _ => ?_
        rw [hterm_eq, dif_pos hi, dif_neg hj]
    · symm; refine Finset.sum_eq_zero fun r_bc _ => Finset.sum_eq_zero fun k₁₂ _ =>
        Finset.sum_eq_zero fun r_cd _ => Finset.sum_eq_zero fun i₂₃ _ =>
        Finset.sum_eq_zero fun r_da _ => Finset.sum_eq_zero fun k₀₃ _ =>
        Finset.sum_eq_zero fun r_ac _ => Finset.sum_eq_zero fun r_bd _ => ?_
      rw [hterm_eq, dif_neg hi]
  rw [hreidx]
  have hmk0 : ∀ ρ, (mkTerm ρ).h = 0 := fun _ => rfl
  simp only [RingTerm.value, hmk0, pow_zero, div_one]
  symm
  -- Abstract the summand behind an opaque helper so sum commutation takes ~0 heartbeats
  have hcomm10 : ∀ (G : Fin R → Fin R → Fin R → Fin R → Fin R → Fin R →
      Fin (2 ^ p) → Fin (2 ^ p) → Fin (2 ^ (N - p)) → Fin (2 ^ (N - p)) → ℝ),
      (∑ ρ : Fin R × Fin R × Fin R × Fin R × Fin R × Fin R,
        ∑ i₀₁ : Fin (2 ^ p), ∑ i₂₃ : Fin (2 ^ p),
        ∑ k₀₃ : Fin (2 ^ (N - p)), ∑ k₁₂ : Fin (2 ^ (N - p)),
          G ρ.1 ρ.2.1 ρ.2.2.1 ρ.2.2.2.1 ρ.2.2.2.2.1 ρ.2.2.2.2.2 i₀₁ i₂₃ k₀₃ k₁₂) =
      ∑ r_ab : Fin R, ∑ i₀₁ : Fin (2 ^ p),
      ∑ r_bc : Fin R, ∑ k₁₂ : Fin (2 ^ (N - p)),
      ∑ r_cd : Fin R, ∑ i₂₃ : Fin (2 ^ p),
      ∑ r_da : Fin R, ∑ k₀₃ : Fin (2 ^ (N - p)),
      ∑ r_ac : Fin R, ∑ r_bd : Fin R,
        G r_ab r_bc r_cd r_da r_ac r_bd i₀₁ i₂₃ k₀₃ k₁₂ := by
    intro G
    let e : (Fin R × Fin R × Fin R × Fin R × Fin R × Fin R) ×
            (Fin (2 ^ p) × Fin (2 ^ p) × Fin (2 ^ (N - p)) × Fin (2 ^ (N - p))) ≃
            (Fin R × Fin (2 ^ p) × Fin R × Fin (2 ^ (N - p)) × Fin R × Fin (2 ^ p) ×
             Fin R × Fin (2 ^ (N - p)) × Fin R × Fin R) :=
      { toFun := fun ⟨(r_ab, r_bc, r_cd, r_da, r_ac, r_bd), (i₀₁, i₂₃, k₀₃, k₁₂)⟩ =>
          (r_ab, i₀₁, r_bc, k₁₂, r_cd, i₂₃, r_da, k₀₃, r_ac, r_bd)
        invFun := fun (r_ab, i₀₁, r_bc, k₁₂, r_cd, i₂₃, r_da, k₀₃, r_ac, r_bd) =>
          ((r_ab, r_bc, r_cd, r_da, r_ac, r_bd), (i₀₁, i₂₃, k₀₃, k₁₂))
        left_inv := fun ⟨(_, _, _, _, _, _), (_, _, _, _)⟩ => rfl
        right_inv := fun (_, _, _, _, _, _, _, _, _, _) => rfl }
    have h := e.sum_comp (fun t =>
      G t.1 t.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2.2.1
        t.2.2.2.2.2.2.2.2.2 t.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2.2.1 t.2.2.2.1)
    rw [Fintype.sum_prod_type] at h
    simpa only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk] using h
  exact hcomm10 fun r_ab r_bc r_cd r_da r_ac r_bd i₀₁ i₂₃ k₀₃ k₁₂ =>
    ((mkTerm (r_ab, r_bc, r_cd, r_da, r_ac, r_bd)).table 0 (x 0) i₀₁ k₀₃ : ℝ) *
    ((mkTerm (r_ab, r_bc, r_cd, r_da, r_ac, r_bd)).table 1 (x 1) i₀₁ k₁₂ : ℝ) *
    ((mkTerm (r_ab, r_bc, r_cd, r_da, r_ac, r_bd)).table 2 (x 2) i₂₃ k₁₂ : ℝ) *
    ((mkTerm (r_ab, r_bc, r_cd, r_da, r_ac, r_bd)).table 3 (x 3) i₂₃ k₀₃ : ℝ)

/-- Splitting any `IsThin δ N F` into `(2 ^ (r + 1)) ^ 6` zero-shift `RingTerm N`s when `δ * N ≤ r`. -/
lemma split_isThin_into_ringTerms {δ : ℝ} {N r : ℕ} {F : (Fin 4 → Fin (2 ^ N)) → ℤ}
    (hF : IsThin δ N F) (hr : δ * (N : ℝ) ≤ (r : ℝ)) :
    let R := 2 ^ (r + 1)
    ∃ g : (Fin R × Fin R × Fin R × Fin R × Fin R × Fin R) → RingTerm N,
      (∀ ρ, (g ρ).h = 0) ∧
      ∀ x, (F x : ℝ) = ∑ ρ, (g ρ).value x := by
  obtain ⟨θ, ab, bc, cd, da, ac, bd, h0, h1, hsq, hab, hcd, hbc, hda, hac, hbd⟩ := hF
  have hu : (⌊θ * (N : ℝ)⌋₊ : ℝ) ≤ θ * (N : ℝ) := Nat.floor_le (by positivity)
  have hu' : θ * (N : ℝ) < (⌊θ * (N : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  let p : ℕ := ⌊θ * (N : ℝ)⌋₊
  have hp : p ≤ N := by
    have : (p : ℝ) ≤ (N : ℝ) := hu.trans (mul_le_of_le_one_left (Nat.cast_nonneg N) h1)
    exact_mod_cast this
  have hkey : ∀ {a w : ℕ} {y : ℝ}, (a : ℝ) ≤ (2 : ℝ) ^ y → y ≤ (r : ℝ) + 1 + (w : ℝ) →
      a ≤ 2 ^ (r + 1) * 2 ^ w := by
    intro a w y ha hy
    rw [← pow_add]
    have hreal : (a : ℝ) ≤ ((2 ^ (r + 1 + w) : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      refine ha.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
      push_cast; linarith
    exact_mod_cast hreal
  have hsub : ((N - p : ℕ) : ℝ) = (N : ℝ) - (p : ℝ) := Nat.cast_sub hp
  refine split_isSquare_into_ringTerms hp hsq
    (hkey hab (by linarith))
    (hkey hbc (by linarith))
    (hkey hcd (by linarith))
    (hkey hda (by linarith))
    (by simpa using hkey (w := 0) hac (by push_cast; linarith))
    (by simpa using hkey (w := 0) hbd (by push_cast; linarith))

/-- Strong form of Direction 2: `CrossingBuilt` yields eventual `RingIdentity` witnesses
whose dyadic shifts `(t j).h` are uniformly bounded by `(2 * C + 5) * N`. -/
lemma bounded_ringIdentity_of_crossingBuilt (hCB : CrossingBuilt) {δ : ℝ} (hδ : 0 < δ) (C : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      ∃ (J : ℕ) (t : Fin J → RingTerm N) (Z : (Fin 4 → Fin (2 ^ N)) → ℤ),
        (J : ℝ) ≤ (2 : ℝ) ^ (δ * N) ∧
        (∀ j : Fin J, (t j).h ≤ (2 * C + 5) * N) ∧
        ∀ x : Fin 4 → Fin (2 ^ N),
          |(1 / (2 : ℝ) ^ (C * N)) * (AbcFoundations.crossing N x : ℝ) -
            (∑ j : Fin J, (t j).value x) - (Z x : ℝ)| ≤ 1 / (2 : ℝ) ^ (2 * C * N) := by
  let δ₁ : ℝ := min (δ / 16) (1 / 16)
  have hδ₁_pos : 0 < δ₁ := lt_min (by positivity) (by norm_num)
  have hδ₁_le1 : δ₁ ≤ δ / 16 := min_le_left _ _
  have hδ₁_le2 : δ₁ ≤ 1 / 16 := min_le_right _ _
  let C₁ : ℝ := 2 * (C : ℝ) + 6
  have hCB_ev := hCB δ₁ hδ₁_pos C₁
  have hpoly := poly_le_two_rpow_eventually ((2 * (C : ℝ) + 5) * 4096) 1 (show (0 : ℝ) < δ / 2 by positivity)
  have hcomb : ∀ᶠ N : ℕ in atTop,
      (∃ 𝓕 : Finset ((Fin 4 → Fin (2 ^ N)) → ℤ),
        (𝓕.card : ℝ) ≤ (2 : ℝ) ^ (δ₁ * N) ∧ (∀ F ∈ 𝓕, IsThin δ₁ N F) ∧
        ofInt ℚ (GaussianFoundations.Seed.crossing (2 ^ N)) ∈
          nearSpan ℚ ((2 : ℝ) ^ (-(C₁ * N))) 𝓕) ∧
      ((2 * (C : ℝ) + 5) * 4096) * (N : ℝ) ^ 1 ≤ (2 : ℝ) ^ (δ / 2 * N) ∧
      24 ≤ N :=
    hCB_ev.and (hpoly.and (Filter.eventually_ge_atTop 24))
  filter_upwards [hcomb] with N ⟨⟨𝓕, h𝓕card, h𝓕thin, hX⟩, hpolyN, hN24⟩
  have hN1 : 1 ≤ N := by omega
  let r : ℕ := ⌊δ₁ * (N : ℝ)⌋₊ + 1
  have hr : δ₁ * (N : ℝ) ≤ (r : ℝ) := by
    have := (Nat.lt_floor_add_one (δ₁ * (N : ℝ))).le
    exact_mod_cast this
  have hr_le : (r : ℝ) ≤ δ₁ * (N : ℝ) + 1 := by
    have := Nat.floor_le (show 0 ≤ δ₁ * (N : ℝ) by positivity)
    dsimp only [r]; push_cast; linarith
  let R : ℕ := 2 ^ (r + 1)
  have hsplitF : ∀ F : {F // F ∈ 𝓕},
      ∃ g : (Fin R × Fin R × Fin R × Fin R × Fin R × Fin R) → RingTerm N,
        (∀ ρ, (g ρ).h = 0) ∧ ∀ x, (F.1 x : ℝ) = ∑ ρ, (g ρ).value x :=
    fun F => split_isThin_into_ringTerms (h𝓕thin F.1 F.2) hr
  choose g hg0 hgval using hsplitF
  -- Bound `|F x| ≤ R^6 * 2^(2*N)` for each `F ∈ 𝓕`
  have hF_bound : ∀ F : {F // F ∈ 𝓕}, ∀ x, |(F.1 x : ℝ)| ≤ (R : ℝ) ^ 6 * (2 : ℝ) ^ (2 * N) := by
    intro F x
    rw [hgval F x]
    calc |∑ ρ : Fin R × Fin R × Fin R × Fin R × Fin R × Fin R, (g F ρ).value x|
        ≤ ∑ ρ : Fin R × Fin R × Fin R × Fin R × Fin R × Fin R, |(g F ρ).value x| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ρ : Fin R × Fin R × Fin R × Fin R × Fin R × Fin R, (2 : ℝ) ^ (2 * N) := by
            refine Finset.sum_le_sum fun ρ _ => ?_
            rw [ringTerm_value_eq_int_div, hg0 F ρ, pow_zero, div_one]
            exact abs_ringTermInt_le (g F ρ) x
      _ = (R : ℝ) ^ 6 * (2 : ℝ) ^ (2 * N) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              nsmul_eq_mul]
            push_cast; ring
  -- Apply `rounds_of_mem` at `μ = 1 / 2^(C * N)`.
  have hX_real : ofInt ℝ (GaussianFoundations.Seed.crossing (2 ^ N)) ∈
      nearSpan ℝ ((2 : ℝ) ^ (-(C₁ * N))) 𝓕 := ofInt_mem_nearSpan.2 hX
  have hrounds := rounds_of_mem (by positivity) hX_real (1 / (2 : ℝ) ^ (C * N))
  obtain ⟨Z, hZ⟩ := hrounds
  obtain ⟨c, hc⟩ := near_iff.1 hZ
  -- Absorb integer parts `⌊c F⌋` into `Z` and expand fractional parts in binary to `L = (2*C + 5)*N` bits.
  let L : ℕ := (2 * C + 5) * N
  let Z' : (Fin 4 → Fin (2 ^ N)) → ℤ := fun x => Z x + ∑ F ∈ 𝓕, ⌊c F⌋ * F x
  let kOf : ((Fin 4 → Fin (2 ^ N)) → ℤ) → ℕ := fun F => ⌊(2 : ℝ) ^ L * Int.fract (c F)⌋₊
  have hkOf_lt : ∀ F, kOf F < 2 ^ L := by
    intro F
    have hlt : (2 : ℝ) ^ L * Int.fract (c F) < ((2 ^ L : ℕ) : ℝ) := by
      have h1 := Int.fract_lt_one (c F)
      push_cast; nlinarith [show (0 : ℝ) < (2 : ℝ) ^ L by positivity]
    exact (Nat.floor_lt (mul_nonneg (by positivity) (Int.fract_nonneg _))).2 hlt
  have hfract_approx : ∀ F, |Int.fract (c F) - (kOf F : ℝ) / (2 : ℝ) ^ L| ≤ 1 / (2 : ℝ) ^ L := by
    intro F
    have hposL : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
    have h1 : (kOf F : ℝ) ≤ (2 : ℝ) ^ L * Int.fract (c F) :=
      Nat.floor_le (mul_nonneg hposL.le (Int.fract_nonneg _))
    have h2 : (2 : ℝ) ^ L * Int.fract (c F) < (kOf F : ℝ) + 1 := Nat.lt_floor_add_one _
    have hnn : 0 ≤ Int.fract (c F) - (kOf F : ℝ) / (2 : ℝ) ^ L := by
      rw [sub_nonneg, div_le_iff₀ hposL]; linarith
    rw [abs_of_nonneg hnn, sub_le_iff_le_add]
    have hdiv : Int.fract (c F) < ((kOf F : ℝ) + 1) / (2 : ℝ) ^ L :=
      (lt_div_iff₀ hposL).2 (by linarith)
    linarith [show ((kOf F : ℝ) + 1) / (2 : ℝ) ^ L = (kOf F : ℝ) / (2 : ℝ) ^ L + 1 / (2 : ℝ) ^ L by ring]
  -- Construct the indexed family of `RingTerm N`s over `{F // F ∈ 𝓕} × (Fin R)^6 × Fin L`.
  let Idx := {F // F ∈ 𝓕} × (Fin R × Fin R × Fin R × Fin R × Fin R × Fin R) × Fin L
  let J : ℕ := Fintype.card Idx
  let eIdx : Fin J ≃ Idx := (Fintype.equivFin Idx).symm
  let termOf : Idx → RingTerm N := fun ⟨F, ρ, b⟩ =>
    let base := g F ρ
    { p := base.p
      hp := base.hp
      h := L - b.val
      table := fun v x i k =>
        if v = 0 then
          if (kOf F.1).testBit b.val then base.table 0 x i k else SignType.zero
        else base.table v x i k }
  have htermOf_val : ∀ (F : {F // F ∈ 𝓕}) (ρ : Fin R × Fin R × Fin R × Fin R × Fin R × Fin R)
      (b : Fin L) (x : Fin 4 → Fin (2 ^ N)),
      (termOf (F, ρ, b)).value x =
        ((if (kOf F.1).testBit b.val then (1 : ℝ) else 0) * (2 : ℝ) ^ b.val / (2 : ℝ) ^ L) *
          (g F ρ).value x := by
    intro F ρ b x
    have hsub : (2 : ℝ) ^ (L - b.val) = (2 : ℝ) ^ L / (2 : ℝ) ^ b.val := by
      have hle : b.val ≤ L := b.isLt.le
      rw [eq_div_iff (by positivity), ← pow_add, Nat.sub_add_cancel hle]
    by_cases hb : (kOf F.1).testBit b.val = true
    · simp only [termOf, RingTerm.value, hb, ↓reduceIte, one_mul, hg0 F ρ, pow_zero, div_one]
      rw [hsub]
      have hne1 : (1 : Fin 4) ≠ 0 := by decide
      have hne2 : (2 : Fin 4) ≠ 0 := by decide
      have hne3 : (3 : Fin 4) ≠ 0 := by decide
      simp only [hne1, hne2, hne3, ↓reduceIte]
      field_simp
    · simp only [termOf, RingTerm.value, hb, ↓reduceIte, zero_mul, zero_div]
      simp [SignType.coe_zero]
  -- Check that the sum of `(termOf idx).value x` equals `∑ F ∈ 𝓕, (kOf F / 2^L) * F x`.
  have hsum_terms : ∀ x,
      (∑ j : Fin J, (termOf (eIdx j)).value x) =
        ∑ F ∈ 𝓕, ((kOf F : ℝ) / (2 : ℝ) ^ L) * (F x : ℝ) := by
    intro x
    rw [eIdx.sum_comp (fun idx => (termOf idx).value x)]
    dsimp only [Idx]
    rw [Fintype.sum_prod_type]
    rw [← Finset.sum_attach 𝓕 (fun F => ((kOf F : ℝ) / (2 : ℝ) ^ L) * (F x : ℝ))]
    refine Finset.sum_congr rfl fun F _ => ?_
    rw [Fintype.sum_prod_type]
    simp_rw [htermOf_val]
    have hswap : ∀ ρ, (∑ b : Fin L,
        ((if (kOf F.1).testBit b.val then (1 : ℝ) else 0) * (2 : ℝ) ^ b.val / (2 : ℝ) ^ L) *
          (g F ρ).value x) =
        ((kOf F.1 : ℝ) / (2 : ℝ) ^ L) * (g F ρ).value x := by
      intro ρ
      rw [← Finset.sum_mul]
      congr 1
      have hbin := nat_eq_sum_testBit L (kOf F.1) (hkOf_lt F.1)
      rw [← Fin.sum_univ_eq_sum_range (fun b => (if (kOf F.1).testBit b then 1 else 0) * 2 ^ b)] at hbin
      have hcast : (kOf F.1 : ℝ) =
          ∑ b : Fin L, (if (kOf F.1).testBit b.val then (1 : ℝ) else 0) * (2 : ℝ) ^ b.val := by
        have h1 : ((kOf F.1 : ℕ) : ℝ) =
            ∑ b : Fin L, (((if (kOf F.1).testBit b.val then (1 : ℕ) else 0) * 2 ^ b.val : ℕ) : ℝ) := by
          exact_mod_cast hbin
        rw [h1]
        refine Finset.sum_congr rfl fun b _ => ?_
        split_ifs <;> push_cast <;> rfl
      rw [hcast, Finset.sum_div]
    simp_rw [hswap]
    rw [← Finset.mul_sum, ← hgval F x]
  -- Bound `J ≤ 2 ^ (δ * N)`
  have hR6_bound : ((R : ℝ) ^ 6) ≤ 4096 * (2 : ℝ) ^ (6 * δ₁ * N) := by
    have hR : (R : ℝ) = (2 : ℝ) ^ ((r + 1 : ℕ) : ℝ) := by
      dsimp only [R]; rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
    have hpow : (R : ℝ) ^ 6 = (2 : ℝ) ^ (6 * ((r + 1 : ℕ) : ℝ)) := by
      rw [hR, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1; push_cast; ring
    rw [hpow]
    have h4096 : (4096 : ℝ) * (2 : ℝ) ^ (6 * δ₁ * N) = (2 : ℝ) ^ (12 + 6 * δ₁ * N) := by
      rw [Real.rpow_add two_pos]; norm_num
    rw [h4096]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    push_cast; linarith
  have hJ_bound : (J : ℝ) ≤ (2 : ℝ) ^ (δ * N) := by
    have hJ_eq : (J : ℝ) = (𝓕.card : ℝ) * (R : ℝ) ^ 6 * (L : ℝ) := by
      dsimp only [J, Idx]
      simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
      push_cast; ring
    rw [hJ_eq]
    have hL_eq : (L : ℝ) = (2 * (C : ℝ) + 5) * (N : ℝ) := by dsimp only [L]; push_cast; ring
    calc (𝓕.card : ℝ) * (R : ℝ) ^ 6 * (L : ℝ)
        ≤ (2 : ℝ) ^ (δ₁ * N) * (4096 * (2 : ℝ) ^ (6 * δ₁ * N)) * ((2 * (C : ℝ) + 5) * (N : ℝ)) := by
            rw [hL_eq]; gcongr
      _ = ((2 * (C : ℝ) + 5) * 4096 * (N : ℝ) ^ 1) * ((2 : ℝ) ^ (δ₁ * N) * (2 : ℝ) ^ (6 * δ₁ * N)) := by
            ring
      _ ≤ (2 : ℝ) ^ (δ / 2 * N) * (2 : ℝ) ^ (7 * δ₁ * N) := by
            rw [← Real.rpow_add two_pos, show δ₁ * N + 6 * δ₁ * N = 7 * δ₁ * N by ring]
            gcongr
      _ = (2 : ℝ) ^ (δ / 2 * N + 7 * δ₁ * N) := (Real.rpow_add two_pos _ _).symm
      _ ≤ (2 : ℝ) ^ (δ * N) := by
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
            nlinarith
  -- Exhibit bounded-height `RingIdentity` witness!
  refine ⟨J, fun j => termOf (eIdx j), Z', hJ_bound, fun j => Nat.sub_le _ _, fun x => ?_⟩
  rw [hsum_terms x]
  have hcr : AbcFoundations.crossing N x = GaussianFoundations.Seed.crossing (2 ^ N) x := rfl
  rw [hcr]
  -- Split error into `rounds_of_mem` error + binary truncation error
  have hsplit_eq : 1 / (2 : ℝ) ^ (C * N) * (GaussianFoundations.Seed.crossing (2 ^ N) x : ℝ) -
      ∑ F ∈ 𝓕, (kOf F : ℝ) / (2 : ℝ) ^ L * (F x : ℝ) - (Z' x : ℝ) =
      (((1 / (2 : ℝ) ^ (C * N)) • ofInt ℝ (GaussianFoundations.Seed.crossing (2 ^ N)) - ofInt ℝ Z) x -
        ∑ F ∈ 𝓕, c F * (F x : ℝ)) +
      ∑ F ∈ 𝓕, (Int.fract (c F) - (kOf F : ℝ) / (2 : ℝ) ^ L) * (F x : ℝ) := by
    simp only [Z', Int.cast_add, Int.cast_sum, Int.cast_mul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, ofInt_apply, sub_mul, Finset.sum_sub_distrib]
    have hfl : ∀ F ∈ 𝓕, Int.fract (c F) * (F x : ℝ) = c F * (F x : ℝ) - (⌊c F⌋ : ℝ) * (F x : ℝ) := by
      intro F _; rw [Int.fract, sub_mul]
    rw [Finset.sum_congr rfl hfl, Finset.sum_sub_distrib]
    ring
  rw [hsplit_eq]
  -- Bound part 1: `|rounds error| ≤ 2 ^ (-(2 * C + 2) * N)`
  have hpart1 : |((1 / (2 : ℝ) ^ (C * N)) • ofInt ℝ (GaussianFoundations.Seed.crossing (2 ^ N)) -
      ofInt ℝ Z) x - ∑ F ∈ 𝓕, c F * (F x : ℝ)| ≤ (2 : ℝ) ^ (-(2 * (C : ℝ) + 2) * (N : ℝ)) := by
    refine (hc x).trans ?_
    have hcard_eq : (Fintype.card (Fin 4 → Fin (2 ^ N)) : ℝ) = (2 : ℝ) ^ ((4 * N : ℕ) : ℝ) := by
      simp only [Fintype.card_fun, Fintype.card_fin, ← pow_mul, Nat.cast_pow, Nat.cast_ofNat,
        Real.rpow_natCast]
      ring_nf
    rw [hcard_eq, ← Real.rpow_add two_pos]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    dsimp only [C₁]; push_cast; linarith
  -- Bound part 2: `|truncation error| ≤ 2 ^ (-(2 * C + 2) * N)`
  have hpart2 : |∑ F ∈ 𝓕, (Int.fract (c F) - (kOf F : ℝ) / (2 : ℝ) ^ L) * (F x : ℝ)| ≤
      (2 : ℝ) ^ (-(2 * (C : ℝ) + 2) * (N : ℝ)) := by
    calc |∑ F ∈ 𝓕, (Int.fract (c F) - (kOf F : ℝ) / (2 : ℝ) ^ L) * (F x : ℝ)|
        ≤ ∑ F ∈ 𝓕, |(Int.fract (c F) - (kOf F : ℝ) / (2 : ℝ) ^ L) * (F x : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ F ∈ 𝓕, (1 / (2 : ℝ) ^ L) * ((R : ℝ) ^ 6 * (2 : ℝ) ^ (2 * N)) := by
            rw [← Finset.sum_attach 𝓕 (fun F => |(Int.fract (c F) - (kOf F : ℝ) / (2 : ℝ) ^ L) * (F x : ℝ)|)]
            rw [← Finset.sum_attach 𝓕 (fun _ => (1 / (2 : ℝ) ^ L) * ((R : ℝ) ^ 6 * (2 : ℝ) ^ (2 * N)))]
            refine Finset.sum_le_sum fun F _ => ?_
            rw [abs_mul]
            exact mul_le_mul (hfract_approx F.1) (hF_bound F x) (abs_nonneg _) (by positivity)
      _ = (𝓕.card : ℝ) * (R : ℝ) ^ 6 * ((2 : ℝ) ^ (2 * N) / (2 : ℝ) ^ L) := by
            simp only [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (2 : ℝ) ^ (δ₁ * N) * (4096 * (2 : ℝ) ^ (6 * δ₁ * N)) * ((2 : ℝ) ^ (2 * N) / (2 : ℝ) ^ L) := by
            gcongr
      _ = (2 : ℝ) ^ (12 + 7 * δ₁ * N + 2 * N - (L : ℝ)) := by
            have h4096 : (4096 : ℝ) = (2 : ℝ) ^ (12 : ℝ) := by norm_num
            rw [h4096, ← Real.rpow_natCast 2 (2 * N), ← Real.rpow_natCast 2 L, div_eq_mul_inv,
              ← Real.rpow_neg (by norm_num)]
            simp only [← Real.rpow_add two_pos]
            congr 1; push_cast; ring
      _ ≤ (2 : ℝ) ^ (-(2 * (C : ℝ) + 2) * (N : ℝ)) := by
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            have hL : (L : ℝ) = (2 * (C : ℝ) + 5) * (N : ℝ) := by dsimp only [L]; push_cast; ring
            rw [hL]
            have hN24' : (24 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN24
            nlinarith
  -- Combine part 1 + part 2 ≤ 1 / 2 ^ (2 * C * N)
  refine ((abs_add_le _ _).trans (add_le_add hpart1 hpart2)).trans ?_
  have htwo_sum : (2 : ℝ) ^ (-(2 * (C : ℝ) + 2) * (N : ℝ)) +
      (2 : ℝ) ^ (-(2 * (C : ℝ) + 2) * (N : ℝ)) =
      (2 : ℝ) ^ (1 + -(2 * (C : ℝ) + 2) * (N : ℝ)) := by
    rw [Real.rpow_add two_pos, Real.rpow_one]; ring
  rw [htwo_sum, one_div, ← Real.rpow_natCast 2 (2 * C * N), ← Real.rpow_neg (by norm_num)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have hN1' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  push_cast
  nlinarith

/-- Direction 2: `CrossingBuilt → ¬ AbcFoundations.NoRingIdentity`
(equivalently `AbcFoundations.NoRingIdentity → GaussianFoundations.Seed.Claim`). -/
theorem not_noRingIdentity_of_crossingBuilt (hCB : CrossingBuilt) : ¬ NoRingIdentity := by
  rintro ⟨δ, C, hδ, hfreq⟩
  have hev := bounded_ringIdentity_of_crossingBuilt hCB hδ C
  obtain ⟨N, hN_no, J, t, Z, hJ, -, happrox⟩ := (hfreq.and_eventually hev).exists
  exact hN_no J hJ ⟨t, Z, happrox⟩

/-- **Equivalence 1:** `GaussianFoundations.Seed.Claim ↔ AbcFoundations.NoRingIdentity`. -/
theorem seedClaim_iff_noRingIdentity : Claim ↔ NoRingIdentity := by
  constructor
  · intro hClaim
    by_contra hnot
    exact hClaim (crossingBuilt_of_not_noRingIdentity hnot)
  · intro hRoot hCB
    exact not_noRingIdentity_of_crossingBuilt hCB hRoot


end Unification
