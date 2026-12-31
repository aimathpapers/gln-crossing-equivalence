import Unification.CollapseRatedCrossing
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.NormNum

/-!
# Three-Way Equivalence (`Seed.Claim ↔ NoRingIdentity ↔ NoModOrder`), One-Way Bridges, and `|Q| ≥ 6`

This module provides complete, sorry-free Mathlib-only proofs of:
1. Bidirectional three-way equivalence:
   - `seedClaim_iff_noRingIdentity : GaussianFoundations.Seed.Claim ↔ AbcFoundations.NoRingIdentity`
   - `seedClaim_iff_noModOrder : GaussianFoundations.Seed.Claim ↔ NoModOrder`
   - `noRingIdentity_iff_noModOrder : AbcFoundations.NoRingIdentity ↔ NoModOrder`
   where `Seed.Claim` and `NoRingIdentity` are copied verbatim from `constantterm/gln`, and
   `NoModOrder` uses our Mathlib transcription (`ModLe`) of Eto's Definition 4.1 (`⪯_M`).
2. One-way bridges from axiomatized spectral-point / flat interfaces:
   - `hasModSpec4_implies_noModOrder : HasModSpec4 → NoModOrder`
   - `modularFlat_refutes_at_b8 : 2 * Real.sqrt 2 * (8 + Real.logb 2 9) < 32`
   - `modularFlat_not_modLe_at_b8 : ModularFlatOnSquare → ¬ ModLe (tensorPow X2 8) (Ub 8)`
   - `modularFlat_implies_seedClaim` & `modularFlat_implies_not_ratedCrossingExpansion`
3. Elementary inequality sharpening Eto's flat-threshold bound for `W_Q` from `|Q| ≥ 11` to `|Q| ≥ 6`:
   - `wq_flat_threshold_six : ∀ q : ℕ, 6 ≤ q → 2 * Real.sqrt 2 * Real.log (2 * q) < 4 * Real.log q`.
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

/-! ## Section 3: `Seed.Claim ↔ NoModOrder` (via Block Profiles and `profileSplitEquiv`) -/

/-- Canonical equivalence `(Fin n → Fin b → Fin 2) ≃ Fin (2 ^ (b * n))`. -/
noncomputable def blockBitsEquiv (b n : ℕ) :
    (Fin n → Fin b → Fin 2) ≃ Fin (2 ^ (b * n)) :=
  Fintype.equivFinOfCardEq (by simp [pow_mul])

lemma tensorPow_X2_eq_crossing (b n : ℕ) (x : Fin 4 → Fin n → Fin b → Fin 2) :
    tensorPow (tensorPow X2 b) n x =
      AbcFoundations.crossing (b * n) (fun v => blockBitsEquiv b n (x v)) := by
  unfold tensorPow X2 AbcFoundations.crossing
  have hprod : (∏ i : Fin n, ∏ j : Fin b,
      if x 0 i j = x 2 i j ∧ x 1 i j = x 3 i j then (1 : ℤ) else 0) =
      if ∀ i : Fin n, ∀ j : Fin b, x 0 i j = x 2 i j ∧ x 1 i j = x 3 i j then 1 else 0 := by
    by_cases h : ∀ i : Fin n, ∀ j : Fin b, x 0 i j = x 2 i j ∧ x 1 i j = x 3 i j
    · rw [if_pos h]
      refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j _ => if_pos (h i j)
    · rw [if_neg h]
      push_neg at h
      obtain ⟨i, j, hij⟩ := h
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      exact if_neg (fun ⟨h1, h2⟩ => hij h1 h2)
  rw [hprod]
  congr 1
  rw [propext_iff]
  constructor
  · intro h
    constructor <;> apply congrArg (blockBitsEquiv b n) <;> funext i j
    · exact (h i j).1
    · exact (h i j).2
  · rintro ⟨h02, h13⟩ i j
    have h02' := (blockBitsEquiv b n).injective h02
    have h13' := (blockBitsEquiv b n).injective h13
    exact ⟨congrFun (congrFun h02' i) j, congrFun (congrFun h13' i) j⟩

/-- Greedy block profile splitting `p ≤ b * n` into `n` integers in `{0, …, b}` summing to `p`. -/
def blockProfile (b n p : ℕ) : Fin n → Fin (b + 1) :=
  fun r => ⟨min b (p - r.val * b), Nat.lt_succ_of_le (min_le_left _ _)⟩

lemma sum_blockProfile (b n p : ℕ) (hp : p ≤ b * n) :
    ∑ r : Fin n, (blockProfile b n p r : ℕ) = p := by
  induction n generalizing p with
  | zero =>
    have : p = 0 := Nat.le_zero.1 (by simpa using hp)
    simp [this]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    by_cases hle : p ≤ b * n
    · have hih := ih p hle
      have hlast : (blockProfile b (n + 1) p (Fin.last n) : ℕ) = 0 := by
        simp only [blockProfile, Fin.val_last]
        have : p - n * b = 0 := Nat.sub_eq_zero_of_le (by rw [mul_comm]; exact hle)
        simp [this]
      rw [hlast, add_zero]
      exact hih
    · have hbn : b * (n + 1) = n * b + b := by ring
      have hlast : (blockProfile b (n + 1) p (Fin.last n) : ℕ) = p - n * b := by
        simp only [blockProfile, Fin.val_last]
        exact min_eq_right (by omega)
      have hfirst : ∑ i : Fin n, (blockProfile b (n + 1) p i.castSucc : ℕ) = n * b := by
        have hall : ∀ i : Fin n, (blockProfile b (n + 1) p i.castSucc : ℕ) = b := by
          intro i
          simp only [blockProfile, Fin.val_castSucc]
          apply min_eq_left
          have h1 : (i.val + 1) * b ≤ n * b := Nat.mul_le_mul_right b i.isLt
          have h1' : (i.val + 1) * b = i.val * b + b := by ring
          have h2 : n * b < p := by rw [mul_comm]; omega
          omega
        simp [hall]
      rw [hfirst, hlast]
      have : n * b ≤ p := by rw [mul_comm]; omega
      omega

/-- Splitting a function type `α → β` along a decidable predicate `p`. -/
def splitPredEquiv {α β : Type*} (p : α → Prop) [DecidablePred p] :
    (α → β) ≃ ({a // p a} → β) × ({a // ¬ p a} → β) where
  toFun f := (fun a => f a.1, fun a => f a.1)
  invFun g a := if h : p a then g.1 ⟨a, h⟩ else g.2 ⟨a, h⟩
  left_inv f := funext fun a => by dsimp; split_ifs <;> rfl
  right_inv g := Prod.ext
    (funext fun ⟨a, h⟩ => by dsimp; rw [dif_pos h])
    (funext fun ⟨a, h⟩ => by dsimp; rw [dif_neg h])

lemma sum_profile_le {b n : ℕ} (q : Fin n → Fin (b + 1)) :
    ∑ r : Fin n, (q r : ℕ) ≤ b * n := by
  calc ∑ r : Fin n, (q r : ℕ) ≤ ∑ _r : Fin n, b :=
        Finset.sum_le_sum fun r _ => Nat.lt_succ_iff.1 (q r).isLt
    _ = n * b := by simp
    _ = b * n := mul_comm _ _

lemma card_profile_lt {b n : ℕ} (q : Fin n → Fin (b + 1)) :
    Fintype.card {u : Fin n × Fin b // u.2.val < (q u.1).val} = ∑ r : Fin n, (q r : ℕ) := by
  have e1 : {u : Fin n × Fin b // u.2.val < (q u.1).val} ≃
      Σ r : Fin n, {i : Fin b // i.val < (q r).val} :=
    Equiv.subtypeProdEquivSigmaSubtype (fun (r : Fin n) (i : Fin b) => i.val < (q r).val)
  rw [Fintype.card_congr e1, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun r _ => ?_
  have e2 : {i : Fin b // i.val < (q r).val} ≃ Fin (q r).val :=
    { toFun := fun ⟨i, hi⟩ => ⟨i.val, hi⟩
      invFun := fun ⟨j, hj⟩ => ⟨⟨j, lt_of_lt_of_le hj (Nat.lt_succ_iff.1 (q r).isLt)⟩, hj⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [Fintype.card_congr e2, Fintype.card_fin]

lemma card_profile_nlt {b n : ℕ} (q : Fin n → Fin (b + 1)) :
    Fintype.card {u : Fin n × Fin b // ¬ u.2.val < (q u.1).val} =
      b * n - ∑ r : Fin n, (q r : ℕ) := by
  have hcompl := Fintype.card_subtype_compl (fun u : Fin n × Fin b => u.2.val < (q u.1).val)
  rw [card_profile_lt q, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm] at hcompl
  exact hcompl

/-- Splits `(Fin n → Fin b → Fin 2)` along block profile `q` into `Fin (2 ^ P) × Fin (2 ^ (b * n - P))`,
where `P = ∑ r, q r`. -/
noncomputable def profileSplitEquiv {b n : ℕ} (q : Fin n → Fin (b + 1)) :
    (Fin n → Fin b → Fin 2) ≃
      Fin (2 ^ (∑ r : Fin n, (q r : ℕ))) × Fin (2 ^ (b * n - ∑ r : Fin n, (q r : ℕ))) :=
  (Equiv.curry (Fin n) (Fin b) (Fin 2)).symm.trans <|
  (splitPredEquiv (fun u : Fin n × Fin b => u.2.val < (q u.1).val)).trans <|
  Equiv.prodCongr
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_fun, Fintype.card_fin, card_profile_lt q]))
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_fun, Fintype.card_fin, card_profile_nlt q]))

lemma prod_cycleBlock_eq_ite_profileSplit {b n : ℕ} (q : Fin n → Fin (b + 1))
    (w : Fin 4 → Fin n → Fin b → Fin 2) :
    (∏ r : Fin n, cycleBlock b (q r) (fun v => w v r)) =
      if (profileSplitEquiv q (w 0)).1 = (profileSplitEquiv q (w 1)).1 ∧
         (profileSplitEquiv q (w 2)).1 = (profileSplitEquiv q (w 3)).1 ∧
         (profileSplitEquiv q (w 1)).2 = (profileSplitEquiv q (w 2)).2 ∧
         (profileSplitEquiv q (w 3)).2 = (profileSplitEquiv q (w 0)).2
      then 1 else 0 := by
  unfold cycleBlock
  have hprod : (∏ r : Fin n, ∏ i : Fin b,
      if (i : ℕ) < (q r : ℕ) then
        if w 0 r i = w 1 r i ∧ w 2 r i = w 3 r i then (1 : ℤ) else 0
      else
        if w 1 r i = w 2 r i ∧ w 3 r i = w 0 r i then 1 else 0) =
      if ∀ r : Fin n, ∀ i : Fin b,
          if (i : ℕ) < (q r : ℕ) then w 0 r i = w 1 r i ∧ w 2 r i = w 3 r i
          else w 1 r i = w 2 r i ∧ w 3 r i = w 0 r i
      then 1 else 0 := by
    by_cases h : ∀ r : Fin n, ∀ i : Fin b,
        if (i : ℕ) < (q r : ℕ) then w 0 r i = w 1 r i ∧ w 2 r i = w 3 r i
        else w 1 r i = w 2 r i ∧ w 3 r i = w 0 r i
    · rw [if_pos h]
      refine Finset.prod_eq_one fun r _ => Finset.prod_eq_one fun i _ => ?_
      have hri := h r i
      split_ifs at hri ⊢ <;> simp_all
    · rw [if_neg h]
      push_neg at h
      obtain ⟨r, i, hri⟩ := h
      refine Finset.prod_eq_zero (Finset.mem_univ r) (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
      split_ifs at hri ⊢ <;> simp_all
  rw [hprod]
  -- Characterize equality of `.1` and `.2` under `profileSplitEquiv q`.
  have h1_iff : ∀ f g : Fin n → Fin b → Fin 2,
      (profileSplitEquiv q f).1 = (profileSplitEquiv q g).1 ↔
      ∀ r : Fin n, ∀ i : Fin b, i.val < (q r).val → f r i = g r i := by
    intro f g
    simp only [profileSplitEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_fst,
      EmbeddingLike.apply_eq_iff_eq, splitPredEquiv, Equiv.coe_fn_mk, Equiv.curry_symm_apply]
    constructor
    · intro h r i hi
      exact congrFun h ⟨(r, i), hi⟩
    · intro h
      funext ⟨⟨r, i⟩, hi⟩
      exact h r i hi
  have h2_iff : ∀ f g : Fin n → Fin b → Fin 2,
      (profileSplitEquiv q f).2 = (profileSplitEquiv q g).2 ↔
      ∀ r : Fin n, ∀ i : Fin b, ¬ i.val < (q r).val → f r i = g r i := by
    intro f g
    simp only [profileSplitEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_snd,
      EmbeddingLike.apply_eq_iff_eq, splitPredEquiv, Equiv.coe_fn_mk, Equiv.curry_symm_apply]
    constructor
    · intro h r i hi
      exact congrFun h ⟨(r, i), hi⟩
    · intro h
      funext ⟨⟨r, i⟩, hi⟩
      exact h r i hi
  congr 1
  rw [h1_iff, h1_iff, h2_iff, h2_iff, propext_iff]
  constructor
  · intro h
    refine ⟨fun r i hi => by have := h r i; simp [hi] at this; exact this.1,
            fun r i hi => by have := h r i; simp [hi] at this; exact this.2,
            fun r i hi => by have := h r i; simp [hi] at this; exact this.1,
            fun r i hi => by have := h r i; simp [hi] at this; exact this.2⟩
  · rintro ⟨h01, h23, h12, h30⟩ r i
    split_ifs with hi
    · exact ⟨h01 r i hi, h23 r i hi⟩
    · exact ⟨h12 r i hi, h30 r i hi⟩

lemma tensorPow_Ub_eq_sum_profile (b n : ℕ)
    (y : Fin 4 → Fin n → Fin (b + 1) × (Fin b → Fin 2)) :
    tensorPow (Ub b) n y =
      ∑ q : Fin n → Fin (b + 1),
        (if ∀ v : Fin 4, ∀ r : Fin n, (y v r).1 = q r then 1 else 0) *
          (∏ r : Fin n, cycleBlock b (q r) (fun v => (y v r).2)) := by
  unfold tensorPow Ub
  by_cases hall : ∀ r : Fin n, (y 0 r).1 = (y 1 r).1 ∧ (y 1 r).1 = (y 2 r).1 ∧ (y 2 r).1 = (y 3 r).1
  · let q₀ : Fin n → Fin (b + 1) := fun r => (y 0 r).1
    have hq₀ : ∀ v : Fin 4, ∀ r : Fin n, (y v r).1 = q₀ r := by
      intro v r
      have hr := hall r
      fin_cases v <;> simp [q₀, hr.1, hr.2.1, hr.2.2]
    have hlhs : (∏ r : Fin n,
        if (y 0 r).1 = (y 1 r).1 ∧ (y 1 r).1 = (y 2 r).1 ∧ (y 2 r).1 = (y 3 r).1
        then cycleBlock b (y 0 r).1 (fun v => (y v r).2) else 0) =
        ∏ r : Fin n, cycleBlock b (q₀ r) (fun v => (y v r).2) :=
      Finset.prod_congr rfl fun r _ => if_pos (hall r)
    rw [hlhs, Finset.sum_eq_single q₀]
    · simp [hq₀]
    · intro q _ hne
      have hnot : ¬ (∀ v : Fin 4, ∀ r : Fin n, (y v r).1 = q r) := by
        intro hq
        apply hne
        funext r
        exact (hq 0 r).symm
      simp [hnot]
    · intro h; exact absurd (Finset.mem_univ q₀) h
  · push_neg at hall
    obtain ⟨r₀, hr₀⟩ := hall
    have hlhs : (∏ r : Fin n,
        if (y 0 r).1 = (y 1 r).1 ∧ (y 1 r).1 = (y 2 r).1 ∧ (y 2 r).1 = (y 3 r).1
        then cycleBlock b (y 0 r).1 (fun v => (y v r).2) else 0) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ r₀) ?_
      rw [if_neg]
      rintro ⟨h1, h2, h3⟩
      exact hr₀ h1 h2 h3
    rw [hlhs]
    symm
    refine Finset.sum_eq_zero fun q _ => ?_
    have hnot : ¬ (∀ v : Fin 4, ∀ r : Fin n, (y v r).1 = q r) := by
      intro hq
      exact hr₀ ((hq 0 r₀).trans (hq 1 r₀).symm)
        ((hq 1 r₀).trans (hq 2 r₀).symm) ((hq 2 r₀).trans (hq 3 r₀).symm)
    simp [hnot]

/-- A single `RingTerm (b * n)` scaled by `α : ℚ` embeds as a 1-copy restriction of `(Ub b)^n`. -/
lemma ringTerm_as_Ub_restriction {b n : ℕ} (t : RingTerm (b * n)) (α : ℚ) :
    ∃ M : ∀ v : Fin 4, (Fin n → Fin b → Fin 2) → (Fin n → Fin (b + 1) × (Fin b → Fin 2)) → ℚ,
      (∀ v x y, (v = 0 → M v x y = 0 ∨ M v x y = α ∨ M v x y = -α) ∧
                (v ≠ 0 → M v x y = 0 ∨ M v x y = 1 ∨ M v x y = -1)) ∧
      ∀ x : Fin 4 → Fin n → Fin b → Fin 2,
        ∑ y : Fin 4 → Fin n → Fin (b + 1) × (Fin b → Fin 2),
          (∏ v : Fin 4, M v (x v) (y v)) * (tensorPow (Ub b) n y : ℚ) =
        α * (ringTermInt t (fun v => blockBitsEquiv b n (x v)) : ℚ) := by
  let q : Fin n → Fin (b + 1) := blockProfile b n t.p
  have hsumq : ∑ r : Fin n, (q r : ℕ) = t.p := sum_blockProfile b n t.p t.hp
  let e : (Fin n → Fin b → Fin 2) ≃ Fin (2 ^ t.p) × Fin (2 ^ (b * n - t.p)) :=
    (profileSplitEquiv q).trans (Equiv.prodCongr (finCongr (by rw [hsumq])) (finCongr (by rw [hsumq])))
  let M : ∀ v : Fin 4, (Fin n → Fin b → Fin 2) → (Fin n → Fin (b + 1) × (Fin b → Fin 2)) → ℚ :=
    fun v xv yv =>
      if ∀ r : Fin n, (yv r).1 = q r then
        let pair := e (fun r => (yv r).2)
        let s : ℚ := ((t.table v (blockBitsEquiv b n xv) pair.1 pair.2 : ℤ) : ℚ)
        if v = 0 then α * s else s
      else 0
  refine ⟨M, ?_, ?_⟩
  · intro v xv yv
    dsimp only [M]
    split_ifs with hq hv
    · constructor
      · intro _
        cases t.table v (blockBitsEquiv b n xv) (e (fun r => (yv r).2)).1 (e (fun r => (yv r).2)).2 <;>
          simp
      · intro hne; exact absurd hv hne
    · constructor
      · intro hv0; exact absurd hv0 hv
      · intro _
        cases t.table v (blockBitsEquiv b n xv) (e (fun r => (yv r).2)).1 (e (fun r => (yv r).2)).2 <;>
          simp
    · exact ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl⟩
  · intro x
    -- Only `y` with `(y v r).1 = q r` for all `v, r` contribute to the sum.
    let liftW : (Fin 4 → Fin n → Fin b → Fin 2) →
        (Fin 4 → Fin n → Fin (b + 1) × (Fin b → Fin 2)) :=
      fun w v r => (q r, w v r)
    let S : Finset (Fin 4 → Fin n → Fin (b + 1) × (Fin b → Fin 2)) :=
      Finset.univ.filter (fun y => ∀ v : Fin 4, ∀ r : Fin n, (y v r).1 = q r)
    have hsum_restrict :
        (∑ y : Fin 4 → Fin n → Fin (b + 1) × (Fin b → Fin 2),
          (∏ v : Fin 4, M v (x v) (y v)) * (tensorPow (Ub b) n y : ℚ)) =
        ∑ w : Fin 4 → Fin n → Fin b → Fin 2,
          (∏ v : Fin 4, M v (x v) (liftW w v)) * (tensorPow (Ub b) n (liftW w) : ℚ) := by
      have hsub :
          (∑ y : Fin 4 → Fin n → Fin (b + 1) × (Fin b → Fin 2),
            (∏ v : Fin 4, M v (x v) (y v)) * (tensorPow (Ub b) n y : ℚ)) =
          ∑ y ∈ S, (∏ v : Fin 4, M v (x v) (y v)) * (tensorPow (Ub b) n y : ℚ) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ S) fun y _ hy => ?_
        have hnot : ¬ (∀ v : Fin 4, ∀ r : Fin n, (y v r).1 = q r) := by
          intro h; exact hy (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
        push Not at hnot
        obtain ⟨v₀, r₀, hv₀⟩ := hnot
        have hM0 : M v₀ (x v₀) (y v₀) = 0 := by
          dsimp only [M]
          rw [if_neg]
          intro h; exact hv₀ (h r₀)
        rw [Finset.prod_eq_zero (Finset.mem_univ v₀) hM0, zero_mul]
      rw [hsub]
      symm
      refine Finset.sum_nbij' liftW (fun y v r => (y v r).2)
        (fun w _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, fun _ _ => rfl⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ => rfl)
        (fun y hy => by
          have hyq := (Finset.mem_filter.1 hy).2
          funext v r
          exact Prod.ext (hyq v r).symm rfl)
        (fun _ _ => rfl)
    rw [hsum_restrict]
    -- Simplify `tensorPow (Ub b) n (liftW w)` and `∏ v, M v (x v) (liftW w v)`
    have hUb_lift : ∀ w : Fin 4 → Fin n → Fin b → Fin 2,
        tensorPow (Ub b) n (liftW w) =
          if (e (w 0)).1 = (e (w 1)).1 ∧ (e (w 2)).1 = (e (w 3)).1 ∧
             (e (w 1)).2 = (e (w 2)).2 ∧ (e (w 3)).2 = (e (w 0)).2
          then 1 else 0 := by
      intro w
      rw [tensorPow_Ub_eq_sum_profile, Finset.sum_eq_single q]
      · simp only [liftW, implies_true, ↓reduceIte, one_mul, prod_cycleBlock_eq_ite_profileSplit]
        congr 1
        simp only [e, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd,
          EmbeddingLike.apply_eq_iff_eq]
      · intro q' _ hne
        have hnot : ¬ (∀ v : Fin 4, ∀ r : Fin n, (liftW w v r).1 = q' r) := by
          intro h; apply hne; funext r; exact (h 0 r).symm
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ q) h
    have hprod_M : ∀ w : Fin 4 → Fin n → Fin b → Fin 2,
        (∏ v : Fin 4, M v (x v) (liftW w v)) =
          α * ((t.table 0 (blockBitsEquiv b n (x 0)) (e (w 0)).1 (e (w 0)).2 : ℤ) : ℚ) *
              ((t.table 1 (blockBitsEquiv b n (x 1)) (e (w 1)).1 (e (w 1)).2 : ℤ) : ℚ) *
              ((t.table 2 (blockBitsEquiv b n (x 2)) (e (w 2)).1 (e (w 2)).2 : ℤ) : ℚ) *
              ((t.table 3 (blockBitsEquiv b n (x 3)) (e (w 3)).1 (e (w 3)).2 : ℤ) : ℚ) := by
      intro w
      rw [Fin.prod_univ_four]
      have h10 : (1 : Fin 4) ≠ 0 := by decide
      have h20 : (2 : Fin 4) ≠ 0 := by decide
      have h30 : (3 : Fin 4) ≠ 0 := by decide
      simp only [M, liftW, implies_true, ↓reduceIte, h10, h20, h30]
    simp_rw [hprod_M, hUb_lift]
    -- Reindex the 4-tuple `w : Fin 4 → (Fin n → Fin b → Fin 2)` via `e` into 4 pairs `(p_v, q_v)`
    let e4 : (Fin 4 → Fin n → Fin b → Fin 2) ≃
        ((Fin (2 ^ t.p) × Fin (2 ^ (b * n - t.p))) ×
         (Fin (2 ^ t.p) × Fin (2 ^ (b * n - t.p))) ×
         (Fin (2 ^ t.p) × Fin (2 ^ (b * n - t.p))) ×
         (Fin (2 ^ t.p) × Fin (2 ^ (b * n - t.p)))) :=
      (Equiv.piCongrRight fun _ => e).trans
        { toFun := fun f => (f 0, f 1, f 2, f 3)
          invFun := fun (p0, p1, p2, p3) v =>
            match v with
            | ⟨0, _⟩ => p0
            | ⟨1, _⟩ => p1
            | ⟨2, _⟩ => p2
            | ⟨3, _⟩ => p3
          left_inv := fun f => funext fun v => by fin_cases v <;> rfl
          right_inv := fun (_, _, _, _) => rfl }
    have hreidx := e4.sum_comp (fun p =>
      (α * ((t.table 0 (blockBitsEquiv b n (x 0)) p.1.1 p.1.2 : ℤ) : ℚ) *
           ((t.table 1 (blockBitsEquiv b n (x 1)) p.2.1.1 p.2.1.2 : ℤ) : ℚ) *
           ((t.table 2 (blockBitsEquiv b n (x 2)) p.2.2.1.1 p.2.2.1.2 : ℤ) : ℚ) *
           ((t.table 3 (blockBitsEquiv b n (x 3)) p.2.2.2.1 p.2.2.2.2 : ℤ) : ℚ)) *
      (if p.1.1 = p.2.1.1 ∧ p.2.2.1.1 = p.2.2.2.1 ∧
          p.2.1.2 = p.2.2.1.2 ∧ p.2.2.2.2 = p.1.2 then (1 : ℚ) else 0))
    have hcast_ite :
        (∑ w : Fin 4 → Fin n → Fin b → Fin 2,
          α * ((t.table 0 (blockBitsEquiv b n (x 0)) (e (w 0)).1 (e (w 0)).2 : ℤ) : ℚ) *
              ((t.table 1 (blockBitsEquiv b n (x 1)) (e (w 1)).1 (e (w 1)).2 : ℤ) : ℚ) *
              ((t.table 2 (blockBitsEquiv b n (x 2)) (e (w 2)).1 (e (w 2)).2 : ℤ) : ℚ) *
              ((t.table 3 (blockBitsEquiv b n (x 3)) (e (w 3)).1 (e (w 3)).2 : ℤ) : ℚ) *
          Int.cast (if (e (w 0)).1 = (e (w 1)).1 ∧ (e (w 2)).1 = (e (w 3)).1 ∧
               (e (w 1)).2 = (e (w 2)).2 ∧ (e (w 3)).2 = (e (w 0)).2
            then (1 : ℤ) else 0)) =
        ∑ p : (Fin (2 ^ t.p) × Fin (2 ^ (b * n - t.p))) ×
              (Fin (2 ^ t.p) × Fin (2 ^ (b * n - t.p))) ×
              (Fin (2 ^ t.p) × Fin (2 ^ (b * n - t.p))) ×
              (Fin (2 ^ t.p) × Fin (2 ^ (b * n - t.p))),
          α * ((t.table 0 (blockBitsEquiv b n (x 0)) p.1.1 p.1.2 : ℤ) : ℚ) *
              ((t.table 1 (blockBitsEquiv b n (x 1)) p.2.1.1 p.2.1.2 : ℤ) : ℚ) *
              ((t.table 2 (blockBitsEquiv b n (x 2)) p.2.2.1.1 p.2.2.1.2 : ℤ) : ℚ) *
              ((t.table 3 (blockBitsEquiv b n (x 3)) p.2.2.2.1 p.2.2.2.2 : ℤ) : ℚ) *
          (if p.1.1 = p.2.1.1 ∧ p.2.2.1.1 = p.2.2.2.1 ∧
              p.2.1.2 = p.2.2.1.2 ∧ p.2.2.2.2 = p.1.2 then (1 : ℚ) else 0) := by
      rw [← hreidx]
      refine Finset.sum_congr rfl fun w _ => ?_
      change _ = α * ((t.table 0 (blockBitsEquiv b n (x 0)) (e (w 0)).1 (e (w 0)).2 : ℤ) : ℚ) *
          ((t.table 1 (blockBitsEquiv b n (x 1)) (e (w 1)).1 (e (w 1)).2 : ℤ) : ℚ) *
          ((t.table 2 (blockBitsEquiv b n (x 2)) (e (w 2)).1 (e (w 2)).2 : ℤ) : ℚ) *
          ((t.table 3 (blockBitsEquiv b n (x 3)) (e (w 3)).1 (e (w 3)).2 : ℤ) : ℚ) *
        (if (e (w 0)).1 = (e (w 1)).1 ∧ (e (w 2)).1 = (e (w 3)).1 ∧
            (e (w 1)).2 = (e (w 2)).2 ∧ (e (w 3)).2 = (e (w 0)).2 then (1 : ℚ) else 0)
      split_ifs <;> simp
    trans (∑ p : (Fin (2 ^ t.p) × Fin (2 ^ (b * n - t.p))) ×
              (Fin (2 ^ t.p) × Fin (2 ^ (b * n - t.p))) ×
              (Fin (2 ^ t.p) × Fin (2 ^ (b * n - t.p))) ×
              (Fin (2 ^ t.p) × Fin (2 ^ (b * n - t.p))),
          α * ((t.table 0 (blockBitsEquiv b n (x 0)) p.1.1 p.1.2 : ℤ) : ℚ) *
              ((t.table 1 (blockBitsEquiv b n (x 1)) p.2.1.1 p.2.1.2 : ℤ) : ℚ) *
              ((t.table 2 (blockBitsEquiv b n (x 2)) p.2.2.1.1 p.2.2.1.2 : ℤ) : ℚ) *
              ((t.table 3 (blockBitsEquiv b n (x 3)) p.2.2.2.1 p.2.2.2.2 : ℤ) : ℚ) *
          (if p.1.1 = p.2.1.1 ∧ p.2.2.1.1 = p.2.2.2.1 ∧
              p.2.1.2 = p.2.2.1.2 ∧ p.2.2.2.2 = p.1.2 then (1 : ℚ) else 0))
    · exact hcast_ite
    simp only [Fintype.sum_prod_type]
    unfold ringTermInt signSquare
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    -- Collapse the 6 redundant sums using `Finset.sum_eq_single`
    have hcollapse :
        (∑ l : Fin (2 ^ (b * n - t.p)),
         ∑ i1 : Fin (2 ^ t.p), ∑ j : Fin (2 ^ (b * n - t.p)),
         ∑ k : Fin (2 ^ t.p), ∑ j2 : Fin (2 ^ (b * n - t.p)),
         ∑ k3 : Fin (2 ^ t.p), ∑ l3 : Fin (2 ^ (b * n - t.p)),
          α * ↑↑(t.table 0 (blockBitsEquiv b n (x 0)) i l) *
              ↑↑(t.table 1 (blockBitsEquiv b n (x 1)) i1 j) *
              ↑↑(t.table 2 (blockBitsEquiv b n (x 2)) k j2) *
              ↑↑(t.table 3 (blockBitsEquiv b n (x 3)) k3 l3) *
              (if i = i1 ∧ k = k3 ∧ j = j2 ∧ l3 = l then (1 : ℚ) else 0)) =
        ∑ j : Fin (2 ^ (b * n - t.p)), ∑ k : Fin (2 ^ t.p), ∑ l : Fin (2 ^ (b * n - t.p)),
          α * (↑↑(t.table 0 (blockBitsEquiv b n (x 0)) i l) *
               ↑↑(t.table 1 (blockBitsEquiv b n (x 1)) i j) *
               ↑↑(t.table 2 (blockBitsEquiv b n (x 2)) k j) *
               ↑↑(t.table 3 (blockBitsEquiv b n (x 3)) k l)) := by
      have hinner : ∀ l j k,
          (∑ i1 : Fin (2 ^ t.p), ∑ j2 : Fin (2 ^ (b * n - t.p)),
           ∑ k3 : Fin (2 ^ t.p), ∑ l3 : Fin (2 ^ (b * n - t.p)),
            α * ↑↑(t.table 0 (blockBitsEquiv b n (x 0)) i l) *
                ↑↑(t.table 1 (blockBitsEquiv b n (x 1)) i1 j) *
                ↑↑(t.table 2 (blockBitsEquiv b n (x 2)) k j2) *
                ↑↑(t.table 3 (blockBitsEquiv b n (x 3)) k3 l3) *
                (if i = i1 ∧ k = k3 ∧ j = j2 ∧ l3 = l then (1 : ℚ) else 0)) =
          α * (↑↑(t.table 0 (blockBitsEquiv b n (x 0)) i l) *
               ↑↑(t.table 1 (blockBitsEquiv b n (x 1)) i j) *
               ↑↑(t.table 2 (blockBitsEquiv b n (x 2)) k j) *
               ↑↑(t.table 3 (blockBitsEquiv b n (x 3)) k l)) := by
        intro l j k
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single j]
          · rw [Finset.sum_eq_single k]
            · rw [Finset.sum_eq_single l]
              · simp; ring
              · intro l3 _ hl3; simp [hl3]
              · intro h; exact absurd (Finset.mem_univ l) h
            · intro k3 _ hk3
              refine Finset.sum_eq_zero fun l3 _ => ?_
              have : k ≠ k3 := hk3.symm
              simp [this]
            · intro h; exact absurd (Finset.mem_univ k) h
          · intro j2 _ hj2
            refine Finset.sum_eq_zero fun k3 _ => Finset.sum_eq_zero fun l3 _ => ?_
            have : j ≠ j2 := hj2.symm
            simp [this]
          · intro h; exact absurd (Finset.mem_univ j) h
        · intro i1 _ hi1
          refine Finset.sum_eq_zero fun j2 _ => Finset.sum_eq_zero fun k3 _ =>
            Finset.sum_eq_zero fun l3 _ => ?_
          have : i ≠ i1 := hi1.symm
          simp [this]
        · intro h; exact absurd (Finset.mem_univ i) h
      calc _ = ∑ l : Fin (2 ^ (b * n - t.p)), ∑ j : Fin (2 ^ (b * n - t.p)),
                 ∑ k : Fin (2 ^ t.p),
                   ∑ i1 : Fin (2 ^ t.p), ∑ j2 : Fin (2 ^ (b * n - t.p)),
                   ∑ k3 : Fin (2 ^ t.p), ∑ l3 : Fin (2 ^ (b * n - t.p)),
                    α * ↑↑(t.table 0 (blockBitsEquiv b n (x 0)) i l) *
                        ↑↑(t.table 1 (blockBitsEquiv b n (x 1)) i1 j) *
                        ↑↑(t.table 2 (blockBitsEquiv b n (x 2)) k j2) *
                        ↑↑(t.table 3 (blockBitsEquiv b n (x 3)) k3 l3) *
                        (if i = i1 ∧ k = k3 ∧ j = j2 ∧ l3 = l then (1 : ℚ) else 0) := by
                refine Finset.sum_congr rfl fun l _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.sum_comm]
        _ = ∑ l : Fin (2 ^ (b * n - t.p)), ∑ j : Fin (2 ^ (b * n - t.p)),
              ∑ k : Fin (2 ^ t.p),
                α * (↑↑(t.table 0 (blockBitsEquiv b n (x 0)) i l) *
                     ↑↑(t.table 1 (blockBitsEquiv b n (x 1)) i j) *
                     ↑↑(t.table 2 (blockBitsEquiv b n (x 2)) k j) *
                     ↑↑(t.table 3 (blockBitsEquiv b n (x 3)) k l)) := by
                simp_rw [hinner]
        _ = ∑ j : Fin (2 ^ (b * n - t.p)), ∑ k : Fin (2 ^ t.p),
              ∑ l : Fin (2 ^ (b * n - t.p)),
                α * (↑↑(t.table 0 (blockBitsEquiv b n (x 0)) i l) *
                     ↑↑(t.table 1 (blockBitsEquiv b n (x 1)) i j) *
                     ↑↑(t.table 2 (blockBitsEquiv b n (x 2)) k j) *
                     ↑↑(t.table 3 (blockBitsEquiv b n (x 3)) k l)) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
    have hmul_in :
        (∑ j : Fin (2 ^ (b * n - t.p)), ∑ k : Fin (2 ^ t.p), ∑ l : Fin (2 ^ (b * n - t.p)),
          α * (↑↑(t.table 0 (blockBitsEquiv b n (x 0)) i l) *
               ↑↑(t.table 1 (blockBitsEquiv b n (x 1)) i j) *
               ↑↑(t.table 2 (blockBitsEquiv b n (x 2)) k j) *
               ↑↑(t.table 3 (blockBitsEquiv b n (x 3)) k l))) =
        ∑ j : Fin (2 ^ (b * n - t.p)), α * (∑ k : Fin (2 ^ t.p), ∑ l : Fin (2 ^ (b * n - t.p)),
          ↑↑(t.table 0 (blockBitsEquiv b n (x 0)) i l) *
          ↑↑(t.table 1 (blockBitsEquiv b n (x 1)) i j) *
          ↑↑(t.table 2 (blockBitsEquiv b n (x 2)) k j) *
          ↑↑(t.table 3 (blockBitsEquiv b n (x 3)) k l)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum ..).symm
    rw [← hmul_in]
    exact hcollapse

/-- Elementary dyadic-height lemmas for `0`, `±1`, and `±(2^A / 2^B)` when `A, B ≤ H`. -/
lemma isDyadicHeight_zero (H : ℕ) : IsDyadicHeight H 0 :=
  ⟨0, by simp, by positivity⟩

lemma isDyadicHeight_neg {H : ℕ} {a : ℚ} (ha : IsDyadicHeight H a) :
    IsDyadicHeight H (-a) := by
  obtain ⟨k, rfl, hle⟩ := ha
  exact ⟨-k, by simp [neg_div], by simpa [abs_neg] using hle⟩

lemma isDyadicHeight_one (H : ℕ) : IsDyadicHeight H 1 := by
  refine ⟨(2 : ℤ) ^ H, ?_, ?_⟩
  · push_cast; field_simp
  · rw [abs_one]; exact one_le_pow₀ (by norm_num)

lemma isDyadicHeight_two_pow_div {H A B : ℕ} (hA : A ≤ H) (hB : B ≤ H) :
    IsDyadicHeight H ((2 : ℚ) ^ A / (2 : ℚ) ^ B) := by
  refine ⟨(2 : ℤ) ^ (H + A - B), ?_, ?_⟩
  · push_cast
    have hle : B ≤ H + A := hB.trans (Nat.le_add_right H A)
    rw [eq_div_iff (by positivity)]
    calc ((2 : ℚ) ^ A / (2 : ℚ) ^ B) * (2 : ℚ) ^ H
        = (2 : ℚ) ^ (H + A) / (2 : ℚ) ^ B := by rw [pow_add]; ring
      _ = (2 : ℚ) ^ (H + A - B) := by
          rw [div_eq_iff (by positivity), ← pow_add, Nat.sub_add_cancel hle]
  · rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    calc (2 : ℚ) ^ A ≤ (2 : ℚ) ^ H := pow_le_pow_right₀ (by norm_num) hA
      _ ≤ (2 : ℚ) ^ H * (2 : ℚ) ^ B := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))

/-- Direction A of `Seed.Claim ↔ NoModOrder`:
`CrossingBuilt` implies `X_2^{\otimes b} ≤_M U_b` for every `b ≥ 1` (so `NoModOrder → Seed.Claim`). -/
theorem crossingBuilt_implies_forall_modLe (hCB : CrossingBuilt) :
    ∀ b : ℕ, 1 ≤ b → ModLe (tensorPow X2 b) (Ub b) := by
  intro b hb ε hε c hc
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hev := bounded_ringIdentity_of_crossingBuilt hCB (δ := ε / (b : ℝ)) (by positivity) c
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  refine ⟨(2 * c + 5) * b, N₀, fun n hn => ?_⟩
  have hbn_ge : N₀ ≤ b * n := hn.trans (Nat.le_mul_of_pos_left n (show 0 < b by omega))
  obtain ⟨J, t, Z, hJ_bound, hh_bound, happrox⟩ := hN₀ (b * n) hbn_ge
  let α : Fin J → ℚ := fun j => (2 : ℚ) ^ (c * (b * n)) / (2 : ℚ) ^ (t j).h
  have hres : ∀ j : Fin J,
      ∃ M : ∀ v : Fin 4, (Fin n → Fin b → Fin 2) → (Fin n → Fin (b + 1) × (Fin b → Fin 2)) → ℚ,
        (∀ v x y, (v = 0 → M v x y = 0 ∨ M v x y = α j ∨ M v x y = -α j) ∧
                  (v ≠ 0 → M v x y = 0 ∨ M v x y = 1 ∨ M v x y = -1)) ∧
        ∀ x : Fin 4 → Fin n → Fin b → Fin 2,
          ∑ y : Fin 4 → Fin n → Fin (b + 1) × (Fin b → Fin 2),
            (∏ v : Fin 4, M v (x v) (y v)) * (tensorPow (Ub b) n y : ℚ) =
          α j * (ringTermInt (t j) (fun v => blockBitsEquiv b n (x v)) : ℚ) :=
    fun j => ringTerm_as_Ub_restriction (t j) (α j)
  choose Mj hMj_entries hMj_val using hres
  let M : ∀ v : Fin 4, (Fin n → Fin b → Fin 2) → Fin J →
      (Fin n → Fin (b + 1) × (Fin b → Fin 2)) → ℚ :=
    fun v x j y => Mj j v x y
  let G : (Fin 4 → Fin n → Fin b → Fin 2) → ℤ :=
    fun x => (2 : ℤ) ^ (c * (b - 1) * n) * Z (fun v => blockBitsEquiv b n (x v))
  refine ⟨J, M, G, ?_, ?_, ?_⟩
  · -- Cardinality bound `J ≤ 2 ^ (ε * n)`
    have hexp : ε / (b : ℝ) * ((b * n : ℕ) : ℝ) = ε * (n : ℝ) := by
      push_cast; field_simp
    rwa [hexp] at hJ_bound
  · -- Dyadic height bound `IsDyadicHeight ((2 * c + 5) * b * n) (M v x j y)`
    intro v x j y
    have hH_eq : (2 * c + 5) * b * n = (2 * c + 5) * (b * n) := by ring
    have hα_dyad : IsDyadicHeight ((2 * c + 5) * b * n) (α j) := by
      rw [hH_eq]
      exact isDyadicHeight_two_pow_div
        (Nat.mul_le_mul_right (b * n) (by omega))
        (hh_bound j)
    by_cases hv : v = 0
    · rcases (hMj_entries j v x y).1 hv with h0 | h1 | h2
      · rw [show M v x j y = 0 from h0]; exact isDyadicHeight_zero _
      · rw [show M v x j y = α j from h1]; exact hα_dyad
      · rw [show M v x j y = -α j from h2]; exact isDyadicHeight_neg hα_dyad
    · rcases (hMj_entries j v x y).2 hv with h0 | h1 | h2
      · rw [show M v x j y = 0 from h0]; exact isDyadicHeight_zero _
      · rw [show M v x j y = 1 from h1]; exact isDyadicHeight_one _
      · rw [show M v x j y = -1 from h2]; exact isDyadicHeight_neg (isDyadicHeight_one _)
  · -- Entrywise two-error bound in `ℚ`
    intro x
    let x' : Fin 4 → Fin (2 ^ (b * n)) := fun v => blockBitsEquiv b n (x v)
    have hreal_bound :
        |((tensorPow (tensorPow X2 b) n x : ℚ) : ℝ) -
          (((∑ j : Fin J, ∑ y : Fin 4 → Fin n → Fin (b + 1) × (Fin b → Fin 2),
            (∏ v : Fin 4, M v (x v) j (y v)) * (tensorPow (Ub b) n y : ℚ)) : ℚ) : ℝ) -
          (((2 : ℚ) ^ (c * n) * (G x : ℚ) : ℚ) : ℝ)| ≤
        (((2 : ℚ)⁻¹ ^ (c * n) : ℚ) : ℝ) := by
      have hsum_q :
          (∑ j : Fin J, ∑ y : Fin 4 → Fin n → Fin (b + 1) × (Fin b → Fin 2),
            (∏ v : Fin 4, M v (x v) j (y v)) * (tensorPow (Ub b) n y : ℚ)) =
          ∑ j : Fin J, α j * (ringTermInt (t j) x' : ℚ) :=
        Finset.sum_congr rfl fun j _ => hMj_val j x
      rw [hsum_q, tensorPow_X2_eq_crossing]
      have hx := happrox x'
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (c * (b * n)) := by positivity
      have hmul : |(2 : ℝ) ^ (c * (b * n)) *
          ((1 / (2 : ℝ) ^ (c * (b * n))) * (AbcFoundations.crossing (b * n) x' : ℝ) -
            (∑ j : Fin J, (t j).value x') - (Z x' : ℝ))| ≤
          (2 : ℝ) ^ (c * (b * n)) * (1 / (2 : ℝ) ^ (2 * c * (b * n))) := by
        rw [abs_mul, abs_of_pos hpos]
        exact mul_le_mul_of_nonneg_left hx hpos.le
      have hlhs :
          (2 : ℝ) ^ (c * (b * n)) *
            ((1 / (2 : ℝ) ^ (c * (b * n))) * (AbcFoundations.crossing (b * n) x' : ℝ) -
              (∑ j : Fin J, (t j).value x') - (Z x' : ℝ)) =
          (((AbcFoundations.crossing (b * n) x' : ℚ) : ℝ)) -
            (((∑ j : Fin J, α j * (ringTermInt (t j) x' : ℚ)) : ℚ) : ℝ) -
            (((2 : ℚ) ^ (c * n) * (G x : ℚ) : ℚ) : ℝ) := by
        have hG_pow : (2 : ℝ) ^ (c * n) * (2 : ℝ) ^ (c * (b - 1) * n) = (2 : ℝ) ^ (c * (b * n)) := by
          rw [← pow_add]
          congr 1
          have hb1 : 1 + (b - 1) = b := Nat.add_sub_of_le hb
          calc c * n + c * (b - 1) * n = c * (1 + (b - 1)) * n := by ring
            _ = c * b * n := by rw [hb1]
            _ = c * (b * n) := by ring
        simp only [G, α, x', Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
          Rat.cast_intCast, Rat.cast_ofNat, ringTerm_value_eq_int_div, Int.cast_mul, Int.cast_pow,
          Int.cast_ofNat]
        rw [mul_sub, mul_sub, Finset.mul_sum]
        have h1 : (2 : ℝ) ^ (c * (b * n)) * (1 / (2 : ℝ) ^ (c * (b * n)) *
            (AbcFoundations.crossing (b * n) (fun v => blockBitsEquiv b n (x v)) : ℝ)) =
            (AbcFoundations.crossing (b * n) (fun v => blockBitsEquiv b n (x v)) : ℝ) := by
          field_simp
        rw [h1]
        have h2 : ∑ j : Fin J, (2 : ℝ) ^ (c * (b * n)) *
            ((ringTermInt (t j) (fun v => blockBitsEquiv b n (x v)) : ℝ) / (2 : ℝ) ^ (t j).h) =
            ∑ j : Fin J, (2 : ℝ) ^ (c * (b * n)) / (2 : ℝ) ^ (t j).h *
              (ringTermInt (t j) (fun v => blockBitsEquiv b n (x v)) : ℝ) :=
          Finset.sum_congr rfl fun j _ => by ring
        rw [h2]
        have h3 : (2 : ℝ) ^ (c * n) * ((2 : ℝ) ^ (c * (b - 1) * n) *
            (Z (fun v => blockBitsEquiv b n (x v)) : ℝ)) =
            (2 : ℝ) ^ (c * (b * n)) * (Z (fun v => blockBitsEquiv b n (x v)) : ℝ) := by
          rw [← mul_assoc, hG_pow]
        rw [h3]
      have hrhs : (2 : ℝ) ^ (c * (b * n)) * (1 / (2 : ℝ) ^ (2 * c * (b * n))) ≤
          (((2 : ℚ)⁻¹ ^ (c * n) : ℚ) : ℝ) := by
        have h2c : 2 * c * (b * n) = c * (b * n) + c * (b * n) := by ring
        have hsimp : (2 : ℝ) ^ (c * (b * n)) * (1 / (2 : ℝ) ^ (2 * c * (b * n))) =
            (2 : ℝ)⁻¹ ^ (c * (b * n)) := by
          rw [h2c, pow_add, inv_pow]; field_simp
        rw [hsimp]
        simp only [Rat.cast_pow, Rat.cast_inv, Rat.cast_ofNat]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
          (Nat.mul_le_mul_left c (Nat.le_mul_of_pos_left n (show 0 < b by omega)))
      rw [← hlhs]
      exact hmul.trans hrhs
    have hcast :
        Rat.cast (K := ℝ)
          (|((tensorPow (tensorPow X2 b) n x : ℚ) -
            (∑ j : Fin J, ∑ y : Fin 4 → Fin n → Fin (b + 1) × (Fin b → Fin 2),
              (∏ v : Fin 4, M v (x v) j (y v)) * (tensorPow (Ub b) n y : ℚ)) -
            (2 : ℚ) ^ (c * n) * (G x : ℚ))|) ≤
        (((2 : ℚ)⁻¹ ^ (c * n) : ℚ) : ℝ) := by
      rw [Rat.cast_abs, Rat.cast_sub, Rat.cast_sub]
      exact hreal_bound
    exact_mod_cast hcast

/-- Canonical splitting of `Fin (2 ^ k)` into `(Fin n → Fin b → Fin 2) × (Fin r → Fin 2)`
whenever `b * n + r = k`. -/
noncomputable def splitRemEquiv {b n r k : ℕ} (hk : b * n + r = k) :
    Fin (2 ^ k) ≃ (Fin n → Fin b → Fin 2) × (Fin r → Fin 2) :=
  (Fintype.equivFinOfCardEq (by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_mul, ← pow_add, hk])).symm

lemma crossing_eq_mul_rem {b n r k : ℕ} (hk : b * n + r = k) (x : Fin 4 → Fin (2 ^ k)) :
    GaussianFoundations.Seed.crossing (2 ^ k) x =
      tensorPow (tensorPow X2 b) n (fun v => (splitRemEquiv hk (x v)).1) *
      tensorPow X2 r (fun v => (splitRemEquiv hk (x v)).2) := by
  let xm : Fin 4 → Fin n → Fin b → Fin 2 := fun v => (splitRemEquiv hk (x v)).1
  let xr : Fin 4 → Fin r → Fin 2 := fun v => (splitRemEquiv hk (x v)).2
  have h1 : tensorPow (tensorPow X2 b) n xm =
      if xm 0 = xm 2 ∧ xm 1 = xm 3 then 1 else 0 := by
    rw [tensorPow_X2_eq_crossing]
    unfold AbcFoundations.crossing
    congr 1
    rw [propext_iff]
    constructor
    · rintro ⟨h02, h13⟩
      exact ⟨(blockBitsEquiv b n).injective h02, (blockBitsEquiv b n).injective h13⟩
    · rintro ⟨h02, h13⟩
      exact ⟨congrArg _ h02, congrArg _ h13⟩
  have h2 : tensorPow X2 r xr = if xr 0 = xr 2 ∧ xr 1 = xr 3 then 1 else 0 := by
    unfold tensorPow X2
    by_cases h : xr 0 = xr 2 ∧ xr 1 = xr 3
    · rw [if_pos h]
      refine Finset.prod_eq_one fun i _ => ?_
      rw [if_pos ⟨congrFun h.1 i, congrFun h.2 i⟩]
    · rw [if_neg h]
      have hne : ∃ i : Fin r, ¬ (xr 0 i = xr 2 i ∧ xr 1 i = xr 3 i) := by
        by_contra hall
        push Not at hall
        exact h ⟨funext fun i => (hall i).1, funext fun i => (hall i).2⟩
      obtain ⟨i, hi⟩ := hne
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  change GaussianFoundations.Seed.crossing (2 ^ k) x =
    tensorPow (tensorPow X2 b) n xm * tensorPow X2 r xr
  rw [h1, h2]
  unfold GaussianFoundations.Seed.crossing
  have hiff : (x 0 = x 2 ∧ x 1 = x 3) ↔ ((xm 0 = xm 2 ∧ xm 1 = xm 3) ∧ (xr 0 = xr 2 ∧ xr 1 = xr 3)) := by
    constructor
    · rintro ⟨h02, h13⟩
      exact ⟨⟨by simp [xm, h02], by simp [xm, h13]⟩, ⟨by simp [xr, h02], by simp [xr, h13]⟩⟩
    · rintro ⟨⟨hm02, hm13⟩, ⟨hr02, hr13⟩⟩
      constructor
      · exact (splitRemEquiv hk).injective (Prod.ext hm02 hr02)
      · exact (splitRemEquiv hk).injective (Prod.ext hm13 hr13)
  by_cases hx : x 0 = x 2 ∧ x 1 = x 3
  · have hmr := hiff.1 hx
    simp [hx, hmr.1, hmr.2]
  · have hmr : ¬ ((xm 0 = xm 2 ∧ xm 1 = xm 3) ∧ (xr 0 = xr 2 ∧ xr 1 = xr 3)) :=
      fun h => hx (hiff.2 h)
    by_cases hm : xm 0 = xm 2 ∧ xm 1 = xm 3
    · have hr : ¬ (xr 0 = xr 2 ∧ xr 1 = xr 3) := fun h => hmr ⟨hm, h⟩
      simp [hx, hm, hr]
    · simp [hx, hm]

/-- Explicit Boolean 4-cycle square contraction (`ac = bd = 1`), trivially satisfying `IsSquare`. -/
def boolCycleSquare {N ab bc cd da : ℕ}
    (A : Fin N → Fin da → Fin ab → Bool)
    (B : Fin N → Fin ab → Fin bc → Bool)
    (C : Fin N → Fin bc → Fin cd → Bool)
    (D : Fin N → Fin cd → Fin da → Bool)
    (x : Fin 4 → Fin N) : ℤ :=
  ∑ i : Fin ab, ∑ j : Fin bc, ∑ k : Fin cd, ∑ l : Fin da,
    if A (x 0) l i ∧ B (x 1) i j ∧ C (x 2) j k ∧ D (x 3) k l then 1 else 0

lemma boolCycleSquare_isSquare {N ab bc cd da : ℕ}
    (A : Fin N → Fin da → Fin ab → Bool)
    (B : Fin N → Fin ab → Fin bc → Bool)
    (C : Fin N → Fin bc → Fin cd → Bool)
    (D : Fin N → Fin cd → Fin da → Bool) :
    IsSquare ab bc cd da 1 1 (boolCycleSquare A B C D) := by
  refine ⟨fun x l i _ => A x l i, fun x i j _ => B x i j,
    fun x j k _ => C x j k, fun x k l _ => D x k l, fun x => ?_⟩
  unfold boolCycleSquare
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  simp

/-- Direction B of `Seed.Claim ↔ NoModOrder`:
If `X_2^{\otimes b} ≤_M U_b` holds for all `b ≥ 1`, then `CrossingBuilt` holds
(so `Seed.Claim → NoModOrder`). -/
theorem crossingBuilt_of_forall_modLe
    (hMod : ∀ b : ℕ, 1 ≤ b → ModLe (tensorPow X2 b) (Ub b)) : CrossingBuilt := by
  intro δ hδ C_seed
  -- Step 1: Pick block size `b ≥ 1` with `(b + 1 : ℝ) ≤ 2 ^ (δ / 4 * b)`.
  have hpoly_b := poly_le_two_rpow_eventually (2 : ℝ) 1 (show (0 : ℝ) < δ / 4 by positivity)
  obtain ⟨b, hb1, hb_pow⟩ := ((Filter.eventually_ge_atTop 1).and hpoly_b).exists
  have hb_plus : (b + 1 : ℝ) ≤ (2 : ℝ) ^ (δ / 4 * (b : ℝ)) := by
    have hb1' : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
    have : (b : ℝ) + 1 ≤ 2 * (b : ℝ) ^ 1 := by linarith
    exact this.trans hb_pow
  have hb_pos : 0 < b := by omega
  -- Step 2: Apply `ModLe` at block size `b`, `ε = δ * b / 4`, `c = max 1 (2 * (⌈C_seed⌉₊ + 4) * b)`.
  let ε : ℝ := δ * (b : ℝ) / 4
  have hε : 0 < ε := by positivity
  let c : ℕ := max 1 (2 * (Nat.ceil C_seed + 4) * b)
  have hc : 1 ≤ c := le_max_left _ _
  obtain ⟨K, N₁, hN₁⟩ := hMod b hb1 ε hε c hc
  -- Step 3: Choose `k` large enough that `n = k / b ≥ max N₁ 1` and polynomial factors fit in `2^(δ/2 * k)`.
  have hpoly_k := poly_le_two_rpow_eventually
    ((2 : ℝ) ^ (2 * b) * (4 * (K : ℝ) + 2) ^ 4) 4 (show (0 : ℝ) < δ / 2 by positivity)
  filter_upwards [Filter.eventually_ge_atTop (max (b * max N₁ 1) 1), hpoly_k] with k hk_ge hpolyk
  have hk1 : 1 ≤ k := (le_max_right _ _).trans hk_ge
  let n : ℕ := k / b
  let r : ℕ := k % b
  have hk_eq : b * n + r = k := Nat.div_add_mod k b
  have hr_lt : r < b := Nat.mod_lt k hb_pos
  have hn_ge : max N₁ 1 ≤ n := by
    have h1 : b * max N₁ 1 ≤ k := (le_max_left _ _).trans hk_ge
    exact (Nat.le_div_iff_mul_le hb_pos).2 (by rw [mul_comm]; exact h1)
  have hn_N₁ : N₁ ≤ n := (le_max_left _ _).trans hn_ge
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn_ge
  obtain ⟨m, M, G, hm_card, hM_dyad, hM_approx⟩ := hN₁ n hn_N₁
  -- Extract numerators `numM v xv i yv : ℤ` for each dyadic entry `M v xv i yv` of height `H = K * n`.
  let H : ℕ := K * n
  have hnum : ∀ v xv i yv, ∃ z : ℤ,
      M v xv i yv = (z : ℚ) / (2 : ℚ) ^ H ∧ z.natAbs < 2 ^ (2 * H + 1) := by
    intro v xv i yv
    obtain ⟨z, hz_eq, hz_abs⟩ := hM_dyad v xv i yv
    refine ⟨z, hz_eq, ?_⟩
    have hHpos : (0 : ℚ) < (2 : ℚ) ^ H := by positivity
    rw [hz_eq, abs_div, abs_of_pos hHpos, div_le_iff₀ hHpos] at hz_abs
    have h2 : |(z : ℚ)| ≤ (2 : ℚ) ^ (2 * H) := by
      have : (2 : ℚ) ^ H * (2 : ℚ) ^ H = (2 : ℚ) ^ (2 * H) := by rw [← pow_add, two_mul]
      linarith
    have hnat_q : ((z.natAbs : ℕ) : ℚ) ≤ ((2 ^ (2 * H) : ℕ) : ℚ) := by
      have hzq : ((z.natAbs : ℕ) : ℚ) = |(z : ℚ)| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      rw [hzq]; simpa using h2
    have hnat : z.natAbs ≤ 2 ^ (2 * H) := by exact_mod_cast hnat_q
    exact lt_of_le_of_lt hnat (Nat.pow_lt_pow_right (by norm_num) (by omega))
  choose numM hnum_eq hnum_lt using hnum
  -- Build the finite family `𝓕` of Boolean 4-cycle squares indexed by
  -- `Fin m × (Fin n → Fin (b + 1)) × (Fin 4 → Bool × Fin (2 * H + 1)) × (Fin r → Fin 2) × (Fin r → Fin 2)`.
  let Rem := (Fin r → Fin 2) × (Fin r → Fin 2)
  let Bit4 := Fin 4 → Bool × Fin (2 * H + 1)
  let Prof := Fin n → Fin (b + 1)
  let Idx := Fin m × Prof × Bit4 × Rem
  let mkSquare (idx : Idx) : (Fin 4 → Fin (2 ^ k)) → ℤ :=
    let i := idx.1
    let q := idx.2.1
    let s := idx.2.2.1
    let u := idx.2.2.2.1
    let w_rem := idx.2.2.2.2
    let e := profileSplitEquiv q
    boolCycleSquare
      (fun x0 l_i i_i => decide ((splitRemEquiv hk_eq x0).2 = u) &&
        intSignedBit (numM 0 (splitRemEquiv hk_eq x0).1 i (fun t => (q t, e.symm (i_i, l_i) t))) (s 0))
      (fun x1 i_i j_i => decide ((splitRemEquiv hk_eq x1).2 = w_rem) &&
        intSignedBit (numM 1 (splitRemEquiv hk_eq x1).1 i (fun t => (q t, e.symm (i_i, j_i) t))) (s 1))
      (fun x2 j_i k_i => decide ((splitRemEquiv hk_eq x2).2 = u) &&
        intSignedBit (numM 2 (splitRemEquiv hk_eq x2).1 i (fun t => (q t, e.symm (k_i, j_i) t))) (s 2))
      (fun x3 k_i l_i => decide ((splitRemEquiv hk_eq x3).2 = w_rem) &&
        intSignedBit (numM 3 (splitRemEquiv hk_eq x3).1 i (fun t => (q t, e.symm (k_i, l_i) t))) (s 3))
  let 𝓕 : Finset ((Fin 4 → Fin (2 ^ k)) → ℤ) := Finset.univ.image mkSquare
  refine ⟨𝓕, ?_, ?_, ?_⟩
  · -- Cardinality bound `|𝓕| ≤ |Idx| ≤ 2 ^ (δ * k)`
    have hcard_le : (𝓕.card : ℝ) ≤ (Fintype.card Idx : ℝ) := by
      exact_mod_cast (Finset.card_image_le (f := mkSquare))
    have hcard_idx : (Fintype.card Idx : ℝ) =
        (m : ℝ) * ((b : ℝ) + 1) ^ n * (2 * (2 * (H : ℝ) + 1)) ^ 4 * (2 : ℝ) ^ (2 * r) := by
      dsimp only [Idx, Prof, Bit4, Rem]
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
      push_cast
      rw [show (2 : ℝ) ^ r * (2 : ℝ) ^ r = (2 : ℝ) ^ (2 * r) by rw [← pow_add, two_mul]]
      ring
    have hbn_le_k : ((b * n : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : b * n ≤ k)
    have hn_le_k : (n : ℝ) ≤ (k : ℝ) := by
      have : n ≤ b * n := Nat.le_mul_of_pos_left n hb_pos
      exact_mod_cast (this.trans (by omega : b * n ≤ k))
    have hm_le : (m : ℝ) ≤ (2 : ℝ) ^ (δ / 4 * (k : ℝ)) := by
      refine hm_card.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
      dsimp only [ε]
      have : (b : ℝ) * (n : ℝ) ≤ (k : ℝ) := by simpa using hbn_le_k
      nlinarith
    have hprof_le : ((b : ℝ) + 1) ^ n ≤ (2 : ℝ) ^ (δ / 4 * (k : ℝ)) := by
      calc ((b : ℝ) + 1) ^ n ≤ ((2 : ℝ) ^ (δ / 4 * (b : ℝ))) ^ n :=
            pow_le_pow_left₀ (by positivity) hb_plus n
        _ = (2 : ℝ) ^ (δ / 4 * ((b * n : ℕ) : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            congr 1; push_cast; ring
        _ ≤ (2 : ℝ) ^ (δ / 4 * (k : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
    have hpoly_part : (2 * (2 * (H : ℝ) + 1)) ^ 4 * (2 : ℝ) ^ (2 * r) ≤ (2 : ℝ) ^ (δ / 2 * (k : ℝ)) := by
      have hH_le : 2 * (2 * (H : ℝ) + 1) ≤ (4 * (K : ℝ) + 2) * (k : ℝ) := by
        have hH_eq : (H : ℝ) = (K : ℝ) * (n : ℝ) := by dsimp only [H]; push_cast; rfl
        have hk1' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
        rw [hH_eq]
        nlinarith
      have h2r_le : (2 : ℝ) ^ (2 * r) ≤ (2 : ℝ) ^ (2 * b) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      calc (2 * (2 * (H : ℝ) + 1)) ^ 4 * (2 : ℝ) ^ (2 * r)
          ≤ ((4 * (K : ℝ) + 2) * (k : ℝ)) ^ 4 * (2 : ℝ) ^ (2 * b) := by
            exact mul_le_mul (pow_le_pow_left₀ (by positivity) hH_le 4) h2r_le (by positivity) (by positivity)
        _ = ((2 : ℝ) ^ (2 * b) * (4 * (K : ℝ) + 2) ^ 4) * (k : ℝ) ^ 4 := by ring
        _ ≤ (2 : ℝ) ^ (δ / 2 * (k : ℝ)) := hpolyk
    calc (𝓕.card : ℝ) ≤ (Fintype.card Idx : ℝ) := hcard_le
      _ = (m : ℝ) * ((b : ℝ) + 1) ^ n * ((2 * (2 * (H : ℝ) + 1)) ^ 4 * (2 : ℝ) ^ (2 * r)) := by
          rw [hcard_idx]; ring
      _ ≤ (2 : ℝ) ^ (δ / 4 * (k : ℝ)) * (2 : ℝ) ^ (δ / 4 * (k : ℝ)) * (2 : ℝ) ^ (δ / 2 * (k : ℝ)) := by
          gcongr
      _ = (2 : ℝ) ^ (δ * (k : ℝ)) := by
          simp only [← Real.rpow_add two_pos]
          congr 1; ring
  · -- Thinness of every `F ∈ 𝓕`
    intro F hF
    obtain ⟨idx, -, rfl⟩ := Finset.mem_image.1 hF
    let q := idx.2.1
    let P := ∑ j : Fin n, (q j : ℕ)
    let Q := b * n - P
    have hP_le_bn : P ≤ b * n := sum_profile_le q
    have hP_le_k : P ≤ k := hP_le_bn.trans (by omega)
    have hQ_le : Q ≤ k - P := by omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    let θ : ℝ := (P : ℝ) / (k : ℝ)
    refine ⟨θ, 2 ^ P, 2 ^ Q, 2 ^ P, 2 ^ Q, 1, 1,
      div_nonneg (Nat.cast_nonneg P) hk_pos.le,
      (div_le_one hk_pos).2 (by exact_mod_cast hP_le_k),
      boolCycleSquare_isSquare _ _ _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have : θ * (k : ℝ) = (P : ℝ) := div_mul_cancel₀ _ hk_pos.ne'
      nlinarith
    · rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have : θ * (k : ℝ) = (P : ℝ) := div_mul_cancel₀ _ hk_pos.ne'
      nlinarith
    · rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have h1 : (Q : ℝ) ≤ (k : ℝ) - (P : ℝ) := by
        have : ((Q : ℕ) : ℝ) ≤ ((k - P : ℕ) : ℝ) := by exact_mod_cast hQ_le
        rwa [Nat.cast_sub hP_le_k] at this
      have : (1 - θ) * (k : ℝ) = (k : ℝ) - (P : ℝ) := by
        dsimp only [θ]; field_simp
      nlinarith
    · rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have h1 : (Q : ℝ) ≤ (k : ℝ) - (P : ℝ) := by
        have : ((Q : ℕ) : ℝ) ≤ ((k - P : ℕ) : ℝ) := by exact_mod_cast hQ_le
        rwa [Nat.cast_sub hP_le_k] at this
      have : (1 - θ) * (k : ℝ) = (k : ℝ) - (P : ℝ) := by
        dsimp only [θ]; field_simp
      nlinarith
    · rw [Nat.cast_one]
      exact Real.one_le_rpow (by norm_num) (by positivity)
    · rw [Nat.cast_one]
      exact Real.one_le_rpow (by norm_num) (by positivity)
  · -- Membership in `nearSpan ℚ (2 ^ (-(C_seed * k))) 𝓕`
    let weightBit (s : Bool × Fin (2 * H + 1)) : ℚ :=
      (if s.1 then (-1 : ℚ) else 1) * ((2 : ℚ) ^ s.2.val / (2 : ℚ) ^ H)
    let coef (idx : Idx) : ℝ :=
      ((∏ v : Fin 4, weightBit (idx.2.2.1 v)) : ℝ)
    let uVec : (Fin 4 → Fin (2 ^ k)) → ℝ :=
      ∑ idx : Idx, coef idx • ofInt ℝ (mkSquare idx)
    have hu_mem : uVec ∈ Submodule.span ℝ (ofInt ℝ '' (𝓕 : Set ((Fin 4 → Fin (2 ^ k)) → ℤ))) := by
      refine Submodule.sum_mem _ fun idx _ => Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨mkSquare idx, Finset.mem_image_of_mem mkSquare (Finset.mem_univ idx), rfl⟩
    -- Prove `uVec x` equals the real cast of `(tensorPow X2 r xr) * (ModLe approximation at xm)`.
    have hu_eval : ∀ x : Fin 4 → Fin (2 ^ k),
        uVec x =
          ((tensorPow X2 r (fun v => (splitRemEquiv hk_eq (x v)).2) : ℝ) *
           (((∑ i : Fin m, ∑ y : Fin 4 → Fin n → Fin (b + 1) × (Fin b → Fin 2),
              (∏ v : Fin 4, M v ((splitRemEquiv hk_eq (x v)).1) i (y v)) *
                (tensorPow (Ub b) n y : ℚ)) : ℚ) : ℝ)) := by
      intro x
      let xm : Fin 4 → Fin n → Fin b → Fin 2 := fun v => (splitRemEquiv hk_eq (x v)).1
      let xr : Fin 4 → Fin r → Fin 2 := fun v => (splitRemEquiv hk_eq (x v)).2
      -- First prove the exact identity in `ℚ`, then cast to `ℝ`.
      have hq_id :
          (∑ idx : Idx, (∏ v : Fin 4, weightBit (idx.2.2.1 v)) * (mkSquare idx x : ℚ)) =
          (tensorPow X2 r xr : ℚ) *
          (∑ i : Fin m, ∑ y : Fin 4 → Fin n → Fin (b + 1) × (Fin b → Fin 2),
            (∏ v : Fin 4, M v (xm v) i (y v)) * (tensorPow (Ub b) n y : ℚ)) := by
        -- Expand `∑ idx` over `Fin m × Prof × Bit4 × Rem`
        dsimp only [Idx]
        rw [Fintype.sum_prod_type]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        -- On RHS, expand `tensorPow (Ub b) n y` over profiles `q : Prof`
        have hrhs_prof :
            (∑ y : Fin 4 → Fin n → Fin (b + 1) × (Fin b → Fin 2),
              (∏ v : Fin 4, M v (xm v) i (y v)) * (tensorPow (Ub b) n y : ℚ)) =
            ∑ q : Prof,
              ∑ p_i : Fin (2 ^ (∑ j : Fin n, (q j : ℕ))),
              ∑ p_j : Fin (2 ^ (b * n - ∑ j : Fin n, (q j : ℕ))),
              ∑ p_k : Fin (2 ^ (∑ j : Fin n, (q j : ℕ))),
              ∑ p_l : Fin (2 ^ (b * n - ∑ j : Fin n, (q j : ℕ))),
                M 0 (xm 0) i (fun t => (q t, (profileSplitEquiv q).symm (p_i, p_l) t)) *
                M 1 (xm 1) i (fun t => (q t, (profileSplitEquiv q).symm (p_i, p_j) t)) *
                M 2 (xm 2) i (fun t => (q t, (profileSplitEquiv q).symm (p_k, p_j) t)) *
                M 3 (xm 3) i (fun t => (q t, (profileSplitEquiv q).symm (p_k, p_l) t)) := by
          simp_rw [tensorPow_Ub_eq_sum_profile, Int.cast_sum, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => ?_
          let e := profileSplitEquiv q
          let P := ∑ j : Fin n, (q j : ℕ)
          let Q := b * n - P
          let liftW : (Fin 4 → Fin n → Fin b → Fin 2) →
              (Fin 4 → Fin n → Fin (b + 1) × (Fin b → Fin 2)) := fun w v t => (q t, w v t)
          let Sq : Finset (Fin 4 → Fin n → Fin (b + 1) × (Fin b → Fin 2)) :=
            Finset.univ.filter (fun y => ∀ v : Fin 4, ∀ t : Fin n, (y v t).1 = q t)
          have hfilt :
              (∑ y : Fin 4 → Fin n → Fin (b + 1) × (Fin b → Fin 2),
                (∏ v : Fin 4, M v (xm v) i (y v)) *
                (((if ∀ v : Fin 4, ∀ t : Fin n, (y v t).1 = q t then 1 else 0) *
                  (∏ t : Fin n, cycleBlock b (q t) (fun v => (y v t).2)) : ℤ) : ℚ)) =
              ∑ w : Fin 4 → Fin n → Fin b → Fin 2,
                (∏ v : Fin 4, M v (xm v) i (liftW w v)) *
                (if (e (w 0)).1 = (e (w 1)).1 ∧ (e (w 2)).1 = (e (w 3)).1 ∧
                    (e (w 1)).2 = (e (w 2)).2 ∧ (e (w 3)).2 = (e (w 0)).2 then (1 : ℚ) else 0) := by
            have hsub :
                (∑ y : Fin 4 → Fin n → Fin (b + 1) × (Fin b → Fin 2),
                  (∏ v : Fin 4, M v (xm v) i (y v)) *
                  (((if ∀ v : Fin 4, ∀ t : Fin n, (y v t).1 = q t then 1 else 0) *
                    (∏ t : Fin n, cycleBlock b (q t) (fun v => (y v t).2)) : ℤ) : ℚ)) =
                ∑ y ∈ Sq, (∏ v : Fin 4, M v (xm v) i (y v)) *
                  (((if ∀ v : Fin 4, ∀ t : Fin n, (y v t).1 = q t then 1 else 0) *
                    (∏ t : Fin n, cycleBlock b (q t) (fun v => (y v t).2)) : ℤ) : ℚ) := by
              symm
              refine Finset.sum_subset (Finset.subset_univ Sq) fun y _ hy => ?_
              have hnot : ¬ (∀ v : Fin 4, ∀ t : Fin n, (y v t).1 = q t) := fun h =>
                hy (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
              simp [hnot]
            rw [hsub]
            symm
            refine Finset.sum_nbij' liftW (fun y v t => (y v t).2)
              (fun _ _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, fun _ _ => rfl⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ => rfl)
              (fun y hy => by
                have hyq := (Finset.mem_filter.1 hy).2
                funext v t; exact Prod.ext (hyq v t).symm rfl)
              (fun w _ => ?_)
            simp only [liftW, implies_true, ↓reduceIte, one_mul, prod_cycleBlock_eq_ite_profileSplit]
            split_ifs <;> simp
          rw [hfilt]
          let e4 : (Fin 4 → Fin n → Fin b → Fin 2) ≃
              ((Fin (2 ^ P) × Fin (2 ^ Q)) × (Fin (2 ^ P) × Fin (2 ^ Q)) ×
               (Fin (2 ^ P) × Fin (2 ^ Q)) × (Fin (2 ^ P) × Fin (2 ^ Q))) :=
            (Equiv.piCongrRight fun _ => e).trans
              { toFun := fun f => (f 0, f 1, f 2, f 3)
                invFun := fun (p0, p1, p2, p3) v =>
                  match v with
                  | ⟨0, _⟩ => p0
                  | ⟨1, _⟩ => p1
                  | ⟨2, _⟩ => p2
                  | ⟨3, _⟩ => p3
                left_inv := fun f => funext fun v => by fin_cases v <;> rfl
                right_inv := fun (_, _, _, _) => rfl }
          have hreidx := e4.sum_comp (fun p =>
            (M 0 (xm 0) i (fun t => (q t, e.symm p.1 t)) *
             M 1 (xm 1) i (fun t => (q t, e.symm p.2.1 t)) *
             M 2 (xm 2) i (fun t => (q t, e.symm p.2.2.1 t)) *
             M 3 (xm 3) i (fun t => (q t, e.symm p.2.2.2 t))) *
            (if p.1.1 = p.2.1.1 ∧ p.2.2.1.1 = p.2.2.2.1 ∧
                p.2.1.2 = p.2.2.1.2 ∧ p.2.2.2.2 = p.1.2 then (1 : ℚ) else 0))
          have hmatch :
              (∑ w : Fin 4 → Fin n → Fin b → Fin 2,
                (∏ v : Fin 4, M v (xm v) i (liftW w v)) *
                (if (e (w 0)).1 = (e (w 1)).1 ∧ (e (w 2)).1 = (e (w 3)).1 ∧
                    (e (w 1)).2 = (e (w 2)).2 ∧ (e (w 3)).2 = (e (w 0)).2 then (1 : ℚ) else 0)) =
              ∑ p : (Fin (2 ^ P) × Fin (2 ^ Q)) × (Fin (2 ^ P) × Fin (2 ^ Q)) ×
                    (Fin (2 ^ P) × Fin (2 ^ Q)) × (Fin (2 ^ P) × Fin (2 ^ Q)),
                (M 0 (xm 0) i (fun t => (q t, e.symm p.1 t)) *
                 M 1 (xm 1) i (fun t => (q t, e.symm p.2.1 t)) *
                 M 2 (xm 2) i (fun t => (q t, e.symm p.2.2.1 t)) *
                 M 3 (xm 3) i (fun t => (q t, e.symm p.2.2.2 t))) *
                (if p.1.1 = p.2.1.1 ∧ p.2.2.1.1 = p.2.2.2.1 ∧
                    p.2.1.2 = p.2.2.1.2 ∧ p.2.2.2.2 = p.1.2 then (1 : ℚ) else 0) := by
            rw [← hreidx]
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [Fin.prod_univ_four]
            have hinv : ∀ v : Fin 4, (fun t => (q t, e.symm (e (w v)) t)) = liftW w v := by
              intro v; funext t; simp [liftW]
            change _ = (M 0 (xm 0) i (fun t => (q t, e.symm (e (w 0)) t)) *
              M 1 (xm 1) i (fun t => (q t, e.symm (e (w 1)) t)) *
              M 2 (xm 2) i (fun t => (q t, e.symm (e (w 2)) t)) *
              M 3 (xm 3) i (fun t => (q t, e.symm (e (w 3)) t))) *
              (if (e (w 0)).1 = (e (w 1)).1 ∧ (e (w 2)).1 = (e (w 3)).1 ∧
                  (e (w 1)).2 = (e (w 2)).2 ∧ (e (w 3)).2 = (e (w 0)).2 then (1 : ℚ) else 0)
            rw [hinv 0, hinv 1, hinv 2, hinv 3]
          rw [hmatch]
          simp only [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun p_i _ => ?_
          have hinner : ∀ p_l p_j p_k,
              (∑ i1 : Fin (2 ^ P), ∑ j2 : Fin (2 ^ Q), ∑ k3 : Fin (2 ^ P), ∑ l3 : Fin (2 ^ Q),
                M 0 (xm 0) i (fun t => (q t, e.symm (p_i, p_l) t)) *
                M 1 (xm 1) i (fun t => (q t, e.symm (i1, p_j) t)) *
                M 2 (xm 2) i (fun t => (q t, e.symm (p_k, j2) t)) *
                M 3 (xm 3) i (fun t => (q t, e.symm (k3, l3) t)) *
                (if p_i = i1 ∧ p_k = k3 ∧ p_j = j2 ∧ l3 = p_l then (1 : ℚ) else 0)) =
              M 0 (xm 0) i (fun t => (q t, e.symm (p_i, p_l) t)) *
              M 1 (xm 1) i (fun t => (q t, e.symm (p_i, p_j) t)) *
              M 2 (xm 2) i (fun t => (q t, e.symm (p_k, p_j) t)) *
              M 3 (xm 3) i (fun t => (q t, e.symm (p_k, p_l) t)) := by
            intro p_l p_j p_k
            rw [Finset.sum_eq_single p_i]
            · rw [Finset.sum_eq_single p_j]
              · rw [Finset.sum_eq_single p_k]
                · rw [Finset.sum_eq_single p_l]
                  · simp
                  · intro l3 _ hl3; simp [hl3]
                  · intro h; exact absurd (Finset.mem_univ p_l) h
                · intro k3 _ hk3
                  refine Finset.sum_eq_zero fun l3 _ => ?_
                  have : p_k ≠ k3 := hk3.symm; simp [this]
                · intro h; exact absurd (Finset.mem_univ p_k) h
              · intro j2 _ hj2
                refine Finset.sum_eq_zero fun k3 _ => Finset.sum_eq_zero fun l3 _ => ?_
                have : p_j ≠ j2 := hj2.symm; simp [this]
              · intro h; exact absurd (Finset.mem_univ p_j) h
            · intro i1 _ hi1
              refine Finset.sum_eq_zero fun j2 _ => Finset.sum_eq_zero fun k3 _ =>
                Finset.sum_eq_zero fun l3 _ => ?_
              have : p_i ≠ i1 := hi1.symm; simp [this]
            · intro h; exact absurd (Finset.mem_univ p_i) h
          calc _ = ∑ p_l : Fin (2 ^ Q), ∑ p_j : Fin (2 ^ Q), ∑ p_k : Fin (2 ^ P),
                    ∑ i1 : Fin (2 ^ P), ∑ j2 : Fin (2 ^ Q), ∑ k3 : Fin (2 ^ P), ∑ l3 : Fin (2 ^ Q),
                      M 0 (xm 0) i (fun t => (q t, e.symm (p_i, p_l) t)) *
                      M 1 (xm 1) i (fun t => (q t, e.symm (i1, p_j) t)) *
                      M 2 (xm 2) i (fun t => (q t, e.symm (p_k, j2) t)) *
                      M 3 (xm 3) i (fun t => (q t, e.symm (k3, l3) t)) *
                      (if p_i = i1 ∧ p_k = k3 ∧ p_j = j2 ∧ l3 = p_l then (1 : ℚ) else 0) := by
                    refine Finset.sum_congr rfl fun p_l _ => ?_
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun p_j _ => Finset.sum_comm
            _ = ∑ p_l : Fin (2 ^ Q), ∑ p_j : Fin (2 ^ Q), ∑ p_k : Fin (2 ^ P),
                  M 0 (xm 0) i (fun t => (q t, e.symm (p_i, p_l) t)) *
                  M 1 (xm 1) i (fun t => (q t, e.symm (p_i, p_j) t)) *
                  M 2 (xm 2) i (fun t => (q t, e.symm (p_k, p_j) t)) *
                  M 3 (xm 3) i (fun t => (q t, e.symm (p_k, p_l) t)) := by
                    simp_rw [hinner]
            _ = ∑ p_j : Fin (2 ^ Q), ∑ p_k : Fin (2 ^ P), ∑ p_l : Fin (2 ^ Q),
                  M 0 (xm 0) i (fun t => (q t, e.symm (p_i, p_l) t)) *
                  M 1 (xm 1) i (fun t => (q t, e.symm (p_i, p_j) t)) *
                  M 2 (xm 2) i (fun t => (q t, e.symm (p_k, p_j) t)) *
                  M 3 (xm 3) i (fun t => (q t, e.symm (p_k, p_l) t)) := by
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun p_j _ => Finset.sum_comm
        rw [hrhs_prof, Finset.mul_sum, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Fintype.sum_prod_type]
        -- On LHS, sum over `s : Bit4` and `rem : Rem`
        have hrem_sum :
            (∑ rem : Rem, if xr 0 = rem.1 ∧ xr 1 = rem.2 ∧ xr 2 = rem.1 ∧ xr 3 = rem.2
              then (1 : ℚ) else 0) = (tensorPow X2 r xr : ℚ) := by
          have h2 : tensorPow X2 r xr = if xr 0 = xr 2 ∧ xr 1 = xr 3 then 1 else 0 := by
            unfold tensorPow X2
            by_cases h : xr 0 = xr 2 ∧ xr 1 = xr 3
            · rw [if_pos h]
              exact Finset.prod_eq_one fun t _ => if_pos ⟨congrFun h.1 t, congrFun h.2 t⟩
            · rw [if_neg h]
              have hne : ∃ t : Fin r, ¬ (xr 0 t = xr 2 t ∧ xr 1 t = xr 3 t) := by
                by_contra hall; push Not at hall
                exact h ⟨funext fun t => (hall t).1, funext fun t => (hall t).2⟩
              obtain ⟨t, ht⟩ := hne
              exact Finset.prod_eq_zero (Finset.mem_univ t) (if_neg ht)
          rw [h2, Finset.sum_eq_single (xr 0, xr 1)]
          · by_cases h : xr 0 = xr 2 ∧ xr 1 = xr 3
            · simp [h.1.symm, h.2.symm]
            · simp only [h, ↓reduceIte, true_and, Int.cast_zero]
              rw [if_neg]
              rintro ⟨h20, h31⟩; exact h ⟨h20.symm, h31.symm⟩
          · intro rem _ hne
            have hnot : ¬ (xr 0 = rem.1 ∧ xr 1 = rem.2 ∧ xr 2 = rem.1 ∧ xr 3 = rem.2) := by
              rintro ⟨h0, h1, _, _⟩; exact hne (Prod.ext h0.symm h1.symm)
            simp [hnot]
          · intro h; exact absurd (Finset.mem_univ (xr 0, xr 1)) h
        -- Rewrite `mkSquare (i, q, s, rem) x` cleanly
        have hmk_eval : ∀ (s : Bit4) (rem : Rem),
            (mkSquare (i, q, s, rem) x : ℚ) =
            (if xr 0 = rem.1 ∧ xr 1 = rem.2 ∧ xr 2 = rem.1 ∧ xr 3 = rem.2 then (1 : ℚ) else 0) *
            (∑ p_i : Fin (2 ^ (∑ j : Fin n, (q j : ℕ))),
             ∑ p_j : Fin (2 ^ (b * n - ∑ j : Fin n, (q j : ℕ))),
             ∑ p_k : Fin (2 ^ (∑ j : Fin n, (q j : ℕ))),
             ∑ p_l : Fin (2 ^ (b * n - ∑ j : Fin n, (q j : ℕ))),
              (if intSignedBit (numM 0 (xm 0) i (fun t => (q t, (profileSplitEquiv q).symm (p_i, p_l) t))) (s 0) then (1 : ℚ) else 0) *
              (if intSignedBit (numM 1 (xm 1) i (fun t => (q t, (profileSplitEquiv q).symm (p_i, p_j) t))) (s 1) then (1 : ℚ) else 0) *
              (if intSignedBit (numM 2 (xm 2) i (fun t => (q t, (profileSplitEquiv q).symm (p_k, p_j) t))) (s 2) then (1 : ℚ) else 0) *
              (if intSignedBit (numM 3 (xm 3) i (fun t => (q t, (profileSplitEquiv q).symm (p_k, p_l) t))) (s 3) then (1 : ℚ) else 0)) := by
          intro s rem
          dsimp only [mkSquare, boolCycleSquare]
          simp only [Int.cast_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p_i _ => Finset.sum_congr rfl fun p_j _ =>
            Finset.sum_congr rfl fun p_k _ => Finset.sum_congr rfl fun p_l _ => ?_
          rw [apply_ite (Int.cast (R := ℚ)), Int.cast_one, Int.cast_zero]
          change (if (decide (xr 0 = rem.1) &&
                  intSignedBit (numM 0 (xm 0) i (fun t => (q t, (profileSplitEquiv q).symm (p_i, p_l) t))) (s 0)) = true ∧
                (decide (xr 1 = rem.2) &&
                  intSignedBit (numM 1 (xm 1) i (fun t => (q t, (profileSplitEquiv q).symm (p_i, p_j) t))) (s 1)) = true ∧
                (decide (xr 2 = rem.1) &&
                  intSignedBit (numM 2 (xm 2) i (fun t => (q t, (profileSplitEquiv q).symm (p_k, p_j) t))) (s 2)) = true ∧
                (decide (xr 3 = rem.2) &&
                  intSignedBit (numM 3 (xm 3) i (fun t => (q t, (profileSplitEquiv q).symm (p_k, p_l) t))) (s 3)) = true
            then (1 : ℚ) else 0) = _
          by_cases hrem : xr 0 = rem.1 ∧ xr 1 = rem.2 ∧ xr 2 = rem.1 ∧ xr 3 = rem.2
          · rcases hrem with ⟨hr0, hr1, hr2, hr3⟩
            simp only [hr0, hr1, hr2, hr3, decide_true, Bool.true_and, and_self, ↓reduceIte, one_mul]
            by_cases b0 : intSignedBit (numM 0 (xm 0) i (fun t => (q t, (profileSplitEquiv q).symm (p_i, p_l) t))) (s 0) = true <;>
            by_cases b1 : intSignedBit (numM 1 (xm 1) i (fun t => (q t, (profileSplitEquiv q).symm (p_i, p_j) t))) (s 1) = true <;>
            by_cases b2 : intSignedBit (numM 2 (xm 2) i (fun t => (q t, (profileSplitEquiv q).symm (p_k, p_j) t))) (s 2) = true <;>
            by_cases b3 : intSignedBit (numM 3 (xm 3) i (fun t => (q t, (profileSplitEquiv q).symm (p_k, p_l) t))) (s 3) = true <;>
            simp [b0, b1, b2, b3]
          · simp only [hrem, ↓reduceIte, zero_mul]
            have hfalse : ¬ ((decide (xr 0 = rem.1) &&
                  intSignedBit (numM 0 (xm 0) i (fun t => (q t, (profileSplitEquiv q).symm (p_i, p_l) t))) (s 0)) = true ∧
                (decide (xr 1 = rem.2) &&
                  intSignedBit (numM 1 (xm 1) i (fun t => (q t, (profileSplitEquiv q).symm (p_i, p_j) t))) (s 1)) = true ∧
                (decide (xr 2 = rem.1) &&
                  intSignedBit (numM 2 (xm 2) i (fun t => (q t, (profileSplitEquiv q).symm (p_k, p_j) t))) (s 2)) = true ∧
                (decide (xr 3 = rem.2) &&
                  intSignedBit (numM 3 (xm 3) i (fun t => (q t, (profileSplitEquiv q).symm (p_k, p_l) t))) (s 3)) = true) := by
              rintro ⟨h0, h1, h2, h3⟩
              simp only [Bool.and_eq_true, decide_eq_true_eq] at h0 h1 h2 h3
              exact hrem ⟨h0.1, h1.1, h2.1, h3.1⟩
            rw [if_neg hfalse]
        simp_rw [hmk_eval]
        -- Factor out `∑ rem` and collapse `∑ s : Bit4` via `int_div_two_pow_eq_sum_signedBit`!
        have hfactor_rem :
            (∑ s : Bit4, ∑ rem : Rem,
              (∏ v : Fin 4, weightBit (s v)) *
              ((if xr 0 = rem.1 ∧ xr 1 = rem.2 ∧ xr 2 = rem.1 ∧ xr 3 = rem.2 then (1 : ℚ) else 0) *
               (∑ p_i : Fin (2 ^ (∑ j : Fin n, (q j : ℕ))),
                ∑ p_j : Fin (2 ^ (b * n - ∑ j : Fin n, (q j : ℕ))),
                ∑ p_k : Fin (2 ^ (∑ j : Fin n, (q j : ℕ))),
                ∑ p_l : Fin (2 ^ (b * n - ∑ j : Fin n, (q j : ℕ))),
                  (if intSignedBit (numM 0 (xm 0) i (fun t => (q t, (profileSplitEquiv q).symm (p_i, p_l) t))) (s 0) then (1 : ℚ) else 0) *
                  (if intSignedBit (numM 1 (xm 1) i (fun t => (q t, (profileSplitEquiv q).symm (p_i, p_j) t))) (s 1) then (1 : ℚ) else 0) *
                  (if intSignedBit (numM 2 (xm 2) i (fun t => (q t, (profileSplitEquiv q).symm (p_k, p_j) t))) (s 2) then (1 : ℚ) else 0) *
                  (if intSignedBit (numM 3 (xm 3) i (fun t => (q t, (profileSplitEquiv q).symm (p_k, p_l) t))) (s 3) then (1 : ℚ) else 0)))) =
            (tensorPow X2 r xr : ℚ) *
            (∑ s : Bit4,
              (∏ v : Fin 4, weightBit (s v)) *
              (∑ p_i : Fin (2 ^ (∑ j : Fin n, (q j : ℕ))),
               ∑ p_j : Fin (2 ^ (b * n - ∑ j : Fin n, (q j : ℕ))),
               ∑ p_k : Fin (2 ^ (∑ j : Fin n, (q j : ℕ))),
               ∑ p_l : Fin (2 ^ (b * n - ∑ j : Fin n, (q j : ℕ))),
                (if intSignedBit (numM 0 (xm 0) i (fun t => (q t, (profileSplitEquiv q).symm (p_i, p_l) t))) (s 0) then (1 : ℚ) else 0) *
                (if intSignedBit (numM 1 (xm 1) i (fun t => (q t, (profileSplitEquiv q).symm (p_i, p_j) t))) (s 1) then (1 : ℚ) else 0) *
                (if intSignedBit (numM 2 (xm 2) i (fun t => (q t, (profileSplitEquiv q).symm (p_k, p_j) t))) (s 2) then (1 : ℚ) else 0) *
                (if intSignedBit (numM 3 (xm 3) i (fun t => (q t, (profileSplitEquiv q).symm (p_k, p_l) t))) (s 3) then (1 : ℚ) else 0))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← hrem_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun rem _ => by ring
        rw [hfactor_rem]
        congr 1
        -- Push `∑ s : Bit4` inside the 4-fold `(p_i, p_j, p_k, p_l)` sum and apply `int_div_two_pow_eq_sum_signedBit`!
        have hswap_s :
            (∑ s : Bit4,
              (∏ v : Fin 4, weightBit (s v)) *
              (∑ p_i : Fin (2 ^ (∑ j : Fin n, (q j : ℕ))),
               ∑ p_j : Fin (2 ^ (b * n - ∑ j : Fin n, (q j : ℕ))),
               ∑ p_k : Fin (2 ^ (∑ j : Fin n, (q j : ℕ))),
               ∑ p_l : Fin (2 ^ (b * n - ∑ j : Fin n, (q j : ℕ))),
                (if intSignedBit (numM 0 (xm 0) i (fun t => (q t, (profileSplitEquiv q).symm (p_i, p_l) t))) (s 0) then (1 : ℚ) else 0) *
                (if intSignedBit (numM 1 (xm 1) i (fun t => (q t, (profileSplitEquiv q).symm (p_i, p_j) t))) (s 1) then (1 : ℚ) else 0) *
                (if intSignedBit (numM 2 (xm 2) i (fun t => (q t, (profileSplitEquiv q).symm (p_k, p_j) t))) (s 2) then (1 : ℚ) else 0) *
                (if intSignedBit (numM 3 (xm 3) i (fun t => (q t, (profileSplitEquiv q).symm (p_k, p_l) t))) (s 3) then (1 : ℚ) else 0))) =
            ∑ p_i : Fin (2 ^ (∑ j : Fin n, (q j : ℕ))),
            ∑ p_j : Fin (2 ^ (b * n - ∑ j : Fin n, (q j : ℕ))),
            ∑ p_k : Fin (2 ^ (∑ j : Fin n, (q j : ℕ))),
            ∑ p_l : Fin (2 ^ (b * n - ∑ j : Fin n, (q j : ℕ))),
              ∑ s : Bit4,
                (∏ v : Fin 4, weightBit (s v)) *
                ((if intSignedBit (numM 0 (xm 0) i (fun t => (q t, (profileSplitEquiv q).symm (p_i, p_l) t))) (s 0) then (1 : ℚ) else 0) *
                 (if intSignedBit (numM 1 (xm 1) i (fun t => (q t, (profileSplitEquiv q).symm (p_i, p_j) t))) (s 1) then (1 : ℚ) else 0) *
                 (if intSignedBit (numM 2 (xm 2) i (fun t => (q t, (profileSplitEquiv q).symm (p_k, p_j) t))) (s 2) then (1 : ℚ) else 0) *
                 (if intSignedBit (numM 3 (xm 3) i (fun t => (q t, (profileSplitEquiv q).symm (p_k, p_l) t))) (s 3) then (1 : ℚ) else 0)) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p_i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p_j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p_k _ => Finset.sum_comm
        rw [hswap_s]
        refine Finset.sum_congr rfl fun p_i _ => Finset.sum_congr rfl fun p_j _ =>
          Finset.sum_congr rfl fun p_k _ => Finset.sum_congr rfl fun p_l _ => ?_
        let z0 := numM 0 (xm 0) i (fun t => (q t, (profileSplitEquiv q).symm (p_i, p_l) t))
        let z1 := numM 1 (xm 1) i (fun t => (q t, (profileSplitEquiv q).symm (p_i, p_j) t))
        let z2 := numM 2 (xm 2) i (fun t => (q t, (profileSplitEquiv q).symm (p_k, p_j) t))
        let z3 := numM 3 (xm 3) i (fun t => (q t, (profileSplitEquiv q).symm (p_k, p_l) t))
        have hM0 : M 0 (xm 0) i (fun t => (q t, (profileSplitEquiv q).symm (p_i, p_l) t)) =
            ∑ s0, weightBit s0 * (if intSignedBit z0 s0 then 1 else 0) := by
          rw [hnum_eq, int_div_two_pow_eq_sum_signedBit z0 (hnum_lt ..)]
        have hM1 : M 1 (xm 1) i (fun t => (q t, (profileSplitEquiv q).symm (p_i, p_j) t)) =
            ∑ s1, weightBit s1 * (if intSignedBit z1 s1 then 1 else 0) := by
          rw [hnum_eq, int_div_two_pow_eq_sum_signedBit z1 (hnum_lt ..)]
        have hM2 : M 2 (xm 2) i (fun t => (q t, (profileSplitEquiv q).symm (p_k, p_j) t)) =
            ∑ s2, weightBit s2 * (if intSignedBit z2 s2 then 1 else 0) := by
          rw [hnum_eq, int_div_two_pow_eq_sum_signedBit z2 (hnum_lt ..)]
        have hM3 : M 3 (xm 3) i (fun t => (q t, (profileSplitEquiv q).symm (p_k, p_l) t)) =
            ∑ s3, weightBit s3 * (if intSignedBit z3 s3 then 1 else 0) := by
          rw [hnum_eq, int_div_two_pow_eq_sum_signedBit z3 (hnum_lt ..)]
        rw [hM0, hM1, hM2, hM3]
        -- Match `∑ s : Bit4` with the 4-fold product of sums via `Equiv` on `Fin 4 → α`
        let eBit4 : Bit4 ≃ (Bool × Fin (2 * H + 1)) × (Bool × Fin (2 * H + 1)) ×
            (Bool × Fin (2 * H + 1)) × (Bool × Fin (2 * H + 1)) :=
          { toFun := fun f => (f 0, f 1, f 2, f 3)
            invFun := fun (s0, s1, s2, s3) v =>
              match v with
              | ⟨0, _⟩ => s0
              | ⟨1, _⟩ => s1
              | ⟨2, _⟩ => s2
              | ⟨3, _⟩ => s3
            left_inv := fun f => funext fun v => by fin_cases v <;> rfl
            right_inv := fun (_, _, _, _) => rfl }
        have hbit4 := eBit4.sum_comp (fun p =>
          (weightBit p.1 * (if intSignedBit z0 p.1 then (1 : ℚ) else 0)) *
          (weightBit p.2.1 * (if intSignedBit z1 p.2.1 then (1 : ℚ) else 0)) *
          (weightBit p.2.2.1 * (if intSignedBit z2 p.2.2.1 then (1 : ℚ) else 0)) *
          (weightBit p.2.2.2 * (if intSignedBit z3 p.2.2.2 then (1 : ℚ) else 0)))
        trans (∑ p : (Bool × Fin (2 * H + 1)) × (Bool × Fin (2 * H + 1)) ×
                     (Bool × Fin (2 * H + 1)) × (Bool × Fin (2 * H + 1)),
          (weightBit p.1 * (if intSignedBit z0 p.1 then (1 : ℚ) else 0)) *
          (weightBit p.2.1 * (if intSignedBit z1 p.2.1 then (1 : ℚ) else 0)) *
          (weightBit p.2.2.1 * (if intSignedBit z2 p.2.2.1 then (1 : ℚ) else 0)) *
          (weightBit p.2.2.2 * (if intSignedBit z3 p.2.2.2 then (1 : ℚ) else 0)))
        · rw [← hbit4]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Fin.prod_univ_four]
          change _ = (weightBit (s 0) * (if intSignedBit z0 (s 0) then (1 : ℚ) else 0)) *
            (weightBit (s 1) * (if intSignedBit z1 (s 1) then (1 : ℚ) else 0)) *
            (weightBit (s 2) * (if intSignedBit z2 (s 2) then (1 : ℚ) else 0)) *
            (weightBit (s 3) * (if intSignedBit z3 (s 3) then (1 : ℚ) else 0))
          ring
        · let S := Bool × Fin (2 * H + 1)
          let f0 : S → ℚ := fun s0 => weightBit s0 * (if intSignedBit z0 s0 then 1 else 0)
          let f1 : S → ℚ := fun s1 => weightBit s1 * (if intSignedBit z1 s1 then 1 else 0)
          let f2 : S → ℚ := fun s2 => weightBit s2 * (if intSignedBit z2 s2 then 1 else 0)
          let f3 : S → ℚ := fun s3 => weightBit s3 * (if intSignedBit z3 s3 then 1 else 0)
          change (∑ p : S × S × S × S, f0 p.1 * f1 p.2.1 * f2 p.2.2.1 * f3 p.2.2.2) =
            (∑ s0 : S, f0 s0) * (∑ s1 : S, f1 s1) * (∑ s2 : S, f2 s2) * (∑ s3 : S, f3 s3)
          rw [Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type]
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      -- Cast `hq_id` from `ℚ` to `ℝ`
      have hcast := congrArg (Rat.cast (K := ℝ)) hq_id
      simpa only [uVec, coef, xm, xr, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ofInt_apply,
        Rat.cast_sum, Rat.cast_prod, Rat.cast_mul, Rat.cast_intCast] using hcast
    -- Apply `ofInt_mem_nearSpan_of_twoError` with `Q = 2 ^ (c * n)` and `ε_err = (2 ^ (c * n))⁻¹`!
    let Z : (Fin 4 → Fin (2 ^ k)) → ℤ := fun x =>
      tensorPow X2 r (fun v => (splitRemEquiv hk_eq (x v)).2) *
      G (fun v => (splitRemEquiv hk_eq (x v)).1)
    have htwo : ofInt ℚ (GaussianFoundations.Seed.crossing (2 ^ k)) ∈
        nearSpan ℚ (3 * (((2 : ℝ) ^ (c * n))⁻¹ + ((2 ^ (c * n) : ℕ) : ℝ)⁻¹)) 𝓕 := by
      refine ofInt_mem_nearSpan_of_twoError (abs_crossing_le_one (2 ^ k))
        (Nat.two_pow_pos (c * n)) (by positivity) ⟨uVec, hu_mem, Z, fun x => ?_⟩
      rw [crossing_eq_mul_rem hk_eq x, hu_eval x]
      let xm : Fin 4 → Fin n → Fin b → Fin 2 := fun v => (splitRemEquiv hk_eq (x v)).1
      let xr : Fin 4 → Fin r → Fin 2 := fun v => (splitRemEquiv hk_eq (x v)).2
      have hxr_abs : |(tensorPow X2 r xr : ℝ)| ≤ 1 := by
        unfold tensorPow X2
        by_cases h : ∀ t : Fin r, xr 0 t = xr 2 t ∧ xr 1 t = xr 3 t
        · have : (∏ t : Fin r, if xr 0 t = xr 2 t ∧ xr 1 t = xr 3 t then (1 : ℤ) else 0) = 1 :=
            Finset.prod_eq_one fun t _ => if_pos (h t)
          rw [this]; norm_num
        · push Not at h
          obtain ⟨t, ht⟩ := h
          have : (∏ t : Fin r, if xr 0 t = xr 2 t ∧ xr 1 t = xr 3 t then (1 : ℤ) else 0) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ t) (if_neg fun ⟨h1, h2⟩ => ht h1 h2)
          rw [this]; norm_num
      have happrox_r :
          |(tensorPow (tensorPow X2 b) n xm : ℝ) -
            (((∑ i : Fin m, ∑ y : Fin 4 → Fin n → Fin (b + 1) × (Fin b → Fin 2),
              (∏ v : Fin 4, M v (xm v) i (y v)) * (tensorPow (Ub b) n y : ℚ)) : ℚ) : ℝ) -
            ((2 ^ (c * n) : ℕ) : ℝ) * (G xm : ℝ)| ≤ ((2 : ℝ) ^ (c * n))⁻¹ := by
        have hq := hM_approx xm
        have hq' : (|((tensorPow (tensorPow X2 b) n xm : ℚ) -
            (∑ i : Fin m, ∑ y : Fin 4 → Fin n → Fin (b + 1) × (Fin b → Fin 2),
              (∏ v : Fin 4, M v (xm v) i (y v)) * (tensorPow (Ub b) n y : ℚ)) -
            (2 : ℚ) ^ (c * n) * (G xm : ℚ))| : ℝ) ≤ (((2 : ℚ)⁻¹ ^ (c * n) : ℚ) : ℝ) := by
          exact_mod_cast hq
        simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow, Rat.cast_inv,
          Rat.cast_intCast, Rat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat, inv_pow] using hq'
      have hfac :
          ((tensorPow (tensorPow X2 b) n xm * tensorPow X2 r xr : ℤ) : ℝ) -
            (tensorPow X2 r xr : ℝ) *
              (((∑ i : Fin m, ∑ y : Fin 4 → Fin n → Fin (b + 1) × (Fin b → Fin 2),
                (∏ v : Fin 4, M v (xm v) i (y v)) * (tensorPow (Ub b) n y : ℚ)) : ℚ) : ℝ) -
            ((2 ^ (c * n) : ℕ) : ℝ) * (Z x : ℝ) =
          (tensorPow X2 r xr : ℝ) *
            ((tensorPow (tensorPow X2 b) n xm : ℝ) -
              (((∑ i : Fin m, ∑ y : Fin 4 → Fin n → Fin (b + 1) × (Fin b → Fin 2),
                (∏ v : Fin 4, M v (xm v) i (y v)) * (tensorPow (Ub b) n y : ℚ)) : ℚ) : ℝ) -
              ((2 ^ (c * n) : ℕ) : ℝ) * (G xm : ℝ)) := by
        simp only [Z, xm, xr, Int.cast_mul]; ring
      rw [hfac, abs_mul]
      calc |(tensorPow X2 r xr : ℝ)| * _ ≤ 1 * ((2 : ℝ) ^ (c * n))⁻¹ :=
            mul_le_mul hxr_abs happrox_r (abs_nonneg _) zero_le_one
        _ = ((2 : ℝ) ^ (c * n))⁻¹ := one_mul _
    refine nearSpan_mono ?_ subset_rfl htwo
    -- Show `6 / 2^(c*n) ≤ 2^(-(C_seed * k))` using `c * n ≥ (C_seed + 4) * k`!
    have hcn_ge : (C_seed + 3) * (k : ℝ) ≤ ((c * n : ℕ) : ℝ) := by
      have hc2 : 2 * (Nat.ceil C_seed + 4) * b ≤ c := le_max_right _ _
      have hc2' : (2 * ((Nat.ceil C_seed : ℝ) + 4) * (b : ℝ)) ≤ (c : ℝ) := by exact_mod_cast hc2
      have hCceil : C_seed ≤ (Nat.ceil C_seed : ℝ) := Nat.le_ceil C_seed
      have hk_le_2bn : (k : ℝ) ≤ 2 * (b : ℝ) * (n : ℝ) := by
        have hbn_le : b ≤ b * n := by
          simpa using Nat.mul_le_mul_left b hn1
        have h2bn : 2 * b * n = b * n + b * n := by ring
        have hknat : k ≤ 2 * b * n := by omega
        have hkr : (k : ℝ) ≤ ((2 * b * n : ℕ) : ℝ) := by exact_mod_cast hknat
        simpa [Nat.cast_mul, mul_assoc] using hkr
      have hC4_pos : (0 : ℝ) ≤ (Nat.ceil C_seed : ℝ) + 4 := by positivity
      calc (C_seed + 3) * (k : ℝ)
          ≤ ((Nat.ceil C_seed : ℝ) + 4) * (k : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg k)
        _ ≤ ((Nat.ceil C_seed : ℝ) + 4) * (2 * (b : ℝ) * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hk_le_2bn hC4_pos
        _ = (2 * ((Nat.ceil C_seed : ℝ) + 4) * (b : ℝ)) * (n : ℝ) := by ring
        _ ≤ (c : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right hc2' (Nat.cast_nonneg n)
        _ = ((c * n : ℕ) : ℝ) := by push_cast; rfl
    have hpow_le : (6 : ℝ) * (2 : ℝ) ^ (C_seed * (k : ℝ)) ≤ (2 : ℝ) ^ (c * n) := by
      have h6 : (6 : ℝ) ≤ (2 : ℝ) ^ (3 : ℝ) := by norm_num
      calc (6 : ℝ) * (2 : ℝ) ^ (C_seed * (k : ℝ))
          ≤ (2 : ℝ) ^ (3 : ℝ) * (2 : ℝ) ^ (C_seed * (k : ℝ)) := by gcongr
        _ = (2 : ℝ) ^ (3 + C_seed * (k : ℝ)) := (Real.rpow_add two_pos _ _).symm
        _ ≤ (2 : ℝ) ^ (((c * n : ℕ) : ℝ)) := by
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            have hk1' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
            nlinarith
        _ = (2 : ℝ) ^ (c * n) := Real.rpow_natCast 2 (c * n)
    have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (c * n) := by positivity
    rw [Real.rpow_neg (by norm_num), Nat.cast_pow, Nat.cast_ofNat]
    have hlhs : 3 * (((2 : ℝ) ^ (c * n))⁻¹ + ((2 : ℝ) ^ (c * n))⁻¹) =
        6 / (2 : ℝ) ^ (c * n) := by ring
    rw [hlhs, inv_eq_one_div, div_le_div_iff₀ hpos2 (by positivity)]
    linarith

/-- **Part I(b) Equivalence:** `GaussianFoundations.Seed.Claim ↔ NoModOrder`. -/
theorem seedClaim_iff_noModOrder : Claim ↔ NoModOrder := by
  constructor
  · intro hClaim
    by_contra hno
    apply hClaim
    refine crossingBuilt_of_forall_modLe fun b hb => ?_
    by_contra hnot
    exact hno ⟨b, hb, hnot⟩
  · rintro ⟨b, hb, hnot⟩ hCB
    exact hnot (crossingBuilt_implies_forall_modLe hCB b hb)

/-- **Transitive Equivalence:** `AbcFoundations.NoRingIdentity ↔ NoModOrder`. -/
theorem noRingIdentity_iff_noModOrder : NoRingIdentity ↔ NoModOrder :=
  seedClaim_iff_noRingIdentity.symm.trans seedClaim_iff_noModOrder

/-! ## Section 4: Modular Flat at `b = 8`, Modular Spectral Point, and Sharpened `W_Q` Threshold -/

/-- Exact numerical inequality showing any modular flat refutes `X_2^{\otimes 8} ≤_M U_8`. -/
theorem modularFlat_refutes_at_b8 :
    2 * Real.sqrt 2 * (8 + Real.logb 2 9) < 32 := by
  have hsqrt : Real.sqrt 2 < 71 / 50 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hlog : Real.logb 2 9 < 16 / 5 := by
    rw [Real.logb]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [div_lt_iff₀ hlog2_pos]
    have hpow : Real.log ((9 : ℝ) ^ 5) < Real.log ((2 : ℝ) ^ 16) :=
      Real.log_lt_log (by positivity) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at hpow
    push_cast at hpow
    linarith
  have hpos : 0 < 8 + Real.logb 2 9 := by
    have : 0 ≤ Real.logb 2 9 := Real.logb_nonneg (by norm_num) (by norm_num)
    linarith
  nlinarith [Real.sqrt_nonneg 2]

/-- Any modular flat on the unit square refutes `X_2^{\otimes 8} ≤_M U_8`. -/
theorem modularFlat_not_modLe_at_b8 (F : ModularFlatOnSquare) :
    ¬ ModLe (tensorPow X2 8) (Ub 8) := by
  intro hle
  have hmono := F.mono (tensorPow X2 8) (Ub 8) hle
  rw [F.val_X2_pow 8] at hmono
  have hub := F.val_Ub_le 8
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlt : 2 * Real.sqrt 2 * ((8 : ℝ) + Real.logb 2 ((8 : ℝ) + 1)) * Real.log 2 <
      4 * (8 : ℝ) * Real.log 2 := by
    have hb8 := modularFlat_refutes_at_b8
    have h9 : (8 : ℝ) + 1 = 9 := by norm_num
    rw [h9]
    nlinarith
  push_cast at hmono hub
  linarith

/-- Any modular flat on the unit square implies `NoModOrder` (explicitly at `b = 8`). -/
theorem modularFlat_implies_noModOrder (F : ModularFlatOnSquare) : NoModOrder :=
  ⟨8, by omega, modularFlat_not_modLe_at_b8 F⟩

/-- Any modular flat on the unit square implies `GaussianFoundations.Seed.Claim`,
`AbcFoundations.NoRingIdentity`, and `¬ AbcFoundations.Diagonal.RatedCrossingExpansion`. -/
theorem modularFlat_implies_seedClaim (F : ModularFlatOnSquare) : Claim :=
  seedClaim_iff_noModOrder.2 (modularFlat_implies_noModOrder F)

theorem modularFlat_implies_not_ratedCrossingExpansion (F : ModularFlatOnSquare) :
    ¬ AbcFoundations.Diagonal.RatedCrossingExpansion :=
  not_ratedCrossingExpansion_of_seedClaim (modularFlat_implies_seedClaim F)

/-- Any 4-point modular spectral point separating `X_2` from `max(T_1, T_2)` implies `NoModOrder`. -/
theorem hasModSpec4_implies_noModOrder (h : HasModSpec4) : NoModOrder := by
  obtain ⟨φ, hsep⟩ := h
  let M : ℝ := max (φ.val T1) (φ.val T2)
  have hM0 : 0 ≤ M := le_trans (φ.nonneg T1) (le_max_left _ _)
  have hMlt : M < φ.val X2 := hsep
  have hxpos : 0 < φ.val X2 := lt_of_le_of_lt hM0 hMlt
  -- Find `b ≥ 1` such that `(b + 1) * M ^ b < (φ.val X2) ^ b`.
  have hex : ∃ b : ℕ, 1 ≤ b ∧ ((b : ℝ) + 1) * M ^ b < (φ.val X2) ^ b := by
    by_cases hMzero : M = 0
    · refine ⟨1, le_rfl, ?_⟩
      simp [hMzero, hxpos]
    · have hMpos : 0 < M := lt_of_le_of_ne hM0 (Ne.symm hMzero)
      have hr : 1 < φ.val X2 / M := (one_lt_div hMpos).2 hMlt
      have htend := tendsto_pow_const_div_const_pow_of_one_lt 1 hr
      have hev : ∀ᶠ b : ℕ in atTop, (b : ℝ) ^ 1 / (φ.val X2 / M) ^ b < 1 / 2 :=
        htend.eventually (Iio_mem_nhds (by norm_num))
      have hdiv_ev : ∀ᶠ b : ℕ in atTop, (1 : ℝ) / (φ.val X2 / M) ^ b < 1 / 2 := by
        have ht0 := tendsto_pow_const_div_const_pow_of_one_lt 0 hr
        simpa using ht0.eventually (Iio_mem_nhds (by norm_num))
      obtain ⟨b, hb1, h1, h0⟩ :=
        ((Filter.eventually_ge_atTop 1).and (hev.and hdiv_ev)).exists
      refine ⟨b, hb1, ?_⟩
      have hrpos : 0 < (φ.val X2 / M) ^ b := by positivity
      have hsum : ((b : ℝ) + 1) / (φ.val X2 / M) ^ b < 1 := by
        have h1' : (b : ℝ) / (φ.val X2 / M) ^ b < 1 / 2 := by simpa using h1
        linarith [show ((b : ℝ) + 1) / (φ.val X2 / M) ^ b =
          (b : ℝ) / (φ.val X2 / M) ^ b + 1 / (φ.val X2 / M) ^ b by ring]
      have hlt' : (b : ℝ) + 1 < (φ.val X2 / M) ^ b := (div_lt_one hrpos).1 hsum
      rw [div_pow] at hlt'
      have := mul_lt_mul_of_pos_right hlt' (pow_pos hMpos b)
      rwa [div_mul_cancel₀ _ (pow_pos hMpos b).ne'] at this
  obtain ⟨b, hb1, hb_lt⟩ := hex
  refine ⟨b, hb1, fun hle => ?_⟩
  have hmono := φ.mono (tensorPow X2 b) (Ub b) hle
  rw [φ.mul_pow X2 b] at hmono
  have hub : φ.val (Ub b) ≤ ((b : ℝ) + 1) * M ^ b := by
    calc φ.val (Ub b)
        ≤ ∑ p : Fin (b + 1), φ.val T1 ^ (p : ℕ) * φ.val T2 ^ (b - (p : ℕ)) := φ.ub_le b
      _ ≤ ∑ p : Fin (b + 1), M ^ (p : ℕ) * M ^ (b - (p : ℕ)) := by
            refine Finset.sum_le_sum fun p _ => mul_le_mul
              (pow_le_pow_left₀ (φ.nonneg T1) (le_max_left _ _) _)
              (pow_le_pow_left₀ (φ.nonneg T2) (le_max_right _ _) _)
              (pow_nonneg (φ.nonneg T2) _) (pow_nonneg hM0 _)
      _ = ∑ _p : Fin (b + 1), M ^ b := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.1 p.isLt)]
      _ = ((b : ℝ) + 1) * M ^ b := by simp
  linarith

/-- **Sharpened Track 1A Theorem:** Every flat satisfies `2 √2 log(2 q) < 4 log q` for all `q ≥ 6`,
improving Eto's `|Q| ≥ 11` threshold to `|Q| ≥ 6`. -/
theorem wq_flat_threshold_six :
    ∀ q : ℕ, 6 ≤ q → 2 * Real.sqrt 2 * Real.log (2 * q) < 4 * Real.log q := by
  intro q hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hq6 : (6 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hsqrt : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h5log2 : 5 * Real.log 2 < 2 * Real.log (q : ℝ) := by
    have hpow : Real.log ((2 : ℝ) ^ 5) < Real.log ((q : ℝ) ^ 2) :=
      Real.log_lt_log (by positivity) (by nlinarith)
    rw [Real.log_pow, Real.log_pow] at hpow
    push_cast at hpow
    linarith
  have hstep : (1 + Real.sqrt 2) * Real.log 2 < Real.log (q : ℝ) := by
    have h1 : (1 + Real.sqrt 2) * Real.log 2 < (5 / 2) * Real.log 2 := by nlinarith
    linarith
  have hfactor : 0 < 4 - 2 * Real.sqrt 2 := by linarith
  have hmul := mul_lt_mul_of_pos_left hstep hfactor
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hlhs : (4 - 2 * Real.sqrt 2) * ((1 + Real.sqrt 2) * Real.log 2) =
      2 * Real.sqrt 2 * Real.log 2 := by
    linear_combination -2 * Real.log 2 * hsq
  rw [hlhs] at hmul
  rw [Real.log_mul (by norm_num) hq_pos.ne']
  linarith

end Unification
