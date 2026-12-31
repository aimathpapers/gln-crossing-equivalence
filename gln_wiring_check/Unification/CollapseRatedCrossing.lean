import Unification.TwoErrorBridge
import AbcConjecture.Foundations.DiagonalArgument.RatedStatements
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod

/-!
# Direct Bridge: `GaussianFoundations.Seed.Claim → ¬ AbcFoundations.Diagonal.RatedCrossingExpansion`

In `constantterm/gln`, `GaussianFoundations.Seed.claim` (`PlanarCrossing/`, ~12.5K LOC) and
`AbcFoundations.Diagonal.noRingIdentity` (`DiagonalArgument/`, ~29.5K LOC) are proved by two
separate developments, with `DiagonalArgument` consuming both `RatedCrossingExpansion` and
`RatedCayleyRouting`.

Here we prove directly in 359 lines of pure Mathlib — without `RatedCayleyRouting` — that
`GaussianFoundations.Seed.Claim → ¬ AbcFoundations.Diagonal.RatedCrossingExpansion`.
-/

namespace Unification

open Finset GaussianFoundations.Seed AbcFoundations.Diagonal

/-! ## Sign-to-Bool 16-term splitting for signed 4-cycle tensor networks -/

/-- Extracts the positive (`b = false`) or negative (`b = true`) indicator bit of a `SignType`. -/
def signBit (b : Bool) (s : SignType) : Bool :=
  if b then decide (s = .neg) else decide (s = .pos)

/-- Sign factor `+1` for `false` and `-1` for `true`. -/
def signCoef (b : Bool) : ℤ :=
  if b then -1 else 1

lemma signType_eq_sum (s : SignType) :
    (s : ℤ) = ∑ b : Bool, signCoef b * (if signBit b s then 1 else 0) := by
  cases s <;> decide

/-- Explicit 4-cycle `SignType` tensor contraction with side bond dimensions `ab, bc, cd, da`. -/
def signSquare {N : ℕ} (ab bc cd da : ℕ)
    (A : Fin N → Fin da → Fin ab → SignType)
    (B : Fin N → Fin ab → Fin bc → SignType)
    (C : Fin N → Fin bc → Fin cd → SignType)
    (D : Fin N → Fin cd → Fin da → SignType)
    (x : Fin 4 → Fin N) : ℤ :=
  ∑ i : Fin ab, ∑ j : Fin bc, ∑ k : Fin cd, ∑ l : Fin da,
    (A (x 0) l i : ℤ) * (B (x 1) i j : ℤ) * (C (x 2) j k : ℤ) * (D (x 3) k l : ℤ)

/-- One of the 16 Boolean `IsSquare` components obtained by splitting a `signSquare`. -/
def signSquareBool {N : ℕ} (ab bc cd da : ℕ)
    (A : Fin N → Fin da → Fin ab → SignType)
    (B : Fin N → Fin ab → Fin bc → SignType)
    (C : Fin N → Fin bc → Fin cd → SignType)
    (D : Fin N → Fin cd → Fin da → SignType)
    (σ : Bool × Bool × Bool × Bool) (x : Fin 4 → Fin N) : ℤ :=
  ∑ i : Fin ab, ∑ j : Fin bc, ∑ k : Fin cd, ∑ l : Fin da,
    if signBit σ.1 (A (x 0) l i) ∧ signBit σ.2.1 (B (x 1) i j) ∧
       signBit σ.2.2.1 (C (x 2) j k) ∧ signBit σ.2.2.2 (D (x 3) k l)
    then 1 else 0

lemma signType_mul_four_eq_sum (s₀ s₁ s₂ s₃ : SignType) :
    (s₀ : ℤ) * (s₁ : ℤ) * (s₂ : ℤ) * (s₃ : ℤ) =
      ∑ σ : Bool × Bool × Bool × Bool,
        (signCoef σ.1 * signCoef σ.2.1 * signCoef σ.2.2.1 * signCoef σ.2.2.2) *
          (if signBit σ.1 s₀ ∧ signBit σ.2.1 s₁ ∧ signBit σ.2.2.1 s₂ ∧ signBit σ.2.2.2 s₃
           then 1 else 0) := by
  rw [mul_assoc, mul_assoc,
    signType_eq_sum s₀, signType_eq_sum s₁, signType_eq_sum s₂, signType_eq_sum s₃]
  simp only [Fintype.sum_prod_type]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b₀ _ => Finset.sum_congr rfl fun b₁ _ =>
    Finset.sum_congr rfl fun b₂ _ => Finset.sum_congr rfl fun b₃ _ => ?_
  by_cases h0 : signBit b₀ s₀ <;> by_cases h1 : signBit b₁ s₁ <;>
    by_cases h2 : signBit b₂ s₂ <;> by_cases h3 : signBit b₃ s₃ <;>
    (simp [h0, h1, h2, h3]; try ring)

lemma signSquare_eq_sum {N : ℕ} (ab bc cd da : ℕ)
    (A : Fin N → Fin da → Fin ab → SignType)
    (B : Fin N → Fin ab → Fin bc → SignType)
    (C : Fin N → Fin bc → Fin cd → SignType)
    (D : Fin N → Fin cd → Fin da → SignType)
    (x : Fin 4 → Fin N) :
    signSquare ab bc cd da A B C D x =
      ∑ σ : Bool × Bool × Bool × Bool,
        (signCoef σ.1 * signCoef σ.2.1 * signCoef σ.2.2.1 * signCoef σ.2.2.2) *
          signSquareBool ab bc cd da A B C D σ x := by
  simp only [signSquare, signSquareBool, Finset.mul_sum]
  simp_rw [signType_mul_four_eq_sum]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin da)))]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin cd)))]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin bc)))]
  rw [Finset.sum_comm]

lemma signSquareBool_isSquare {N : ℕ} (ab bc cd da : ℕ)
    (A : Fin N → Fin da → Fin ab → SignType)
    (B : Fin N → Fin ab → Fin bc → SignType)
    (C : Fin N → Fin bc → Fin cd → SignType)
    (D : Fin N → Fin cd → Fin da → SignType)
    (σ : Bool × Bool × Bool × Bool) :
    IsSquare ab bc cd da 1 1 (signSquareBool ab bc cd da A B C D σ) := by
  refine ⟨fun x l i _ => signBit σ.1 (A x l i),
          fun x i j _ => signBit σ.2.1 (B x i j),
          fun x j k _ => signBit σ.2.2.1 (C x j k),
          fun x k l _ => signBit σ.2.2.2 (D x k l), fun x => ?_⟩
  simp [signSquareBool]

lemma signSquareBool_isThin {n p : ℕ} (hp : p ≤ n) {δ : ℝ} (hδ : 0 < δ)
    (A : Fin (2 ^ n) → Fin (2 ^ (n - p)) → Fin (2 ^ p) → SignType)
    (B : Fin (2 ^ n) → Fin (2 ^ p) → Fin (2 ^ (n - p)) → SignType)
    (C : Fin (2 ^ n) → Fin (2 ^ (n - p)) → Fin (2 ^ p) → SignType)
    (D : Fin (2 ^ n) → Fin (2 ^ p) → Fin (2 ^ (n - p)) → SignType)
    (σ : Bool × Bool × Bool × Bool) :
    IsThin δ n (signSquareBool (2 ^ p) (2 ^ (n - p)) (2 ^ p) (2 ^ (n - p)) A B C D σ) := by
  by_cases hn : n = 0
  · subst hn
    have hp0 : p = 0 := Nat.le_zero.1 hp
    subst hp0
    refine ⟨0, 1, 1, 1, 1, 1, 1, le_rfl, zero_le_one, ?_, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num⟩
    simpa using signSquareBool_isSquare 1 1 1 1 A B C D σ
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
    let θ : ℝ := (p : ℝ) / (n : ℝ)
    have hθ0 : 0 ≤ θ := by positivity
    have hθ1 : θ ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hp) hn_pos.le
    have hθn : θ * (n : ℝ) = (p : ℝ) := div_mul_cancel₀ _ hn_pos.ne'
    have h1 : ((2 ^ p : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((θ + δ) * (n : ℝ)) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      rw [add_mul, hθn]
      linarith [mul_nonneg hδ.le hn_pos.le]
    have h2 : ((2 ^ (n - p) : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((1 - θ + δ) * (n : ℝ)) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      rw [Nat.cast_sub hp, add_mul, sub_mul, one_mul, hθn]
      linarith [mul_nonneg hδ.le hn_pos.le]
    have h3 : ((1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (δ * (n : ℝ)) := by
      rw [Nat.cast_one]
      exact Real.one_le_rpow (by norm_num) (mul_nonneg hδ.le hn_pos.le)
    exact ⟨θ, 2 ^ p, 2 ^ (n - p), 2 ^ p, 2 ^ (n - p), 1, 1, hθ0, hθ1,
      signSquareBool_isSquare _ _ _ _ A B C D σ, h1, h1, h2, h2, h3, h3⟩

lemma ofInt_signSquare_mem_span {N : ℕ} (ab bc cd da : ℕ)
    (A : Fin N → Fin da → Fin ab → SignType)
    (B : Fin N → Fin ab → Fin bc → SignType)
    (C : Fin N → Fin bc → Fin cd → SignType)
    (D : Fin N → Fin cd → Fin da → SignType)
    {𝓕 : Finset ((Fin 4 → Fin N) → ℤ)}
    (h𝓕 : ∀ σ, signSquareBool ab bc cd da A B C D σ ∈ 𝓕) :
    ofInt ℝ (signSquare ab bc cd da A B C D) ∈
      Submodule.span ℝ (ofInt ℝ '' (𝓕 : Set ((Fin 4 → Fin N) → ℤ))) := by
  have heq : ofInt ℝ (signSquare ab bc cd da A B C D) =
      ∑ σ : Bool × Bool × Bool × Bool,
        ((signCoef σ.1 * signCoef σ.2.1 * signCoef σ.2.2.1 * signCoef σ.2.2.2 : ℤ) : ℝ) •
          ofInt ℝ (signSquareBool ab bc cd da A B C D σ) := by
    ext x
    simp only [ofInt_apply, signSquare_eq_sum, Int.cast_sum, Int.cast_mul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
  rw [heq]
  exact Submodule.sum_mem _ fun σ _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h𝓕 σ, rfl⟩)

/-- Packing wire assignments `(i, k, l, j)` for `side` on `Fin 4`. -/
def mkSideWire {n p : ℕ}
    (i : Fin (2 ^ p)) (k : Fin (2 ^ p))
    (l : Fin (2 ^ (n - p))) (j : Fin (2 ^ (n - p))) :
    (q : Fin 4) → Fin (2 ^ (![p, p, n - p, n - p] q))
  | ⟨0, _⟩ => i
  | ⟨1, _⟩ => k
  | ⟨2, _⟩ => l
  | ⟨3, _⟩ => j

/-- Equivalence between 4-tuples `(i, j, k, l)` and dependent wire assignments on `side`. -/
def sideWireEquiv (n p : ℕ) :
    (Fin (2 ^ p) × Fin (2 ^ (n - p)) × Fin (2 ^ p) × Fin (2 ^ (n - p))) ≃
      ((q : Fin 4) → Fin (2 ^ (![p, p, n - p, n - p] q))) where
  toFun t := mkSideWire t.1 t.2.2.1 t.2.2.2 t.2.1
  invFun y := (y 0, y 3, y 1, y 2)
  left_inv := fun ⟨_, _, _, _⟩ => rfl
  right_inv y := by
    funext q
    fin_cases q <;> rfl

/-- Any `IsSignTensorNetworkContractionWire` on `side ![p, p, n - p, n - p]` is a `signSquare`. -/
lemma exists_signSquare_of_sideWire {n p : ℕ} {t : (Fin 4 → Fin (2 ^ n)) → ℤ}
    (ht : IsSignTensorNetworkContractionWire (Leg := fun _ => Fin (2 ^ n)) side ![p, p, n - p, n - p] t) :
    ∃ (A : Fin (2 ^ n) → Fin (2 ^ (n - p)) → Fin (2 ^ p) → SignType)
      (B : Fin (2 ^ n) → Fin (2 ^ p) → Fin (2 ^ (n - p)) → SignType)
      (C : Fin (2 ^ n) → Fin (2 ^ (n - p)) → Fin (2 ^ p) → SignType)
      (D : Fin (2 ^ n) → Fin (2 ^ p) → Fin (2 ^ (n - p)) → SignType),
      t = signSquare (2 ^ p) (2 ^ (n - p)) (2 ^ p) (2 ^ (n - p)) A B C D := by
  obtain ⟨A, hloc, hval⟩ := ht
  let z0 : Fin (2 ^ p) := ⟨0, Nat.two_pow_pos p⟩
  let z1 : Fin (2 ^ (n - p)) := ⟨0, Nat.two_pow_pos (n - p)⟩
  refine ⟨fun x l i => A 0 x (mkSideWire i z0 l z1),
          fun x i j => A 1 x (mkSideWire i z0 z1 j),
          fun x j k => A 2 x (mkSideWire z0 k z1 j),
          fun x k l => A 3 x (mkSideWire z0 k l z1), ?_⟩
  ext x
  rw [hval x, ← (sideWireEquiv n p).sum_comp]
  simp only [Fintype.sum_prod_type, signSquare, sideWireEquiv, Equiv.coe_fn_mk]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [Fin.prod_univ_four]
  have h0 : A 0 (x 0) (mkSideWire i k l j) = A 0 (x 0) (mkSideWire i z0 l z1) := by
    apply hloc 0 (x 0); intro q ⟨b, hb⟩
    fin_cases q <;> cases b <;> simp [side, mkSideWire] at hb ⊢
  have h1 : A 1 (x 1) (mkSideWire i k l j) = A 1 (x 1) (mkSideWire i z0 z1 j) := by
    apply hloc 1 (x 1); intro q ⟨b, hb⟩
    fin_cases q <;> cases b <;> simp [side, mkSideWire] at hb ⊢
  have h2 : A 2 (x 2) (mkSideWire i k l j) = A 2 (x 2) (mkSideWire z0 k z1 j) := by
    apply hloc 2 (x 2); intro q ⟨b, hb⟩
    fin_cases q <;> cases b <;> simp [side, mkSideWire] at hb ⊢
  have h3 : A 3 (x 3) (mkSideWire i k l j) = A 3 (x 3) (mkSideWire z0 k l z1) := by
    apply hloc 3 (x 3); intro q ⟨b, hb⟩
    fin_cases q <;> cases b <;> simp [side, mkSideWire] at hb ⊢
  rw [h0, h1, h2, h3]

lemma abs_crossing_le_one (N : ℕ) (x : Fin 4 → Fin N) :
    |(GaussianFoundations.Seed.crossing N x : ℝ)| ≤ 1 := by
  unfold GaussianFoundations.Seed.crossing
  split_ifs <;> norm_num

/-! ## Direct Collapse Theorem -/

/-- `RatedCrossingExpansion` directly implies `GaussianFoundations.Seed.CrossingBuilt`
(without `RatedCayleyRouting`). -/
theorem crossingBuilt_of_ratedCrossingExpansion (hRCE : RatedCrossingExpansion) :
    CrossingBuilt := by
  intro δ hδ C_seed
  let ρ : ℕ := Nat.ceil (2 / δ) + 1
  have hρ_pos : 0 < ρ := Nat.succ_pos _
  obtain ⟨n₀, β, hNF⟩ := hRCE ρ hρ_pos
  let C₁ : ℕ := max 1 (Nat.ceil C_seed + 3)
  have hC₁_ge1 : 1 ≤ C₁ := le_max_left _ _
  have hC₁_bound : C_seed + 3 ≤ (C₁ : ℝ) := by
    have h1 : (Nat.ceil C_seed + 3 : ℕ) ≤ C₁ := le_max_right _ _
    have h2 : C_seed ≤ (Nat.ceil C_seed : ℝ) := Nat.le_ceil C_seed
    have h3 : ((Nat.ceil C_seed + 3 : ℕ) : ℝ) ≤ (C₁ : ℝ) := by exact_mod_cast h1
    push_cast at h3
    linarith
  let N₀ : ℕ := max (n₀ * (C₁ + C₁) ^ 3) (max (Nat.ceil (8 / δ) + 1) 1)
  rw [Filter.eventually_atTop]
  refine ⟨N₀, fun n hn => ?_⟩
  have hn_rce : n₀ * (C₁ + C₁) ^ 3 ≤ n := (le_max_left _ _).trans hn
  have hn_delta : Nat.ceil (8 / δ) + 1 ≤ n :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn_pos : 1 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hn_rpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  obtain ⟨t, h, E, Z, hgood, happrox⟩ := hNF C₁ C₁ n hC₁_ge1 hC₁_ge1 hn_rce
  -- Split each signed 4-cycle tensor `t j` into 16 Boolean `IsThin δ n` tensors.
  have hsplit : ∀ j : Fin (2 ^ (n / ρ)),
      ∃ (S : Finset ((Fin 4 → Fin (2 ^ n)) → ℤ)),
        S.card ≤ 16 ∧ (∀ F ∈ S, IsThin δ n F) ∧
        ofInt ℝ (t j) ∈ Submodule.span ℝ (ofInt ℝ '' (S : Set ((Fin 4 → Fin (2 ^ n)) → ℤ))) := by
    intro j
    obtain ⟨p, hp, hwire⟩ := (hgood j).1
    obtain ⟨A, B, C, D, ht⟩ := exists_signSquare_of_sideWire hwire
    let S : Finset ((Fin 4 → Fin (2 ^ n)) → ℤ) :=
      Finset.univ.image (signSquareBool (2 ^ p) (2 ^ (n - p)) (2 ^ p) (2 ^ (n - p)) A B C D)
    refine ⟨S, ?_, ?_, ?_⟩
    · calc S.card ≤ Finset.univ.card := Finset.card_image_le
        _ = 16 := by decide
    · intro F hF
      obtain ⟨σ, -, rfl⟩ := Finset.mem_image.1 hF
      exact signSquareBool_isThin hp hδ A B C D σ
    · rw [ht]
      exact ofInt_signSquare_mem_span _ _ _ _ A B C D fun σ =>
        Finset.mem_image_of_mem _ (Finset.mem_univ σ)
  choose S hScard hSthin hSmem using hsplit
  let 𝓕 : Finset ((Fin 4 → Fin (2 ^ n)) → ℤ) := Finset.univ.biUnion S
  refine ⟨𝓕, ?_, ?_, ?_⟩
  · -- Cardinality bound: `|𝓕| ≤ 16 * 2 ^ (n / ρ) ≤ 2 ^ (δ * n)`
    have hcard_nat : 𝓕.card ≤ 2 ^ (n / ρ + 4) := by
      calc 𝓕.card ≤ ∑ j : Fin (2 ^ (n / ρ)), (S j).card := Finset.card_biUnion_le
        _ ≤ ∑ _j : Fin (2 ^ (n / ρ)), 16 := Finset.sum_le_sum fun j _ => hScard j
        _ = 2 ^ (n / ρ) * 16 := by simp
        _ = 2 ^ (n / ρ + 4) := by rw [pow_add]; norm_num
    have hcard_real : (𝓕.card : ℝ) ≤ (2 : ℝ) ^ ((n / ρ + 4 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hcard_nat
    refine hcard_real.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    have hρ_gt : 2 / δ < (ρ : ℝ) := by
      have := Nat.le_ceil (2 / δ)
      dsimp only [ρ]; push_cast; linarith
    have hdiv1 : ((n / ρ : ℕ) : ℝ) ≤ (δ / 2) * (n : ℝ) := by
      have hmul : (n / ρ : ℕ) * ρ ≤ n := Nat.div_mul_le_self n ρ
      have hmul' : ((n / ρ : ℕ) : ℝ) * (ρ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmul
      have h1 : ((n / ρ : ℕ) : ℝ) ≤ (n : ℝ) / (ρ : ℝ) :=
        (le_div_iff₀ (by positivity)).2 hmul'
      have h2 : (n : ℝ) / (ρ : ℝ) ≤ (n : ℝ) / (2 / δ) :=
        div_le_div_of_nonneg_left hn_rpos.le (by positivity) hρ_gt.le
      have h3 : (n : ℝ) / (2 / δ) = (δ / 2) * (n : ℝ) := by field_simp
      linarith
    have hdiv2 : (4 : ℝ) ≤ (δ / 2) * (n : ℝ) := by
      have h8 : 8 / δ ≤ (n : ℝ) := by
        have h1 : 8 / δ ≤ (Nat.ceil (8 / δ) : ℝ) := Nat.le_ceil (8 / δ)
        have h2 : ((Nat.ceil (8 / δ) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_delta
        push_cast at h2; linarith
      have : 8 ≤ (n : ℝ) * δ := (div_le_iff₀ hδ).1 h8
      linarith
    push_cast
    linarith
  · -- Thinness of every element in `𝓕`
    intro F hF
    obtain ⟨j, -, hFj⟩ := Finset.mem_biUnion.1 hF
    exact hSthin j F hFj
  · -- Membership in `nearSpan ℚ (2 ^ (-(C_seed * n))) 𝓕` via `ofInt_mem_nearSpan_of_twoError`
    have hu_mem : (∑ j : Fin (2 ^ (n / ρ)), ((2 : ℝ) ^ (h j)) • ofInt ℝ (t j)) ∈
        Submodule.span ℝ (ofInt ℝ '' (𝓕 : Set ((Fin 4 → Fin (2 ^ n)) → ℤ))) := by
      refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
      refine Submodule.span_mono (Set.image_mono ?_) (hSmem j)
      intro F hF
      exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, hF⟩
    have htwo : ofInt ℚ (GaussianFoundations.Seed.crossing (2 ^ n)) ∈
        nearSpan ℚ (3 * (((2 : ℝ) ^ (C₁ * n))⁻¹ + ((2 ^ (C₁ * n) : ℕ) : ℝ)⁻¹)) 𝓕 := by
      refine ofInt_mem_nearSpan_of_twoError (abs_crossing_le_one (2 ^ n))
        (Nat.two_pow_pos (C₁ * n)) (by positivity) ⟨_, hu_mem, Z, fun x => ?_⟩
      obtain ⟨heq_q, herr_q, -⟩ := happrox x
      have heq_r : ((GaussianFoundations.Seed.crossing (2 ^ n) x : ℤ) : ℝ) =
          (∑ j : Fin (2 ^ (n / ρ)), (2 : ℝ) ^ (h j) * (t j x : ℝ)) +
            (E x : ℝ) / (2 : ℝ) ^ ((C₁ + β) * n) + ((2 ^ (C₁ * n) : ℕ) : ℝ) * (Z x : ℝ) := by
        have hcast := congrArg (Rat.cast (K := ℝ)) heq_q
        have hcr : AbcFoundations.crossing n x = GaussianFoundations.Seed.crossing (2 ^ n) x := rfl
        rw [hcr] at hcast
        simpa [Rat.cast_sum, Rat.cast_zpow] using hcast
      have hsub : ((GaussianFoundations.Seed.crossing (2 ^ n) x : ℤ) : ℝ) -
          (∑ j : Fin (2 ^ (n / ρ)), ((2 : ℝ) ^ (h j)) • ofInt ℝ (t j)) x -
          ((2 ^ (C₁ * n) : ℕ) : ℝ) * (Z x : ℝ) =
          (E x : ℝ) / (2 : ℝ) ^ ((C₁ + β) * n) := by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ofInt_apply]
        linarith
      rw [hsub]
      have herr_r : |(E x : ℝ) / (2 : ℝ) ^ ((C₁ + β) * n)| ≤ 1 / (2 : ℝ) ^ (C₁ * n) := by
        have hcast : (|(E x : ℚ) / (2 : ℚ) ^ ((C₁ + β) * n)| : ℝ) ≤
            ((1 / (2 : ℚ) ^ (C₁ * n) : ℚ) : ℝ) := by exact_mod_cast herr_q
        simpa [Rat.cast_abs] using hcast
      simpa [one_div] using herr_r
    refine nearSpan_mono ?_ subset_rfl htwo
    have hpow_le : (6 : ℝ) * (2 : ℝ) ^ (C_seed * (n : ℝ)) ≤ (2 : ℝ) ^ (C₁ * n) := by
      have h6 : (6 : ℝ) ≤ (2 : ℝ) ^ (3 : ℝ) := by norm_num
      calc (6 : ℝ) * (2 : ℝ) ^ (C_seed * (n : ℝ))
          ≤ (2 : ℝ) ^ (3 : ℝ) * (2 : ℝ) ^ (C_seed * (n : ℝ)) := by gcongr
        _ = (2 : ℝ) ^ (3 + C_seed * (n : ℝ)) := (Real.rpow_add two_pos _ _).symm
        _ ≤ (2 : ℝ) ^ (((C₁ * n : ℕ) : ℝ)) := by
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            push_cast
            have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
            nlinarith
        _ = (2 : ℝ) ^ (C₁ * n) := Real.rpow_natCast 2 (C₁ * n)
    have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (C₁ * n) := by positivity
    rw [Real.rpow_neg (by norm_num), Nat.cast_pow, Nat.cast_ofNat]
    have hlhs : 3 * (((2 : ℝ) ^ (C₁ * n))⁻¹ + ((2 : ℝ) ^ (C₁ * n))⁻¹) =
        6 / (2 : ℝ) ^ (C₁ * n) := by ring
    rw [hlhs, inv_eq_one_div, div_le_div_iff₀ hpos2 (by positivity)]
    linarith

/-- Direct bridge: `GaussianFoundations.Seed.Claim` implies
`¬ AbcFoundations.Diagonal.RatedCrossingExpansion` without using `RatedCayleyRouting`. -/
theorem not_ratedCrossingExpansion_of_seedClaim (h : Claim) :
    ¬ RatedCrossingExpansion :=
  fun hRCE => h (crossingBuilt_of_ratedCrossingExpansion hRCE)

end Unification
