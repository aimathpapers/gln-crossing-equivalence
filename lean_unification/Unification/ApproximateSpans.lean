import Unification.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative Equivalence Between `nearSpan` and `Rounds`

Self-contained Mathlib-only proofs of `rounds_of_mem` and `ofInt_mem_of_rounds`
(matching `GaussianModel/Foundations/PlanarCrossing/ApproximateSpans.lean`), plus
the reusable two-error bridge `ofInt_mem_nearSpan_of_twoError`.
-/

namespace GaussianFoundations.Seed

open Finset

variable {ι κ : Type*} {ε ε' : ℝ} {𝓕 𝓕' : Finset (ι → ℤ)} {v w : ι → ℝ}
variable {K L : Type*} [Field K] [Field L]

lemma Near.of_small (h : ∀ i, |v i| ≤ ε) : Near ε 𝓕 v :=
  ⟨0, zero_mem _, by simpa using h⟩

lemma Near.of_mem (hε : 0 ≤ ε) {F : ι → ℤ} (h : F ∈ 𝓕) : Near ε 𝓕 (ofInt ℝ F) :=
  ⟨_, Submodule.subset_span ⟨F, h, rfl⟩, fun _ => by simpa using hε⟩

lemma Near.mono (h : Near ε 𝓕 v) (hε : ε ≤ ε') (h𝓕 : 𝓕 ⊆ 𝓕') : Near ε' 𝓕' v := by
  obtain ⟨u, hu, h⟩ := h
  exact ⟨u, Submodule.span_mono (Set.image_mono h𝓕) hu, fun i => (h i).trans hε⟩

lemma Near.add (h : Near ε 𝓕 v) (h' : Near ε' 𝓕 w) : Near (ε + ε') 𝓕 (v + w) := by
  obtain ⟨u, hu, h⟩ := h
  obtain ⟨u', hu', h'⟩ := h'
  refine ⟨u + u', add_mem hu hu', fun i => ?_⟩
  simp only [Pi.add_apply, add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add (h i) (h' i))

lemma Near.smul (h : Near ε 𝓕 v) (c : ℝ) : Near (|c| * ε) 𝓕 (c • v) := by
  obtain ⟨u, hu, h⟩ := h
  refine ⟨c • u, Submodule.smul_mem _ _ hu, fun i => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul]
  gcongr; exact h i

lemma near_iff : Near ε 𝓕 v ↔ ∃ c : (ι → ℤ) → ℝ, ∀ i, |v i - ∑ F ∈ 𝓕, c F * F i| ≤ ε := by
  simp only [Near, Submodule.mem_span_image_finset_iff_exists_fun']
  constructor
  · rintro ⟨_, ⟨c, rfl⟩, h⟩; exact ⟨c, by simpa using h⟩
  · rintro ⟨c, h⟩; exact ⟨_, ⟨c, rfl⟩, by simpa using h⟩

lemma Near.mem {Z : ι → ℤ} (h : Near ε 𝓕 (ofInt ℝ Z)) : ofInt K Z ∈ nearSpan K ε 𝓕 :=
  Submodule.subset_span ⟨Z, h, rfl⟩

lemma mem_nearSpan (hε : 0 ≤ ε) {F : ι → ℤ} (h : F ∈ 𝓕) : ofInt K F ∈ nearSpan K ε 𝓕 :=
  (Near.of_mem hε h).mem

lemma span_le_nearSpan (hε : 0 ≤ ε) :
    Submodule.span K (ofInt K '' (𝓕 : Set (ι → ℤ))) ≤ nearSpan K ε 𝓕 :=
  Submodule.span_mono (Set.image_mono fun _ => Near.of_mem hε)

lemma nearSpan_mono (hε : ε ≤ ε') (h𝓕 : 𝓕 ⊆ 𝓕') : nearSpan K ε 𝓕 ≤ nearSpan K ε' 𝓕' :=
  Submodule.span_mono (Set.image_mono fun _ h => Near.mono h hε h𝓕)

lemma nearSpan_comp (φ : K →+ L) {T : ι → K} (h : T ∈ nearSpan K ε 𝓕) :
    (fun i => φ (T i)) ∈ nearSpan L ε 𝓕 := by
  induction h using Submodule.span_induction generalizing φ with
  | mem _ h =>
    obtain ⟨Z, hZ, rfl⟩ := h
    convert Submodule.smul_mem _ (φ 1) (Near.mem (K := L) hZ) using 2 with i
    simpa [mul_comm] using φ.map_zsmul (Z i) 1
  | zero => simp only [Pi.zero_apply, map_zero]; exact zero_mem _
  | add x y _ _ hx hy => simp only [Pi.add_apply, map_add]; exact add_mem (hx φ) (hy φ)
  | smul a x _ hx => exact hx (φ.comp (AddMonoidHom.mulLeft a))

lemma ratCast_mem_nearSpan [CharZero K] {T : ι → ℚ} :
    (fun i => (T i : K)) ∈ nearSpan K ε 𝓕 ↔ T ∈ nearSpan ℚ ε 𝓕 := by
  refine ⟨fun h => ?_, nearSpan_comp (Rat.castHom K).toAddMonoidHom⟩
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero (α := K))
  convert nearSpan_comp φ.toAddMonoidHom h with i
  have := φ.map_smul (T i) 1
  simpa [hφ, Rat.smul_def] using this.symm

lemma ofInt_mem_nearSpan [CharZero K] {T : ι → ℤ} :
    ofInt K T ∈ nearSpan K ε 𝓕 ↔ ofInt ℚ T ∈ nearSpan ℚ ε 𝓕 := by
  rw [← ratCast_mem_nearSpan (K := K)]
  simp only [ofInt_apply, Rat.cast_intCast]
  rfl

lemma Rounds.mono (h : Rounds ε 𝓕 v) (hε : ε ≤ ε') (h𝓕 : 𝓕 ⊆ 𝓕') : Rounds ε' 𝓕' v :=
  fun μ => (h μ).imp fun _ h => h.mono hε h𝓕

lemma Rounds.smul (h : Rounds ε 𝓕 v) (c : ℝ) : Rounds ε 𝓕 (c • v) :=
  fun μ => by rw [smul_smul]; exact h _

lemma Rounds.add (h : Rounds ε 𝓕 v) (h' : Rounds ε' 𝓕 w) : Rounds (ε + ε') 𝓕 (v + w) := fun μ => by
  obtain ⟨Z, h⟩ := h μ
  obtain ⟨Z', h'⟩ := h' μ
  refine ⟨Z + Z', ?_⟩
  convert h.add h' using 1
  ext i; simp; ring

lemma Rounds.sum {s : Finset κ} {f : κ → ι → ℝ} (h : ∀ k ∈ s, Rounds ε 𝓕 (f k)) :
    Rounds (s.card * ε) 𝓕 (∑ k ∈ s, f k) := by
  induction s using Finset.cons_induction with
  | empty => exact fun μ => ⟨0, .of_small (by simp)⟩
  | cons a s ha ih =>
    rw [forall_mem_cons] at h
    rw [sum_cons, card_cons]
    exact (h.1.add (ih h.2)).mono (by push_cast; linarith) subset_rfl

lemma Near.rounds {Z : ι → ℤ} (hε : 0 ≤ ε) (h : Near ε 𝓕 (ofInt ℝ Z)) :
    Rounds ε 𝓕 (ofInt ℝ Z) := fun μ => by
  refine ⟨⌊μ⌋ • Z, ?_⟩
  convert (h.smul (Int.fract μ)).mono (mul_le_of_le_one_left hε ?_) subset_rfl using 1
  · ext i; simp [-Int.self_sub_floor, Int.fract]; ring
  · rw [Int.abs_fract]; exact (Int.fract_lt_one μ).le

/-- Membership in `nearSpan ℝ ε 𝓕` implies `Rounds (|ι| * ε) 𝓕`. -/
theorem rounds_of_mem [Fintype ι] (hε : 0 ≤ ε) (h : v ∈ nearSpan ℝ ε 𝓕) :
    Rounds (Fintype.card ι * ε) 𝓕 v := by
  obtain ⟨b, hb, hs, hl⟩ := exists_linearIndependent ℝ (ofInt ℝ '' {Z | Near ε 𝓕 (ofInt ℝ Z)})
  lift b to Finset (ι → ℝ) using hl.setFinite
  rw [nearSpan, ← hs, Submodule.mem_span_finset] at h
  obtain ⟨c, -, rfl⟩ := h
  refine (Rounds.sum (ε := ε) fun u hu => ?_).mono ?_ subset_rfl
  · obtain ⟨Z, hZ, rfl⟩ := hb hu; exact (Near.rounds hε hZ).smul _
  · gcongr; simpa using LinearIndependent.finset_card_le_finrank hl

/-- Conversely, `Rounds ε 𝓕 (ofInt ℝ T)` implies membership in `nearSpan K (3 * ε) 𝓕`
via dyadic telescoping. -/
theorem ofInt_mem_of_rounds [Finite ι] (hε : 0 < ε) {T : ι → ℤ} (h : Rounds ε 𝓕 (ofInt ℝ T)) :
    ofInt K T ∈ nearSpan K (3 * ε) 𝓕 := by
  have key (j : ℕ) : ∀ Z : ι → ℤ, Near ε 𝓕 ((2⁻¹ : ℝ) ^ j • ofInt ℝ T - ofInt ℝ Z) →
      ofInt K T - (2 : K) ^ j • ofInt K Z ∈ nearSpan K (3 * ε) 𝓕 := by
    induction j with
    | zero =>
      intro Z hZ
      have : Near ε 𝓕 (ofInt ℝ (T - Z)) := by convert hZ using 1; ext; simp
      convert (this.mono (ε' := 3 * ε) (by linarith) subset_rfl).mem (K := K) using 1
      ext; simp
    | succ j ih =>
      intro Z' hZ'
      obtain ⟨Z, hZ⟩ := h (2⁻¹ ^ j)
      have : Near (3 * ε) 𝓕 (ofInt ℝ (Z - 2 • Z')) := by
        convert (hZ'.smul 2).add (hZ.smul (-1)) using 1
        · norm_num; ring
        · ext; simp [-inv_pow]; ring
      convert add_mem (ih Z hZ) (Submodule.smul_mem _ (2 ^ j : K) this.mem) using 1
      ext; simp; ring
  obtain ⟨M, hM⟩ := Finite.exists_le fun i => |(T i : ℝ)|
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (M / ε) one_lt_two
  convert key j 0 (.of_small fun i => ?_) using 1
  · ext; simp
  · rw [div_lt_iff₀ hε] at hj
    simpa [inv_mul_le_iff₀] using (hM i).trans hj.le

/-- Reusable two-error bridge: any bounded integral tensor `T` (`|T i| ≤ 1`) admitting a
single decomposition `T = u + M * Z + E` with `u ∈ span ℝ 𝓕`, `Z` integral, `M > 0`, and
`|E i| ≤ ε` satisfies `Rounds (ε + M⁻¹) 𝓕 T`, hence lies in `nearSpan ℚ (3 * (ε + M⁻¹)) 𝓕`. -/
theorem ofInt_mem_nearSpan_of_twoError [Finite ι] {T : ι → ℤ}
    (hT : ∀ i, |(T i : ℝ)| ≤ 1) {M : ℕ} (hM : 0 < M) (hε : 0 ≤ ε)
    (h : ∃ u ∈ Submodule.span ℝ (ofInt ℝ '' (𝓕 : Set (ι → ℤ))), ∃ Z : ι → ℤ,
      ∀ i, |(T i : ℝ) - u i - (M : ℝ) * (Z i : ℝ)| ≤ ε) :
    ofInt ℚ T ∈ nearSpan ℚ (3 * (ε + (M : ℝ)⁻¹)) 𝓕 := by
  obtain ⟨u, hu, Z, hbound⟩ := h
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hpos : 0 < ε + (M : ℝ)⁻¹ := by positivity
  refine ofInt_mem_of_rounds (K := ℚ) hpos fun μ => ?_
  let q : ℤ := ⌊μ⌋
  let r : ℝ := Int.fract μ
  let m : ℤ := ⌊(M : ℝ) * r⌋
  let α : ℝ := (m : ℝ) / (M : ℝ)
  let η : ℝ := r - α
  have hr0 : 0 ≤ r := Int.fract_nonneg μ
  have hr1 : r < 1 := Int.fract_lt_one μ
  have hm0 : (0 : ℝ) ≤ m := by
    exact_mod_cast Int.floor_nonneg.2 (mul_nonneg hMpos.le hr0)
  have hm_le : (m : ℝ) ≤ (M : ℝ) * r := Int.floor_le _
  have hα0 : 0 ≤ α := div_nonneg hm0 hMpos.le
  have hα1 : α ≤ 1 := by
    rw [div_le_one hMpos]
    exact hm_le.trans (by nlinarith)
  have hη0 : 0 ≤ η := by
    show 0 ≤ r - (m : ℝ) / (M : ℝ)
    rw [sub_nonneg, div_le_iff₀ hMpos]
    linarith
  have hη1 : η ≤ (M : ℝ)⁻¹ := by
    show r - (m : ℝ) / (M : ℝ) ≤ (M : ℝ)⁻¹
    have hlt : (M : ℝ) * r < (m : ℝ) + 1 := Int.lt_floor_add_one _
    rw [sub_le_iff_le_add]
    have hdiv : r < ((m : ℝ) + 1) / (M : ℝ) := (lt_div_iff₀ hMpos).2 (by linarith)
    linarith [show ((m : ℝ) + 1) / (M : ℝ) = (m : ℝ) / (M : ℝ) + (M : ℝ)⁻¹ by field_simp]
  refine ⟨fun i => q * T i + m * Z i, α • u, Submodule.smul_mem _ α hu, fun i => ?_⟩
  have hμ : μ = (q : ℝ) + α + η := by
    have : μ = (q : ℝ) + r := (Int.floor_add_fract μ).symm
    linarith
  have heq : (μ • ofInt ℝ T - ofInt ℝ (fun i => q * T i + m * Z i)) i - (α • u) i =
      α * ((T i : ℝ) - u i - (M : ℝ) * (Z i : ℝ)) + η * (T i : ℝ) := by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ofInt_apply, Int.cast_add, Int.cast_mul]
    have hαM : α * (M : ℝ) = (m : ℝ) := div_mul_cancel₀ _ hMpos.ne'
    rw [hμ]
    linear_combination (Z i : ℝ) * hαM
  rw [heq]
  have h1 : |α * ((T i : ℝ) - u i - (M : ℝ) * (Z i : ℝ))| ≤ ε := by
    rw [abs_mul, abs_of_nonneg hα0]
    exact (mul_le_mul_of_nonneg_left (hbound i) hα0).trans (mul_le_of_le_one_left hε hα1)
  have h2 : |η * (T i : ℝ)| ≤ (M : ℝ)⁻¹ := by
    rw [abs_mul, abs_of_nonneg hη0]
    exact (mul_le_mul_of_nonneg_left (hT i) hη0).trans (by linarith)
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

end GaussianFoundations.Seed
