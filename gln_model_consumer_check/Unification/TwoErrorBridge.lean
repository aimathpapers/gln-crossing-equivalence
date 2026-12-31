import GaussianModel.Foundations.PlanarCrossing.ApproximateSpans

namespace GaussianFoundations.Seed

variable {ι : Type*} {ε : ℝ} {𝓕 : Finset (ι → ℤ)}

/-- Reusable two-error bridge over `gln`'s live `GaussianFoundations.Seed` definitions:
any bounded integral tensor `T` (`|T i| ≤ 1`) admitting a decomposition `T = u + M * Z + E`
with `u ∈ span ℝ 𝓕`, `Z` integral, `M > 0`, and `|E i| ≤ ε` lies in
`nearSpan ℚ (3 * (ε + M⁻¹)) 𝓕`. -/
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
