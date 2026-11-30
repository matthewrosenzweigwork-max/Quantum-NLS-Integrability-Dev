import NlsGge.InfiniteVolume.Fields.GaussianLocalizationMean
import NlsGge.InfiniteVolume.Fields.FourierLocalization

/-!
The actual same-sample localized Gaussian tuple in ST-07. The multiplication
operators act on one physical Gaussian Hilbert vector, retaining all correlations
between overlapping patches. This file does not assert a uniform trace bound.
-/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
noncomputable section

namespace NlsGge.Thermodynamic.GaussianLocalization
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.Analysis
  NlsGge.Signed.Periodic NlsGge.Probability

/-- A fixed finite tuple of localized fields has a centered Gaussian Hilbert
realization on the original physical sample space, with finite second moment. -/
theorem exists_localized_gaussian_tuple
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : NlsGge.Signed.IsConvexReference p b sc)
    (σ : ℝ) (hσ : 0 < σ) (hσp : σ < p / 2)
    (k : ℕ) (χ : Fin k → ℝ → ℝ) (T : Fin k → ℝ)
    (hχ : ∀ i, IsGevrey σ (χ i) ∧ HasCompactSupport (χ i))
    (hT : ∀ i, 0 < T i)
    (s : ℝ) (hs : (1 : ℝ) / 2 < s) (L : ℝ) (hL : 0 < L) (h : Fin k → ℝ) :
    let S := NlsGge.Signed.evenSeries sc
    letI : Fact (∀ r, 0 < S r) :=
      ⟨NlsGge.Signed.IsConvexReference.evenSeries_pos (lt_trans (by norm_num) hp) hsc⟩
    let γ := physicalGaussianLaw p b hp hb sc hsc L hL
    ∃ F : SmoothPeriodic L → ((i : Fin k) → GaussianHilbert S (T i) s),
      Measurable F ∧ IsGaussian (γ.map F) ∧
      (∀ Λ : ((i : Fin k) → GaussianHilbert S (T i) s) →L[ℝ] ℝ,
        (∫ u, Λ (F u) ∂γ) = 0) ∧
      Integrable (fun u => ∑ i : Fin k, ‖F u i‖ ^ 2) γ ∧
      (∀ᵐ u ∂γ, ∀ (i : Fin k) (n : ℤ),
        cmPhysicalCoefficients S (T i) s (F u i) n =
          cellFourierCoeff (T i) (fun x => (χ i x : ℂ) * u.val.toFun (x + h i)) n) := by
  classical
  let hp₀ : 0 < p := lt_trans (by norm_num) hp
  let S := NlsGge.Signed.evenSeries sc
  let : Fact (∀ r, 0 < S r) :=
    ⟨NlsGge.Signed.IsConvexReference.evenSeries_pos hp₀ hsc⟩
  let γ := physicalGaussianLaw p b hp hb sc hsc L hL
  obtain ⟨_, _, _, _, _, _, Γ, hΓ, _⟩ :=
    gaussian_support p b hp hb sc hsc L hL s hs
  rcases hΓ with ⟨hprob, _, hrep, hsq, _, _, _, _, hG, hcenter, _⟩
  obtain ⟨_, _, K, _, _, hK, _, _, hmap, hsample, _⟩ := hrep
  have : IsProbabilityMeasure Γ := hprob
  have hK₂ : MemLp K 2 γ := by
    have hm : MemLp id 2 (γ.map K) := by
      rw [hmap]
      exact (memLp_two_iff_integrable_sq_norm (by fun_prop)).2 hsq
    exact (memLp_map_measure_iff (by fun_prop) hK.aemeasurable).1 hm
  have hex : ∀ i : Fin k,
      ∃ A : GaussianHilbert S L s →L[ℝ] GaussianHilbert S (T i) s,
        ∀ (z : GaussianHilbert S L s) (n : ℤ),
          cmPhysicalCoefficients S (T i) s (A z) n =
            cellFourierCoeff (T i) (fun x => (χ i x : ℂ) *
              (hilbertSmooth hp₀ hb hsc s hL z).val.toFun (x + h i)) n := by
    intro i
    obtain ⟨A, hA⟩ := exists_convex_multiplication hp hb hsc hσ hσp
      (hχ i).1 (hχ i).2 (hT i) hL s (h i)
    exact ⟨A.restrictScalars ℝ, hA⟩
  choose A hA using hex
  let B : GaussianHilbert S L s →L[ℝ] ((i : Fin k) → GaussianHilbert S (T i) s) :=
    ContinuousLinearMap.pi A
  let F := B ∘ K
  have hF : Measurable F := B.continuous.measurable.comp hK
  have hmapF : γ.map F = Γ.map B := by
    rw [← hmap, Measure.map_map B.continuous.measurable hK]
  refine ⟨F, hF, ?_, ?_, ?_, ?_⟩
  · rw [hmapF]
    exact @ProbabilityTheory.isGaussian_map _ _ _ _ _ _ _ _ _ _ Γ hG B
  · intro Λ
    calc
      (∫ u, Λ (F u) ∂γ) = ∫ z, Λ (B z) ∂Γ := by
        rw [← hmap, integral_map hK.aemeasurable]
        · rfl
        · exact (Λ.comp B).continuous.aestronglyMeasurable
      _ = 0 := hcenter (Λ.comp B)
  · exact integrable_finsetSum _ fun i _ => ((A i).comp_memLp' hK₂).norm.integrable_sq
  · filter_upwards [hsample] with u hu
    have heq := hilbertSmooth_eq_of_fourier hp₀ hb hsc s hL (K u) u hu
    intro i n
    exact (hA i (K u) n).trans (by rw [heq])

end NlsGge.Thermodynamic.GaussianLocalization
