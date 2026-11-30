import NlsGge.InfiniteVolume.Fields.GaussianLocalizationHarmonic
import NlsGge.InfiniteVolume.Fields.GaussianLocalizationMeanUniqueness

/-! Actual physical-law harmonicity for every smooth version of the pointwise
conditional mean. All Gaussian/Hilbert inputs are realized by GaussianSupport. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
noncomputable section
namespace NlsGge.Thermodynamic.GaussianLocalization
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.Analysis NlsGge.Signed.Periodic
  NlsGge.Probability NlsGge.Signed

/-- Actual smooth conditional means are simultaneously Gevrey-test harmonic.
This applies directly to the SAME M chosen by residual/conditional bounds. -/
theorem physical_conditional_mean_harmonic
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : IsConvexReference p b sc)
    (σ : ℝ) (hσ : 1 < σ) (hσp : σ < p / 2)
    (L : ℝ) (hL : 0 < L) (O : TopologicalSpace.Opens ℝ)
    (M : SmoothPeriodic L → SmoothPeriodic L)
    (hM : ∀ x : ℝ, (fun u => (M u).val.toFun x) =ᵐ[physicalGaussianLaw p b hp hb sc hsc L hL]
      (physicalGaussianLaw p b hp hb sc hsc L hL)[fun u : SmoothPeriodic L => u.val.toFun x |
        smoothRestrictionSigma L O])
    (I : Set ℝ) (hO : ∀ x : ℝ, x + L ∈ (O : Set ℝ) ↔ x ∈ (O : Set ℝ))
    (hIO : Disjoint I (O : Set ℝ)) :
    ∀ᵐ u ∂physicalGaussianLaw p b hp hb sc hsc L hL, GevreyHarmonic sc σ I (M u).val.toFun := by
  let hp₀ : 0 < p := lt_trans (by norm_num) hp
  let S := evenSeries sc
  let : Fact (∀ r, 0 < S r) := ⟨IsConvexReference.evenSeries_pos hp₀ hsc⟩
  let γ := physicalGaussianLaw p b hp hb sc hsc L hL
  obtain ⟨_, hsum, _, _, _, _, Γ, hΓ, _⟩ :=
    gaussian_support p b hp hb sc hsc L hL 1 (by norm_num)
  rcases hΓ with ⟨hprob, hcoord, hrep, hsq, _, _, _, _, hG, hcenter, _⟩
  obtain ⟨_, _, K, _, _, hK, _, _, hmap, hsample, _⟩ := hrep
  have : IsProbabilityMeasure Γ := hprob
  have hKI : Integrable K γ := by
    have hI : Integrable id (γ.map K) := by
      rw [hmap]
      exact ((memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr hsq).integrable (by norm_num)
    exact hI.comp_measurable hK
  let H : SmoothPeriodic L → GaussianHilbert S L 1 := γ[K | smoothRestrictionSigma L O]
  let M₀ := smoothConditionalMean hp₀ hb hsc 1 hL γ K O
  have hM₀ : ∀ x : ℝ, (fun u => (M₀ u).val.toFun x) =ᵐ[γ]
      γ[fun u : SmoothPeriodic L => u.val.toFun x | smoothRestrictionSigma L O] := by
    intro x
    let ev := Lift.pointEvalC S L 1 hL hsum x
    have heval := Lift.pointEvalC_physical_ae p b hp hb sc hsc L hL 1 hsum K hsample x
    have heq : (fun u => (M₀ u).val.toFun x) = fun u => ev (H u) := by
      funext u
      exact hilbertSmooth_eval hp₀ hb hsc 1 hL hsum x (H u)
    rw [heq]
    exact (ev.comp_condExp_comm hKI).trans (condExp_congr_ae heval)
  have heq : M =ᵐ[γ] M₀ := smoothPeriodic_ae_eq_of_eval γ M M₀
    (fun x => (hM x).trans (hM₀ x).symm)
  have hh := smoothConditionalMean_harmonic p b hp hb sc hsc σ hσ hσp L 1 hL (by norm_num)
    hsum Γ hcoord hG hcenter K hK hmap hsample O I hO hIO
  filter_upwards [heq, hh] with u hu hh'
  rw [hu]
  exact hh'

end NlsGge.Thermodynamic.GaussianLocalization
