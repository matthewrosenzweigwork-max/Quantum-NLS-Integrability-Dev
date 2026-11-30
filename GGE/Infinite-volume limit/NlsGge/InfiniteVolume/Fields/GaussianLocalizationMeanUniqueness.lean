import NlsGge.InfiniteVolume.Fields.GaussianLocalizationMean

/-! Smooth versions of the same pointwise conditional mean agree on one event. -/
set_option autoImplicit false
open MeasureTheory
noncomputable section
namespace NlsGge.Thermodynamic.GaussianLocalization
open NlsGge.InfiniteVolume NlsGge.Signed.Periodic

/-- Rational evaluations determine a continuous field and require only one
countable union of exceptional sets. -/
theorem smoothPeriodic_ae_eq_of_eval {L : ℝ} (μ : Measure (SmoothPeriodic L))
    (M N : SmoothPeriodic L → SmoothPeriodic L)
    (h : ∀ x : ℝ, (fun u => (M u).val.toFun x) =ᵐ[μ] fun u => (N u).val.toFun x) :
    M =ᵐ[μ] N := by
  filter_upwards [ae_all_iff.mpr (fun q : ℚ => h (q : ℝ))] with u hu
  have hf : (M u).val.toFun = (N u).val.toFun := by
    refine Continuous.ext_on (Rat.denseRange_cast (𝕜 := ℝ))
      (smoothPeriodic_contDiff L _).continuous (smoothPeriodic_contDiff L _).continuous ?_
    rintro x ⟨q, rfl⟩
    exact hu q
  apply Subtype.ext
  ext x
  exact congrFun hf x

end NlsGge.Thermodynamic.GaussianLocalization
