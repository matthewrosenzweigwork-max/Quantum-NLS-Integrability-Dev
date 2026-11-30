import NlsGge.InfiniteVolume.Fields.GaussianLocalizationMean

/-! A countable subcover argument supplies one event for all continuous test
functionals on the separable Gaussian Hilbert carrier. No topology on the
Gevrey test class, or countability assumption on that class, is needed. -/
set_option autoImplicit false
open MeasureTheory Filter Set
noncomputable section
namespace NlsGge.Thermodynamic.GaussianLocalization

/-- Per-test almost-sure identities of continuous functionals on a second
countable carrier hold simultaneously. -/
theorem ae_forall_continuous_zero {Ω E J : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] [SecondCountableTopology E]
    (μ : Measure Ω) (H : Ω → E) (f : J → E → ℂ)
    (hf : ∀ j, Continuous (f j))
    (hzero : ∀ j, ∀ᵐ ω ∂μ, f j (H ω) = 0) :
    ∀ᵐ ω ∂μ, ∀ j, f j (H ω) = 0 := by
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.isOpen_iUnion_countable (fun j => {z : E | f j z ≠ 0})
    (fun j => (isClosed_eq (hf j) continuous_const).isOpen_compl)
  filter_upwards [(ae_ball_iff hDc).mpr (fun j _ => hzero j)] with ω hω j
  by_contra hj
  have hin : H ω ∈ ⋃ j, {z : E | f j z ≠ 0} := mem_iUnion.mpr ⟨j, hj⟩
  rw [← hD] at hin
  obtain ⟨j', hj'D, hj'⟩ := mem_iUnion₂.mp hin
  exact hj' (hω j' hj'D)

end NlsGge.Thermodynamic.GaussianLocalization
