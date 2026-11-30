import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Identifying a likelihood on its actual scalar domain

Generic support for FP-09. A scalar is defined only on `D`; no value is
assigned outside its image. The actual representative witness is retained
when comparing its pointwise limit with a limit in measure. The real L¹ to
convergence-in-measure step is supplied by `ScalarLikelihoodL1Uniqueness`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology

namespace NlsGge.Signed.Periodic.ScalarLikelihood

/-- A limit in measure agrees almost everywhere with a pointwise scalar limit
on an actual domain representative. No measurability or off-image extension
of the scalar is needed for this uniqueness argument. -/
theorem ae_exists_eq_of_tendstoInMeasure {Ω D : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {F : ℕ → Ω → ℝ} {f : Ω → ℝ}
    (realize : D → Ω) (scalar : D → ℝ)
    (hF : TendstoInMeasure μ F atTop f)
    (hD : ∀ᵐ ω ∂μ, ∃ c : D, realize c = ω ∧
      Tendsto (fun n => F n ω) atTop (𝓝 (scalar c))) :
    ∀ᵐ ω ∂μ, ∃ c : D, realize c = ω ∧ f ω = scalar c := by
  obtain ⟨ns, hns, hae⟩ := hF.exists_seq_tendsto_ae
  filter_upwards [hD, hae] with ω hω hfω
  obtain ⟨c, hc, hlim⟩ := hω
  exact ⟨c, hc, tendsto_nhds_unique hfω (hlim.comp hns.tendsto_atTop)⟩

end NlsGge.Signed.Periodic.ScalarLikelihood
