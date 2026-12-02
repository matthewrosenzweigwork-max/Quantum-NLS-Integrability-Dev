import LiebLiniger.FixedPeriod.Quantum.PeriodPhysicalRescalingCLM

/-! The SAME physical period rescaling is onto the actual unit L² carrier.
This is earned from inverse measurable circle dilation and the existing
physical-volume/Haar unitary; it is not a surjectivity premise. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open LiebLiniger.FixedPeriod.Quantum NlsGge.Pilot
variable (L : ℝ) [Fact (0 < L)]

/-- Every actual unit field is S_L of an actual physical period-L field. -/
theorem periodPhysicalRescalingCLM_surjective :
    Function.Surjective (periodPhysicalRescalingCLM L) := by
  let e : AddCircle (1 : ℝ) ≃ᵐ AddCircle L :=
    (AddCircle.homeomorphAddCircle 1 L one_ne_zero (Fact.out : 0 < L).ne').toMeasurableEquiv
  have hp : MeasurePreserving e
      (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ)))
      (AddCircle.haarAddCircle : Measure (AddCircle L)) := by
    change MeasurePreserving (periodDilationEquiv L) _ _
    exact periodDilationEquiv_measurePreserving_haar L
  have hpi : MeasurePreserving e.symm
      (AddCircle.haarAddCircle : Measure (AddCircle L))
      (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))) := by
    refine ⟨e.symm.measurable, ?_⟩
    rw [← hp.map_eq, MeasurableEquiv.map_symm_map]
  let P : Lp ℂ 2 (AddCircle.haarAddCircle : Measure (AddCircle L)) →ₗᵢ[ℂ]
      Lp ℂ 2 (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))) :=
    Lp.compMeasurePreservingₗᵢ ℂ (periodDilationEquiv L)
      (periodDilationEquiv_measurePreserving_haar L)
  have hP : Function.Surjective P := by
    intro v
    let f := Lp.compMeasurePreserving e.symm hpi v
    refine ⟨f, ?_⟩
    apply Lp.ext
    have h1 := Lp.coeFn_compMeasurePreserving f hp
    have h2 := hp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving v hpi)
    filter_upwards [h1, h2] with y hy1 hy2
    change (Lp.compMeasurePreserving e hp f) y = v y
    rw [hy1]
    change f (e y) = v y
    change f (e y) = v (e.symm (e y)) at hy2
    rw [hy2, e.symm_apply_apply]
  intro v
  have hc : (Real.sqrt L : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Fact.out : 0 < L)).ne'
  obtain ⟨f, hf⟩ := hP ((Real.sqrt L : ℂ)⁻¹ • v)
  refine ⟨(physicalHaarL2Equiv L).symm f, ?_⟩
  have hf' : (P f : PhysicalL2) = (Real.sqrt L : ℂ)⁻¹ • v := hf
  have hcancel : (Real.sqrt L : ℂ) • ((Real.sqrt L : ℂ)⁻¹ • v : PhysicalL2) = v := by
    rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
  have hleft : (periodPhysicalRescalingCLM L ((physicalHaarL2Equiv L).symm f) : PhysicalL2) =
      ((Real.sqrt L : ℂ) • (P f : PhysicalL2) : PhysicalL2) := by
    change (Real.sqrt L : ℂ) • P
      ((physicalHaarL2Equiv L) ((physicalHaarL2Equiv L).symm f)) = _
    rw [(physicalHaarL2Equiv L).apply_symm_apply]
  have hmid : ((Real.sqrt L : ℂ) • (P f : PhysicalL2) : PhysicalL2) =
      ((Real.sqrt L : ℂ) • ((Real.sqrt L : ℂ)⁻¹ • v : PhysicalL2) : PhysicalL2) :=
    congrArg (fun x : PhysicalL2 => (Real.sqrt L : ℂ) • x) hf'
  exact hleft.trans (hmid.trans hcancel)
end LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
end
