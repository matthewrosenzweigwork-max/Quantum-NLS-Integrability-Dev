import LiebLiniger.FixedPeriod.Conditional.NlsTwo
import LiebLiniger.FixedPeriod.Quantum.UnitTorusHaar

/-! Exact reflected independent phase laws and conversion to LLFP's Circle Haar. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory NlsGge NlsGge.Pilot NlsGge.Weights NlsGge.Measure
open NlsGge.ThirdConsultation NlsGge.HierarchyRiccati.Core
open scoped ENNReal Topology
namespace LiebLiniger.FixedPeriod.Conditional.NlsTwo
open GaussianPolar Quantum Quantum.PeriodSpectralRescaling
open LLFPUnitTorusCandidate
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The actual radian-circle homeomorphism sends normalized Haar to the
existing LLFP normalized multiplicative-circle measure. -/
theorem phaseHaar_to_circleUniform :
    (AddCircle.haarAddCircle (T := 2 * Real.pi)).map AddCircle.homeomorphCircle' =
      (circleUniform : Measure Circle) := by
  have hd := periodDilationEquiv_measurePreserving_haar (2 * Real.pi)
  rw [← hd.map_eq, Measure.map_map AddCircle.homeomorphCircle'.continuous.measurable
    hd.measurable]
  rfl

/-- Independent uniform phases, with all integer coordinates and zero-mode included. -/
abbrev circlePhaseLaw : Measure (ℤ → Circle) :=
  Measure.infinitePi (fun _ : ℤ => (circleUniform : Measure Circle))

theorem phaseHaar_product_to_circleUniform :
    (Measure.infinitePi (fun _ : ℤ =>
      AddCircle.haarAddCircle (T := 2 * Real.pi))).map
      (fun θ n => AddCircle.homeomorphCircle' (θ n)) = circlePhaseLaw := by
  rw [Measure.infinitePi_map_pi _ (fun _ => AddCircle.homeomorphCircle'.continuous.measurable)]
  simp only [phaseHaar_to_circleUniform]

/-- Reflection preserves the same independent uniform Circle phases. -/
theorem circlePhaseLaw_reflect :
    circlePhaseLaw.map (fun θ n => θ (-n)) = circlePhaseLaw :=
  infinitePi_reflect _

/-- The actual Gaussian's reflected radian action/phase pairs have the exact
independent product law. This is a joint law, not just separate marginals. -/
theorem gaussian_reflected_actionPhase {lo up : ℝ} (c : BoundedCoefficients lo up) :
    (fullWeightSequenceGaussian c.val).map
      (fun z m => actionPhase (z (-m))) =
      Measure.infinitePi (fun m : ℤ =>
        (expMeasure (weight c.val (2 * Real.pi * (m : ℝ)))).prod
          (AddCircle.haarAddCircle (T := 2 * Real.pi))) := by
  have hpos (n : ℤ) : 0 < weight c.val (2 * Real.pi * (n : ℝ)) :=
    weight_pos lo up c.val c.property.1 (fun j => (c.property.2.2 j).1)
      (fun j => (c.property.2.2 j).2) _
  let (n : ℤ) : IsProbabilityMeasure (expMeasure (weight c.val (2 * Real.pi * (n : ℝ)))) :=
    isProbabilityMeasure_expMeasure (hpos n)
  have hm : Measurable (fun z : ℤ → ℂ => fun n => actionPhase (z n)) :=
    measurable_pi_iff.mpr (fun n => measurable_actionPhase.comp (measurable_pi_apply n))
  have hr : Measurable (fun x : ℤ → ℝ × AddCircle (2 * Real.pi) => fun n => x (-n)) :=
    by fun_prop
  change (countableComplexGaussian (fun n : ℤ => weight c.val (2 * Real.pi * (n : ℝ)))).map _ = _
  rw [show (fun z : ℤ → ℂ => fun m => actionPhase (z (-m))) =
    (fun x : ℤ → ℝ × AddCircle (2 * Real.pi) => fun m => x (-m)) ∘
      (fun z : ℤ → ℂ => fun n => actionPhase (z n)) from rfl,
    ← Measure.map_map hr hm,
    countableComplexGaussian_actionPhase (fun n : ℤ => weight c.val (2 * Real.pi * (n : ℝ))) hpos,
    infinitePi_reflect]
  simp only [rate_neg]

/-- The actual reflected Gaussian angles become the existing Circle product Haar. -/
theorem gaussian_reflected_circle_phases {lo up : ℝ} (c : BoundedCoefficients lo up) :
    (fullWeightSequenceGaussian c.val).map (fun z m =>
      AddCircle.homeomorphCircle' ((Complex.arg (z (-m)) : ℝ) : AddCircle (2 * Real.pi))) =
        circlePhaseLaw := by
  have hpos (n : ℤ) : 0 < weight c.val (2 * Real.pi * (n : ℝ)) :=
    weight_pos lo up c.val c.property.1 (fun j => (c.property.2.2 j).1)
      (fun j => (c.property.2.2 j).2) _
  have hp : Measurable (fun z : ℤ → ℂ => fun n =>
      ((Complex.arg (z n) : ℝ) : AddCircle (2 * Real.pi))) := by fun_prop
  have hc : Measurable (fun θ : ℤ → AddCircle (2 * Real.pi) =>
      fun n => AddCircle.homeomorphCircle' (θ n)) := by fun_prop
  have hr : Measurable (fun θ : ℤ → Circle => fun n => θ (-n)) := by fun_prop
  change (countableComplexGaussian (fun n : ℤ => weight c.val (2 * Real.pi * (n : ℝ)))).map _ = _
  rw [show (fun z : ℤ → ℂ => fun m =>
    AddCircle.homeomorphCircle' ((Complex.arg (z (-m)) : ℝ) : AddCircle (2 * Real.pi))) =
      (fun θ : ℤ → Circle => fun m => θ (-m)) ∘
        ((fun θ : ℤ → AddCircle (2 * Real.pi) => fun n => AddCircle.homeomorphCircle' (θ n)) ∘
          (fun z : ℤ → ℂ => fun n => ((Complex.arg (z n) : ℝ) : AddCircle (2 * Real.pi)))) from rfl,
    ← Measure.map_map hr (hc.comp hp), ← Measure.map_map hc hp,
    countableComplexGaussian_phases (fun n : ℤ => weight c.val (2 * Real.pi * (n : ℝ))) hpos,
    phaseHaar_product_to_circleUniform, circlePhaseLaw_reflect]

/-- The complete reflected action/Circle pairs have independent product laws
with the original even rates and the existing normalized Circle Haar. -/
theorem gaussian_reflected_actionCircle {lo up : ℝ} (c : BoundedCoefficients lo up) :
    (fullWeightSequenceGaussian c.val).map (fun z m =>
      (‖z (-m)‖ ^ 2,
        AddCircle.homeomorphCircle' ((Complex.arg (z (-m)) : ℝ) : AddCircle (2 * Real.pi)))) =
      Measure.infinitePi (fun m : ℤ =>
        (expMeasure (weight c.val (2 * Real.pi * (m : ℝ)))).prod
          (circleUniform : Measure Circle)) := by
  have hpos (n : ℤ) : 0 < weight c.val (2 * Real.pi * (n : ℝ)) :=
    weight_pos lo up c.val c.property.1 (fun j => (c.property.2.2 j).1)
      (fun j => (c.property.2.2 j).2) _
  let (n : ℤ) : IsProbabilityMeasure (expMeasure (weight c.val (2 * Real.pi * (n : ℝ)))) :=
    isProbabilityMeasure_expMeasure (hpos n)
  let f : ℝ × AddCircle (2 * Real.pi) → ℝ × Circle :=
    Prod.map id AddCircle.homeomorphCircle'
  have hf : Measurable f := measurable_id.prodMap AddCircle.homeomorphCircle'.continuous.measurable
  have hp : Measurable (fun z : ℤ → ℂ => fun m => actionPhase (z (-m))) :=
    measurable_pi_iff.mpr (fun m => measurable_actionPhase.comp (measurable_pi_apply (-m)))
  change (fullWeightSequenceGaussian c.val).map
    ((fun x : ℤ → ℝ × AddCircle (2 * Real.pi) => fun m => f (x m)) ∘
      (fun z : ℤ → ℂ => fun m => actionPhase (z (-m)))) = _
  have hm : Measurable (fun x : ℤ → ℝ × AddCircle (2 * Real.pi) => fun m => f (x m)) :=
    measurable_pi_iff.mpr (fun m => hf.comp (measurable_pi_apply m))
  rw [← Measure.map_map hm hp,
    gaussian_reflected_actionPhase, Measure.infinitePi_map_pi _ (fun _ => hf)]
  congr 1
  funext m
  rw [← Measure.map_prod_map _ _ measurable_id AddCircle.homeomorphCircle'.continuous.measurable,
    Measure.map_id, phaseHaar_to_circleUniform]

end LiebLiniger.FixedPeriod.Conditional.NlsTwo
