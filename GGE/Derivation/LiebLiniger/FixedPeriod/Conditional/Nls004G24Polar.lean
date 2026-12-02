import LiebLiniger.FixedPeriod.Conditional.Nls004G23Transport
import LiebLiniger.FixedPeriod.Conditional.NlsTwoProduct

/-! G24 support: the exact geometric Gaussian polar law, in both directions.
The phase law is the existing product of normalized Circle Haar measures.
The accepted P-POLAR joint law is converted through the existing radian-to-Circle
Haar theorem; reflection uses the literal even geometric rates, including zero.
No bounded-coefficient witness for the geometric numerators is introduced.
-/
set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional.Nls004
open MeasureTheory ProbabilityTheory NlsGge.Pilot NlsGge.Weights NlsGge.Measure
open LiebLiniger.FixedPeriod.GaussianPolar
local instance g24PhasePeriodPositive : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Reflection preserves the literal geometric rate, for arbitrary coefficients. -/
theorem G24_rate_neg (b : ℝ) (c : ℕ → ℝ) (n : ℤ) :
    rate b c (-n) = rate b c n := by
  simp only [rate, V, Int.cast_neg, mul_neg, weight_even]

/-- The Gaussian's reflected action and Circle phase sequences have the exact
product law PW times the existing normalized product Haar. -/
theorem G24_gaussian_reflected_joint {lo up : ℝ} (b : ℝ)
    (d : BoundedCoefficients lo up) :
    (countableComplexGaussian (rate b d.val)).map NlsTwo.reflectedActionAngles =
      (PW b d).prod NlsTwo.circlePhaseLaw := by
  have hpos (n : ℤ) : 0 < rate b d.val n :=
    V_pos lo up b d.property.1 d.property.2.1 d _
  let (n : ℤ) : IsProbabilityMeasure (expMeasure (rate b d.val n)) :=
    isProbabilityMeasure_expMeasure (hpos n)
  let f : ℝ × AddCircle (2 * Real.pi) → ℝ × Circle :=
    Prod.map id AddCircle.homeomorphCircle'
  have hf : Measurable f :=
    measurable_id.prodMap AddCircle.homeomorphCircle'.continuous.measurable
  have hp : Measurable (fun z : ℤ → ℂ => fun n => actionPhase (z n)) :=
    measurable_pi_iff.mpr (fun n => measurable_actionPhase.comp (measurable_pi_apply n))
  have hr : Measurable (fun p : ℤ → ℝ × AddCircle (2 * Real.pi) => fun n => p (-n)) :=
    by fun_prop
  have hc : Measurable (fun p : ℤ → ℝ × AddCircle (2 * Real.pi) => fun n => f (p n)) :=
    measurable_pi_iff.mpr (fun n => hf.comp (measurable_pi_apply n))
  have hpair : (countableComplexGaussian (rate b d.val)).map
      (fun z n => (‖z (-n)‖ ^ 2, Circle.exp (Complex.arg (z (-n))))) =
      Measure.infinitePi (fun n => (expMeasure (rate b d.val n)).prod
        (LLFPUnitTorusCandidate.circleUniform : Measure Circle)) := by
    change (countableComplexGaussian (rate b d.val)).map
      ((fun p n => f (p n)) ∘ (fun p n => p (-n)) ∘
        (fun z n => actionPhase (z n))) = _
    rw [← Measure.map_map hc (hr.comp hp), ← Measure.map_map hr hp,
      countableComplexGaussian_actionPhase _ hpos, NlsTwo.infinitePi_reflect]
    simp only [G24_rate_neg]
    rw [Measure.infinitePi_map_pi _ (fun _ => hf)]
    congr 1
    funext n
    rw [← Measure.map_prod_map _ _ measurable_id
      AddCircle.homeomorphCircle'.continuous.measurable,
      Measure.map_id, NlsTwo.phaseHaar_to_circleUniform]
  have hgroup := congrArg (Measure.map
    (fun p : ℤ → ℝ × Circle => (fun n => (p n).1, fun n => (p n).2))) hpair
  rw [Measure.map_map (by fun_prop) (by fun_prop), NlsTwo.infinitePi_prod_group] at hgroup
  exact hgroup

/-- Reverse polar reconstruction gives the SAME countable Gaussian, rather
than a newly defined reference measure or merely equality of action norms. -/
theorem G24_polar_gaussian {lo up : ℝ} (b : ℝ)
    (d : BoundedCoefficients lo up) :
    ((PW b d).prod NlsTwo.circlePhaseLaw).map polar =
      countableComplexGaussian (rate b d.val) := by
  have hp : Measurable polar := NlsTwo.measurable_reflectedPolar
  rw [← G24_gaussian_reflected_joint b d,
    Measure.map_map hp NlsTwo.measurable_reflectedActionAngles]
  have heq : polar ∘ NlsTwo.reflectedActionAngles = id :=
    funext NlsTwo.reflectedPolar_actionAngles
  rw [heq, Measure.map_id]

end LiebLiniger.FixedPeriod.Conditional.Nls004
