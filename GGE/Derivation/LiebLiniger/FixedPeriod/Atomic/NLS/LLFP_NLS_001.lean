import LiebLiniger.FixedPeriod.Atomic.NLS.LLFP_NLS_001Joint
import NlsGge.Measure.CountableGaussian

/-! LLFP-NLS-001: the exact complex Gaussian action/angle conversion. The
single-coordinate and countable-product statements use the original Gaussian,
positive source rates, exponential action measures, and normalized circle Haar.
No independence or transformed-law conclusion is assumed. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set NlsGge.Measure
open scoped ENNReal
namespace LiebLiniger.FixedPeriod.GaussianPolar
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The phase of the actual rate-a Gaussian is normalized circle Haar. -/
theorem complexGaussian_phase (a : ℝ) (ha : 0 < a) :
    (complexGaussian a).map
      (fun z : ℂ => ((Complex.arg z : ℝ) : AddCircle (2 * Real.pi))) =
      AddCircle.haarAddCircle (T := 2 * Real.pi) := by
  have : IsProbabilityMeasure (expMeasure a) := isProbabilityMeasure_expMeasure ha
  have hm := congrArg (Measure.map (Prod.snd : ℝ × AddCircle (2 * Real.pi) → _))
    (complexGaussian_actionPhase a ha)
  rw [Measure.map_map measurable_snd measurable_actionPhase,
    Measure.map_snd_prod, measure_univ, one_smul] at hm
  exact hm

/-- The physical action and phase are independent random variables under
exactly the original Gaussian probability measure. -/
theorem complexGaussian_action_phase_independent (a : ℝ) (ha : 0 < a) :
    IndepFun (fun z : ℂ => ‖z‖ ^ 2)
      (fun z : ℂ => ((Complex.arg z : ℝ) : AddCircle (2 * Real.pi)))
      (complexGaussian a) := by
  have hf : Measurable (fun z : ℂ => ‖z‖ ^ 2) := by fun_prop
  have hg : Measurable (fun z : ℂ => ((Complex.arg z : ℝ) : AddCircle (2 * Real.pi))) :=
    AddCircle.measurable_mk'.comp Complex.measurable_arg
  apply (indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable).mpr
  rw [map_sqNorm_complexGaussian a ha, complexGaussian_phase a ha]
  exact complexGaussian_actionPhase a ha

/-- Exact product action/angle law for all independent source coordinates. -/
theorem countableComplexGaussian_actionPhase (q : ℤ → ℝ)
    (hq : ∀ n : ℤ, 0 < q n) :
    (countableComplexGaussian q).map
      (fun z : ℤ → ℂ => fun n : ℤ => actionPhase (z n)) =
      Measure.infinitePi (fun n : ℤ => (expMeasure (q n)).prod
        (AddCircle.haarAddCircle (T := 2 * Real.pi))) := by
  unfold countableComplexGaussian
  rw [Measure.infinitePi_map_pi _ (fun _ => measurable_actionPhase)]
  congr 1
  funext n
  exact complexGaussian_actionPhase (q n) (hq n)

/-- The original action coordinates have the countable product of exponential
laws of their exact unscaled source rates. -/
theorem countableComplexGaussian_actions (q : ℤ → ℝ)
    (hq : ∀ n : ℤ, 0 < q n) :
    (countableComplexGaussian q).map
      (fun z : ℤ → ℂ => fun n : ℤ => ‖z n‖ ^ 2) =
      Measure.infinitePi (fun n : ℤ => expMeasure (q n)) := by
  unfold countableComplexGaussian
  rw [Measure.infinitePi_map_pi (fun n : ℤ => complexGaussian (q n))
    (f := fun _ (z : ℂ) => ‖z‖ ^ 2) (fun _ => by fun_prop)]
  congr 1
  funext n
  exact map_sqNorm_complexGaussian (q n) (hq n)

/-- The original phase coordinates have the product normalized Haar law. -/
theorem countableComplexGaussian_phases (q : ℤ → ℝ)
    (hq : ∀ n : ℤ, 0 < q n) :
    (countableComplexGaussian q).map
      (fun z : ℤ → ℂ => fun n : ℤ =>
        ((Complex.arg (z n) : ℝ) : AddCircle (2 * Real.pi))) =
      Measure.infinitePi (fun _ : ℤ =>
        AddCircle.haarAddCircle (T := 2 * Real.pi)) := by
  unfold countableComplexGaussian
  have hm : Measurable (fun z : ℂ =>
      ((Complex.arg z : ℝ) : AddCircle (2 * Real.pi))) :=
    AddCircle.measurable_mk'.comp Complex.measurable_arg
  rw [Measure.infinitePi_map_pi _ (fun _ => hm)]
  congr 1
  funext n
  exact complexGaussian_phase (q n) (hq n)

/-- All countably many coordinates are nonzero almost surely; therefore
none of the phase-at-zero conventions affects the countable law. -/
theorem countableComplexGaussian_all_ne_zero (q : ℤ → ℝ)
    (hq : ∀ n : ℤ, 0 < q n) :
    ∀ᵐ z ∂countableComplexGaussian q, ∀ n : ℤ, z n ≠ 0 := by
  rw [ae_all_iff]
  intro n
  have hz : (countableComplexGaussian q) {z : ℤ → ℂ | z n = 0} = 0 := by
    have hm := congrArg (fun ν : Measure ℂ => ν {0})
      (countableComplexGaussian_map_eval q n)
    rw [Measure.map_apply (measurable_pi_apply n) (measurableSet_singleton (0 : ℂ)),
      complexGaussian_zero_mass (q n) (hq n)] at hm
    exact hm
  apply ae_iff.mpr
  simpa only [not_not] using hz

/-- The complete family of action/phase pairs is independent, under the
original countable complex Gaussian rather than a newly stipulated law. -/
theorem countableComplexGaussian_independent_pairs (q : ℤ → ℝ) :
    iIndepFun (fun n : ℤ => fun z : ℤ → ℂ => actionPhase (z n))
      (countableComplexGaussian q) := by
  exact iIndepFun_infinitePi (fun _ => measurable_actionPhase)

/-- The full atomic source assertion, retaining the joint law, exact rate,
phase law, independence, and the negligible phase convention at zero. -/
theorem complexGaussian_action_angle (a : ℝ) (ha : 0 < a) :
    (complexGaussian a).map actionPhase =
      (expMeasure a).prod (AddCircle.haarAddCircle (T := 2 * Real.pi)) ∧
    (complexGaussian a).map (fun z : ℂ => ‖z‖ ^ 2) = expMeasure a ∧
    (complexGaussian a).map
      (fun z : ℂ => ((Complex.arg z : ℝ) : AddCircle (2 * Real.pi))) =
      AddCircle.haarAddCircle (T := 2 * Real.pi) ∧
    IndepFun (fun z : ℂ => ‖z‖ ^ 2)
      (fun z : ℂ => ((Complex.arg z : ℝ) : AddCircle (2 * Real.pi)))
      (complexGaussian a) ∧
    complexGaussian a {0} = 0 := by
  exact ⟨complexGaussian_actionPhase a ha, map_sqNorm_complexGaussian a ha,
    complexGaussian_phase a ha, complexGaussian_action_phase_independent a ha,
    complexGaussian_zero_mass a ha⟩

end LiebLiniger.FixedPeriod.GaussianPolar
end
