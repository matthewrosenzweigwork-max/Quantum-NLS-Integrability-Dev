import LiebLiniger.FixedPeriod.Conditional.NlsTwoPhase

/-! Same-inverse polar transport of the actual unit target.
The transported weighted joint law is not asserted to be an action-only tilt. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory NlsGge NlsGge.Pilot NlsGge.Weights NlsGge.Measure
open NlsGge.ThirdConsultation
open scoped ENNReal Topology
namespace LiebLiniger.FixedPeriod.Conditional.NlsTwo
open NlsUnit

/-- Both actions and phases are indexed by the reflected physical label m. -/
def reflectedActionAngles (z : ℤ → ℂ) : (ℤ → ℝ) × (ℤ → Circle) :=
  (fun m => ‖z (-m)‖ ^ 2, fun m => Circle.exp (Complex.arg (z (-m))))

/-- The original coordinate n is reconstructed from the label -n.
Negative raw actions use the prescribed total Real.sqrt, without a cutoff. -/
def reflectedPolar (p : (ℤ → ℝ) × (ℤ → Circle)) : ℤ → ℂ :=
  fun n => (Real.sqrt (p.1 (-n)) : ℂ) * (p.2 (-n) : ℂ)

theorem measurable_reflectedActionAngles : Measurable reflectedActionAngles := by
  unfold reflectedActionAngles
  fun_prop

theorem measurable_reflectedPolar : Measurable reflectedPolar := by
  unfold reflectedPolar
  fun_prop

/-- Pointwise reconstruction includes zero coordinates, with their irrelevant phase. -/
theorem reflectedPolar_actionAngles (z : ℤ → ℂ) :
    reflectedPolar (reflectedActionAngles z) = z := by
  funext n
  simp only [reflectedPolar, reflectedActionAngles, neg_neg,
    Real.sqrt_sq (norm_nonneg _), Circle.coe_exp]
  exact Complex.norm_mul_exp_arg_mul_I (z n)

/-- The same actual physical inverse, including the existing zero extension off ell². -/
def inverseReflectedPolar (p : (ℤ → ℝ) × (ℤ → Circle)) : PhysicalL2 :=
  I.physicalOfSequence (reflectedPolar p)

theorem measurable_inverseReflectedPolar : Measurable inverseReflectedPolar := by
  have hinv : Measurable I.physicalOfSequence := by
    have heq : I.physicalOfSequence = PDE.actualBirkhoffTop38.cleanΦinv :=
      funext fun z => (I.actual_inverse_eq_physicalOfSequence z).symm
    rw [heq]
    exact PDE.actualBirkhoffTop38.measurable_cleanΦinv
  exact hinv.comp measurable_reflectedPolar

/-- Literal equality with the inverse of Phi_actual for every square-summable
polar sequence; no condition on the signs of the raw E is imposed. -/
theorem inverseReflectedPolar_same_inverse (p : (ℤ → ℝ) × (ℤ → Circle))
    (hp : Memℓp (reflectedPolar p) 2) :
    inverseReflectedPolar p = Phi_actual.symm ⟨reflectedPolar p, hp⟩ :=
  unit_inverse_on_L2 ⟨reflectedPolar p, hp⟩

/-- Exact reflected action normalization, including zero actions. -/
theorem reflectedPolar_action (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (θ : ℤ → Circle) (m : ℤ) :
    ‖reflectedPolar (E, θ) (-m)‖ ^ 2 = E m := by
  simp only [reflectedPolar, neg_neg, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Circle.norm_coe,
    mul_one, Real.sq_sqrt (hE m)]

/-- The source's coordinate-indexed phases are the same polar map after
reflection of the phase labels; circlePhaseLaw_reflect proves this preserves Haar. -/
theorem reflectedPolar_coordinate_phases (E : ℤ → ℝ) (θ : ℤ → Circle) (n : ℤ) :
    reflectedPolar (E, fun m => θ (-m)) n =
      (Real.sqrt (E (-n)) : ℂ) * (θ n : ℂ) := by
  simp only [reflectedPolar, neg_neg]

/-- Forward application verifies the literal inverse pair, beyond action norms. -/
theorem Phi_actual_inverseReflectedPolar (p : (ℤ → ℝ) × (ℤ → Circle))
    (hp : Memℓp (reflectedPolar p) 2) :
    Phi_actual (inverseReflectedPolar p) = ⟨reflectedPolar p, hp⟩ := by
  rw [inverseReflectedPolar_same_inverse p hp, Equiv.apply_symm_apply]

/-- The reflected-polar map recovers the exact physical field on raw sequences. -/
theorem inverseReflectedPolar_actionAngles (z : ℤ → ℂ) :
    inverseReflectedPolar (reflectedActionAngles z) = I.physicalOfSequence z := by
  rw [inverseReflectedPolar, reflectedPolar_actionAngles]

/-- Exact transport of the already-proved target law, retaining its actual
weighted joint action/angle law. An action-only density factorization is separate. -/
theorem unitTargetLawL2_reflected_joint {lo up : ℝ} (c : BoundedCoefficients lo up) :
    unitTargetLawL2 c = Measure.map inverseReflectedPolar
      ((unitWeightedGaussianRaw c).map reflectedActionAngles) := by
  rw [Measure.map_map measurable_inverseReflectedPolar measurable_reflectedActionAngles]
  have heq : inverseReflectedPolar ∘ reflectedActionAngles = I.physicalOfSequence :=
    funext inverseReflectedPolar_actionAngles
  rw [heq]
  rfl

end LiebLiniger.FixedPeriod.Conditional.NlsTwo
