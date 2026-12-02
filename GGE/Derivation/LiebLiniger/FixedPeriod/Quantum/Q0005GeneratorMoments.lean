import LiebLiniger.FixedPeriod.Quantum.Q0005CoherentGenerator
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Exact finite-parameter quadratic variation and coherent orbit norm bounds
for the original Fock-space Weyl representation. No Stone interface assumed. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped ComplexConjugate
namespace LiebLiniger.FixedPeriod.Quantum

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]
local notation "H" => Lp ℂ 2 μ

private theorem real_part_exp_gaussian (a b : ℝ) :
    (Complex.exp ((a : ℂ) + Complex.I * (b : ℂ))).re =
      Real.exp a * Real.cos b := by
  rw [Complex.exp_add, Complex.mul_re]
  rw [mul_comm Complex.I (b : ℂ)]
  simp only [Complex.exp_ofReal_re, Complex.exp_ofReal_im,
    Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]

theorem coherentWeyl_difference_norm_sq (t : ℝ) (f g : H) :
    ‖weylOperator μ t f (exponentialVector μ g) - exponentialVector μ g‖^2 =
      2 * (Real.exp (‖g‖^2) -
        (Complex.exp (((‖g‖^2 - t^2 * ‖f‖^2 / 2 : ℝ) : ℂ) +
          Complex.I * ((2 * t * (inner ℂ f g).re : ℝ) : ℂ))).re) := by
  rw [norm_sub_sq (𝕜 := ℂ), norm_weylOperator]
  simp only [exponentialVector_norm_sq]
  rw [inner_re_symm (weylOperator μ t f (exponentialVector μ g)) (exponentialVector μ g)]
  rw [coherentWeyl_diagonal_realGaussian]
  simp only [RCLike.re_eq_complex_re]
  ring


/-- The exact quadratic variation of the physical Fock Weyl orbit in terms
of the real Gaussian damping and the coherent-state mean. -/
theorem coherentWeyl_difference_norm_sq_real (t : ℝ) (f g : H) :
    ‖weylOperator μ t f (exponentialVector μ g) - exponentialVector μ g‖^2 =
      2 * Real.exp (‖g‖^2) *
        (1 - Real.exp (-(t^2 * ‖f‖^2 / 2)) *
          Real.cos (2 * t * (inner ℂ f g).re)) := by
  rw [coherentWeyl_difference_norm_sq]
  have harg : ‖g‖^2 - t^2 * ‖f‖^2 / 2 =
      ‖g‖^2 + (-(t^2 * ‖f‖^2 / 2)) := by ring
  rw [harg, real_part_exp_gaussian, Real.exp_add]
  ring

/-- Uniform, sharp-in-the-parameter quadratic bound for the coherent
Weyl orbit. This supplies the needed spectral-domain quadratic control
without assuming existence of a Stone generator. -/
theorem coherentWeyl_difference_norm_sq_le (t : ℝ) (f g : H) :
    ‖weylOperator μ t f (exponentialVector μ g) - exponentialVector μ g‖^2 ≤
      t^2 * Real.exp (‖g‖^2) *
        (‖f‖^2 + 4 * (inner ℂ f g).re^2) := by
  let a : ℝ := t^2 * ‖f‖^2 / 2
  let b : ℝ := 2 * t * (inner ℂ f g).re
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hExp : 1 - Real.exp (-a) ≤ a := by
    have h := Real.add_one_le_exp (-a)
    linarith
  have hE : 0 ≤ Real.exp (-a) := (Real.exp_pos _).le
  have hEle : Real.exp (-a) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)
  have hCos : 1 - Real.cos b ≤ b^2 / 2 := by
    have h := Real.one_sub_sq_div_two_le_cos (x := b)
    linarith
  have hCosNon : 0 ≤ 1 - Real.cos b := by
    have h := Real.cos_le_one b
    linarith
  have hReal : 1 - Real.exp (-a) * Real.cos b ≤ a + b^2 / 2 := by
    calc
      _ = (1 - Real.exp (-a)) + Real.exp (-a) * (1 - Real.cos b) := by ring
      _ ≤ a + Real.exp (-a) * (1 - Real.cos b) := by linarith [hExp]
      _ ≤ a + 1 * (1 - Real.cos b) := by
        have hm := mul_le_mul_of_nonneg_right hEle hCosNon
        linarith
      _ ≤ a + b^2 / 2 := by linarith
  rw [coherentWeyl_difference_norm_sq_real]
  calc
    2 * Real.exp (‖g‖^2) *
        (1 - Real.exp (-(t^2 * ‖f‖^2 / 2)) *
          Real.cos (2 * t * (inner ℂ f g).re)) ≤
      2 * Real.exp (‖g‖^2) * (a + b^2 / 2) := by
        exact mul_le_mul_of_nonneg_left (by simpa [a,b] using hReal) (by positivity)
    _ = t^2 * Real.exp (‖g‖^2) *
        (‖f‖^2 + 4 * (inner ℂ f g).re^2) := by dsimp [a, b]; ring


/-- The genuine physical Weyl group law in the real coupling parameter,
not an abstract field-exponential assumption. -/
theorem weylOperator_realParameter_group_mul (f : H) (s t : ℝ) :
    weylOperator μ s f * weylOperator μ t f =
      weylOperator μ (s + t) f := by
  rw [← weylOperator_realParameter_eq μ f s,
    ← weylOperator_realParameter_eq μ f t]
  rw [weylOperator_realParameter_mul μ f s t]
  exact (weylOperator_realParameter_eq μ f (s + t))

/-- Uniform quadratic variation between any two real coupling parameters;
we do not infer differentiability or a Stone generator from this alone. -/
theorem coherentWeyl_difference_twoParameters_sq_le
    (s t : ℝ) (f g : H) :
    ‖weylOperator μ t f (exponentialVector μ g) -
      weylOperator μ s f (exponentialVector μ g)‖^2 ≤
      (t - s)^2 * Real.exp (‖g‖^2) *
        (‖f‖^2 + 4 * (inner ℂ f g).re^2) := by
  have hmul : weylOperator μ t f =
      weylOperator μ s f * weylOperator μ (t-s) f := by
    rw [weylOperator_realParameter_group_mul]
    congr 1
    ring
  calc
    ‖weylOperator μ t f (exponentialVector μ g) -
        weylOperator μ s f (exponentialVector μ g)‖^2 =
      ‖weylOperator μ s f
        (weylOperator μ (t-s) f (exponentialVector μ g) -
          exponentialVector μ g)‖^2 := by
        rw [hmul]
        simp only [mul_apply_eq_comp, map_sub]
    _ = ‖weylOperator μ (t-s) f (exponentialVector μ g) -
        exponentialVector μ g‖^2 := by
      rw [norm_weylOperator]
    _ ≤ _ := coherentWeyl_difference_norm_sq_le μ (t-s) f g

/-- The exact coherent Weyl orbit is globally Lipschitz in real time,
with a fully explicit Gaussian Fock-space constant and no spectral assumptions. -/
theorem coherentWeyl_global_lipschitz_estimate
    (s t : ℝ) (f g : H) :
    ‖weylOperator μ t f (exponentialVector μ g) -
      weylOperator μ s f (exponentialVector μ g)‖ ≤
      |t - s| * Real.sqrt (Real.exp (‖g‖^2) *
        (‖f‖^2 + 4 * (inner ℂ f g).re^2)) := by
  have hC : 0 ≤ Real.exp (‖g‖^2) *
      (‖f‖^2 + 4 * (inner ℂ f g).re^2) := by positivity
  have hbound := coherentWeyl_difference_twoParameters_sq_le μ s t f g
  have hsqrt : (|t-s| * Real.sqrt (Real.exp (‖g‖^2) *
      (‖f‖^2 + 4 * (inner ℂ f g).re^2)))^2 =
      (t-s)^2 * Real.exp (‖g‖^2) *
      (‖f‖^2 + 4 * (inner ℂ f g).re^2) := by
    rw [mul_pow, sq_abs, Real.sq_sqrt hC]
    ring
  have hpos : 0 ≤ |t-s| * Real.sqrt (Real.exp (‖g‖^2) *
      (‖f‖^2 + 4 * (inner ℂ f g).re^2)) := by positivity
  nlinarith [norm_nonneg (weylOperator μ t f (exponentialVector μ g) -
    weylOperator μ s f (exponentialVector μ g))]


/-- The dense finite linear span of actual exponential vectors has a uniform
Lipschitz orbit bound, not merely strong continuity. The bound is explicit
for arbitrary finite coherent coefficients and any signed real parameters. -/
theorem coherentWeyl_linearCombination_global_lipschitz
    (s t : ℝ) (f : H) (c : H →₀ ℂ) :
    ‖weylOperator μ t f (Finsupp.linearCombination ℂ (exponentialVector μ) c) -
      weylOperator μ s f (Finsupp.linearCombination ℂ (exponentialVector μ) c)‖ ≤
      |t-s| * ∑ g ∈ c.support, ‖c g‖ *
        Real.sqrt (Real.exp (‖g‖^2) *
          (‖f‖^2 + 4 * (inner ℂ f g).re^2)) := by
  classical
  change ‖weylOperator μ t f (∑ g ∈ c.support, c g • exponentialVector μ g) -
      weylOperator μ s f (∑ g ∈ c.support, c g • exponentialVector μ g)‖ ≤ _
  simp only [map_sum, map_smul, ← Finset.sum_sub_distrib, ← smul_sub]
  calc
    ‖∑ g ∈ c.support, c g •
        (weylOperator μ t f (exponentialVector μ g) -
          weylOperator μ s f (exponentialVector μ g))‖ ≤
      ∑ g ∈ c.support, ‖c g •
        (weylOperator μ t f (exponentialVector μ g) -
          weylOperator μ s f (exponentialVector μ g))‖ := norm_sum_le _ _
    _ = ∑ g ∈ c.support, ‖c g‖ *
        ‖weylOperator μ t f (exponentialVector μ g) -
          weylOperator μ s f (exponentialVector μ g)‖ := by
      simp only [norm_smul]
    _ ≤ ∑ g ∈ c.support, ‖c g‖ *
      (|t-s| * Real.sqrt (Real.exp (‖g‖^2) *
          (‖f‖^2 + 4 * (inner ℂ f g).re^2))) := by
      apply Finset.sum_le_sum
      intro g hg
      exact mul_le_mul_of_nonneg_left
        (coherentWeyl_global_lipschitz_estimate μ s t f g) (norm_nonneg _)
    _ = |t-s| * ∑ g ∈ c.support, ‖c g‖ *
        Real.sqrt (Real.exp (‖g‖^2) *
          (‖f‖^2 + 4 * (inner ℂ f g).re^2)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro g hg
      ring


/-- Elementary complex Gaussian differentiation, restricted to a real
coupling parameter. The quadratic term has zero first derivative at zero. -/
private theorem scalar_gaussian_hasDerivAt_zero (a b c : ℂ) :
    HasDerivAt (fun t : ℝ =>
      Complex.exp (a - (t : ℂ)^2 * c / 2 + (t : ℂ) * b))
      (Complex.exp a * b) 0 := by
  have hp : HasDerivAt
      (fun z : ℂ => a - z^2 * c / 2 + z * b)
      b (0 : ℂ) := by
    convert ((hasDerivAt_const (0 : ℂ) a).sub
      ((((hasDerivAt_id (0 : ℂ)).pow 2).mul_const c).div_const 2)).add
        ((hasDerivAt_id (0 : ℂ)).mul_const b) using 1
    · funext z
      dsimp
      try ring
    · simp
  have hexp := (Complex.hasDerivAt_exp _).comp (0 : ℂ) hp
  simpa [Function.comp_def] using hexp.comp_ofReal

/-- Exact first derivative of the actual Fock coherent-state matrix element
at zero: the weak quantum field pairing, without any unproved generator
identification or hidden domain premise. -/
theorem coherentWeyl_matrixElement_hasDerivAt_zero (f g h : H) :
    HasDerivAt (fun t : ℝ => inner ℂ (exponentialVector μ h)
      (weylOperator μ t f (exponentialVector μ g)))
      (Complex.exp (inner ℂ h g) *
        (Complex.I * (inner ℂ f g + inner ℂ h f))) 0 := by
  convert scalar_gaussian_hasDerivAt_zero
      (inner ℂ h g) (Complex.I * (inner ℂ f g + inner ℂ h f))
        ((‖f‖ : ℂ)^2) using 1
  funext t
  rw [coherentWeyl_matrixElement]
  unfold LLFPWeylCandidate.exponent
  congr 1
  ring


/-- The real-parameter Weyl unitary is the identity at time zero. -/
theorem weylOperator_realParameter_zero (f : H) :
    weylOperator μ 0 f = 1 := by
  rw [← weylOperator_realParameter_eq μ f (0 : ℝ)]
  simp

/-- The actual coherent-state difference quotients are uniformly bounded
by the sharp Gaussian second-moment constant. This is the concrete domain
input for the Stone generator; it is not an assertion that Stone exists. -/
theorem coherentWeyl_difference_quotient_uniform_bound
    (t : ℝ) (ht : t ≠ 0) (f g : H) :
    ‖(t⁻¹ : ℝ) • (weylOperator μ t f (exponentialVector μ g) -
      exponentialVector μ g)‖ ≤
      Real.sqrt (Real.exp (‖g‖^2) *
        (‖f‖^2 + 4 * (inner ℂ f g).re^2)) := by
  have h := coherentWeyl_global_lipschitz_estimate μ 0 t f g
  rw [weylOperator_realParameter_zero, one_apply_eq_self, sub_zero] at h
  have hreal :
      ‖(t⁻¹ : ℝ) • (weylOperator μ t f (exponentialVector μ g) -
        exponentialVector μ g)‖ =
        ‖weylOperator μ t f (exponentialVector μ g) -
          exponentialVector μ g‖ / |t| := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, div_eq_mul_inv]
    ring
  rw [hreal]
  apply (div_le_iff₀ (abs_pos.mpr ht)).2
  nlinarith only [h]

/-- The exact weak field pairing at zero for physical unnormalized
period-L volume; this keeps the entire infinite Fock carrier. -/
theorem physicalCircle_coherentWeyl_matrixElement_hasDerivAt_zero
    (L : ℝ) [Fact (0 < L)]
    (f g h : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    HasDerivAt (fun t : ℝ =>
      inner ℂ (exponentialVector (volume : Measure (AddCircle L)) h)
        (weylOperator (volume : Measure (AddCircle L)) t f
          (exponentialVector (volume : Measure (AddCircle L)) g)))
      (Complex.exp (inner ℂ h g) *
        (Complex.I * (inner ℂ f g + inner ℂ h f))) 0 :=
  coherentWeyl_matrixElement_hasDerivAt_zero (volume : Measure (AddCircle L)) f g h

/-- The physical circle has the same uniform coherent difference-quotient
bound with unnormalized volume, for every positive period. -/
theorem physicalCircle_coherentWeyl_difference_quotient_uniform_bound
    (L : ℝ) [Fact (0 < L)] (t : ℝ) (ht : t ≠ 0)
    (f g : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    ‖(t⁻¹ : ℝ) • (weylOperator (volume : Measure (AddCircle L)) t f
      (exponentialVector (volume : Measure (AddCircle L)) g) -
        exponentialVector (volume : Measure (AddCircle L)) g)‖ ≤
      Real.sqrt (Real.exp (‖g‖^2) *
        (‖f‖^2 + 4 * (inner ℂ f g).re^2)) :=
  coherentWeyl_difference_quotient_uniform_bound
    (volume : Measure (AddCircle L)) t ht f g

end LiebLiniger.FixedPeriod.Quantum
