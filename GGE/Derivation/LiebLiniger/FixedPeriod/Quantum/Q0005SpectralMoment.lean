import LiebLiniger.FixedPeriod.Quantum.Q0005GeneratorMoments

/-!
Two-parameter coherent Weyl matrix elements on the original infinite Fock space.
The resulting covariance identity is an input for the genuine strong Stone
generator-domain argument; no unbounded-generator existence is assumed.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ComplexConjugate
namespace LiebLiniger.FixedPeriod.Quantum

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]
local notation "H" => Lp ℂ 2 μ

/-- The exact two-time covariance of the physical real-parameter Weyl group.
Both inner products are evaluated on the full infinite-dimensional Fock space. -/
theorem coherentWeyl_twoTime_inner (s t : ℝ) (f g : H) :
    inner ℂ (weylOperator μ s f (exponentialVector μ g))
      (weylOperator μ t f (exponentialVector μ g)) =
    inner ℂ (exponentialVector μ g)
      (weylOperator μ (t - s) f (exponentialVector μ g)) := by
  have hgroup : weylOperator μ s f * weylOperator μ (t - s) f =
      weylOperator μ t f := by
    rw [weylOperator_realParameter_group_mul]
    congr 1
    ring
  have happ := congrArg (fun U : FockSpace μ →L[ℂ] FockSpace μ =>
    U (exponentialVector μ g)) hgroup
  rw [← happ]
  simp only [mul_apply_eq_comp]
  exact (weylIsometry μ s f).inner_map_map
    (exponentialVector μ g)
    (weylOperator μ (t - s) f (exponentialVector μ g))

/-- The complete coherent-state two-time covariance is the actual Gaussian
characteristic function of the parameter increment, with the original
conjugate-linear-first inner product and physical one-particle norm. -/
theorem coherentWeyl_twoTime_inner_gaussian (s t : ℝ) (f g : H) :
    inner ℂ (weylOperator μ s f (exponentialVector μ g))
      (weylOperator μ t f (exponentialVector μ g)) =
    Complex.exp (((‖g‖^2 - (t-s)^2 * ‖f‖^2 / 2 : ℝ) : ℂ) +
      Complex.I * ((2 * (t-s) * (inner ℂ f g).re : ℝ) : ℂ)) := by
  rw [coherentWeyl_twoTime_inner μ s t f g,
    coherentWeyl_diagonal_realGaussian]

/-- The exact coherent-state Weyl characteristic function for the physical
one-particle parameter; the exponential vectors here are not normalized. -/
def coherentWeylCharacteristic (f g : H) (t : ℝ) : ℂ :=
  Complex.exp (((‖g‖^2 - t^2 * ‖f‖^2 / 2 : ℝ) : ℂ) +
    Complex.I * ((2 * t * (inner ℂ f g).re : ℝ) : ℂ))

/-- Identification of the characteristic function with the actual bounded
Weyl expectation on the complete Fock space. -/
theorem coherentWeylCharacteristic_eq_diagonal (f g : H) (t : ℝ) :
    coherentWeylCharacteristic μ f g t =
      inner ℂ (exponentialVector μ g)
        (weylOperator μ t f (exponentialVector μ g)) := by
  exact (coherentWeyl_diagonal_realGaussian μ t f g).symm

omit [SigmaFinite μ] [IsFiniteMeasure μ] in
/-- Identical complex-polynomial form of the physical Gaussian,
with the original variance coefficient and coherent mean. -/
theorem coherentWeylCharacteristic_eq_poly (f g : H) (t : ℝ) :
    coherentWeylCharacteristic μ f g t =
    Complex.exp (((‖g‖^2 : ℝ) : ℂ) -
      (t : ℂ)^2 * ((‖f‖^2 : ℝ) : ℂ) / 2 +
      (t : ℂ) * (Complex.I * ((2 * (inner ℂ f g).re : ℝ) : ℂ))) := by
  unfold coherentWeylCharacteristic
  congr 1
  push_cast
  ring

omit [SigmaFinite μ] [IsFiniteMeasure μ] in
/-- The physical characteristic function is a smooth complex-valued function
of the real group parameter, for arbitrary coherent source and test field. -/
theorem coherentWeylCharacteristic_contDiff (f g : H) :
    ContDiff ℝ ⊤ (coherentWeylCharacteristic μ f g) := by
  have hreal1 : ContDiff ℝ ⊤
      (fun t : ℝ => ‖g‖^2 - t^2 * ‖f‖^2 / 2) := by fun_prop
  have hreal2 : ContDiff ℝ ⊤
      (fun t : ℝ => 2 * t * (inner ℂ f g).re) := by fun_prop
  have hc1 : ContDiff ℝ ⊤
      (fun t : ℝ => ((‖g‖^2 - t^2 * ‖f‖^2 / 2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hreal1
  have hc2 : ContDiff ℝ ⊤
      (fun t : ℝ => ((2 * t * (inner ℂ f g).re : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hreal2
  change ContDiff ℝ ⊤ (fun t : ℝ =>
    Complex.exp (((‖g‖^2 - t^2 * ‖f‖^2 / 2 : ℝ) : ℂ) +
      Complex.I * ((2 * t * (inner ℂ f g).re : ℝ) : ℂ)))
  exact Complex.contDiff_exp.comp (hc1.add (contDiff_const.mul hc2))

/-- Exact differentiation of a complex Gaussian along a real time parameter.
This will provide the explicit second spectral moment without assuming the
existence of the Stone generator of the Fock Weyl group. -/
private theorem scalarGaussian_hasDerivAt
    (a b c : ℂ) (t : ℝ) :
    HasDerivAt
      (fun u : ℝ => Complex.exp (a - (u : ℂ)^2 * c / 2 + (u : ℂ) * b))
      (Complex.exp (a - (t : ℂ)^2 * c / 2 + (t : ℂ) * b) *
        (b - (t : ℂ) * c)) t := by
  have hp : HasDerivAt
      (fun z : ℂ => a - z^2 * c / 2 + z * b)
      (b - (t : ℂ) * c) (t : ℂ) := by
    convert ((hasDerivAt_const (t : ℂ) a).sub
      ((((hasDerivAt_id (t : ℂ)).pow 2).mul_const c).div_const 2)).add
        ((hasDerivAt_id (t : ℂ)).mul_const b) using 1
    · funext z
      dsimp
    · simp only [id_eq]
      ring
  have hexp := (Complex.hasDerivAt_exp _).comp (t : ℂ) hp
  simpa only [Function.comp_def] using hexp.comp_ofReal

/-- The derivative of the analytic Gaussian derivative at time zero is its
exact second-moment coefficient, without any unbounded-operator premise. -/
private theorem scalarGaussian_firstDerivative_hasDerivAt_zero
    (a b c : ℂ) :
    HasDerivAt
      (fun t : ℝ =>
        Complex.exp (a - (t : ℂ)^2 * c / 2 + (t : ℂ) * b) *
          (b - (t : ℂ) * c))
      (Complex.exp a * (b^2 - c)) 0 := by
  have h1 := scalarGaussian_hasDerivAt a b c 0
  have h2c : HasDerivAt (fun z : ℂ => b - z * c) (-c) (0 : ℂ) := by
    convert (hasDerivAt_const (0 : ℂ) b).sub
      ((hasDerivAt_id (0 : ℂ)).mul_const c) using 1
    · funext z
      dsimp
    · simp
  have h2 := h2c.comp_ofReal
  have h := h1.mul h2
  convert h using 1
  simp
  ring

omit [SigmaFinite μ] [IsFiniteMeasure μ] in
/-- The physical coherent characteristic function has the exact Gaussian
first derivative at every real parameter. It is the actual Fock-space
expectation of the bounded Weyl group, not an abstract surrogate. -/
theorem coherentWeylCharacteristic_hasDerivAt (f g : H) (t : ℝ) :
    HasDerivAt (coherentWeylCharacteristic μ f g)
      (coherentWeylCharacteristic μ f g t *
        (Complex.I * ((2 * (inner ℂ f g).re : ℝ) : ℂ) -
          (t : ℂ) * ((‖f‖^2 : ℝ) : ℂ))) t := by
  have h := scalarGaussian_hasDerivAt
      (((‖g‖^2 : ℝ) : ℂ))
      (Complex.I * ((2 * (inner ℂ f g).re : ℝ) : ℂ))
      (((‖f‖^2 : ℝ) : ℂ)) t
  have heq : (fun u : ℝ =>
      Complex.exp (((‖g‖^2 : ℝ) : ℂ) -
        (u : ℂ)^2 * ((‖f‖^2 : ℝ) : ℂ) / 2 +
        (u : ℂ) * (Complex.I * ((2 * (inner ℂ f g).re : ℝ) : ℂ)))) =
      coherentWeylCharacteristic μ f g := by
    funext u
    exact (coherentWeylCharacteristic_eq_poly μ f g u).symm
  rw [heq] at h
  convert h using 1
  rw [coherentWeylCharacteristic_eq_poly]

omit [SigmaFinite μ] [IsFiniteMeasure μ] in
/-- The physical Weyl Gaussian's first derivative, stated in Mathlib's
actual real Fréchet derivative interface rather than a symbolic formula. -/
theorem coherentWeylCharacteristic_deriv (f g : H) (t : ℝ) :
    deriv (coherentWeylCharacteristic μ f g) t =
      coherentWeylCharacteristic μ f g t *
        (Complex.I * ((2 * (inner ℂ f g).re : ℝ) : ℂ) -
          (t : ℂ) * ((‖f‖^2 : ℝ) : ℂ)) :=
  (coherentWeylCharacteristic_hasDerivAt μ f g t).deriv

omit [SigmaFinite μ] [IsFiniteMeasure μ] in
/-- The actual physical Fock Weyl expectation has a second real derivative
at zero. Its value is explicitly determined by the exact field variance,
without an invocation of Stone's theorem or a domain assumption. -/
theorem coherentWeylCharacteristic_deriv_hasDerivAt_zero (f g : H) :
    HasDerivAt (fun t : ℝ => deriv (coherentWeylCharacteristic μ f g) t)
      (Complex.exp (((‖g‖^2 : ℝ) : ℂ)) *
        ((Complex.I * ((2 * (inner ℂ f g).re : ℝ) : ℂ))^2 -
          (((‖f‖^2 : ℝ) : ℂ)))) 0 := by
  have hEq :
      (fun t : ℝ => deriv (coherentWeylCharacteristic μ f g) t) =
      (fun t : ℝ =>
        Complex.exp (((‖g‖^2 : ℝ) : ℂ) -
          (t : ℂ)^2 * (((‖f‖^2 : ℝ) : ℂ)) / 2 +
          (t : ℂ) * (Complex.I * ((2 * (inner ℂ f g).re : ℝ) : ℂ))) *
        (Complex.I * ((2 * (inner ℂ f g).re : ℝ) : ℂ) -
          (t : ℂ) * (((‖f‖^2 : ℝ) : ℂ)))) := by
    funext t
    rw [coherentWeylCharacteristic_deriv μ f g t,
      coherentWeylCharacteristic_eq_poly]
  rw [hEq]
  exact scalarGaussian_firstDerivative_hasDerivAt_zero
    (((‖g‖^2 : ℝ) : ℂ))
    (Complex.I * ((2 * (inner ℂ f g).re : ℝ) : ℂ))
    (((‖f‖^2 : ℝ) : ℂ))

omit [SigmaFinite μ] [IsFiniteMeasure μ] in
/-- The exact second real derivative of the physical coherent Weyl
characteristic function. Its negative is the full Gaussian second moment,
with precisely the physical variance and coherent-state mean. -/
theorem coherentWeylCharacteristic_secondDeriv_zero (f g : H) :
    deriv (fun t : ℝ => deriv (coherentWeylCharacteristic μ f g) t) 0 =
    ((-(Real.exp (‖g‖^2) *
      (‖f‖^2 + 4 * (inner ℂ f g).re^2)) : ℝ) : ℂ) := by
  rw [(coherentWeylCharacteristic_deriv_hasDerivAt_zero μ f g).deriv]
  rw [← Complex.ofReal_exp]
  rw [mul_pow, Complex.I_sq]
  push_cast
  ring

omit [SigmaFinite μ] [IsFiniteMeasure μ] in
/-- The exact vacuum Gaussian second moment on the entire physical
Fock space. Unlike a formal field computation, this is a derivative
of the expectation of a proved bounded operator. -/
theorem coherentWeylCharacteristic_secondDeriv_vacuum (f : H) :
    deriv (fun t : ℝ =>
      deriv (coherentWeylCharacteristic μ f (0 : H)) t) 0 =
        (-((‖f‖^2 : ℝ) : ℂ)) := by
  rw [coherentWeylCharacteristic_secondDeriv_zero]
  simp

/-- The explicit second-moment identity for the original arbitrary-period
circle, with its unnormalized volume. No probability-volume scaling. -/
theorem physicalCircle_coherentWeyl_secondDeriv_zero
    (L : ℝ) [Fact (0 < L)]
    (f g : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    deriv (fun t : ℝ =>
      deriv (coherentWeylCharacteristic
        (volume : Measure (AddCircle L)) f g) t) 0 =
    ((-(Real.exp (‖g‖^2) *
      (‖f‖^2 + 4 * (inner ℂ f g).re^2)) : ℝ) : ℂ) :=
  coherentWeylCharacteristic_secondDeriv_zero
    (volume : Measure (AddCircle L)) f g

/-- The two-parameter difference quotient is controlled by the same
single physical Weyl characteristic function at four real increments.
This is an exact infinite-dimensional covariance identity. -/
theorem coherentWeyl_twoTime_increment_inner (s t : ℝ) (f g : H) :
    inner ℂ
      (weylOperator μ s f (exponentialVector μ g) - exponentialVector μ g)
      (weylOperator μ t f (exponentialVector μ g) - exponentialVector μ g) =
    inner ℂ (exponentialVector μ g)
      (weylOperator μ (t-s) f (exponentialVector μ g)) -
    inner ℂ (exponentialVector μ g)
      (weylOperator μ (-s) f (exponentialVector μ g)) -
    (inner ℂ (exponentialVector μ g)
      (weylOperator μ t f (exponentialVector μ g)) -
     inner ℂ (exponentialVector μ g) (exponentialVector μ g)) := by
  have hzero : inner ℂ
      (weylOperator μ s f (exponentialVector μ g))
      (exponentialVector μ g) =
    inner ℂ (exponentialVector μ g)
      (weylOperator μ (-s) f (exponentialVector μ g)) := by
    simpa only [weylOperator_realParameter_zero,
      one_apply_eq_self, zero_sub] using
      coherentWeyl_twoTime_inner μ s 0 f g
  simp only [inner_sub_left, inner_sub_right]
  rw [coherentWeyl_twoTime_inner μ s t f g, hzero]
  generalize hA : inner ℂ (exponentialVector μ g)
    (weylOperator μ (t-s) f (exponentialVector μ g)) = A
  generalize hB : inner ℂ (exponentialVector μ g)
    (weylOperator μ (-s) f (exponentialVector μ g)) = B
  generalize hC : inner ℂ (exponentialVector μ g)
    (weylOperator μ t f (exponentialVector μ g)) = C
  generalize hD : inner ℂ (exponentialVector μ g) (exponentialVector μ g) = D
  ring

/-- Exact covariance of physical coherent orbit increments written using only
the scalar Gaussian characteristic function. This is the key two-parameter
identity for establishing a strong generator derivative, not just a weak one. -/
theorem coherentWeyl_twoTime_increment_characteristic (s t : ℝ) (f g : H) :
    inner ℂ
      (weylOperator μ s f (exponentialVector μ g) - exponentialVector μ g)
      (weylOperator μ t f (exponentialVector μ g) - exponentialVector μ g) =
      coherentWeylCharacteristic μ f g (t-s) -
      coherentWeylCharacteristic μ f g (-s) -
        (coherentWeylCharacteristic μ f g t -
         coherentWeylCharacteristic μ f g 0) := by
  rw [coherentWeyl_twoTime_increment_inner μ s t f g]
  have h0 : inner ℂ (exponentialVector μ g) (exponentialVector μ g) =
      coherentWeylCharacteristic μ f g 0 := by
    simpa only [weylOperator_realParameter_zero, one_apply_eq_self] using
      (coherentWeylCharacteristic_eq_diagonal μ f g 0).symm
  rw [← coherentWeylCharacteristic_eq_diagonal μ f g (t-s),
      ← coherentWeylCharacteristic_eq_diagonal μ f g (-s),
      ← coherentWeylCharacteristic_eq_diagonal μ f g t, h0]

/-- The covariance identity for the reciprocal-parameter expressions on
coherent vectors, without an assumed unbounded generator. -/
theorem coherentWeyl_twoTime_quotient_inner
    (s t : ℝ) (f g : H) :
    inner ℂ
      (((s : ℂ)⁻¹) • (weylOperator μ s f (exponentialVector μ g) -
        exponentialVector μ g))
      (((t : ℂ)⁻¹) • (weylOperator μ t f (exponentialVector μ g) -
        exponentialVector μ g)) =
    ((s : ℂ)⁻¹) * ((t : ℂ)⁻¹) *
      (inner ℂ (exponentialVector μ g)
        (weylOperator μ (t-s) f (exponentialVector μ g)) -
       inner ℂ (exponentialVector μ g)
        (weylOperator μ (-s) f (exponentialVector μ g)) -
       (inner ℂ (exponentialVector μ g)
        (weylOperator μ t f (exponentialVector μ g)) -
        inner ℂ (exponentialVector μ g) (exponentialVector μ g))) := by
  rw [inner_smul_left, inner_smul_right]
  have hstar : (starRingEnd ℂ) ((s : ℂ)⁻¹) = (s : ℂ)⁻¹ := by
    change star ((s : ℂ)⁻¹) = _
    rw [star_inv₀]
    simp
  rw [hstar, coherentWeyl_twoTime_increment_inner]
  simp only [mul_assoc]

/-- Covariance of the actual REAL difference quotients, which are the
ones used in the strongly continuous one-parameter unitary group and its
Stone generator. The two times are explicitly nonzero. -/
theorem coherentWeyl_realQuotient_inner_characteristic
    (s t : ℝ) (_hs : s ≠ 0) (_ht : t ≠ 0) (f g : H) :
    inner ℂ
      ((s⁻¹ : ℝ) • (weylOperator μ s f (exponentialVector μ g) -
        exponentialVector μ g))
      ((t⁻¹ : ℝ) • (weylOperator μ t f (exponentialVector μ g) -
        exponentialVector μ g)) =
    ((s⁻¹ : ℝ) : ℂ) * ((t⁻¹ : ℝ) : ℂ) *
      (coherentWeylCharacteristic μ f g (t - s) -
       coherentWeylCharacteristic μ f g (-s) -
       (coherentWeylCharacteristic μ f g t -
        coherentWeylCharacteristic μ f g 0)) := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ),
    RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rw [inner_smul_real_left, inner_smul_real_right]
  rw [coherentWeyl_twoTime_increment_characteristic]
  simp only [RCLike.real_smul_eq_coe_mul]
  push_cast
  generalize hA : coherentWeylCharacteristic μ f g (t-s) = A
  generalize hB : coherentWeylCharacteristic μ f g (-s) = B
  generalize hC : coherentWeylCharacteristic μ f g t = C
  generalize hD : coherentWeylCharacteristic μ f g 0 = D
  generalize hsInv : ((s : ℂ)⁻¹) = u
  generalize htInv : ((t : ℂ)⁻¹) = v
  ring

/-- First derivative of every off-diagonal coherent matrix element in the
original infinite Fock representation, at an arbitrary real parameter. -/
theorem coherentWeyl_matrixElement_hasDerivAt (f g h : H) (t : ℝ) :
    HasDerivAt
      (fun u : ℝ => inner ℂ (exponentialVector μ h)
        (weylOperator μ u f (exponentialVector μ g)))
      (Complex.exp (inner ℂ h g -
        (t : ℂ)^2 * ((‖f‖^2 : ℝ) : ℂ) / 2 +
        (t : ℂ) * (Complex.I * (inner ℂ f g + inner ℂ h f))) *
        (Complex.I * (inner ℂ f g + inner ℂ h f) -
          (t : ℂ) * ((‖f‖^2 : ℝ) : ℂ))) t := by
  have hd := scalarGaussian_hasDerivAt
    (inner ℂ h g)
    (Complex.I * (inner ℂ f g + inner ℂ h f))
    (((‖f‖^2 : ℝ) : ℂ)) t
  convert hd using 1
  funext u
  rw [coherentWeyl_matrixElement]
  unfold LLFPWeylCandidate.exponent
  congr 1
  push_cast
  ring

/-- The exact second derivative of an arbitrary coherent Fock Weyl matrix
element at zero. The two coherent vectors may differ; no self-adjoint
generator is assumed. -/
theorem coherentWeyl_matrixElement_secondDeriv_zero (f g h : H) :
    deriv (fun t : ℝ =>
      deriv (fun u : ℝ => inner ℂ (exponentialVector μ h)
        (weylOperator μ u f (exponentialVector μ g))) t) 0 =
    Complex.exp (inner ℂ h g) *
      ((Complex.I * (inner ℂ f g + inner ℂ h f))^2 -
        (((‖f‖^2 : ℝ) : ℂ))) := by
  have hfirst : (fun t : ℝ =>
      deriv (fun u : ℝ => inner ℂ (exponentialVector μ h)
        (weylOperator μ u f (exponentialVector μ g))) t) =
      (fun t : ℝ =>
        Complex.exp (inner ℂ h g -
          (t : ℂ)^2 * ((‖f‖^2 : ℝ) : ℂ) / 2 +
          (t : ℂ) * (Complex.I * (inner ℂ f g + inner ℂ h f))) *
          (Complex.I * (inner ℂ f g + inner ℂ h f) -
            (t : ℂ) * ((‖f‖^2 : ℝ) : ℂ))) := by
    funext t
    exact (coherentWeyl_matrixElement_hasDerivAt μ f g h t).deriv
  rw [hfirst]
  exact (scalarGaussian_firstDerivative_hasDerivAt_zero
    (inner ℂ h g)
    (Complex.I * (inner ℂ f g + inner ℂ h f))
    (((‖f‖^2 : ℝ) : ℂ))).deriv

/-- The off-diagonal second spectral-moment identity on the actual
positive-period physical circle, retaining its unnormalized volume. -/
theorem physicalCircle_coherentWeyl_matrixElement_secondDeriv_zero
    (L : ℝ) [Fact (0 < L)]
    (f g h : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    deriv (fun t : ℝ =>
      deriv (fun u : ℝ =>
        inner ℂ (exponentialVector (volume : Measure (AddCircle L)) h)
          (weylOperator (volume : Measure (AddCircle L)) u f
            (exponentialVector (volume : Measure (AddCircle L)) g))) t) 0 =
    Complex.exp (inner ℂ h g) *
      ((Complex.I * (inner ℂ f g + inner ℂ h f))^2 -
        (((‖f‖^2 : ℝ) : ℂ))) :=
  coherentWeyl_matrixElement_secondDeriv_zero
    (volume : Measure (AddCircle L)) f g h


end LiebLiniger.FixedPeriod.Quantum
