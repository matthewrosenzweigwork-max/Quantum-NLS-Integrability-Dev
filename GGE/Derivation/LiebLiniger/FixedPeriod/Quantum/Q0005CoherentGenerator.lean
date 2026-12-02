import LiebLiniger.FixedPeriod.Quantum.WeylUnitary
import LiebLiniger.FixedPeriod.Quantum.CircleIntervalL2
import Mathlib.Analysis.Complex.Exponential

/-!
The source-faithful strongly continuous real Weyl group and its exact
coherent-state matrix elements on the physical Fock carrier.

This develops an actual Q0-005 prerequisite, without asserting the Stone
interface or an unproved identification with an unbounded field exponential.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ComplexConjugate

namespace LiebLiniger.FixedPeriod.Quantum

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]
local notation "H" => Lp ℂ 2 μ

/-- All coherent-state matrix elements of the exact bounded Weyl operator,
before any use of Stone's theorem. This is an identity in the original Fock
space, with the conjugate-linear-first inner product convention. -/
theorem coherentWeyl_matrixElement (t : ℝ) (f g h : H) :
    inner ℂ (exponentialVector μ h)
      (weylOperator μ t f (exponentialVector μ g)) =
    Complex.exp (LLFPWeylCandidate.exponent t f g +
      inner ℂ h g + Complex.I * (t : ℂ) * inner ℂ h f) := by
  rw [weylOperator_exponentialVector]
  unfold weylImage
  rw [inner_smul_right, exponentialVector_inner, ← Complex.exp_add]
  simp only [LLFPWeylCandidate.shift, inner_add_right, inner_smul_right]
  ring_nf

/-- The diagonal coherent-state expectation, an exact Gaussian
characteristic function in the real group parameter. -/
theorem coherentWeyl_diagonal (t : ℝ) (f g : H) :
    inner ℂ (exponentialVector μ g)
      (weylOperator μ t f (exponentialVector μ g)) =
    Complex.exp (inner ℂ g g -
      (t : ℂ)^2 * (‖f‖ : ℂ)^2 / 2 +
      Complex.I * (t : ℂ) * (inner ℂ f g + inner ℂ g f)) := by
  rw [coherentWeyl_matrixElement μ t f g g]
  unfold LLFPWeylCandidate.exponent
  congr 1
  ring_nf


/-- Exact coherent characteristic function with real Gaussian variance and
real mean. Its variance coefficient is ‖f‖², not twice that value. -/
theorem coherentWeyl_diagonal_realGaussian (t : ℝ) (f g : H) :
    inner ℂ (exponentialVector μ g)
      (weylOperator μ t f (exponentialVector μ g)) =
    Complex.exp (((‖g‖^2 - t^2 * ‖f‖^2 / 2 : ℝ) : ℂ) +
      Complex.I * ((2 * t * (inner ℂ f g).re : ℝ) : ℂ)) := by
  have hgg : inner ℂ g g = ((‖g‖^2 : ℝ) : ℂ) := by
    calc
      inner ℂ g g = (‖g‖ : ℂ)^2 := by
        simpa only [RCLike.ofReal_eq_complex_ofReal] using
          (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) g)
      _ = ((‖g‖^2 : ℝ) : ℂ) := by push_cast; rfl
  have hfg : inner ℂ f g + inner ℂ g f =
      ((2 * (inner ℂ f g).re : ℝ) : ℂ) := by
    have hsym : inner ℂ g f = conj (inner ℂ f g) :=
      (inner_conj_symm (𝕜 := ℂ) g f).symm
    rw [hsym]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.conj_re, Complex.ofReal_re]
      ring_nf
    · simp only [Complex.add_im, Complex.conj_im, Complex.ofReal_im]
      ring_nf
  rw [coherentWeyl_diagonal, hgg, hfg]
  congr 1
  push_cast
  ring_nf

/-- The actual parameter subgroup, not a separately assumed abstract group.
Its generator is the object still to be identified in Q0-005. -/
theorem weylOperator_realParameter_mul (f : H) (s t : ℝ) :
    weylOperator μ 1 ((s : ℂ) • f) *
      weylOperator μ 1 ((t : ℂ) • f) =
    weylOperator μ 1 (((s + t : ℝ) : ℂ) • f) := by
  rw [weylOperator_mul]
  have hi : (inner ℂ ((s : ℂ) • f) ((t : ℂ) • f)).im = 0 := by
    have hself : inner ℂ f f = (‖f‖ : ℂ)^2 := by
      simpa only [RCLike.ofReal_eq_complex_ofReal] using
        (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) f)
    rw [inner_smul_left, inner_smul_right, hself, Complex.conj_ofReal]
    have hr : (s : ℂ) * ((t : ℂ) * (‖f‖ : ℂ)^2) =
        ((s * t * ‖f‖^2 : ℝ) : ℂ) := by
      push_cast
      ring_nf
    rw [hr]
    simpa only [RCLike.ofReal_eq_complex_ofReal] using
      (Complex.ofReal_im (s * t * ‖f‖^2))
  have hsum : ((s : ℂ) • f) + ((t : ℂ) • f) =
      (((s + t : ℝ) : ℂ) • f) := by
    rw [← add_smul, Complex.ofReal_add]
  rw [hi]
  rw [hsum]
  simp


/-- Crucial parameter-convention bridge for the Stone generator:
the real one-parameter subgroup `W(1,t f)` is exactly `W(t,f)`,
including negative real t (where the norm factor contains `|t|`). -/
theorem weylOperator_realParameter_eq (f : H) (t : ℝ) :
    weylOperator μ 1 ((t : ℂ) • f) = weylOperator μ t f := by
  apply fockOperator_ext_exponentialVector μ
  intro g
  rw [weylOperator_exponentialVector, weylOperator_exponentialVector]
  unfold weylImage
  have hn : ‖(t : ℂ) • f‖^2 = t^2 * ‖f‖^2 := by
    rw [norm_smul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
  have hi : inner ℂ ((t : ℂ) • f) g =
      (t : ℂ) * inner ℂ f g := by
    rw [inner_smul_left, Complex.conj_ofReal]
  have he : LLFPWeylCandidate.exponent 1 ((t : ℂ) • f) g =
      LLFPWeylCandidate.exponent t f g := by
    unfold LLFPWeylCandidate.exponent
    rw [hi]
    have hnc := congrArg (fun x : ℝ => (x : ℂ)) hn
    push_cast at hnc
    rw [hnc]
    push_cast
    ring_nf
  have hs : LLFPWeylCandidate.shift 1 ((t : ℂ) • f) g =
      LLFPWeylCandidate.shift t f g := by
    simp only [LLFPWeylCandidate.shift, Complex.ofReal_one,
      smul_smul]
    congr 1
    ring_nf
  rw [he, hs]

/-- Strong rather than operator-norm continuity of the concrete real group. -/
theorem continuous_weylOperator_realParameter (f : H) (ψ : FockSpace μ) :
    Continuous (fun t : ℝ => weylOperator μ 1 ((t : ℂ) • f) ψ) := by
  apply (continuous_weylOperator μ 1 ψ).comp
  fun_prop


/-- The same exact Gaussian coherent-state characteristic function on the
physical period-L circle with volume of total mass L, not normalized volume. -/
theorem physicalCircle_coherentWeyl_diagonal_realGaussian
    (L : ℝ) [Fact (0 < L)] (t : ℝ)
    (f g : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    inner ℂ (exponentialVector (volume : Measure (AddCircle L)) g)
      (weylOperator (volume : Measure (AddCircle L)) t f
        (exponentialVector (volume : Measure (AddCircle L)) g)) =
    Complex.exp (((‖g‖^2 - t^2 * ‖f‖^2 / 2 : ℝ) : ℂ) +
      Complex.I * ((2 * t * (inner ℂ f g).re : ℝ) : ℂ)) :=
  coherentWeyl_diagonal_realGaussian (volume : Measure (AddCircle L)) t f g

/-- On the physical circle the real group parameter coincides exactly with
the field-scaling parameter in the Fock Weyl construction. -/
theorem physicalCircle_weylOperator_realParameter_eq
    (L : ℝ) [Fact (0 < L)]
    (f : Lp ℂ 2 (volume : Measure (AddCircle L))) (t : ℝ) :
    weylOperator (volume : Measure (AddCircle L)) 1 ((t : ℂ) • f) =
    weylOperator (volume : Measure (AddCircle L)) t f :=
  weylOperator_realParameter_eq (volume : Measure (AddCircle L)) f t

end LiebLiniger.FixedPeriod.Quantum
