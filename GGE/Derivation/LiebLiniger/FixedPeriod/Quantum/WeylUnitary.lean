import LiebLiniger.FixedPeriod.Quantum.MixedTensor
import LiebLiniger.FixedPeriod.Quantum.WeylCore
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
Concrete bounded Weyl construction from actual exponential vectors.
Candidate only; root owns compiler/MCP queue. No field-exponential identity is
assumed: Q0-005 remains the explicit unbounded-generator boundary.

The real parameter t is used first. The source observable at ε≥0 is obtained by
t=√ε, preserving the positive shift, the negative ordered-product cocycle, and
the Gaussian vacuum expectation. Physical μ is fixed-period length measure.
-/

noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace ComplexConjugate Topology Uniformity

namespace LiebLiniger.FixedPeriod.Quantum

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  [IsFiniteMeasure μ]

local notation "H" => Lp ℂ 2 μ
local notation "F" => FockSpace μ

/-- The literal exponential-vector action before continuous extension. -/
def weylImage (t : ℝ) (f g : H) : F :=
  Complex.exp (LLFPWeylCandidate.exponent t f g) •
    exponentialVector μ (LLFPWeylCandidate.shift t f g)

theorem weylImage_inner (t : ℝ) (f g h : H) :
    inner ℂ (weylImage μ t f g) (weylImage μ t f h) =
      inner ℂ (exponentialVector μ g) (exponentialVector μ h) := by
  rw [weylImage, weylImage, inner_smul_left, inner_smul_right,
    exponentialVector_inner, exponentialVector_inner]
  simpa only [mul_assoc] using LLFPWeylCandidate.gram_scalar t f g h

/-- The actual image rule respects every finite complex linear relation. -/
theorem weylImage_linearCombination_relation (t : ℝ) (f : H) (c : H →₀ ℂ)
    (hc : Finsupp.linearCombination ℂ (exponentialVector μ) c = 0) :
    Finsupp.linearCombination ℂ (weylImage μ t f) c = 0 := by
  have hn := LLFPWeylCandidate.gram_linearCombination_norm
    (exponentialVector μ) (weylImage μ t f) (weylImage_inner μ t f) c
  rw [hc, norm_zero] at hn
  exact norm_eq_zero.mp hn

/-- Concrete totality gives dense coefficient evaluation, with all finite
linear relations retained. -/
theorem exponentialVector_linearCombination_denseRange :
    DenseRange (Finsupp.linearCombination ℂ (exponentialVector μ)) := by
  change Dense (LinearMap.range (Finsupp.linearCombination ℂ (exponentialVector μ)) : Set F)
  rw [Finsupp.range_linearCombination]
  exact Submodule.dense_iff_topologicalClosure_eq_top.mpr (exponentialVector_total μ)

/-- Actual bounded isometry, extended from the preserved Gram matrix. -/
def weylIsometry (t : ℝ) (f : H) : F →ₗᵢ[ℂ] F :=
  LLFPWeylCandidate.extendGramFamily (exponentialVector μ) (weylImage μ t f)
    (weylImage_inner μ t f) (exponentialVector_linearCombination_denseRange μ)

/-- The bounded operator used for multiplication and field expectations. -/
def weylOperator (t : ℝ) (f : H) : F →L[ℂ] F :=
  (weylIsometry μ t f).toContinuousLinearMap

@[simp] theorem weylOperator_exponentialVector (t : ℝ) (f g : H) :
    weylOperator μ t f (exponentialVector μ g) = weylImage μ t f g :=
  LLFPWeylCandidate.extendGramFamily_apply (exponentialVector μ) (weylImage μ t f)
    (weylImage_inner μ t f) (exponentialVector_linearCombination_denseRange μ) g

@[simp] theorem norm_weylOperator (t : ℝ) (f : H) (ψ : F) :
    ‖weylOperator μ t f ψ‖ = ‖ψ‖ :=
  (weylIsometry μ t f).norm_map ψ

/-- The exponential vectors determine a continuous linear operator. -/
theorem fockOperator_ext_exponentialVector {S T : F →L[ℂ] F}
    (h : ∀ g : H, S (exponentialVector μ g) = T (exponentialVector μ g)) : S = T := by
  apply ContinuousLinearMap.ext_on
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr (exponentialVector_total μ))
  rintro _ ⟨g, rfl⟩
  exact h g

/-- The bounded extension of the prescribed coherent action is unique. -/
theorem weylOperator_unique (t : ℝ) (f : H) (T : F →L[ℂ] F)
    (hT : ∀ g : H, T (exponentialVector μ g) = weylImage μ t f g) :
    T = weylOperator μ t f := by
  apply fockOperator_ext_exponentialVector μ
  intro g
  rw [hT, weylOperator_exponentialVector]

/-- The two successive source shifts combine by addition of their fields. -/
theorem weylShift_comp (t : ℝ) (f g h : H) :
    LLFPWeylCandidate.shift t f (LLFPWeylCandidate.shift t g h) =
      LLFPWeylCandidate.shift t (f + g) h := by
  simp only [LLFPWeylCandidate.shift, smul_add]
  abel

/-- Ordered-product logarithmic cocycle in the conjugate-linear-first convention. -/
theorem weylExponent_comp (t : ℝ) (f g h : H) :
    LLFPWeylCandidate.exponent t g h +
        LLFPWeylCandidate.exponent t f (LLFPWeylCandidate.shift t g h) =
      -Complex.I * (t : ℂ)^2 * (inner ℂ f g).im +
        LLFPWeylCandidate.exponent t (f + g) h := by
  have hadd : ‖f + g‖^2 = ‖f‖^2 + 2 * (inner ℂ f g).re + ‖g‖^2 := by
    simpa only [RCLike.re_eq_complex_re] using (norm_add_sq (𝕜 := ℂ) f g)
  apply Complex.ext
  · simp [LLFPWeylCandidate.exponent, LLFPWeylCandidate.shift,
      inner_add_left, inner_add_right, inner_smul_right,
      Complex.mul_re, Complex.mul_im, pow_two]
    ring_nf
    rw [hadd]
    ring
  · simp [LLFPWeylCandidate.exponent, LLFPWeylCandidate.shift,
      inner_add_left, inner_add_right, inner_smul_right,
      Complex.mul_re, Complex.mul_im, pow_two]
    ring

/-- The actual two-factor Weyl multiplication law, before setting t=√ε. -/
theorem weylOperator_mul (t : ℝ) (f g : H) :
    weylOperator μ t f * weylOperator μ t g =
      Complex.exp (-Complex.I * (t : ℂ)^2 * (inner ℂ f g).im) •
        weylOperator μ t (f + g) := by
  apply fockOperator_ext_exponentialVector μ
  intro h
  change weylOperator μ t f (weylOperator μ t g (exponentialVector μ h)) = _
  rw [weylOperator_exponentialVector μ t g h, ContinuousLinearMap.smul_apply,
    weylOperator_exponentialVector μ t (f + g) h]
  unfold weylImage
  rw [map_smul, weylOperator_exponentialVector]
  unfold weylImage
  simp only [smul_smul]
  rw [← Complex.exp_add, weylExponent_comp, Complex.exp_add, weylShift_comp]

@[simp] theorem weylOperator_zero (t : ℝ) : weylOperator μ t (0 : H) = 1 := by
  apply fockOperator_ext_exponentialVector μ
  intro g
  rw [weylOperator_exponentialVector]
  simp [weylImage, LLFPWeylCandidate.exponent, LLFPWeylCandidate.shift]

@[simp] theorem weylOperator_mul_neg (t : ℝ) (f : H) :
    weylOperator μ t f * weylOperator μ t (-f) = 1 := by
  simpa [inner_neg_right, inner_self_eq_norm_sq_to_K, pow_two] using
    weylOperator_mul μ t f (-f)

@[simp] theorem weylOperator_neg_mul (t : ℝ) (f : H) :
    weylOperator μ t (-f) * weylOperator μ t f = 1 := by
  simpa only [neg_neg] using weylOperator_mul_neg μ t (-f)

/-- Explicit inverse and actual isometry give surjectivity. -/
def weylUnitary (t : ℝ) (f : H) : F ≃ₗᵢ[ℂ] F :=
  LinearIsometryEquiv.ofSurjective (weylIsometry μ t f) (by
    intro ψ
    refine ⟨weylOperator μ t (-f) ψ, ?_⟩
    have h := congrArg (fun T : F →L[ℂ] F => T ψ) (weylOperator_mul_neg μ t f)
    exact h)

@[simp] theorem weylUnitary_apply (t : ℝ) (f : H) (ψ : F) :
    weylUnitary μ t f ψ = weylOperator μ t f ψ := rfl

/-- The Hilbert adjoint is the explicitly constructed opposite-field inverse. -/
theorem weylOperator_adjoint (t : ℝ) (f : H) :
    (weylOperator μ t f).adjoint = weylOperator μ t (-f) := by
  have hi : (weylOperator μ t f).adjoint * weylOperator μ t f = 1 :=
    (weylIsometry μ t f).adjoint_comp_self
  exact left_inv_eq_right_inv hi (weylOperator_mul_neg μ t f)

theorem weylOperator_mem_unitary (t : ℝ) (f : H) :
    weylOperator μ t f ∈ unitary (F →L[ℂ] F) := by
  have hs : star (weylOperator μ t f) = weylOperator μ t (-f) :=
    (ContinuousLinearMap.star_eq_adjoint (weylOperator μ t f)).trans
      (weylOperator_adjoint μ t f)
  apply Unitary.mem_iff.mpr
  exact ⟨(congrArg (fun A : F →L[ℂ] F => A * weylOperator μ t f) hs).trans
      (weylOperator_neg_mul μ t f),
    (congrArg (fun A : F →L[ℂ] F => weylOperator μ t f * A) hs).trans
      (weylOperator_mul_neg μ t f)⟩

/-- The vacuum scalar is computed from the actual zero-sector vector. -/
theorem weylOperator_vacuum (t : ℝ) (f : H) :
    inner ℂ (vacuum μ) (weylOperator μ t f (vacuum μ)) =
      (Real.exp (-(t^2 * ‖f‖^2) / 2) : ℂ) := by
  simp only [← exponentialVector_zero]
  rw [weylOperator_exponentialVector]
  unfold weylImage
  rw [inner_smul_right, exponentialVector_inner]
  simp only [inner_zero_left, Complex.exp_zero, mul_one,
    LLFPWeylCandidate.exponent, inner_zero_right, mul_zero, add_zero]
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  rfl

/-- Continuity of the literal image of one exponential vector. -/
theorem continuous_weylImage (t : ℝ) (g : H) : Continuous (fun f : H => weylImage μ t f g) := by
  change Continuous ((fun f : H => Complex.exp (LLFPWeylCandidate.exponent t f g)) •
    (fun f : H => exponentialVector μ (LLFPWeylCandidate.shift t f g)))
  apply Continuous.smul
  · apply Complex.continuous_exp.comp
    unfold LLFPWeylCandidate.exponent
    fun_prop
  · apply (continuous_exponentialVector μ).comp
    unfold LLFPWeylCandidate.shift
    fun_prop

/-- Strong continuity on every finite linear combination of exponential vectors. -/
theorem continuous_weylOperator_linearCombination (t : ℝ) (c : H →₀ ℂ) :
    Continuous (fun f : H => weylOperator μ t f
      (Finsupp.linearCombination ℂ (exponentialVector μ) c)) := by
  classical
  have heq : (fun f : H => weylOperator μ t f
      (Finsupp.linearCombination ℂ (exponentialVector μ) c)) =
      (fun f : H => ∑ g ∈ c.support, c g • weylImage μ t f g) := by
    funext f
    change weylOperator μ t f (∑ g ∈ c.support, c g • exponentialVector μ g) = _
    simp only [map_sum, map_smul, weylOperator_exponentialVector]
  rw [heq]
  apply continuous_finsetSum
  intro g _
  exact (continuous_const : Continuous (fun _ : H => (c g : ℂ))).smul
    (continuous_weylImage μ t g)

/-- Strong continuity on the whole concrete Fock space. The uniform
approximation error is exactly the norm of the original vector approximation. -/
theorem continuous_weylOperator (t : ℝ) (ψ : F) :
    Continuous (fun f : H => weylOperator μ t f ψ) := by
  apply continuous_of_uniform_approx_of_continuous
  intro u hu
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_uniformity_dist.mp hu
  obtain ⟨c, hc⟩ := (exponentialVector_linearCombination_denseRange μ).exists_dist_lt ψ hε
  refine ⟨(fun f : H => weylOperator μ t f
    (Finsupp.linearCombination ℂ (exponentialVector μ) c)),
    continuous_weylOperator_linearCombination μ t c, ?_⟩
  intro f
  apply hsub
  change dist (weylIsometry μ t f ψ)
    (weylIsometry μ t f (Finsupp.linearCombination ℂ (exponentialVector μ) c)) < ε
  rw [(weylIsometry μ t f).isometry.dist_eq]
  exact hc

/-- The exact scaled source Weyl observable, constructed as a bounded operator.
Its identification with exp(i√ε Φ(f)) is Q0-005, not a premise here. -/
def exponentialWeyl (ε : ℝ) (f : H) : F →L[ℂ] F := weylOperator μ (Real.sqrt ε) f

/-- Literal scaled coherent action, with the source positive shift. -/
theorem exponentialWeyl_exponentialVector (ε : ℝ) (hε : 0 ≤ ε) (f g : H) :
    exponentialWeyl μ ε f (exponentialVector μ g) =
      Complex.exp (-(ε : ℂ) * (‖f‖ : ℂ)^2 / 2 +
        Complex.I * (Real.sqrt ε : ℂ) * inner ℂ f g) •
          exponentialVector μ (g + (Complex.I * (Real.sqrt ε : ℂ)) • f) := by
  unfold exponentialWeyl
  rw [weylOperator_exponentialVector]
  simp only [weylImage, LLFPWeylCandidate.exponent, LLFPWeylCandidate.shift,
    ← Complex.ofReal_pow, Real.sq_sqrt hε, neg_mul]

@[simp] theorem exponentialWeyl_mem_unitary (ε : ℝ) (f : H) :
    exponentialWeyl μ ε f ∈ unitary (F →L[ℂ] F) :=
  weylOperator_mem_unitary μ (Real.sqrt ε) f

@[simp] theorem exponentialWeyl_adjoint (ε : ℝ) (f : H) :
    (exponentialWeyl μ ε f).adjoint = exponentialWeyl μ ε (-f) :=
  weylOperator_adjoint μ (Real.sqrt ε) f

@[simp] theorem exponentialWeyl_mul_neg (ε : ℝ) (f : H) :
    exponentialWeyl μ ε f * exponentialWeyl μ ε (-f) = 1 :=
  weylOperator_mul_neg μ (Real.sqrt ε) f

@[simp] theorem exponentialWeyl_neg_mul (ε : ℝ) (f : H) :
    exponentialWeyl μ ε (-f) * exponentialWeyl μ ε f = 1 :=
  weylOperator_neg_mul μ (Real.sqrt ε) f

@[simp] theorem norm_exponentialWeyl (ε : ℝ) (f : H) (ψ : F) :
    ‖exponentialWeyl μ ε f ψ‖ = ‖ψ‖ :=
  norm_weylOperator μ (Real.sqrt ε) f ψ

theorem exponentialWeyl_mul (ε : ℝ) (hε : 0 ≤ ε) (f g : H) :
    exponentialWeyl μ ε f * exponentialWeyl μ ε g =
      Complex.exp (-Complex.I * ε * (inner ℂ f g).im) • exponentialWeyl μ ε (f + g) := by
  have h := weylOperator_mul μ (Real.sqrt ε) f g
  simpa only [exponentialWeyl, ← Complex.ofReal_pow, Real.sq_sqrt hε] using h

theorem exponentialWeyl_vacuum (ε : ℝ) (hε : 0 ≤ ε) (f : H) :
    inner ℂ (vacuum μ) (exponentialWeyl μ ε f (vacuum μ)) =
      (Real.exp (-ε * ‖f‖^2 / 2) : ℂ) := by
  simpa only [exponentialWeyl, Real.sq_sqrt hε, neg_mul] using
    weylOperator_vacuum μ (Real.sqrt ε) f

theorem continuous_exponentialWeyl (ε : ℝ) (ψ : F) :
    Continuous (fun f : H => exponentialWeyl μ ε f ψ) :=
  continuous_weylOperator μ (Real.sqrt ε) ψ

/-- The source one-parameter group with the real scalar explicitly embedded in ℂ. -/
def oneParameterWeyl (f : H) (s : ℝ) : F →L[ℂ] F :=
  exponentialWeyl μ 1 ((s : ℂ) • f)

theorem oneParameterWeyl_add (f : H) (s t : ℝ) :
    oneParameterWeyl μ f (s + t) = oneParameterWeyl μ f s * oneParameterWeyl μ f t := by
  have hm := exponentialWeyl_mul μ 1 (by norm_num) ((s : ℂ) • f) ((t : ℂ) • f)
  have hi : (inner ℂ ((s : ℂ) • f) ((t : ℂ) • f)).im = 0 := by
    rw [inner_smul_left (𝕜 := ℂ), inner_smul_right (𝕜 := ℂ),
      Complex.conj_ofReal, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
    simp only [RCLike.ofReal_eq_complex_ofReal, pow_two, Complex.mul_im,
      Complex.ofReal_im, mul_zero, zero_mul, zero_add, add_zero]
  simp only [hi, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul] at hm
  simpa only [oneParameterWeyl, Complex.ofReal_add, add_smul] using hm.symm

@[simp] theorem oneParameterWeyl_zero (f : H) : oneParameterWeyl μ f 0 = 1 := by
  simp only [oneParameterWeyl, Complex.ofReal_zero, zero_smul, exponentialWeyl, weylOperator_zero]

theorem continuous_oneParameterWeyl (f : H) (ψ : F) :
    Continuous (fun s : ℝ => oneParameterWeyl μ f s ψ) := by
  apply (continuous_exponentialWeyl μ 1 ψ).comp
  fun_prop

end LiebLiniger.FixedPeriod.Quantum
