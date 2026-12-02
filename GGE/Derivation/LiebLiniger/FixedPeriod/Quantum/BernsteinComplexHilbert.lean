import LiebLiniger.FixedPeriod.Quantum.BernsteinComplexC1
import LiebLiniger.FixedPeriod.Quantum.RealComplexPolynomial
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-! Whole source consumption for Q4-011: real/imaginary Bernstein polynomials
are converted by the checked literal Q4-012 substitution to z/bar-z tests on
the SAME physical tuple. Their actual real Frechet derivatives and actual real
Hilbert gradients converge. The Fourier projection is an ordinary specified
bounded real-linear map, never a hypothesis asserting approximation. UNCOMPILED. -/
set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology BigOperators
namespace LiebLiniger.FixedPeriod.Quantum

/-- The literal 2d real coordinates, in exactly Q4-012's frozen indexing. -/
def realModeCoordinateCLM (d : ℕ) : (Fin d → ℂ) →L[ℝ] (Fin (2 * d) → ℝ) :=
  ContinuousLinearMap.pi fun i =>
    match (realCoordinateIndexEquiv d).symm i with
    | Sum.inl j => Complex.reCLM.comp (ContinuousLinearMap.proj j)
    | Sum.inr j => Complex.imCLM.comp (ContinuousLinearMap.proj j)

/-- Inverse real-coordinate map: x+iy, with the SAME two coordinate blocks. -/
def complexModeCoordinateCLM (d : ℕ) : (Fin (2 * d) → ℝ) →L[ℝ] (Fin d → ℂ) :=
  ContinuousLinearMap.pi fun j =>
    Complex.ofRealCLM.comp (ContinuousLinearMap.proj (realCoordinateIndexEquiv d (Sum.inl j))) +
      Complex.I • Complex.ofRealCLM.comp
        (ContinuousLinearMap.proj (realCoordinateIndexEquiv d (Sum.inr j)))

theorem realModeCoordinateCLM_apply (d : ℕ) (z : Fin d → ℂ) (i : Fin (2 * d)) :
    ((realModeCoordinateCLM d z) i : ℂ) =
      realModeCoordinates z ((realCoordinateIndexEquiv d).symm i) := by
  rcases h : (realCoordinateIndexEquiv d).symm i with j | j <;>
    simp [realModeCoordinateCLM, h, realModeCoordinates]

theorem complexModeCoordinateCLM_realMode (d : ℕ) (z : Fin d → ℂ) :
    complexModeCoordinateCLM d (realModeCoordinateCLM d z) = z := by
  funext j
  change ((realModeCoordinateCLM d z (realCoordinateIndexEquiv d (Sum.inl j)) : ℝ) : ℂ) +
    Complex.I * ((realModeCoordinateCLM d z (realCoordinateIndexEquiv d (Sum.inr j)) : ℝ) : ℂ) = z j
  have hre := realModeCoordinateCLM_apply d z (realCoordinateIndexEquiv d (Sum.inl j))
  have him := realModeCoordinateCLM_apply d z (realCoordinateIndexEquiv d (Sum.inr j))
  simp only [Equiv.symm_apply_apply, realModeCoordinates, Sum.elim_inl, Sum.elim_inr] at hre him
  rw [hre, him, mul_comm]
  exact Complex.re_add_im (z j)

theorem realModeCoordinateCLM_complexMode (d : ℕ) (x : Fin (2 * d) → ℝ) :
    realModeCoordinateCLM d (complexModeCoordinateCLM d x) = x := by
  funext i
  obtain ⟨k, rfl⟩ := (realCoordinateIndexEquiv d).surjective i
  rcases k with j | j <;>
    simp [realModeCoordinateCLM, complexModeCoordinateCLM, Complex.real_smul]

/-- The actual finite-mode test polynomial obtained from exactly the complex
combination of the two real Bernstein families. No existential approximant is
substituted for the family already proved to converge. -/
def bernsteinFiniteModePolynomial (d : ℕ) (a b : ℝ) (g : (Fin d → ℂ) → ℂ) (n : ℕ) :
    FiniteModeTestPolynomial d :=
  complexPolynomialOfReal (bernsteinComplexPolynomial (2 * d) a b
    (fun x => g (complexModeCoordinateCLM d x)) n)

theorem bernsteinFiniteModePolynomial_function (d : ℕ) (a b : ℝ)
    (g : (Fin d → ℂ) → ℂ) (n : ℕ) (z : Fin d → ℂ) :
    finiteModeTestFunction (bernsteinFiniteModePolynomial d a b g n) z =
      bernsteinComplexValue (2 * d) a b (fun x => g (complexModeCoordinateCLM d x)) n
        (realModeCoordinateCLM d z) := by
  rw [bernsteinFiniteModePolynomial, ← complexPolynomialOfReal_function_eq]
  unfold realCoordinateFunction bernsteinComplexValue
  congr 1
  exact congrArg MvPolynomial.eval (funext fun i => (realModeCoordinateCLM_apply d z i).symm)

/-- Global smoothness is earned for the literal z/bar-z polynomial on every
real Hilbert space pullback, before any actual derivative identity is used. -/
theorem bernsteinFiniteModePolynomial_contDiff_comp {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] (d : ℕ) (a b : ℝ)
    (g : (Fin d → ℂ) → ℂ) (n : ℕ) (C : H →L[ℝ] (Fin d → ℂ)) :
    ContDiff ℝ ⊤ (fun u : H =>
      finiteModeTestFunction (bernsteinFiniteModePolynomial d a b g n) (C u)) := by
  exact (realPolynomial_to_complexBidegrees_comp C
    (bernsteinComplexPolynomial (2 * d) a b
      (fun x => g (complexModeCoordinateCLM d x)) n)).2.1

/-- Actual C1 convergence pulls back along a specified bounded real-linear
coordinate map. Differentiability is discharged from the actual smooth
polynomials and the source ambient C1 regularity. -/
theorem bernstein_uniform_complex_C1_comp {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] (D : ℕ) (a b c e : ℝ)
    (hab : a < b) (hac : a ≤ c) (hce : c ≤ e) (heb : e ≤ b)
    (f : (Fin D → ℝ) → ℂ)
    (hf : ∀ x ∈ bernsteinRealCube D a b, ContDiffAt ℝ 1 f x)
    (R : H →L[ℝ] (Fin D → ℝ)) :
    TendstoUniformlyOn
      (fun n u => bernsteinComplexValue D a b f (n + 1) (R u))
      (fun u => f (R u)) atTop (R ⁻¹' bernsteinRealCube D c e) ∧
    TendstoUniformlyOn
      (fun n u => fderiv ℝ (fun v => bernsteinComplexValue D a b f (n + 1) (R v)) u)
      (fderiv ℝ (fun v => f (R v))) atTop (R ⁻¹' bernsteinRealCube D c e) := by
  have h := bernstein_uniform_complex_C1_on_subcube D a b c e hab hac hce heb f hf
  refine ⟨h.1.comp R, ?_⟩
  have hD := ((ContinuousLinearMap.compL ℝ H (Fin D → ℝ) ℂ).flip R).uniformContinuous.comp_tendstoUniformlyOn
     (h.2.comp R)
  rw [Metric.tendstoUniformlyOn_iff] at hD ⊢
  intro ε hε
  filter_upwards [hD ε hε] with n hn u hu
  have hlarge : R u ∈ bernsteinRealCube D a b := by
    intro i hi
    exact ⟨hac.trans (hu i hi).1, (hu i hi).2.trans heb⟩
  have hp := ((bernsteinComplexValue_contDiff D a b f (n + 1)).differentiable
    (by simp)) (R u)
  have ht := (hf (R u) hlarge).differentiableAt_one
  have hP := (hp.hasFDerivAt.comp u R.hasFDerivAt).fderiv
  change fderiv ℝ (fun v => bernsteinComplexValue D a b f (n + 1) (R v)) u =
    (fderiv ℝ (bernsteinComplexValue D a b f (n + 1)) (R u)).comp R at hP
  have hT := (ht.hasFDerivAt.comp u R.hasFDerivAt).fderiv
  change fderiv ℝ (fun v => f (R v)) u = (fderiv ℝ f (R u)).comp R at hT
  rw [hP, hT]
  simpa only [Function.comp_def, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply] using hn u hu

/-- Whole complex finite-mode C1 endpoint, already expressed as genuine
z/bar-z test polynomials on the SAME tuple. The source regularity is actual
ambient real C1 at every point of the larger coordinate cube; every target
cube inside it, including a singleton or d=0, is permitted. -/
theorem bernstein_finiteMode_uniform_C1_comp {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] (d : ℕ) (a b c e : ℝ)
    (hab : a < b) (hac : a ≤ c) (hce : c ≤ e) (heb : e ≤ b)
    (g : (Fin d → ℂ) → ℂ)
    (hg : ∀ x ∈ bernsteinRealCube (2 * d) a b,
      ContDiffAt ℝ 1 g (complexModeCoordinateCLM d x))
    (C : H →L[ℝ] (Fin d → ℂ)) :
    TendstoUniformlyOn
      (fun n u => finiteModeTestFunction (bernsteinFiniteModePolynomial d a b g (n + 1)) (C u))
      (fun u => g (C u)) atTop
      ((realModeCoordinateCLM d).comp C ⁻¹' bernsteinRealCube (2 * d) c e) ∧
    TendstoUniformlyOn
      (fun n u => fderiv ℝ (fun v =>
        finiteModeTestFunction (bernsteinFiniteModePolynomial d a b g (n + 1)) (C v)) u)
      (fderiv ℝ (fun v => g (C v))) atTop
      ((realModeCoordinateCLM d).comp C ⁻¹' bernsteinRealCube (2 * d) c e) := by
  let f : (Fin (2 * d) → ℝ) → ℂ := fun x => g (complexModeCoordinateCLM d x)
  have hf : ∀ x ∈ bernsteinRealCube (2 * d) a b, ContDiffAt ℝ 1 f x :=
    fun x hx => (hg x hx).comp x (complexModeCoordinateCLM d).contDiff.contDiffAt
  have h := bernstein_uniform_complex_C1_comp (2 * d) a b c e hab hac hce heb f hf
    ((realModeCoordinateCLM d).comp C)
  have hP (n : ℕ) :
      (fun u => finiteModeTestFunction (bernsteinFiniteModePolynomial d a b g (n + 1)) (C u)) =
      (fun u => bernsteinComplexValue (2 * d) a b f (n + 1)
        (((realModeCoordinateCLM d).comp C) u)) := by
    funext u
    exact bernsteinFiniteModePolynomial_function d a b g (n + 1) (C u)
  have hT : (fun u => f (((realModeCoordinateCLM d).comp C) u)) = fun u => g (C u) := by
    funext u
    exact congrArg g (complexModeCoordinateCLM_realMode d (C u))
  constructor
  · have hv := h.1
    rw [Metric.tendstoUniformlyOn_iff] at hv ⊢
    intro ε hε
    filter_upwards [hv ε hε] with n hn u hu
    simpa only [← congrFun (hP n) u, congrFun hT u] using hn u hu
  · simpa only [← hP, hT] using h.2

/-- Real Hilbert gradients of both components converge in the actual H norm.
This is a consequence of the earned real-Frechet limit, via the Riesz isometry;
there is no gradient-limit premise. These are the gradients used in the real
Hilbert interpretation of the source bracket. -/
theorem bernstein_finiteMode_uniform_real_gradients {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (d : ℕ) (a b c e : ℝ) (hab : a < b) (hac : a ≤ c) (hce : c ≤ e) (heb : e ≤ b)
    (g : (Fin d → ℂ) → ℂ)
    (hg : ∀ x ∈ bernsteinRealCube (2 * d) a b,
      ContDiffAt ℝ 1 g (complexModeCoordinateCLM d x))
    (C : H →L[ℝ] (Fin d → ℂ)) :
    TendstoUniformlyOn
      (fun n u => gradient (fun v =>
        (finiteModeTestFunction (bernsteinFiniteModePolynomial d a b g (n + 1)) (C v)).re) u)
      (gradient (fun v => (g (C v)).re)) atTop
      ((realModeCoordinateCLM d).comp C ⁻¹' bernsteinRealCube (2 * d) c e) ∧
    TendstoUniformlyOn
      (fun n u => gradient (fun v =>
        (finiteModeTestFunction (bernsteinFiniteModePolynomial d a b g (n + 1)) (C v)).im) u)
      (gradient (fun v => (g (C v)).im)) atTop
      ((realModeCoordinateCLM d).comp C ⁻¹' bernsteinRealCube (2 * d) c e) := by
  have h := (bernstein_finiteMode_uniform_C1_comp d a b c e hab hac hce heb g hg C).2
  have hreal := ((ContinuousLinearMap.compL ℝ H ℂ ℝ) Complex.reCLM).uniformContinuous.comp_tendstoUniformlyOn
     h
  have himag := ((ContinuousLinearMap.compL ℝ H ℂ ℝ) Complex.imCLM).uniformContinuous.comp_tendstoUniformlyOn
     h
  have hr := (InnerProductSpace.toDual ℝ H).symm.isometry.uniformContinuous.comp_tendstoUniformlyOn hreal
  have hi := (InnerProductSpace.toDual ℝ H).symm.isometry.uniformContinuous.comp_tendstoUniformlyOn himag
  have hdiff (u : H) (hu : ((realModeCoordinateCLM d).comp C) u ∈
      bernsteinRealCube (2 * d) c e) : DifferentiableAt ℝ (fun v => g (C v)) u := by
    have hlarge : (realModeCoordinateCLM d) (C u) ∈ bernsteinRealCube (2 * d) a b := by
      intro i hi
      exact ⟨hac.trans (hu i hi).1, (hu i hi).2.trans heb⟩
    have hg' := (hg _ hlarge).differentiableAt_one
    rw [complexModeCoordinateCLM_realMode] at hg'
    exact hg'.comp u C.differentiableAt
  have hp (n : ℕ) (u : H) : DifferentiableAt ℝ (fun v =>
      finiteModeTestFunction (bernsteinFiniteModePolynomial d a b g (n + 1)) (C v)) u :=
    ((bernsteinFiniteModePolynomial_contDiff_comp d a b g (n + 1) C).differentiable
      (by simp)) u
  constructor
  · rw [Metric.tendstoUniformlyOn_iff] at hr ⊢
    intro ε hε
    filter_upwards [hr ε hε] with n hn u hu
    have hP := (Complex.reCLM.hasFDerivAt.comp u (hp n u).hasFDerivAt).fderiv
    change fderiv ℝ (fun v =>
      (finiteModeTestFunction (bernsteinFiniteModePolynomial d a b g (n + 1)) (C v)).re) u =
        Complex.reCLM.comp (fderiv ℝ (fun v =>
          finiteModeTestFunction (bernsteinFiniteModePolynomial d a b g (n + 1)) (C v)) u) at hP
    have hT := (Complex.reCLM.hasFDerivAt.comp u (hdiff u hu).hasFDerivAt).fderiv
    change fderiv ℝ (fun v => (g (C v)).re) u =
      Complex.reCLM.comp (fderiv ℝ (fun v => g (C v)) u) at hT
    unfold gradient
    rw [hP, hT]
    simpa only [Function.comp_def, ContinuousLinearMap.compL_apply] using hn u hu
  · rw [Metric.tendstoUniformlyOn_iff] at hi ⊢
    intro ε hε
    filter_upwards [hi ε hε] with n hn u hu
    have hP := (Complex.imCLM.hasFDerivAt.comp u (hp n u).hasFDerivAt).fderiv
    change fderiv ℝ (fun v =>
      (finiteModeTestFunction (bernsteinFiniteModePolynomial d a b g (n + 1)) (C v)).im) u =
        Complex.imCLM.comp (fderiv ℝ (fun v =>
          finiteModeTestFunction (bernsteinFiniteModePolynomial d a b g (n + 1)) (C v)) u) at hP
    have hT := (Complex.imCLM.hasFDerivAt.comp u (hdiff u hu).hasFDerivAt).fderiv
    change fderiv ℝ (fun v => (g (C v)).im) u =
      Complex.imCLM.comp (fderiv ℝ (fun v => g (C v)) u) at hT
    unfold gradient
    rw [hP, hT]
    simpa only [Function.comp_def, ContinuousLinearMap.compL_apply] using hn u hu
end LiebLiniger.FixedPeriod.Quantum
