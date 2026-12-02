import LiebLiniger.FixedPeriod.Quantum.BernsteinDerivativeActualC1
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.Normed.Operator.Bilinear

/-! Q4-011: complex-valued actual C1 approximation by the SAME tensor Bernstein
family applied separately to Re f and Im f. Ordinary polynomial coefficients
are combined literally; no derivative convergence is assumed. UNCOMPILED. -/
set_option autoImplicit false
noncomputable section
open Filter
open scoped BigOperators Topology
namespace LiebLiniger.FixedPeriod.Quantum

private theorem uniformOn_pair {X Y Z : Type*} [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    {F : ℕ → X → Y} {G : ℕ → X → Z} {f : X → Y} {g : X → Z} {s : Set X}
    (hF : TendstoUniformlyOn F f atTop s) (hG : TendstoUniformlyOn G g atTop s) :
    TendstoUniformlyOn (fun n x => (F n x, G n x)) (fun x => (f x, g x)) atTop s := by
  rw [Metric.tendstoUniformlyOn_iff] at hF hG ⊢
  intro ε hε
  filter_upwards [hF ε hε, hG ε hε] with n hn hm x hx
  rw [Prod.dist_eq, max_lt_iff]
  exact ⟨hn x hx, hm x hx⟩

/-- The actual derivative obtained by complex recombination of two real
Frechet derivatives. The pairing is a bounded real-linear operation. -/
def bernsteinRecombineDerivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ((E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)) →L[ℝ] (E →L[ℝ] ℂ) :=
  ((ContinuousLinearMap.compL ℝ E (ℝ × ℝ) ℂ)
    Complex.equivRealProdCLM.symm.toContinuousLinearMap).comp
      (ContinuousLinearMap.prodₗᵢ ℝ).toContinuousLinearEquiv.toContinuousLinearMap

theorem bernsteinRecombineDerivative_apply {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (u v : E →L[ℝ] ℝ) :
    bernsteinRecombineDerivative (u, v) =
      Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp (u.prod v) := rfl

private theorem fderiv_real_pair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u v : E → ℝ) (x : E) (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    fderiv ℝ (fun y => (u y : ℂ) + (v y : ℂ) * Complex.I) x =
      bernsteinRecombineDerivative (fderiv ℝ u x, fderiv ℝ v x) := by
  have h := Complex.equivRealProdCLM.symm.hasFDerivAt.comp x
    (hu.hasFDerivAt.prodMk hv.hasFDerivAt)
  simpa only [Function.comp_def, Complex.equivRealProdCLM_symm_apply,
    bernsteinRecombineDerivative_apply] using h.fderiv

/-- Literal ordinary complex polynomial: the same degree-n real Bernstein
polynomial of Re f plus i times that of Im f, on the SAME normalization cube. -/
def bernsteinComplexPolynomial (d : ℕ) (a b : ℝ) (f : (Fin d → ℝ) → ℂ) (n : ℕ) :
    MvPolynomial (Fin d) ℂ :=
  MvPolynomial.map Complex.ofRealHom
      (bernsteinRealCubePolynomial d a b (fun x => (f x).re) n) +
    MvPolynomial.C Complex.I * MvPolynomial.map Complex.ofRealHom
      (bernsteinRealCubePolynomial d a b (fun x => (f x).im) n)

def bernsteinComplexValue (d : ℕ) (a b : ℝ) (f : (Fin d → ℝ) → ℂ) (n : ℕ)
    (x : Fin d → ℝ) : ℂ :=
  MvPolynomial.eval (fun i => (x i : ℂ)) (bernsteinComplexPolynomial d a b f n)

/-- Evaluation preserves the literal Re/Im combination, so the coefficient
polynomial and the functions whose derivatives converge are identical. -/
theorem bernsteinComplexValue_eq (d : ℕ) (a b : ℝ) (f : (Fin d → ℝ) → ℂ)
    (n : ℕ) (x : Fin d → ℝ) :
    bernsteinComplexValue d a b f n x =
      (MvPolynomial.eval x (bernsteinRealCubePolynomial d a b (fun y => (f y).re) n) : ℂ) +
      (MvPolynomial.eval x (bernsteinRealCubePolynomial d a b (fun y => (f y).im) n) : ℂ) *
        Complex.I := by
  unfold bernsteinComplexValue bernsteinComplexPolynomial
  simp only [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_map]
  have heval (P : MvPolynomial (Fin d) ℝ) :
      MvPolynomial.eval₂ Complex.ofRealHom (fun i => (x i : ℂ)) P =
        (MvPolynomial.eval x P : ℂ) := by
    exact (MvPolynomial.eval₂_comp Complex.ofRealHom x P).symm
  simp only [heval]
  exact congrArg (fun z : ℂ =>
    (MvPolynomial.eval x (bernsteinRealCubePolynomial d a b (fun y => (f y).re) n) : ℂ) + z)
      (mul_comm _ _)

theorem bernsteinComplexValue_contDiff (d : ℕ) (a b : ℝ)
    (f : (Fin d → ℝ) → ℂ) (n : ℕ) :
    ContDiff ℝ ⊤ (bernsteinComplexValue d a b f n) := by
  have heq : bernsteinComplexValue d a b f n = fun x : Fin d → ℝ =>
      (MvPolynomial.eval x (bernsteinRealCubePolynomial d a b (fun y => (f y).re) n) : ℂ) +
      (MvPolynomial.eval x (bernsteinRealCubePolynomial d a b (fun y => (f y).im) n) : ℂ) *
        Complex.I := by
    funext x
    exact bernsteinComplexValue_eq d a b f n x
  rw [heq]
  exact ((Complex.ofRealCLM.contDiff.comp (mvPolynomial_contDiff_eval d _)).add
    ((Complex.ofRealCLM.contDiff.comp (mvPolynomial_contDiff_eval d _)).mul contDiff_const))

/-- Actual complex-valued Frechet derivative of the literal Bernstein family. -/
theorem bernsteinComplexValue_fderiv (d : ℕ) (a b : ℝ)
    (f : (Fin d → ℝ) → ℂ) (n : ℕ) (x : Fin d → ℝ) :
    fderiv ℝ (bernsteinComplexValue d a b f n) x =
      bernsteinRecombineDerivative
        (fderiv ℝ (fun y => MvPolynomial.eval y
          (bernsteinRealCubePolynomial d a b (fun z => (f z).re) n)) x,
         fderiv ℝ (fun y => MvPolynomial.eval y
          (bernsteinRealCubePolynomial d a b (fun z => (f z).im) n)) x) := by
  have heq : bernsteinComplexValue d a b f n = fun y : Fin d → ℝ =>
      (MvPolynomial.eval y (bernsteinRealCubePolynomial d a b (fun z => (f z).re) n) : ℂ) +
      (MvPolynomial.eval y (bernsteinRealCubePolynomial d a b (fun z => (f z).im) n) : ℂ) *
        Complex.I := by
    funext y
    exact bernsteinComplexValue_eq d a b f n y
  rw [heq]
  exact fderiv_real_pair _ _ x (mvPolynomial_differentiable_eval d _ x)
    (mvPolynomial_differentiable_eval d _ x)

private theorem complex_function_fderiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : E → ℂ) (x : E) (hf : DifferentiableAt ℝ f x) :
    fderiv ℝ f x = bernsteinRecombineDerivative
      (fderiv ℝ (fun y => (f y).re) x, fderiv ℝ (fun y => (f y).im) x) := by
  have heq : f = fun y => ((f y).re : ℂ) + ((f y).im : ℂ) * Complex.I := by
    funext y
    exact (Complex.re_add_im (f y)).symm
  calc
    fderiv ℝ f x = fderiv ℝ (fun y => ((f y).re : ℂ) + ((f y).im : ℂ) * Complex.I) x :=
      congrArg (fun g : E → ℂ => fderiv ℝ g x) heq
    _ = _ := fderiv_real_pair _ _ x
      (Complex.reCLM.differentiableAt.comp x hf)
      (Complex.imCLM.differentiableAt.comp x hf)

/-- Whole complex-valued Q4-011 C1 approximation. The actual complex functions
and their real Frechet derivatives converge uniformly in operator norm. Re/Im
regularity and all approximant differentiability are proved, not supplied as
new hypotheses. This uses exactly the source slightly larger cube. -/
theorem bernstein_uniform_complex_C1 (d : ℕ) (a b : ℝ) (hab : a < b)
    (f : (Fin d → ℝ) → ℂ)
    (hf : ∀ x ∈ bernsteinRealCube d a b, ContDiffAt ℝ 1 f x) :
    TendstoUniformlyOn (fun n => bernsteinComplexValue d a b f (n + 1)) f
      atTop (bernsteinRealCube d a b) ∧
    TendstoUniformlyOn (fun n => fderiv ℝ (bernsteinComplexValue d a b f (n + 1)))
      (fderiv ℝ f) atTop (bernsteinRealCube d a b) := by
  have hre : ∀ x ∈ bernsteinRealCube d a b, ContDiffAt ℝ 1 (fun y => (f y).re) x :=
    fun x hx => Complex.reCLM.contDiff.contDiffAt.comp x (hf x hx)
  have him : ∀ x ∈ bernsteinRealCube d a b, ContDiffAt ℝ 1 (fun y => (f y).im) x :=
    fun x hx => Complex.imCLM.contDiff.contDiffAt.comp x (hf x hx)
  have hr := bernstein_uniform_actual_C1 d a b hab (fun y => (f y).re) hre
  have hi := bernstein_uniform_actual_C1 d a b hab (fun y => (f y).im) him
  constructor
  · have h := Complex.equivRealProdCLM.symm.toContinuousLinearMap.uniformContinuous.comp_tendstoUniformlyOn
      (uniformOn_pair hr.1 hi.1)
    change TendstoUniformlyOn
      (fun n (x : Fin d → ℝ) => Complex.equivRealProdCLM.symm
        (MvPolynomial.eval x (bernsteinRealCubePolynomial d a b (fun y => (f y).re) (n + 1)),
         MvPolynomial.eval x (bernsteinRealCubePolynomial d a b (fun y => (f y).im) (n + 1))))
      (fun x : Fin d → ℝ => Complex.equivRealProdCLM.symm ((f x).re, (f x).im))
      atTop (bernsteinRealCube d a b) at h
    simpa only [Complex.equivRealProdCLM_symm_apply,
      ← bernsteinComplexValue_eq, Complex.re_add_im] using h
  · have h := (bernsteinRecombineDerivative (E := Fin d → ℝ)).uniformContinuous.comp_tendstoUniformlyOn
      (uniformOn_pair hr.2 hi.2)
    rw [Metric.tendstoUniformlyOn_iff] at h ⊢
    intro ε hε
    filter_upwards [h ε hε] with n hn x hx
    simpa only [Function.comp_def, ← bernsteinComplexValue_fderiv,
      ← complex_function_fderiv f x (hf x hx).differentiableAt_one] using hn x hx

/-- Restriction to any smaller target cube, including c=e and dimension zero.
The normalization interval remains positive-width, as required by the source. -/
theorem bernstein_uniform_complex_C1_on_subcube (d : ℕ) (a b c e : ℝ)
    (hab : a < b) (hac : a ≤ c) (hce : c ≤ e) (heb : e ≤ b)
    (f : (Fin d → ℝ) → ℂ)
    (hf : ∀ x ∈ bernsteinRealCube d a b, ContDiffAt ℝ 1 f x) :
    TendstoUniformlyOn (fun n => bernsteinComplexValue d a b f (n + 1)) f
      atTop (bernsteinRealCube d c e) ∧
    TendstoUniformlyOn (fun n => fderiv ℝ (bernsteinComplexValue d a b f (n + 1)))
      (fderiv ℝ f) atTop (bernsteinRealCube d c e) := by
  have hsub : bernsteinRealCube d c e ⊆ bernsteinRealCube d a b := by
    intro x hx i hi
    exact ⟨hac.trans (hx i hi).1, (hx i hi).2.trans heb⟩
  have h := bernstein_uniform_complex_C1 d a b hab f hf
  exact ⟨h.1.mono hsub, h.2.mono hsub⟩
end LiebLiniger.FixedPeriod.Quantum
