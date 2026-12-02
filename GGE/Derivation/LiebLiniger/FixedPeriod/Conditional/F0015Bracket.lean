import LiebLiniger.FixedPeriod.Quantum.Q4001FirstContractionReal
import LiebLiniger.FixedPeriod.Conditional.F0014Bracket

/-!
# LLFP-F0-015, part 1: the Hamiltonian vector of `|z|^2` for the canonical physical bracket (Birkhoff-free)

SUPPORT-ONLY. Generic statements on `L^2(mu; C)` for the repo's bracket `q4001CanonicalRealPoisson`
(`{f, g}(u) = -(1/2) (Df_u[i grad Re g] + i Df_u[i grad Im g])`), no Birkhoff hypothesis, no period.

* `poisson_real_second`: for a REAL valued second slot `I`, `{f, I}(u) = Df_u[X_I(u)]` with `X_I = -(i/2) grad Re I`.
  (This is the sense in which `I` "generates" the flow: `d/dt f(gamma(t)) = {f, I}(gamma(t))` along an integral curve of `X_I`.)
* `fderiv_hamVec`: for `I = |z|^2` and any `z_j`, the brackets `{z_j, z} = 0`, `{z_j, conj z} = c` give
  `D z_j [X_I] = c z`.  With `c = -i delta_jn` this is the source computation `{z_j, I_n} = -i delta_jn z_n`.
-/

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional.F0015

open MeasureTheory
open LiebLiniger.FixedPeriod.Quantum
open LiebLiniger.FixedPeriod.Conditional.F0014
open scoped ComplexConjugate ClosedSubmodule

section generic

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]

omit [SigmaFinite μ] in
/-- A vector of `L^2(mu; C)` is determined by its real parts of inner products. -/
theorem ext_of_re_inner (a b : Lp ℂ 2 μ) (h : ∀ v, (inner ℂ a v).re = (inner ℂ b v).re) : a = b := by
  have h1 : (inner ℂ (a - b) (a - b)).re = 0 := by
    rw [inner_sub_left, Complex.sub_re, h (a - b), sub_self]
  have h2 : ‖a - b‖ ^ 2 = 0 := by
    have := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (a - b)
    rw [this] at h1
    exact_mod_cast h1
  exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff (two_ne_zero) |>.mp h2))

/-- The Hamiltonian vector `X(u) = -(i/2) grad Re (|z|^2)` of the real function `|z|^2` (real Riesz gradient of
the repo bracket; on one mode `z = x + iy`, `grad Re |z|^2 = 2z`, so `X = -i z`). -/
def hamVec (z : Lp ℂ 2 μ → ℂ) (u : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  (-(1 / 2 : ℝ)) • (Complex.I • q4001RealGradientRe μ (fun v => (((‖z v‖ ^ 2 : ℝ)) : ℂ)) u)

theorem poisson_real_second (I : Lp ℂ 2 μ → ℝ) (f : Lp ℂ 2 μ → ℂ) (u : Lp ℂ 2 μ) :
    q4001CanonicalRealPoisson μ f (fun v => ((I v : ℝ) : ℂ)) u =
      fderiv ℝ f u ((-(1 / 2 : ℝ)) • (Complex.I • q4001RealGradientRe μ (fun v => ((I v : ℝ) : ℂ)) u)) := by
  have him : q4001RealGradientIm μ (fun v => ((I v : ℝ) : ℂ)) u = 0 := by
    have h0 : Complex.imCLM.comp (fderiv ℝ (fun v => ((I v : ℝ) : ℂ)) u) = 0 := by
      by_cases hd : DifferentiableAt ℝ (fun v => ((I v : ℝ) : ℂ)) u
      · have h1 := Complex.imCLM.hasFDerivAt.comp u hd.hasFDerivAt
        have h2 : HasFDerivAt (fun v => (((I v : ℝ) : ℂ)).im) (0 : Lp ℂ 2 μ →L[ℝ] ℝ) u := by
          simp only [Complex.ofReal_im]
          exact hasFDerivAt_const 0 u
        exact h1.unique h2
      · rw [fderiv_zero_of_not_differentiableAt hd]
        exact ContinuousLinearMap.comp_zero _
    apply ext_of_re_inner
    intro v
    rw [LLFPCond_aux_F14_gradIm_inner]
    have := congrArg (fun A : Lp ℂ 2 μ →L[ℝ] ℝ => A v) h0
    simpa using this
  unfold q4001CanonicalRealPoisson
  rw [him, smul_zero, map_zero, mul_zero, add_zero,
    (fderiv ℝ f u).map_smul (-(1 / 2 : ℝ)), Complex.real_smul]
  push_cast
  rfl

theorem poisson_normSq (z f : Lp ℂ 2 μ → ℂ) (u : Lp ℂ 2 μ) :
    q4001CanonicalRealPoisson μ f (fun v => (((‖z v‖ ^ 2 : ℝ)) : ℂ)) u = fderiv ℝ f u (hamVec μ z u) :=
  poisson_real_second μ (fun v => ‖z v‖ ^ 2) f u

theorem gradRe_normSq (z : Lp ℂ 2 μ → ℂ) (u : Lp ℂ 2 μ) (hz : DifferentiableAt ℝ z u) :
    q4001RealGradientRe μ (fun v => (((‖z v‖ ^ 2 : ℝ)) : ℂ)) u =
      (2 * (z u).re) • q4001RealGradientRe μ z u + (2 * (z u).im) • q4001RealGradientIm μ z u := by
  have hre : HasFDerivAt (fun v => (z v).re) (Complex.reCLM.comp (fderiv ℝ z u)) u :=
    Complex.reCLM.hasFDerivAt.comp u hz.hasFDerivAt
  have him : HasFDerivAt (fun v => (z v).im) (Complex.imCLM.comp (fderiv ℝ z u)) u :=
    Complex.imCLM.hasFDerivAt.comp u hz.hasFDerivAt
  have hn : HasFDerivAt (fun v => ‖z v‖ ^ 2)
      ((2 * (z u).re) • Complex.reCLM.comp (fderiv ℝ z u) +
        (2 * (z u).im) • Complex.imCLM.comp (fderiv ℝ z u)) u := by
    have h := (hre.mul hre).add (him.mul him)
    have e : (fun v => ‖z v‖ ^ 2) = fun v => (z v).re * (z v).re + (z v).im * (z v).im := by
      funext v
      rw [Complex.sq_norm, Complex.normSq_apply]
    rw [e]
    convert h using 1
    ext h'
    simp
    ring
  have hg : HasFDerivAt (fun v => (((‖z v‖ ^ 2 : ℝ)) : ℂ))
      (Complex.ofRealCLM.comp ((2 * (z u).re) • Complex.reCLM.comp (fderiv ℝ z u) +
        (2 * (z u).im) • Complex.imCLM.comp (fderiv ℝ z u))) u := Complex.ofRealCLM.hasFDerivAt.comp u hn
  apply ext_of_re_inner
  intro v
  have hg' := congrArg (fun A => A v) hg.fderiv
  simp only [ContinuousLinearMap.comp_apply] at hg'
  rw [LLFPCond_aux_F14_gradRe_inner, hg', inner_add_left, RCLike.real_smul_eq_coe_smul (K := ℂ) (2 * (z u).re),
    RCLike.real_smul_eq_coe_smul (K := ℂ) (2 * (z u).im), inner_smul_left, inner_smul_left]
  simp [LLFPCond_aux_F14_gradRe_inner, LLFPCond_aux_F14_gradIm_inner]

theorem gradRe_conj (z : Lp ℂ 2 μ → ℂ) (u : Lp ℂ 2 μ) (hz : DifferentiableAt ℝ z u) :
    q4001RealGradientRe μ (fun v => conj (z v)) u = q4001RealGradientRe μ z u := by
  have hc : HasFDerivAt (fun v => conj (z v)) ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ z u)) u :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp u hz.hasFDerivAt
  apply ext_of_re_inner
  intro v
  have hc' := congrArg (fun A => A v) hc.fderiv
  simp only [ContinuousLinearMap.comp_apply] at hc'
  rw [LLFPCond_aux_F14_gradRe_inner, LLFPCond_aux_F14_gradRe_inner, hc']
  simp

theorem gradIm_conj (z : Lp ℂ 2 μ → ℂ) (u : Lp ℂ 2 μ) (hz : DifferentiableAt ℝ z u) :
    q4001RealGradientIm μ (fun v => conj (z v)) u = - q4001RealGradientIm μ z u := by
  have hc : HasFDerivAt (fun v => conj (z v)) ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ z u)) u :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp u hz.hasFDerivAt
  apply ext_of_re_inner
  intro v
  have hc' := congrArg (fun A => A v) hc.fderiv
  simp only [ContinuousLinearMap.comp_apply] at hc'
  rw [LLFPCond_aux_F14_gradIm_inner, inner_neg_left, Complex.neg_re, LLFPCond_aux_F14_gradIm_inner, hc']
  simp

/-- `D z_j [X_{|z|^2}(u)] = c z(u)` when `{z_j, z} = 0` and `{z_j, conj z} = c` at `u`. -/
theorem fderiv_hamVec (z zj : Lp ℂ 2 μ → ℂ) (u : Lp ℂ 2 μ) (hz : DifferentiableAt ℝ z u) (c : ℂ)
    (h1 : q4001CanonicalRealPoisson μ zj z u = 0)
    (h2 : q4001CanonicalRealPoisson μ zj (fun v => conj (z v)) u = c) :
    fderiv ℝ zj u (hamVec μ z u) = c * z u := by
  have e1 : -(1 / 2 : ℂ) * (fderiv ℝ zj u (Complex.I • q4001RealGradientRe μ z u) +
      Complex.I * fderiv ℝ zj u (Complex.I • q4001RealGradientIm μ z u)) = 0 := h1
  have e2 : -(1 / 2 : ℂ) * (fderiv ℝ zj u (Complex.I • q4001RealGradientRe μ z u) +
      Complex.I * fderiv ℝ zj u (Complex.I • (- q4001RealGradientIm μ z u))) = c := by
    rw [← h2]
    unfold q4001CanonicalRealPoisson
    rw [gradRe_conj μ z u hz, gradIm_conj μ z u hz]
  set p := q4001RealGradientRe μ z u with hp
  set q := q4001RealGradientIm μ z u with hq
  set A := fderiv ℝ zj u (Complex.I • p) with hA
  set B := fderiv ℝ zj u (Complex.I • q) with hB
  rw [smul_neg, map_neg] at e2
  have hX : hamVec μ z u = (-(z u).re) • (Complex.I • p) + (-(z u).im) • (Complex.I • q) := by
    unfold hamVec
    rw [gradRe_normSq μ z u hz, smul_add, smul_add, smul_comm Complex.I (2 * (z u).re) p,
      smul_comm Complex.I (2 * (z u).im) q, smul_smul, smul_smul]
    congr 2 <;> ring
  rw [hX, map_add, (fderiv ℝ zj u).map_smul, (fderiv ℝ zj u).map_smul, Complex.real_smul, Complex.real_smul]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hz' : z u = ((z u).re : ℂ) + ((z u).im : ℂ) * Complex.I := (Complex.re_add_im (z u)).symm
  rw [← hA, ← hB]
  conv_rhs => rw [hz']
  push_cast
  linear_combination ((z u).re - (z u).im * Complex.I) * e1 + ((z u).re + (z u).im * Complex.I) * e2 -
    (z u).im * B * hI

end generic

end LiebLiniger.FixedPeriod.Conditional.F0015
