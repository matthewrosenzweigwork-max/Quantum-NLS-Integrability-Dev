/-
LLFP-Q5-009, CONDITIONAL node (support-only, not rooted, no ledger credit): Birkhoff-free layer.

Generic facts about the repo's canonical physical bracket `q4001CanonicalRealPoisson` on `L^2(mu; C)`
(`{f, g}(u) = -(1/2) (Df_u[i grad Re g] + i Df_u[i grad Im g])`), no contract field, no period:

* `LLFPCond_aux_Q5009_poisson_comb`: the bracket is COMPLEX-linear in `Dg`: if `Dg(u) = c1 Dg1(u) + c2 Dg2(u)` then
  `{f, g}(u) = c1 {f, g1}(u) + c2 {f, g2}(u)`.
* `..._mul`, `..._pow`, `..._prod`: the Leibniz rule, in the "logarithmic derivative" form used for characters:
  if `{f, g_n}(u) = lam_n g_n(u)` then `{f, prod g_n}(u) = (sum lam_n) prod g_n(u)`.
* `LLFPCond_aux_Q5009_fderiv_split`: for coordinate functions `z_j`, `z_n` with `{z_j, z_n} = 0`, `{z_j, conj z_n} = c`
  one gets `D z_j[i grad Re z_n] = -c` and `D z_j[i grad Im z_n] = -i c`.
-/
import LiebLiniger.FixedPeriod.Conditional.F0015Bracket

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional.Q5009

open MeasureTheory
open LiebLiniger.FixedPeriod.Quantum
open LiebLiniger.FixedPeriod.Conditional.F0014
open LiebLiniger.FixedPeriod.Conditional.F0015
open scoped ComplexConjugate ClosedSubmodule

section generic

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]

/-- `Re Dg(u)[v]` of a complex combination `c1 Dg1 + c2 Dg2`, in terms of the real Riesz gradients. -/
theorem LLFPCond_aux_Q5009_gradRe_comb (g g1 g2 : Lp ℂ 2 μ → ℂ) (u : Lp ℂ 2 μ) (c1 c2 : ℂ)
    (h : fderiv ℝ g u = c1 • fderiv ℝ g1 u + c2 • fderiv ℝ g2 u) :
    q4001RealGradientRe μ g u =
      (c1.re • q4001RealGradientRe μ g1 u - c1.im • q4001RealGradientIm μ g1 u) +
        (c2.re • q4001RealGradientRe μ g2 u - c2.im • q4001RealGradientIm μ g2 u) := by
  apply ext_of_re_inner
  intro v
  have hv : fderiv ℝ g u v = c1 * fderiv ℝ g1 u v + c2 * fderiv ℝ g2 u v := by
    rw [h]; simp
  rw [LLFPCond_aux_F14_gradRe_inner, hv, inner_add_left, inner_sub_left, inner_sub_left,
    RCLike.real_smul_eq_coe_smul (K := ℂ) c1.re, RCLike.real_smul_eq_coe_smul (K := ℂ) c1.im,
    RCLike.real_smul_eq_coe_smul (K := ℂ) c2.re, RCLike.real_smul_eq_coe_smul (K := ℂ) c2.im,
    inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left]
  simp [LLFPCond_aux_F14_gradRe_inner, LLFPCond_aux_F14_gradIm_inner]

theorem LLFPCond_aux_Q5009_gradIm_comb (g g1 g2 : Lp ℂ 2 μ → ℂ) (u : Lp ℂ 2 μ) (c1 c2 : ℂ)
    (h : fderiv ℝ g u = c1 • fderiv ℝ g1 u + c2 • fderiv ℝ g2 u) :
    q4001RealGradientIm μ g u =
      (c1.im • q4001RealGradientRe μ g1 u + c1.re • q4001RealGradientIm μ g1 u) +
        (c2.im • q4001RealGradientRe μ g2 u + c2.re • q4001RealGradientIm μ g2 u) := by
  apply ext_of_re_inner
  intro v
  have hv : fderiv ℝ g u v = c1 * fderiv ℝ g1 u v + c2 * fderiv ℝ g2 u v := by
    rw [h]; simp
  rw [LLFPCond_aux_F14_gradIm_inner, hv, inner_add_left, inner_add_left, inner_add_left,
    RCLike.real_smul_eq_coe_smul (K := ℂ) c1.re, RCLike.real_smul_eq_coe_smul (K := ℂ) c1.im,
    RCLike.real_smul_eq_coe_smul (K := ℂ) c2.re, RCLike.real_smul_eq_coe_smul (K := ℂ) c2.im,
    inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left]
  simp [LLFPCond_aux_F14_gradRe_inner, LLFPCond_aux_F14_gradIm_inner]
  ring

/-- **Complex linearity of the bracket in the second slot**: `Dg(u) = c1 Dg1(u) + c2 Dg2(u)` gives
`{f, g}(u) = c1 {f, g1}(u) + c2 {f, g2}(u)`. -/
theorem LLFPCond_aux_Q5009_poisson_comb (f g g1 g2 : Lp ℂ 2 μ → ℂ) (u : Lp ℂ 2 μ) (c1 c2 : ℂ)
    (h : fderiv ℝ g u = c1 • fderiv ℝ g1 u + c2 • fderiv ℝ g2 u) :
    q4001CanonicalRealPoisson μ f g u =
      c1 * q4001CanonicalRealPoisson μ f g1 u + c2 * q4001CanonicalRealPoisson μ f g2 u := by
  unfold q4001CanonicalRealPoisson
  rw [LLFPCond_aux_Q5009_gradRe_comb μ g g1 g2 u c1 c2 h, LLFPCond_aux_Q5009_gradIm_comb μ g g1 g2 u c1 c2 h]
  simp only [smul_add, smul_sub, map_add, map_sub, smul_comm Complex.I]
  simp only [map_smul, Complex.real_smul]
  set P1 := fderiv ℝ f u (Complex.I • q4001RealGradientRe μ g1 u)
  set Q1 := fderiv ℝ f u (Complex.I • q4001RealGradientIm μ g1 u)
  set P2 := fderiv ℝ f u (Complex.I • q4001RealGradientRe μ g2 u)
  set Q2 := fderiv ℝ f u (Complex.I • q4001RealGradientIm μ g2 u)
  have h1 : c1 = (c1.re : ℂ) + (c1.im : ℂ) * Complex.I := (Complex.re_add_im c1).symm
  have h2 : c2 = (c2.re : ℂ) + (c2.im : ℂ) * Complex.I := (Complex.re_add_im c2).symm
  rw [h1, h2]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.add_im, Complex.mul_im]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  push_cast
  linear_combination (1 / 2 : ℂ) * ((c1.im : ℂ) * Q1 + (c2.im : ℂ) * Q2) * hI

/-- Leibniz rule for the second slot at a point of differentiability. -/
theorem LLFPCond_aux_Q5009_poisson_mul (f g h : Lp ℂ 2 μ → ℂ) (u : Lp ℂ 2 μ)
    (hg : DifferentiableAt ℝ g u) (hh : DifferentiableAt ℝ h u) :
    q4001CanonicalRealPoisson μ f (fun v => g v * h v) u =
      g u * q4001CanonicalRealPoisson μ f h u + h u * q4001CanonicalRealPoisson μ f g u := by
  have hd := (hg.hasFDerivAt.mul hh.hasFDerivAt).fderiv
  exact LLFPCond_aux_Q5009_poisson_comb μ f _ h g u (g u) (h u) hd

/-- The bracket with a constant function vanishes. -/
theorem LLFPCond_aux_Q5009_poisson_const (f : Lp ℂ 2 μ → ℂ) (c : ℂ) (u : Lp ℂ 2 μ) :
    q4001CanonicalRealPoisson μ f (fun _ => c) u = 0 := by
  have h := LLFPCond_aux_Q5009_poisson_comb μ f (fun _ : Lp ℂ 2 μ => c) (fun _ => c) (fun _ => c) u 0 0
    (by ext v; simp)
  simpa using h

/-- Logarithmic-derivative form of the product rule. -/
theorem LLFPCond_aux_Q5009_logd_mul (f g h : Lp ℂ 2 μ → ℂ) (u : Lp ℂ 2 μ) (a b : ℂ)
    (hg : DifferentiableAt ℝ g u) (hh : DifferentiableAt ℝ h u)
    (hga : q4001CanonicalRealPoisson μ f g u = a * g u) (hhb : q4001CanonicalRealPoisson μ f h u = b * h u) :
    q4001CanonicalRealPoisson μ f (fun v => g v * h v) u = (a + b) * (g u * h u) := by
  rw [LLFPCond_aux_Q5009_poisson_mul μ f g h u hg hh, hga, hhb]
  ring

/-- Powers: `{f, g} = a g` gives `{f, g^k} = k a g^k`. -/
theorem LLFPCond_aux_Q5009_logd_pow (f g : Lp ℂ 2 μ → ℂ) (u : Lp ℂ 2 μ) (a : ℂ)
    (hg : DifferentiableAt ℝ g u) (hga : q4001CanonicalRealPoisson μ f g u = a * g u) (k : ℕ) :
    q4001CanonicalRealPoisson μ f (fun v => g v ^ k) u = ((k : ℂ) * a) * g u ^ k := by
  induction k with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    exact LLFPCond_aux_Q5009_poisson_const μ f 1 u
  | succ k ih =>
    have e : (fun v => g v ^ (k + 1)) = fun v => g v ^ k * g v := by
      funext v; rw [pow_succ]
    rw [e, LLFPCond_aux_Q5009_poisson_mul μ f (fun v => g v ^ k) g u (hg.pow k) hg, ih, hga]
    push_cast
    ring

/-- Differentiability and the logarithmic-derivative rule for finite products. -/
theorem LLFPCond_aux_Q5009_logd_prod {ι : Type*} [DecidableEq ι] (f : Lp ℂ 2 μ → ℂ) (g : ι → Lp ℂ 2 μ → ℂ)
    (u : Lp ℂ 2 μ) (a : ι → ℂ) (s : Finset ι)
    (hd : ∀ n ∈ s, DifferentiableAt ℝ (g n) u)
    (hb : ∀ n ∈ s, q4001CanonicalRealPoisson μ f (g n) u = a n * g n u) :
    DifferentiableAt ℝ (fun v => ∏ n ∈ s, g n v) u ∧
      q4001CanonicalRealPoisson μ f (fun v => ∏ n ∈ s, g n v) u = (∑ n ∈ s, a n) * ∏ n ∈ s, g n u := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simp, ?_⟩
    simp [LLFPCond_aux_Q5009_poisson_const μ f 1 u]
  | insert m s hm ih =>
    obtain ⟨ihd, ihb⟩ := ih (fun n hn => hd n (Finset.mem_insert_of_mem hn))
      (fun n hn => hb n (Finset.mem_insert_of_mem hn))
    have hdm := hd m (Finset.mem_insert_self m s)
    have hbm := hb m (Finset.mem_insert_self m s)
    have e : (fun v => ∏ n ∈ insert m s, g n v) = fun v => g m v * ∏ n ∈ s, g n v := by
      funext v; rw [Finset.prod_insert hm]
    refine ⟨?_, ?_⟩
    · rw [e]; exact hdm.mul ihd
    · rw [e, LLFPCond_aux_Q5009_logd_mul μ f (g m) _ u (a m) (∑ n ∈ s, a n) hdm ihd hbm ihb,
        Finset.sum_insert hm, Finset.prod_insert hm]

/-- Skew-symmetric splitting of the coordinate derivatives: with `{z_j, z_n}(u) = 0`, `{z_j, conj z_n}(u) = c`,
`D z_j(u)[i grad Re z_n] = -c` and `D z_j(u)[i grad Im z_n] = -i c`. -/
theorem LLFPCond_aux_Q5009_fderiv_split (zn zj : Lp ℂ 2 μ → ℂ) (u : Lp ℂ 2 μ)
    (hz : DifferentiableAt ℝ zn u) (c : ℂ)
    (h1 : q4001CanonicalRealPoisson μ zj zn u = 0)
    (h2 : q4001CanonicalRealPoisson μ zj (fun v => conj (zn v)) u = c) :
    fderiv ℝ zj u (Complex.I • q4001RealGradientRe μ zn u) = -c ∧
      fderiv ℝ zj u (Complex.I • q4001RealGradientIm μ zn u) = -(Complex.I * c) := by
  have e1 : -(1 / 2 : ℂ) * (fderiv ℝ zj u (Complex.I • q4001RealGradientRe μ zn u) +
      Complex.I * fderiv ℝ zj u (Complex.I • q4001RealGradientIm μ zn u)) = 0 := h1
  have e2 : -(1 / 2 : ℂ) * (fderiv ℝ zj u (Complex.I • q4001RealGradientRe μ zn u) +
      Complex.I * fderiv ℝ zj u (Complex.I • (- q4001RealGradientIm μ zn u))) = c := by
    rw [← h2]
    unfold q4001CanonicalRealPoisson
    rw [gradRe_conj μ zn u hz, gradIm_conj μ zn u hz]
  rw [smul_neg, map_neg] at e2
  set A := fderiv ℝ zj u (Complex.I • q4001RealGradientRe μ zn u)
  set B := fderiv ℝ zj u (Complex.I • q4001RealGradientIm μ zn u)
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  constructor
  · linear_combination (-1 : ℂ) * e1 + (-1 : ℂ) * e2
  · linear_combination Complex.I * e1 - Complex.I * e2 + B * hI

end generic

end LiebLiniger.FixedPeriod.Conditional.Q5009
