import LiebLiniger.FixedPeriod.Quantum.BernsteinDerivativeC1Assembly
import LiebLiniger.FixedPeriod.Quantum.RealMvPolynomialDerivative
import Mathlib.Algebra.BigOperators.Pi

/-! Actual-calculus consumer for Q4-011. The formal polynomial partials from
4fe0 are first bound to genuine Frechet derivatives by the proved polynomial
calculus bridge, then the actual finite-coordinate estimate earns uniform
convergence in operator norm. No derivative identification is assumed.
UNCOMPILED author candidate; provider API and independent audit are pending. -/
set_option autoImplicit false
noncomputable section
open Filter
open scoped BigOperators Topology
namespace LiebLiniger.FixedPeriod.Quantum

private theorem realCube_clm_norm_le_coordinates (d : ℕ)
    (T : (Fin d → ℝ) →L[ℝ] ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hT : ∀ j : Fin d, ‖T (Pi.single j (1 : ℝ))‖ ≤ δ) :
    ‖T‖ ≤ (d : ℝ) * δ := by
  classical
  apply ContinuousLinearMap.opNorm_le_bound T (mul_nonneg (Nat.cast_nonneg d) hδ)
  intro v
  calc
    ‖T v‖ = ‖T (∑ j : Fin d, v j • Pi.single j (1 : ℝ))‖ :=
      congrArg (fun w => ‖T w‖) (_root_.pi_eq_sum_univ' v)
    _ = ‖∑ j : Fin d, v j • T (Pi.single j (1 : ℝ))‖ := by
      rw [map_sum]
      simp only [map_smul]
    _ ≤ ∑ j : Fin d, ‖v j • T (Pi.single j (1 : ℝ))‖ := norm_sum_le _ _
    _ = ∑ j : Fin d, ‖v j‖ * ‖T (Pi.single j (1 : ℝ))‖ := by simp only [norm_smul]
    _ ≤ ∑ j : Fin d, ‖v‖ * δ := Finset.sum_le_sum fun j _ =>
      mul_le_mul (norm_le_pi_norm v j) (hT j) (norm_nonneg _) (norm_nonneg _)
    _ = ((d : ℝ) * δ) * ‖v‖ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

/-- Uniform convergence of the genuine derivative-coordinate vectors of the
SAME approximating polynomials, not merely their formal pderiv expressions. -/
theorem bernstein_uniform_actual_gradient (d : ℕ) (a b : ℝ) (hab : a < b)
    (f : (Fin d → ℝ) → ℝ)
    (hf : ∀ x ∈ bernsteinRealCube d a b, ContDiffAt ℝ 1 f x) :
    TendstoUniformlyOn
      (fun n x => fun j : Fin d =>
        fderiv ℝ (fun y => MvPolynomial.eval y (bernsteinRealCubePolynomial d a b f (n + 1)))
          x (Pi.single j (1 : ℝ)))
      (fun x => fun j : Fin d => fderiv ℝ f x (Pi.single j (1 : ℝ)))
      atTop (bernsteinRealCube d a b) := by
  simpa only [mvPolynomial_fderiv_coordinate] using (bernstein_uniform_C1 d a b hab f hf).2

/-- Whole actual Frechet C1 endpoint: the SAME polynomial values and genuine
Frechet derivatives converge uniformly, the latter in continuous-linear-map
operator norm. Dimension zero and all boundary faces are included. -/
theorem bernstein_uniform_actual_C1 (d : ℕ) (a b : ℝ) (hab : a < b)
    (f : (Fin d → ℝ) → ℝ)
    (hf : ∀ x ∈ bernsteinRealCube d a b, ContDiffAt ℝ 1 f x) :
    TendstoUniformlyOn
      (fun n x => MvPolynomial.eval x (bernsteinRealCubePolynomial d a b f (n + 1)))
      f atTop (bernsteinRealCube d a b) ∧
    TendstoUniformlyOn
      (fun n x => fderiv ℝ
        (fun y => MvPolynomial.eval y (bernsteinRealCubePolynomial d a b f (n + 1))) x)
      (fderiv ℝ f) atTop (bernsteinRealCube d a b) := by
  refine ⟨(bernstein_uniform_C1 d a b hab f hf).1, ?_⟩
  have hgrad := bernstein_uniform_actual_gradient d a b hab f hf
  rw [Metric.tendstoUniformlyOn_iff] at hgrad ⊢
  intro ε hε
  let δ : ℝ := ε / ((d : ℝ) + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  filter_upwards [hgrad δ hδ] with n hn x hx
  let T : (Fin d → ℝ) →L[ℝ] ℝ :=
    fderiv ℝ (fun y => MvPolynomial.eval y (bernsteinRealCubePolynomial d a b f (n + 1))) x -
      fderiv ℝ f x
  have hcoord (j : Fin d) : ‖T (Pi.single j (1 : ℝ))‖ ≤ δ := by
    have hj := (dist_pi_lt_iff hδ).mp (hn x hx) j
    simpa only [T, ContinuousLinearMap.sub_apply, Real.norm_eq_abs,
      Real.dist_eq, abs_sub_comm] using hj.le
  have hnorm := realCube_clm_norm_le_coordinates d T δ hδ.le hcoord
  have hsmall : (d : ℝ) * δ < ε := by
    have hden : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    dsimp only [δ]
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hden).mpr
    nlinarith only [hε]
  have hlt : ‖T‖ < ε := hnorm.trans_lt hsmall
  simpa only [T, dist_eq_norm, norm_sub_rev] using hlt

/-- Actual Frechet C1 convergence on every smaller target cube, including a
collapsed target, using the source positive-width larger normalization cube. -/
theorem bernstein_uniform_actual_C1_on_subcube (d : ℕ) (a b c e : ℝ) (hab : a < b)
    (hac : a ≤ c) (hce : c ≤ e) (heb : e ≤ b)
    (f : (Fin d → ℝ) → ℝ)
    (hf : ∀ x ∈ bernsteinRealCube d a b, ContDiffAt ℝ 1 f x) :
    TendstoUniformlyOn
      (fun n x => MvPolynomial.eval x (bernsteinRealCubePolynomial d a b f (n + 1)))
      f atTop (bernsteinRealCube d c e) ∧
    TendstoUniformlyOn
      (fun n x => fderiv ℝ
        (fun y => MvPolynomial.eval y (bernsteinRealCubePolynomial d a b f (n + 1))) x)
      (fderiv ℝ f) atTop (bernsteinRealCube d c e) := by
  have hsub : bernsteinRealCube d c e ⊆ bernsteinRealCube d a b := by
    intro x hx i hi
    exact ⟨hac.trans (hx i hi).1, (hx i hi).2.trans heb⟩
  have h := bernstein_uniform_actual_C1 d a b hab f hf
  exact ⟨h.1.mono hsub, h.2.mono hsub⟩
end LiebLiniger.FixedPeriod.Quantum
