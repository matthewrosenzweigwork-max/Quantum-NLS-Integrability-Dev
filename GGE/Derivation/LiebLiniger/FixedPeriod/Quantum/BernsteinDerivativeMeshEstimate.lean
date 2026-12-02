import LiebLiniger.FixedPeriod.Quantum.BernsteinRealCube
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.UniformSpace.HeineCantor

/-! The actual uniform mesh-difference estimate needed in Q4-011, earned from
C1 regularity near every point of the closed cube. Ambient differentiability
is used even at cube faces; no unjustified within-derivative extension occurs.
UNCOMPILED author candidate. -/
set_option autoImplicit false
noncomputable section
open Set
open scoped Topology
namespace LiebLiniger.FixedPeriod.Quantum

/-- Uniform first-order remainder estimate on the actual closed cube. The
regularity premise is C1 on a neighborhood of each cube point, matching the
source's slightly-larger-cube condition. -/
theorem bernstein_cube_uniform_taylor_remainder (d : ℕ) (a b : ℝ)
    (f : (Fin d → ℝ) → ℝ)
    (hf : ∀ x ∈ bernsteinRealCube d a b, ContDiffAt ℝ 1 f x) :
    ∀ ε > 0, ∃ δ > 0, ∀ x ∈ bernsteinRealCube d a b,
      ∀ y ∈ bernsteinRealCube d a b, dist x y < δ →
      |f y - f x - fderiv ℝ f x (y - x)| ≤ ε * ‖y - x‖ := by
  have hcompact : IsCompact (bernsteinRealCube d a b) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  have hconvex : Convex ℝ (bernsteinRealCube d a b) :=
    convex_pi (fun _ _ => convex_Icc a b)
  have hDf : ContinuousOn (fderiv ℝ f) (bernsteinRealCube d a b) :=
    fun x hx => ((hf x hx).continuousAt_fderiv one_ne_zero).continuousWithinAt
  have hUC := Metric.uniformContinuousOn_iff.mp (hcompact.uniformContinuousOn_of_continuous hDf)
  intro ε hε
  obtain ⟨δ, hδ, hδD⟩ := hUC ε hε
  refine ⟨δ, hδ, ?_⟩
  intro x hx y hy hxy
  let K := bernsteinRealCube d a b ∩ Metric.closedBall x (dist x y)
  let g : (Fin d → ℝ) → ℝ := fun z => f z - fderiv ℝ f x z
  have hK : Convex ℝ K := hconvex.inter (convex_closedBall x (dist x y))
  have hxK : x ∈ K := ⟨hx, by simp only [Metric.mem_closedBall, dist_self]; exact dist_nonneg⟩
  have hyK : y ∈ K := ⟨hy, by simp only [Metric.mem_closedBall, dist_comm]; exact le_rfl⟩
  have hder (z : Fin d → ℝ) (hz : z ∈ K) :
      HasFDerivWithinAt g (fderiv ℝ f z - fderiv ℝ f x) K z :=
    (((hf z hz.1).differentiableAt_one.hasFDerivAt).sub
      (fderiv ℝ f x).hasFDerivAt).hasFDerivWithinAt
  have hbound (z : Fin d → ℝ) (hz : z ∈ K) :
      ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ ε := by
    have hzx : dist z x < δ :=
      (show dist z x ≤ dist x y from hz.2).trans_lt hxy
    have h := hδD z hz.1 x hx hzx
    simpa only [dist_eq_norm] using h.le
  have h := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hder hbound hK hxK hyK
  have halg : g y - g x = f y - f x - fderiv ℝ f x (y - x) := by
    simp only [g, map_sub]
    ring
  simpa only [halg, Real.norm_eq_abs] using h

private theorem directional_quotient_of_taylor {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (A : E →L[ℝ] ℝ) (K : Set E) (x v : E) (ε δ h : ℝ)
    (hv : ‖v‖ = 1) (hh : 0 < h) (hsmall : h < δ) (hy : x + h • v ∈ K)
    (hR : ∀ y ∈ K, dist x y < δ → |f y - f x - A (y - x)| ≤ ε * ‖y - x‖) :
    |(f (x + h • v) - f x) / h - A v| ≤ ε := by
  have hn : ‖h • v‖ = h := by
    rw [norm_smul, Real.norm_of_nonneg hh.le, hv, mul_one]
  have hd : dist x (x + h • v) < δ := by
    simpa only [dist_eq_norm, sub_add_cancel_left, norm_neg, hn] using hsmall
  have hr : |f (x + h • v) - f x - A ((x + h • v) - x)| ≤
      ε * ‖(x + h • v) - x‖ := hR (x + h • v) hy hd
  simp only [add_sub_cancel_left, map_smul, smul_eq_mul, hn] at hr
  have hid : (f (x + h • v) - f x) / h - A v =
      (f (x + h • v) - f x - h * A v) / h := by
    field_simp [hh.ne']
  rw [hid, abs_div, abs_of_pos hh]
  exact (div_le_iff₀ hh).mpr hr

/-- Uniform forward mesh quotients approximate the genuine coordinate partial
derivative. Both endpoints must lie in the closed cube, as they do for the
actual Bernstein adjacent grid points; no derivative convergence is assumed. -/
theorem bernstein_cube_uniform_coordinate_quotient (d : ℕ) (a b : ℝ)
    (f : (Fin d → ℝ) → ℝ)
    (hf : ∀ x ∈ bernsteinRealCube d a b, ContDiffAt ℝ 1 f x) :
    ∀ ε > 0, ∃ δ > 0, ∀ x ∈ bernsteinRealCube d a b, ∀ j : Fin d,
      ∀ h : ℝ, 0 < h → h < δ → x + h • Pi.single j (1 : ℝ) ∈ bernsteinRealCube d a b →
      |(f (x + h • Pi.single j (1 : ℝ)) - f x) / h -
        fderiv ℝ f x (Pi.single j (1 : ℝ))| ≤ ε := by
  intro ε hε
  obtain ⟨δ, hδ, hδR⟩ := bernstein_cube_uniform_taylor_remainder d a b f hf ε hε
  refine ⟨δ, hδ, ?_⟩
  intro x hx j h hh hsmall hy
  exact directional_quotient_of_taylor f (fderiv ℝ f x) (bernsteinRealCube d a b)
    x (Pi.single j (1 : ℝ)) ε δ h (by rw [Pi.norm_single, norm_one])
    hh hsmall hy (hδR x hx)
end LiebLiniger.FixedPeriod.Quantum
