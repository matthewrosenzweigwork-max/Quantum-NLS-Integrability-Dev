import LiebLiniger.FixedPeriod.Spectral.FiniteEnergy
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Lipschitz

/-! LLFP-S3-013: the literal lower-truncated logarithm and regularized-kernel bound. -/

noncomputable section
open Set MeasureTheory
open scoped NNReal

namespace LiebLiniger.FixedPeriod.VariationalLimitCandidate

/-- Exactly the source logarithm truncated below at log δ. -/
def truncatedLog (δ r : ℝ) : ℝ := Real.log (max r δ)

/-- The source bound is global because max(r,δ) always lies in [δ,∞). -/
theorem truncated_log_lipschitz_global {δ : ℝ} (hδ : 0 < δ) :
    LipschitzWith (⟨δ⁻¹, inv_nonneg.mpr hδ.le⟩ : ℝ≥0) (truncatedLog δ) := by
  have hlog : LipschitzOnWith (⟨δ⁻¹, inv_nonneg.mpr hδ.le⟩ : ℝ≥0) Real.log (Ici δ) := by
    apply (convex_Ici δ).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun x hx => (Real.hasDerivAt_log (ne_of_gt (hδ.trans_le hx))).hasDerivWithinAt)
    intro x hx
    apply NNReal.coe_le_coe.mp
    change ‖x⁻¹‖ ≤ δ⁻¹
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (hδ.le.trans hx))]
    exact inv_anti₀ hδ hx
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hm : dist (max x δ) (max y δ) ≤ dist x y := by
    simpa only [id_eq, NNReal.coe_one, one_mul] using (LipschitzWith.id.max_const δ).dist_le_mul x y
  exact (hlog.dist_le_mul _ (le_max_right x δ) _ (le_max_right y δ)).trans
    (mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr hδ.le))

/-- Exact S3-013 Lipschitz assertion on the nonnegative source separation. -/
theorem truncated_log_lipschitz {δ : ℝ} (hδ : 0 < δ) :
    LipschitzOnWith (⟨1 / δ, one_div_nonneg.mpr hδ.le⟩ : ℝ≥0) (truncatedLog δ) (Ici 0) := by
  simpa only [one_div] using (truncated_log_lipschitz_global hδ).lipschitzOnWith (s := Ici 0)

lemma truncated_log_abs_sub_le {δ : ℝ} (hδ : 0 < δ) (x y : ℝ) :
    |truncatedLog δ x - truncatedLog δ y| ≤ (1 / δ) * |x - y| := by
  simpa only [Real.dist_eq, NNReal.coe_mk, one_div] using! (truncated_log_lipschitz_global hδ).dist_le_mul x y

/-- The regularized logarithmic upper bound includes separation zero. -/
theorem ell_le_truncated_log {ε r : ℝ} (hε : 0 < ε) (hr : 0 ≤ r) (δ : ℝ) :
    ell ε r ≤ truncatedLog δ (r + ε) := by
  exact (ell_le_log_add hε hr).trans
    (Real.log_le_log (add_pos_of_nonneg_of_pos hr hε) (le_max_left (r + ε) δ))

end LiebLiniger.FixedPeriod.VariationalLimitCandidate
