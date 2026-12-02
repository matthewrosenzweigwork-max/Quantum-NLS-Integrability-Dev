import LiebLiniger.FixedPeriod.Conditional.Nls004G05Majorant

/-!
# NLS-004 G05 P2: continuity and locally uniform convergence (SUPPORT-ONLY, author Nls004G05Impl)

Geometric twins of `continuous_fullEnergy38` and `tendstoLocallyUniformly_fullEnergy38`: the same
ball-of-radius-one majorant data, with `K'` replaced by `b * K'` in the majorant of
`geomTerm_le_majorant`. No hypothesis is added; `N = 0` is covered.
-/

set_option autoImplicit false
noncomputable section

namespace LiebLiniger.FixedPeriod.Conditional.Nls004

open NlsGge NlsGge.Pilot NlsGge.HierarchyRiccati.Core Filter

/-- The geometric energy is continuous on every finite plane. -/
theorem continuous_geomEnergy (lo up b : ℝ) (hb : 0 < b) (hlo : 0 < lo) (hlu : lo ≤ up)
    (d : BoundedCoefficients lo up) (N : ℕ) :
    Continuous fun z : FourierPlane N => geomEnergy b d.val N z := by
  rw [continuous_iff_continuousAt]
  intro z₀
  set A' : ℝ := (2 * N + 1) * (‖z₀‖ + 1)
  set K' : ℝ := max 1 (max (2 * Real.pi * N) A')
  have hon : ContinuousOn (fun z : FourierPlane N => geomEnergy b d.val N z)
      (Metric.ball z₀ 1) := by
    unfold geomEnergy
    refine continuousOn_tsum (u := fun j : ℕ =>
        up * A' ^ 2 * Real.exp (8 * (b * K')) * ((8 * (b * K')) ^ j / (j.factorial : ℝ)))
      (fun j => ?_) (summable_majorant38 up A' (b * K')) (fun j z hz => ?_)
    · exact (continuous_const.mul (continuous_localCharge38 N j)).continuousOn
    · rw [Real.norm_eq_abs]
      exact geomTerm_le_majorant lo up b hb hlo hlu d N z j A' K'
        (planeAmp38_le_of_ball z₀ z hz) (planeK38_mono N z A' (planeAmp38_le_of_ball z₀ z hz))
  exact hon.continuousAt (Metric.ball_mem_nhds z₀ one_pos)

/-- Locally uniform convergence of the geometric energy series on each finite plane. -/
theorem tendstoLocallyUniformly_geomEnergy (lo up b : ℝ) (hb : 0 < b) (hlo : 0 < lo)
    (hlu : lo ≤ up) (d : BoundedCoefficients lo up) (N : ℕ) :
    TendstoLocallyUniformly
      (fun (M : ℕ) (z : FourierPlane N) => ∑ j ∈ Finset.range M,
        alpha b d.val j * localCharge38 (planeReal N z) j)
      (geomEnergy b d.val N) atTop := by
  refine tendstoLocallyUniformly_of_forall_exists_nhds fun z₀ => ?_
  refine ⟨Metric.ball z₀ 1, Metric.ball_mem_nhds z₀ one_pos, ?_⟩
  set A' : ℝ := (2 * N + 1 : ℝ) * (‖z₀‖ + 1)
  set K' : ℝ := max 1 (max (2 * Real.pi * N) A')
  have hu := summable_majorant38 up A' (b * K')
  refine tendstoUniformlyOn_tsum_nat hu (fun j z hz => ?_)
  rw [Real.norm_eq_abs]
  have hA : planeAmp38 z ≤ A' := planeAmp38_le_of_ball z₀ z hz
  exact geomTerm_le_majorant lo up b hb hlo hlu d N z j A' K' hA (planeK38_mono N z A' hA)

end LiebLiniger.FixedPeriod.Conditional.Nls004

end
