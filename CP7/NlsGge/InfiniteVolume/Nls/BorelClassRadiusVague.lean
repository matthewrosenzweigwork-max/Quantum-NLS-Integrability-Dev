import NlsGge.InfiniteVolume.Nls.BorelClassWindow

/-!
# NS-07 helper: vague convergence along real radii and shifted windows

Adjacent-integer squeezing in the spatial radius (proof:NS-07, spatial shift paragraph), carried
out at the level of measures: the normalized windowed measures at real radius `r` are squeezed
between rescaled integer-radius measures, and the shifted window `[y-r,y+r]` between the centered
windows of radii `r ∓ |y|`.
-/

noncomputable section
open scoped ENNReal NNReal Topology CompactlySupported
open MeasureTheory Filter NlsGge.InfiniteVolume

namespace NlsGge.InfiniteVolume.Nls

theorem smul_le_smul_nn {c : ℝ≥0} {μ ν : Measure ℝ} (h : μ ≤ ν) : c • μ ≤ c • ν := by
  refine Measure.le_iff.mpr fun B hB => ?_
  rw [Measure.smul_apply, Measure.smul_apply, ENNReal.smul_def, ENNReal.smul_def]
  exact mul_le_mul_right (h B) _

theorem avgCoeff_mul (r r' : ℝ) (hr : 0 < r) (hr' : 0 < r') :
    Real.toNNReal (r / r') * avgCoeff r = avgCoeff r' := by
  unfold avgCoeff
  rw [← Real.toNNReal_mul (by positivity)]
  congr 1
  field_simp

theorem vague_nat_of_succ (G : ℝ × ℝ → ℝ≥0∞) (μ : Measure ℝ)
    (h : VagueTo atTop (fun N : ℕ => avgCoeff ((N : ℝ) + 1) • winMeasure G ((N : ℝ) + 1) 0) μ) :
    VagueTo atTop (fun n : ℕ => avgCoeff (n : ℝ) • winMeasure G (n : ℝ) 0) μ := by
  intro φ
  refine (tendsto_add_atTop_iff_nat 1).mp ?_
  simpa only [Nat.cast_add, Nat.cast_one] using h φ

theorem vague_real_of_nat (G : ℝ × ℝ → ℝ≥0∞) (hG : LocalEnergyIntegrable G) (μ : Measure ℝ)
    [IsFiniteMeasureOnCompacts μ]
    (h : VagueTo atTop (fun n : ℕ => avgCoeff (n : ℝ) • winMeasure G (n : ℝ) 0) μ) :
    VagueTo atTop (fun r : ℝ => avgCoeff r • winMeasure G r 0) μ := by
  have hfin : ∀ r y, IsFiniteMeasureOnCompacts (winMeasure G r y) :=
    winMeasure_isFiniteMeasureOnCompacts G hG
  have hfl : Tendsto (fun r : ℝ => ⌊r⌋₊) atTop atTop := tendsto_nat_floor_atTop
  have hc1 : Tendsto (fun r : ℝ => Real.toNNReal ((⌊r⌋₊ : ℝ) / r)) atTop (𝓝 1) := by
    have := (continuous_real_toNNReal.tendsto 1).comp
      (tendsto_nat_floor_div_atTop : Tendsto (fun x : ℝ => (⌊x⌋₊ : ℝ) / x) atTop (𝓝 1))
    simp only [Real.toNNReal_one] at this
    exact this
  have hc2 : Tendsto (fun r : ℝ => Real.toNNReal (((⌊r⌋₊ + 1 : ℕ) : ℝ) / r)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun r : ℝ => 1 / r) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h1 : Tendsto (fun r : ℝ => (⌊r⌋₊ : ℝ) / r + 1 / r) atTop (𝓝 (1 + 0)) :=
      (tendsto_nat_floor_div_atTop : Tendsto (fun x : ℝ => (⌊x⌋₊ : ℝ) / x) atTop (𝓝 1)).add h0
    have := (continuous_real_toNNReal.tendsto (1 + 0)).comp h1
    simp only [add_zero, Real.toNNReal_one] at this
    refine this.congr fun r => ?_
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, add_div]
  have hlo : VagueTo atTop (fun r : ℝ => Real.toNNReal ((⌊r⌋₊ : ℝ) / r) •
      (avgCoeff (⌊r⌋₊ : ℝ) • winMeasure G (⌊r⌋₊ : ℝ) 0)) μ :=
    VagueTo.smul _ hc1 (h.comp _ hfl)
  have hhi : VagueTo atTop (fun r : ℝ => Real.toNNReal (((⌊r⌋₊ + 1 : ℕ) : ℝ) / r) •
      (avgCoeff ((⌊r⌋₊ + 1 : ℕ) : ℝ) • winMeasure G ((⌊r⌋₊ + 1 : ℕ) : ℝ) 0)) μ :=
    VagueTo.smul _ hc2 (h.comp (fun r : ℝ => ⌊r⌋₊ + 1)
      ((tendsto_add_atTop_nat 1).comp hfl))
  refine VagueTo.squeeze (lo := fun r : ℝ => Real.toNNReal ((⌊r⌋₊ : ℝ) / r) •
      (avgCoeff (⌊r⌋₊ : ℝ) • winMeasure G (⌊r⌋₊ : ℝ) 0))
    (hi := fun r : ℝ => Real.toNNReal (((⌊r⌋₊ + 1 : ℕ) : ℝ) / r) •
      (avgCoeff ((⌊r⌋₊ + 1 : ℕ) : ℝ) • winMeasure G ((⌊r⌋₊ + 1 : ℕ) : ℝ) 0))
    (fun r => inferInstance) (fun r => inferInstance) (fun r => inferInstance) ?_ ?_ hlo hhi
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    have hn : (1 : ℝ) ≤ ⌊r⌋₊ := by exact_mod_cast Nat.le_floor (by simpa using hr)
    have hnr : (⌊r⌋₊ : ℝ) ≤ r := Nat.floor_le (by linarith)
    simp only [smul_smul]
    rw [avgCoeff_mul (⌊r⌋₊ : ℝ) r (by linarith) (by linarith)]
    refine smul_le_smul_nn (winMeasure_mono G ?_)
    exact Set.Icc_subset_Icc (by linarith) (by linarith)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    have hn : (1 : ℝ) ≤ ⌊r⌋₊ := by exact_mod_cast Nat.le_floor (by simpa using hr)
    have hrn : r ≤ ((⌊r⌋₊ + 1 : ℕ) : ℝ) := by
      push_cast; exact (Nat.lt_floor_add_one r).le
    simp only [smul_smul]
    rw [avgCoeff_mul (((⌊r⌋₊ + 1 : ℕ) : ℝ)) r (by push_cast; linarith) (by linarith)]
    refine smul_le_smul_nn (winMeasure_mono G ?_)
    exact Set.Icc_subset_Icc (by simpa using (by linarith : (0:ℝ) - ((⌊r⌋₊ + 1 : ℕ) : ℝ) ≤ 0 - r))
      (by simpa using hrn)

theorem vague_window_shift (G : ℝ × ℝ → ℝ≥0∞) (hG : LocalEnergyIntegrable G) (μ : Measure ℝ)
    [IsFiniteMeasureOnCompacts μ]
    (h : VagueTo atTop (fun r : ℝ => avgCoeff r • winMeasure G r 0) μ) (y : ℝ) :
    VagueTo atTop (fun r : ℝ => avgCoeff r • winMeasure G r y) μ := by
  have hfin : ∀ r y, IsFiniteMeasureOnCompacts (winMeasure G r y) :=
    winMeasure_isFiniteMeasureOnCompacts G hG
  have h0 : Tendsto (fun r : ℝ => |y| / r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hc1 : Tendsto (fun r : ℝ => Real.toNNReal ((r - |y|) / r)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun r : ℝ => 1 - |y| / r) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub h0
    have := (continuous_real_toNNReal.tendsto (1 - 0)).comp h1
    simp only [sub_zero, Real.toNNReal_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    simp only [Function.comp_apply]
    congr 1
    field_simp
  have hc2 : Tendsto (fun r : ℝ => Real.toNNReal ((r + |y|) / r)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun r : ℝ => 1 + |y| / r) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add h0
    have := (continuous_real_toNNReal.tendsto (1 + 0)).comp h1
    simp only [add_zero, Real.toNNReal_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    simp only [Function.comp_apply]
    congr 1
    field_simp
  have hlo : VagueTo atTop (fun r : ℝ => Real.toNNReal ((r - |y|) / r) •
      (avgCoeff (r - |y|) • winMeasure G (r - |y|) 0)) μ :=
    VagueTo.smul _ hc1 (h.comp (fun r : ℝ => r - |y|) (tendsto_atTop_add_const_right _ _ tendsto_id))
  have hhi : VagueTo atTop (fun r : ℝ => Real.toNNReal ((r + |y|) / r) •
      (avgCoeff (r + |y|) • winMeasure G (r + |y|) 0)) μ :=
    VagueTo.smul _ hc2 (h.comp (fun r : ℝ => r + |y|) (tendsto_atTop_add_const_right _ _ tendsto_id))
  refine VagueTo.squeeze (lo := fun r : ℝ => Real.toNNReal ((r - |y|) / r) •
      (avgCoeff (r - |y|) • winMeasure G (r - |y|) 0))
    (hi := fun r : ℝ => Real.toNNReal ((r + |y|) / r) •
      (avgCoeff (r + |y|) • winMeasure G (r + |y|) 0))
    (fun r => inferInstance) (fun r => inferInstance) (fun r => inferInstance) ?_ ?_ hlo hhi
  · filter_upwards [eventually_gt_atTop (|y|)] with r hr
    have hy := abs_nonneg y
    simp only [smul_smul]
    rw [avgCoeff_mul (r - |y|) r (by linarith) (by linarith)]
    refine smul_le_smul_nn (winMeasure_mono G ?_)
    exact Set.Icc_subset_Icc (by linarith [le_abs_self y]) (by linarith [neg_abs_le y])
  · filter_upwards [eventually_gt_atTop (|y|)] with r hr
    have hy := abs_nonneg y
    simp only [smul_smul]
    rw [avgCoeff_mul (r + |y|) r (by linarith) (by linarith)]
    refine smul_le_smul_nn (winMeasure_mono G ?_)
    exact Set.Icc_subset_Icc (by linarith [neg_abs_le y]) (by linarith [le_abs_self y])

end NlsGge.InfiniteVolume.Nls
