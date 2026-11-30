import NlsGge.InfiniteVolume.Nls.BorelClassVagueTools
import NlsGge.InfiniteVolume.Nls.AveragedMeasures
import NlsGge.InfiniteVolume.Nls.BorelClassEnergy

/-!
# NS-07 helper: unnormalized windowed time measures

`winMeasure G r y` is `t ↦ ∫_{[y-r,y+r]} G(t,x) dx` as a measure in time (no normalization).  The
admitted averaged measure at radius `N+1` is its rescaling by `1/(2(N+1))` (window centered at `0`).
Nested windows give nested measures, which is the squeezing device of proof:NS-07.
-/

noncomputable section
open scoped ENNReal NNReal Topology CompactlySupported
open MeasureTheory Filter NlsGge.InfiniteVolume

namespace NlsGge.InfiniteVolume.Nls

/-- Time measure with density `t ↦ ∫_{[y-r,y+r]} G(t,x) dx`. -/
def winMeasure (G : ℝ × ℝ → ℝ≥0∞) (r y : ℝ) : Measure ℝ :=
  volume.withDensity (fun t : ℝ => ∫⁻ x in Set.Icc (y - r) (y + r), G (t, x))

/-- The normalizing constant `1/(2r)` as a nonnegative real. -/
def avgCoeff (r : ℝ) : ℝ≥0 := Real.toNNReal (1 / (2 * r))

theorem winMeasure_apply (G : ℝ × ℝ → ℝ≥0∞) (r y : ℝ) (B : Set ℝ) (hB : MeasurableSet B) :
    winMeasure G r y B = ∫⁻ t in B, ∫⁻ x in Set.Icc (y - r) (y + r), G (t, x) :=
  withDensity_apply _ hB

theorem winMeasure_mono (G : ℝ × ℝ → ℝ≥0∞) {r y r' y' : ℝ}
    (h : Set.Icc (y - r) (y + r) ⊆ Set.Icc (y' - r') (y' + r')) :
    winMeasure G r y ≤ winMeasure G r' y' := by
  refine Measure.le_iff.mpr fun B hB => ?_
  rw [winMeasure_apply _ _ _ _ hB, winMeasure_apply _ _ _ _ hB]
  exact lintegral_mono fun t => lintegral_mono_set h

theorem winMeasure_isFiniteMeasureOnCompacts (G : ℝ × ℝ → ℝ≥0∞) (hG : LocalEnergyIntegrable G)
    (r y : ℝ) : IsFiniteMeasureOnCompacts (winMeasure G r y) := by
  constructor
  intro K hK
  obtain ⟨ρ, hρ⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hρ
  let R : ℝ := max (max ρ (|y| + |r|)) 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hρR : ρ ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hyR : |y| + |r| ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have hsubset : K ×ˢ Set.Icc (y - r) (y + r) ⊆ Set.Icc (-R, -R) (R, R) := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    have h1 := abs_le.mp (show |y| ≤ R by linarith [abs_nonneg r])
    have h2 : |r| ≤ R := by linarith [abs_nonneg y]
    have h3 := abs_le.mp h2
    refine ⟨⟨(neg_le_neg hρR).trans (hρ ht).1, ?_⟩, ⟨(hρ ht).2.trans hρR, ?_⟩⟩
    · have := hx.1
      linarith [h1.1, h1.2, h3.1, h3.2, abs_nonneg y, abs_nonneg r, neg_abs_le y, le_abs_self r, neg_abs_le r, le_abs_self y]
    · have := hx.2
      linarith [h1.1, h1.2, h3.1, h3.2, abs_nonneg y, abs_nonneg r, neg_abs_le y, le_abs_self r, neg_abs_le r, le_abs_self y]
  have hprod : AEMeasurable G ((volume : Measure ℝ).prod volume) := by
    simpa only [← Measure.volume_eq_prod] using hG.1
  rw [winMeasure_apply _ _ _ _ hK.isClosed.measurableSet]
  calc ∫⁻ t in K, ∫⁻ x in Set.Icc (y - r) (y + r), G (t, x)
      = ∫⁻ z in K ×ˢ Set.Icc (y - r) (y + r), G z := (setLIntegral_prod G hprod.restrict).symm
    _ ≤ ∫⁻ z in Set.Icc (-R, -R) (R, R), G z := by
        exact lintegral_mono_set hsubset
    _ < ⊤ := hG.2 R hR

theorem avgCoeff_coe (r : ℝ) (hr : 0 < r) :
    ((avgCoeff r : ℝ≥0) : ℝ≥0∞) = (ENNReal.ofReal (2 * r))⁻¹ := by
  show ENNReal.ofReal (1 / (2 * r)) = _
  rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity)]

theorem averagedEnergyMeasure_eq (p a b : ℝ) (u : EnergyIntegrablePath p a b) (N : ℕ) :
    (averagedEnergyMeasure p a b u N).1 =
      avgCoeff ((N : ℝ) + 1) • winMeasure
        (fun z => PositiveEnergy.energy p a b (evaluate z.1 u.1) z.2) ((N : ℝ) + 1) 0 := by
  refine Measure.ext fun B hB => ?_
  rw [averagedEnergyMeasure_apply p a b u N B hB, Measure.smul_apply, ENNReal.smul_def,
    winMeasure_apply _ _ _ _ hB, avgCoeff_coe _ (by positivity)]
  simp only [zero_sub, zero_add]
  rfl

end NlsGge.InfiniteVolume.Nls
