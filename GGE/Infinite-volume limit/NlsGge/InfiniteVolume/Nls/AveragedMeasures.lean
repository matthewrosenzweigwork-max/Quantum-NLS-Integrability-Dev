import NlsGge.InfiniteVolume.Nls.Classes
import NlsGge.Probability.LocalPositiveMeasures
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Time measures on the local-energy-integrability locus

CP7 DEF-NS-AVERAGE-MEASURES. The source domain is part of the carrier;
local finiteness follows from local space-time integrability by Tonelli.
`N : ℕ` represents the positive integer radius `N + 1`.
-/

noncomputable section
open scoped ENNReal NNReal Topology
open MeasureTheory

namespace NlsGge.InfiniteVolume.Nls

private def centeredTimeMeasure (D : ℝ × ℝ → ℝ≥0∞) (N : ℕ) : Measure ℝ :=
  volume.withDensity (fun t : ℝ =>
    (ENNReal.ofReal (2 * ((N : ℝ) + 1)))⁻¹ *
      ∫⁻ x in Set.Icc (-((N : ℝ) + 1)) ((N : ℝ) + 1), D (t, x))

private lemma centeredTimeMeasure_apply (D : ℝ × ℝ → ℝ≥0∞)
    (hD : LocalEnergyIntegrable D) (N : ℕ) (B : Set ℝ) (hB : MeasurableSet B) :
    centeredTimeMeasure D N B =
      (ENNReal.ofReal (2 * ((N : ℝ) + 1)))⁻¹ *
        ∫⁻ t in B, ∫⁻ x in Set.Icc (-((N : ℝ) + 1)) ((N : ℝ) + 1), D (t, x) := by
  have hprod : AEMeasurable D ((volume : Measure ℝ).prod volume) := by
    simpa only [← Measure.volume_eq_prod] using hD.1
  have hrestrict := hprod.restrict
    (s := Set.univ ×ˢ Set.Icc (-((N : ℝ) + 1)) ((N : ℝ) + 1))
  rw [← Measure.prod_restrict, Measure.restrict_univ] at hrestrict
  rw [centeredTimeMeasure, withDensity_apply _ hB,
    lintegral_const_mul'' _ hrestrict.lintegral_prod_right'.restrict]

private lemma centeredTimeMeasure_finite (D : ℝ × ℝ → ℝ≥0∞)
    (hD : LocalEnergyIntegrable D) (N : ℕ) :
    IsFiniteMeasureOnCompacts (centeredTimeMeasure D N) := by
  constructor
  intro K hK
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hr
  let R : ℝ := max (max r ((N : ℝ) + 1)) 1
  have hrR : r ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hNR : (N : ℝ) + 1 ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hsubset : K ×ˢ Set.Icc (-((N : ℝ) + 1)) ((N : ℝ) + 1) ⊆
      Set.Icc (-R, -R) (R, R) := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    exact ⟨⟨(neg_le_neg hrR).trans (hr ht).1,
      (neg_le_neg hNR).trans hx.1⟩,
      ⟨(hr ht).2.trans hrR, hx.2.trans hNR⟩⟩
  have hprod : AEMeasurable D ((volume : Measure ℝ).prod volume) := by
    simpa only [← Measure.volume_eq_prod] using hD.1
  have hfinite :
      (∫⁻ t in K, ∫⁻ x in Set.Icc (-((N : ℝ) + 1)) ((N : ℝ) + 1), D (t, x)) < ⊤ := by
    rw [← setLIntegral_prod D hprod.restrict, ← Measure.volume_eq_prod]
    exact (lintegral_mono_set hsubset).trans_lt (hD.2 R hR)
  rw [centeredTimeMeasure_apply D hD N K hK.isClosed.measurableSet]
  exact ENNReal.mul_lt_top
    (lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr (by positivity))) hfinite

/-- Smooth paths whose positive energy is locally integrable in space-time.
No equation, stationarity, or growth restriction is included. -/
def EnergyIntegrablePath (p a b : ℝ) :=
  {u : SmoothNlsPath // LocalEnergyIntegrable
    (fun z : ℝ × ℝ => PositiveEnergy.energy p a b (evaluate z.1 u) z.2)}

/-- The source's locally finite averaged time measure at integer radius `N+1`.
Its carrier requires the exact local-energy-integrability domain. -/
def averagedEnergyMeasure (p a b : ℝ) (u : EnergyIntegrablePath p a b) (N : ℕ) :
    Probability.LocalPositiveMeasure :=
  ⟨centeredTimeMeasure
    (fun z => PositiveEnergy.energy p a b (evaluate z.1 u.1) z.2) N,
    centeredTimeMeasure_finite _ u.2 N⟩

/-- The defining formula on each real-time Borel set. -/
theorem averagedEnergyMeasure_apply (p a b : ℝ) (u : EnergyIntegrablePath p a b)
    (N : ℕ) (B : Set ℝ) (hB : MeasurableSet B) :
    (averagedEnergyMeasure p a b u N).1 B =
      (ENNReal.ofReal (2 * ((N : ℝ) + 1)))⁻¹ *
        ∫⁻ t in B, ∫⁻ x in Set.Icc (-((N : ℝ) + 1)) ((N : ℝ) + 1),
          PositiveEnergy.energy p a b (evaluate t u.1) x :=
  centeredTimeMeasure_apply _ u.2 N B hB

/-- Local finiteness is derived from the domain, rather than added to a class. -/
theorem averagedEnergyMeasure_isFiniteMeasureOnCompacts (p a b : ℝ)
    (u : EnergyIntegrablePath p a b) (N : ℕ) :
    IsFiniteMeasureOnCompacts (averagedEnergyMeasure p a b u N).1 :=
  (averagedEnergyMeasure p a b u N).2

/-- Every averaged time measure is absolutely continuous with respect to time
Lebesgue measure. This does not assert the same of an arbitrary vague limit. -/
theorem averagedEnergyMeasure_absolutelyContinuous (p a b : ℝ)
    (u : EnergyIntegrablePath p a b) (N : ℕ) :
    (averagedEnergyMeasure p a b u N).1 ≪ volume :=
  withDensity_absolutelyContinuous _ _

end NlsGge.InfiniteVolume.Nls
