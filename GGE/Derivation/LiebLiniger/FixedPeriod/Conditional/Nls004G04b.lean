import LiebLiniger.FixedPeriod.Conditional.Nls004G04a
import LiebLiniger.FixedPeriod.Conditional.Nls004G03
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! G04 item 2: the literal geometric product Gaussian on the genuine E_s carrier.
The reconstruction is zero off its measurable summability set and preserves every
coordinate almost everywhere. No Cameron–Martin assertion is made here. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped ENNReal BigOperators Topology

namespace LiebLiniger.FixedPeriod.Conditional.Nls004
open NlsGge.Pilot NlsGge.Measure
variable {lo up : ℝ}
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

instance geomEMeasurableSpace (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ) :
    MeasurableSpace (GeomE b d s) := borel (GeomE b d s)

instance geomEBorelSpace (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ) :
    BorelSpace (GeomE b d s) := ⟨rfl⟩

/-- Membership is literal weighted square summability. -/
theorem geomE_membership_iff (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ)
    (z : ℤ → ℂ) :
    z ∈ weightedSubmodule (geomModeWeight b d s) ↔
      Summable (fun n : ℤ => geomModeWeight b d s n * ‖z n‖ ^ 2) := by
  change Memℓp (weightedCoordinates (geomModeWeight b d s) z) 2 ↔ _
  exact weightedCoordinates_mem_l2_iff _ (fun n => (geomModeWeight_pos b d s n).le) z

/-- The coordinate rate cancels exactly in the expected E_s energy. -/
theorem geomModeWeight_div_rate (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ)
    (n : ℤ) : geomModeWeight b d s n / rate b d.val n = jn n ^ (-2 * s) := by
  unfold geomModeWeight
  field_simp [(geomRate_pos b d n).ne']

theorem geomExpectedEnergy (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ) :
    (∫⁻ z : ℤ → ℂ, sequenceEnergy (geomModeWeight b d s) z
      ∂countableComplexGaussian (rate b d.val)) =
      ∑' n : ℤ, ENNReal.ofReal (jn n ^ (-2 * s)) := by
  rw [lintegral_sequenceEnergy _ _ (geomRate_pos b d)
    (fun n => (geomModeWeight_pos b d s n).le)]
  simp only [geomModeWeight_div_rate]

theorem ae_geomSummable (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ)
    (hs : (1 : ℝ) / 2 < s) :
    ∀ᵐ z ∂countableComplexGaussian (rate b d.val),
      Summable (fun n : ℤ => geomModeWeight b d s n * ‖z n‖ ^ 2) := by
  apply ae_sequenceSummable _ _ (geomRate_pos b d)
    (fun n => (geomModeWeight_pos b d s n).le)
  simp only [geomModeWeight_div_rate]
  exact summable_japaneseBracket_sobolev_decay s hs

lemma measurableSet_geomSequenceSupport (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ) :
    MeasurableSet {z : ℤ → ℂ |
      Summable (fun n : ℤ => geomModeWeight b d s n * ‖z n‖ ^ 2)} := by
  exact
    measurableSet_sequenceSummable (geomModeWeight b d s)
      (fun n => (geomModeWeight_pos b d s n).le)

def geomSequenceRealization (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ) (z : ℤ → ℂ) :
    GeomE b d s := by
  classical
  exact if hz : Summable (fun n : ℤ => geomModeWeight b d s n * ‖z n‖ ^ 2) then
    (show NlsGge.Pilot.WeightedHilbert (geomModeWeight b d s) from
      ⟨z, (geomE_membership_iff b d s z).2 hz⟩)
  else 0

lemma geomSequenceRealization_apply (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ) (z : ℤ → ℂ)
    (hz : Summable (fun n : ℤ => geomModeWeight b d s n * ‖z n‖ ^ 2)) (n : ℤ) :
    (show NlsGge.Pilot.WeightedHilbert (geomModeWeight b d s) from
      geomSequenceRealization b d s z) n = z n := by
  simp [geomSequenceRealization, hz]

def geomSequencePartial (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ) (N : ℕ) (z : ℤ → ℂ) :
    GeomE b d s :=
  (NlsGge.Pilot.weightedIsometry (geomModeWeight b d s)).symm
    (∑ n ∈ NlsGge.Pilot.symmetricModes N,
      lp.single 2 n (NlsGge.Pilot.weightedCoordinates (geomModeWeight b d s) z n))

lemma continuous_geomSequencePartial (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ) (N : ℕ) :
    Continuous (geomSequencePartial b d s N) := by
  have hterm (n : ℤ) : Continuous (fun z : ℤ → ℂ =>
      lp.single (E := fun _ : ℤ => ℂ) 2 n
        (NlsGge.Pilot.weightedCoordinates (geomModeWeight b d s) z n)) := by
    have hc : Continuous (fun z : ℤ → ℂ =>
        NlsGge.Pilot.weightedCoordinates (geomModeWeight b d s) z n) :=
      continuous_const.mul (continuous_apply n)
    exact (lp.isometry_single (p := (2 : ℝ≥0∞)) (E := fun _ : ℤ => ℂ) n).continuous.comp hc
  have hsum : Continuous (fun z : ℤ → ℂ =>
      (∑ n ∈ NlsGge.Pilot.symmetricModes N,
        lp.single 2 n
          (NlsGge.Pilot.weightedCoordinates (geomModeWeight b d s) z n) :
        lp (fun _ : ℤ => ℂ) 2)) :=
    continuous_finsetSum (NlsGge.Pilot.symmetricModes N) (fun n _ => hterm n)
  exact (NlsGge.Pilot.weightedIsometry (geomModeWeight b d s)).symm.continuous.comp
    hsum

def geomSequenceApproximation (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ) (N : ℕ) (z : ℤ → ℂ) :
    GeomE b d s := by
  classical
  exact if Summable (fun n : ℤ => geomModeWeight b d s n * ‖z n‖ ^ 2) then
    geomSequencePartial b d s N z else 0

lemma measurable_geomSequenceApproximation (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ) (N : ℕ) :
    Measurable (geomSequenceApproximation b d s N) := by
  classical
  exact Measurable.ite (measurableSet_geomSequenceSupport b d s)
    (continuous_geomSequencePartial b d s N).measurable measurable_const

lemma geomSequenceApproximation_tendsto (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ) (z : ℤ → ℂ) :
    Tendsto (fun N : ℕ => geomSequenceApproximation b d s N z) atTop
      (𝓝 (geomSequenceRealization b d s z)) := by
  classical
  by_cases hz : Summable (fun n : ℤ => geomModeWeight b d s n * ‖z n‖ ^ 2)
  · have heq (N : ℕ) : geomSequencePartial b d s N z =
        NlsGge.Pilot.weightedProjection (geomModeWeight b d s)
          (NlsGge.Pilot.symmetricModes N) (geomSequenceRealization b d s z) := by
      unfold geomSequencePartial NlsGge.Pilot.weightedProjection
      apply congrArg (NlsGge.Pilot.weightedIsometry (geomModeWeight b d s)).symm
      apply Finset.sum_congr rfl
      intro n _
      apply congrArg (lp.single (E := fun _ : ℤ => ℂ) 2 n)
      change NlsGge.Pilot.weightedCoordinates (geomModeWeight b d s) z n =
        NlsGge.Pilot.weightedCoordinates (geomModeWeight b d s)
          (fun j => (show NlsGge.Pilot.WeightedHilbert (geomModeWeight b d s) from
            geomSequenceRealization b d s z) j) n
      unfold NlsGge.Pilot.weightedCoordinates
      exact congrArg (fun value : ℂ =>
        (Real.sqrt (geomModeWeight b d s n) : ℂ) * value)
        (geomSequenceRealization_apply b d s z hz n).symm
    have ht := NlsGge.Pilot.weightedProjection_tendsto (geomModeWeight b d s)
      (show NlsGge.Pilot.WeightedHilbert (geomModeWeight b d s) from
        geomSequenceRealization b d s z)
    have ht' : Tendsto (fun N : ℕ =>
        (show GeomE b d s from
          NlsGge.Pilot.weightedProjection (geomModeWeight b d s)
            (NlsGge.Pilot.symmetricModes N) (geomSequenceRealization b d s z))) atTop
          (𝓝 (geomSequenceRealization b d s z)) := by
      convert! ht using 1
    simpa [geomSequenceApproximation, hz, heq] using
      ht'
  · simpa [geomSequenceApproximation, geomSequenceRealization, hz] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ =>
        (0 : GeomE b d s)) atTop (𝓝 0))

lemma measurable_geomSequenceRealization (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ) :
    Measurable (geomSequenceRealization b d s) :=
  measurable_of_tendsto_metrizable (measurable_geomSequenceApproximation b d s)
    (tendsto_pi_nhds.mpr (geomSequenceApproximation_tendsto b d s))

theorem ae_geomSequenceRealization_coordinates (b : ℝ) (d : BoundedCoefficients lo up)
    (s : ℝ) (hs : (1 : ℝ) / 2 < s) :
    ∀ᵐ z ∂countableComplexGaussian (rate b d.val),
      geomCoordinates b d s (geomSequenceRealization b d s z) = z := by
  filter_upwards [ae_geomSummable b d s hs] with z hz
  funext n
  exact geomSequenceRealization_apply b d s z hz n

/-- The geometric product law realized on E_s with its norm-Borel structure. -/
def gamma (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ) :
    Measure (GeomE b d s) :=
  (countableComplexGaussian (rate b d.val)).map (geomSequenceRealization b d s)

instance gamma_probability (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ) :
    IsProbabilityMeasure (gamma b d s) where
  measure_univ := by
    unfold gamma
    rw [Measure.map_apply (measurable_geomSequenceRealization b d s) MeasurableSet.univ]
    simp

theorem measurable_geomCoordinates (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ) :
    Measurable (geomCoordinates b d s) :=
  Measurable.of_eval (fun n => (geomCoordinate_continuous b d s n).measurable)

/-- The entire coordinate pushforward is the literal infinite product. -/
theorem gamma_coordinates (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ)
    (hs : (1 : ℝ) / 2 < s) :
    (gamma b d s).map (geomCoordinates b d s) =
      countableComplexGaussian (rate b d.val) := by
  unfold gamma
  rw [Measure.map_map (measurable_geomCoordinates b d s)
    (measurable_geomSequenceRealization b d s)]
  exact (Measure.map_congr (ae_geomSequenceRealization_coordinates b d s hs)).trans
    (Measure.map_id)

/-- Every finite coordinate marginal is exactly the G04a Fourier-plane law. -/
theorem gamma_finite_marginal (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ)
    (hs : (1 : ℝ) / 2 < s) (N : ℕ) :
    (gamma b d s).map
      (fun x => fun i : Fin (2 * N + 1) => geomCoordinates b d s x (modeIndex N i)) =
      gammaN b d N := by
  have hm : Measurable (fun z : ℤ → ℂ => fun i : Fin (2 * N + 1) => z (modeIndex N i)) :=
    Measurable.of_eval (fun i => measurable_pi_apply (modeIndex N i))
  change (gamma b d s).map
    ((fun z : ℤ → ℂ => fun i : Fin (2 * N + 1) => z (modeIndex N i)) ∘
      geomCoordinates b d s) = gammaN b d N
  rw [← Measure.map_map hm (measurable_geomCoordinates b d s), gamma_coordinates b d s hs]
  exact countableComplexGaussian_map_modes N (rate b d.val)

/-- Taking the actual orthogonal cutoff first gives the same finite-plane law. -/
theorem gamma_projection_marginal (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ)
    (hs : (1 : ℝ) / 2 < s) (N : ℕ) :
    (gamma b d s).map (fun x => fun i : Fin (2 * N + 1) =>
      geomCoordinates b d s (geomProjection b d s N x) (modeIndex N i)) =
      gammaN b d N := by
  have heq : (fun x : GeomE b d s => fun i : Fin (2 * N + 1) =>
      geomCoordinates b d s (geomProjection b d s N x) (modeIndex N i)) =
      (fun x => fun i : Fin (2 * N + 1) => geomCoordinates b d s x (modeIndex N i)) := by
    funext x i
    rw [geomProjection_apply]
    have hi : modeIndex N i ∈ symmetricModes N :=
      (geom_mem_symmetricModes N _).2 (abs_le.mpr (modeIndex_bounds N i))
    exact ite_eq_left hi
  rw [heq]
  exact gamma_finite_marginal b d s hs N

/-- All real Sobolev orders, under the raw coordinate product. -/
theorem ae_geomProduct_sobolev {b : ℝ} (hb : 0 < b)
    (d : BoundedCoefficients lo up) (r : ℝ) :
    ∀ᵐ z ∂countableComplexGaussian (rate b d.val), SobolevSquareSummable r z := by
  exact ae_sequenceSummable _ _ (geomRate_pos b d)
    (fun n => Real.rpow_nonneg (japaneseBracket_pos n).le _)
    (summable_reciprocal_rate hb d.property.1 d.property.2.1 (2 * r) d)

theorem measurableSet_geomSobolev (b : ℝ) (d : BoundedCoefficients lo up)
    (s r : ℝ) :
    MeasurableSet {x : GeomE b d s | SobolevSquareSummable r (geomCoordinates b d s x)} :=
  (measurableSet_sequenceSummable (fun n => japaneseBracket n ^ (2 * r))
    (fun n => Real.rpow_nonneg (japaneseBracket_pos n).le _)).preimage
      (measurable_geomCoordinates b d s)

theorem ae_gamma_sobolev {b : ℝ} (hb : 0 < b) (d : BoundedCoefficients lo up)
    (s : ℝ) (hs : (1 : ℝ) / 2 < s) (r : ℝ) :
    ∀ᵐ x ∂gamma b d s, SobolevSquareSummable r (geomCoordinates b d s x) := by
  have h := ae_geomProduct_sobolev hb d r
  rw [← gamma_coordinates b d s hs] at h
  exact ae_of_ae_map (measurable_geomCoordinates b d s).aemeasurable h

/-- Probability one in the manuscript's Prop-defined real-order h^r set. -/
theorem gamma_sobolev_measure_one {b : ℝ} (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) (hs : (1 : ℝ) / 2 < s) (r : ℝ) :
    gamma b d s {x | SobolevSquareSummable r (geomCoordinates b d s x)} = 1 :=
  (mem_ae_iff_prob_eq_one (measurableSet_geomSobolev b d s r)).mp
    (ae_gamma_sobolev hb d s hs r)

/-- One full-measure set supports every real order simultaneously. -/
theorem ae_gamma_everyRealSobolev {b : ℝ} (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) (hs : (1 : ℝ) / 2 < s) :
    ∀ᵐ x ∂gamma b d s, ∀ r : ℝ, SobolevSquareSummable r (geomCoordinates b d s x) := by
  have hall : ∀ᵐ x ∂gamma b d s, ∀ m : ℕ,
      SobolevSquareSummable (m : ℝ) (geomCoordinates b d s x) := by
    rw [ae_all_iff]
    exact fun m => ae_gamma_sobolev hb d s hs m
  filter_upwards [hall] with x hx
  intro r
  obtain ⟨m, hm⟩ := exists_nat_ge r
  exact sobolevSquareSummable_restrict r (m : ℝ) hm _ (hx m)

end LiebLiniger.FixedPeriod.Conditional.Nls004
