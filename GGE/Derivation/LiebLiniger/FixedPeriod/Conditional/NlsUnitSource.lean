import LiebLiniger.FixedPeriod.Conditional.NlsUnitCarrier

/-! Source-object identities and finiteness for the unit-period supporting result. -/

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology BigOperators
open NlsGge.Pilot NlsGge.Measure NlsGge.Weights NlsGge.Sobolev38
open NlsGge.Birkhoff NlsGge.HierarchyRiccati.Core NlsGge.SpectralFoundations
open NlsGge.ThirdConsultation

namespace LiebLiniger.FixedPeriod.Conditional.NlsUnit

/-- The complete nonnegative energy, before conversion to a real number. -/
def unitEnergyENN {lo up : ℝ} (c : BoundedCoefficients lo up) (N : ℕ)
    (z : FourierPlane N) : ℝ≥0∞ :=
  ∑' j : ℕ, ENNReal.ofReal (c.val j / (j.factorial : ℝ) ^ 4 *
    localCharge38 (planeReal N z) j)

/-- Summability makes the complete nonnegative series finite. -/
theorem unitEnergyENN_eq {lo up : ℝ} (c : BoundedCoefficients lo up)
    (N : ℕ) (z : FourierPlane N) :
    unitEnergyENN c N z = ENNReal.ofReal (fullEnergy38 c N z) := by
  exact (ENNReal.ofReal_tsum_of_nonneg
    (fun j => mul_nonneg (coeff_nonneg38 c j) (localCharge38_plane_nonneg N z j))
    (fullEnergy38_summable c N z)).symm

theorem unitEnergyENN_ne_top {lo up : ℝ} (c : BoundedCoefficients lo up)
    (N : ℕ) (z : FourierPlane N) : unitEnergyENN c N z ≠ ⊤ := by
  rw [unitEnergyENN_eq]
  exact ENNReal.ofReal_ne_top

/-- The justified finite real energy is precisely the energy in the Fourier law. -/
theorem unitEnergyENN_toReal {lo up : ℝ} (c : BoundedCoefficients lo up)
    (N : ℕ) (z : FourierPlane N) :
    (unitEnergyENN c N z).toReal = fullEnergy38 c N z := by
  rw [unitEnergyENN_eq, ENNReal.toReal_ofReal (fullEnergy38_nonneg c N z)]

/-- Full hierarchy energy equals the doubled-variable spectral energy, with integrability. -/
theorem unit_full_energy_spectral {lo up : ℝ} (c : BoundedCoefficients lo up)
    (N : ℕ) (z : FourierPlane N) :
    Integrable (fun t : ℝ => weight c.val (2 * t) * actualGapHeightE02_38 (planeL2 N z) t) ∧
    fullEnergy38 c N z = (2 / Real.pi) *
      ∫ t : ℝ, weight c.val (2 * t) * actualGapHeightE02_38 (planeL2 N z) t :=
  fullEnergy38_eq_spectral c N z

/-- Every Gaussian coordinate has rate W(2πn), with no omitted zero mode. -/
theorem unit_gaussian_coordinate {lo up : ℝ} (c : BoundedCoefficients lo up) (n : ℤ) :
    (fullWeightSequenceGaussian c.val).map (fun z : ℤ → ℂ => z n) =
      complexGaussian (weight c.val (2 * Real.pi * (n : ℝ))) :=
  fullWeightSequenceGaussian_map_eval c.val n

/-- Each real component has variance 1/(2a), for the same positive rate a. -/
theorem unit_gaussian_component_variance {lo up : ℝ} (c : BoundedCoefficients lo up) (n : ℤ) :
    (componentVariance (weight c.val (2 * Real.pi * (n : ℝ))) : ℝ) =
      1 / (2 * weight c.val (2 * Real.pi * (n : ℝ))) :=
  componentVariance_coe _ (NlsGge.HierarchyRiccati.Core.fullWeightRate_pos38 c n)

/-- On the probability-one source domain the remainder is an absolutely
convergent series of gap differences; the max representative is inactive. -/
theorem unit_gap_remainder_ae {lo up : ℝ} (c : BoundedCoefficients lo up) :
    ∀ᵐ z ∂fullWeightSequenceGaussian c.val,
      Summable (fun n : ℤ => |gapRemainderTermE02_38 (weight c.val) (I.physicalOfSequence z) n|) ∧
      I.sequenceRemainder (weight c.val) z =
        ∑' n : ℤ, gapRemainderTermE02_38 (weight c.val) (I.physicalOfSequence z) n := by
  have hW := weight_continuous38 c.property.1 (coef_bound38 c) (coef_upper38 c)
  filter_upwards [ae_mem_Omega038 lo up c.val c.property.1
    (coef_bound38 c) (coef_upper38 c)] with z hz
  have h := PDE.actualBirkhoffTop38.remainder_tendsto_pathwise38 lo up c.val
    c.property.1 (coef_bound38 c) (coef_upper38 c) z hz isExhaustion_stdExh38
  have heq : (fun n : ℤ => gapRemainderTermE02_38 (weight c.val) (I.physicalOfSequence z) n) =
      fun n : ℤ => remainderSummand38 c.val (PDE.actualBirkhoffTop38.cleanΦinv z) n := by
    funext n
    rw [I.actual_inverse_eq_physicalOfSequence]
    exact (remainderSummand38_eq_gapRemainderTerm c.val hW _ n).symm
  constructor
  · simpa only [← heq, Real.norm_eq_abs] using h.1.norm
  · unfold I.sequenceRemainder I.remainderForWeight
    rw [heq]
    exact max_eq_right h.2.2.2.2

end LiebLiniger.FixedPeriod.Conditional.NlsUnit
