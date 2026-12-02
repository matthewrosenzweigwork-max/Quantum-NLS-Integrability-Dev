import NlsGge.Atomic.T.T011
import NlsGge.ThirdConsultation.I.ActualEnsembleBridge

/-!
Concrete unit-period supporting result for LLFP-NLS-UNIT, using NLS
5f82a1b1c9ff8f6569756bbc4e8d9dca0a573775. This does not install or discharge
an LLFP provider contract. The atomic record's proposed contract has no Lean
fields in this branch. All objects below are the actual NLS objects.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology BigOperators BoundedContinuousFunction
open NlsGge.Pilot NlsGge.Measure NlsGge.Weights NlsGge.Sobolev38
open NlsGge.Birkhoff NlsGge.HierarchyRiccati.Core
open NlsGge.ThirdConsultation NlsGge.ThirdConsultation.Common

namespace LiebLiniger.FixedPeriod.Conditional.NlsUnit

/-- A single auxiliary weighted space; no restriction on the real Sobolev order. -/
theorem unitWindowLower : (1 : ℝ) / 2 < 5 / 8 := by norm_num

theorem unitWindowUpper : (5 / 8 : ℝ) < 3 / 4 := by norm_num

abbrev UnitSobolev (r : ℝ) := SobolevHilbert r

abbrev unitRelativeZ {lo up : ℝ} (c : BoundedCoefficients lo up) :=
  T.relativePartition c

abbrev unitTargetZ {lo up : ℝ} (c : BoundedCoefficients lo up) :=
  I.limitNormalizer (weight c.val)

abbrev unitFourierLawL2 {lo up : ℝ} (c : BoundedCoefficients lo up) :=
  T.fullFourierLaw c

abbrev unitTargetLawL2 {lo up : ℝ} (c : BoundedCoefficients lo up) :=
  I.physicalLaw (weight c.val)

abbrev unitWeightedGaussianRaw {lo up : ℝ} (c : BoundedCoefficients lo up) :=
  I.weightedSequenceLaw (weight c.val)

/-- The real-r Sobolev lift of the actual full-energy Fourier law. -/
def unitFourierLaw {lo up : ℝ} (c : BoundedCoefficients lo up) (r : ℝ) (N : ℕ) :
    Measure (UnitSobolev r) :=
  (T.fullFourierLawE c (5 / 8) N).map (T.ordinarySobolev c (5 / 8) r)

/-- The real-r Sobolev lift of the same physical limiting law. -/
def unitTargetLaw {lo up : ℝ} (c : BoundedCoefficients lo up) (r : ℝ) :
    Measure (UnitSobolev r) :=
  (T.muWE c (5 / 8) unitWindowLower unitWindowUpper).map
    (T.ordinarySobolev c (5 / 8) r)

theorem continuous_unitSobolevMap {lo up : ℝ} (c : BoundedCoefficients lo up) (r : ℝ) :
    Continuous (T.ordinarySobolev c (5 / 8) r) :=
  ((continuous_ofCarrier38 r).comp (continuous_reflCF11_38 r)).comp
    (continuous_eToSob38 c (5 / 8) r)

/-- The weighted lift's finite marginal is exactly the original physical law. -/
theorem unitFourierLawE_map {lo up : ℝ} (c : BoundedCoefficients lo up) (N : ℕ) :
    (T.fullFourierLawE c (5 / 8) N).map (T.physicalInclusion c (5 / 8)) =
      unitFourierLawL2 c N :=
  T.fullFourierLawE_map_fullFourierLaw lo up c (5 / 8) unitWindowLower N

/-- The limiting weighted lift has exactly the I physical marginal. -/
theorem unitTargetLawE_map {lo up : ℝ} (c : BoundedCoefficients lo up) :
    (T.muWE c (5 / 8) unitWindowLower unitWindowUpper).map
      (T.physicalInclusion c (5 / 8)) = unitTargetLawL2 c :=
  T.muWE_map_physicalLaw lo up c (5 / 8) unitWindowLower unitWindowUpper

/-- T-009 supplies positivity before normalization and the free-relative limit. -/
theorem unit_normalizers {lo up : ℝ} (c : BoundedCoefficients lo up) :
    0 < unitTargetZ c ∧
    Tendsto (unitRelativeZ c) atTop (𝓝 (unitTargetZ c)) ∧
    ∃ zmin : ℝ, 0 < zmin ∧ ∀ N : ℕ, zmin ≤ unitRelativeZ c N :=
  T.fullFourier_normalizers_limit_lower lo up c

/-- T-011 as convergence of actual pushforward measures, for every real r ≥ 0. -/
theorem unit_weak_all_fixedSobolev {lo up : ℝ} (c : BoundedCoefficients lo up)
    (r : ℝ) (hr : 0 ≤ r) (F : UnitSobolev r →ᵇ ℝ) :
    Tendsto (fun N => ∫ u, F u ∂unitFourierLaw c r N) atTop
      (𝓝 (∫ u, F u ∂unitTargetLaw c r)) := by
  have hm := (continuous_unitSobolevMap c r).measurable
  simp only [unitFourierLaw, unitTargetLaw,
    integral_map hm.aemeasurable F.continuous.aestronglyMeasurable]
  exact T.fullFourier_weak_all_fixedSobolev lo up c (5 / 8)
    unitWindowLower unitWindowUpper r hr F

/-- The inverse is the actual realized Birkhoff inverse, on raw sequences. -/
theorem unitTargetLawL2_eq_actual_inverse_raw {lo up : ℝ}
    (c : BoundedCoefficients lo up) :
    unitTargetLawL2 c =
      (unitWeightedGaussianRaw c).map PDE.actualBirkhoffTop38.cleanΦinv := by
  unfold unitTargetLawL2 I.physicalLaw
  congr 1
  exact funext (fun z => (I.actual_inverse_eq_physicalOfSequence z).symm)

/-- The source's pointwise inverse on its genuine square-summable domain. -/
theorem unit_inverse_on_L2 (z : NlsGge.GK38.Lib.L2Z) :
    I.physicalOfSequence (z : ℤ → ℂ) = actualPhiInv z := by
  unfold I.physicalOfSequence actualPhiInv
  rw [dite_eq_left (lp.memℓp z)]

/-- Exact Gaussian rates and normalized density, including the source's ae representative. -/
theorem unitWeightedGaussianRaw_density {lo up : ℝ} (c : BoundedCoefficients lo up) :
    unitWeightedGaussianRaw c =
      (countableComplexGaussian (fun n : ℤ => weight c.val (2 * Real.pi * (n : ℝ)))).withDensity
        (fun z => ENNReal.ofReal ((unitTargetZ c)⁻¹ *
          Real.exp (-I.sequenceRemainder (weight c.val) z))) := by
  unfold unitWeightedGaussianRaw I.weightedSequenceLaw gibbsLaw38 Measure.tilted
    unitTargetZ I.limitNormalizer gibbsPartition38
  simp only [div_eq_inv_mul]

/-- The remainder representative agrees almost everywhere with the actual ensemble. -/
theorem unit_remainder_ae {lo up : ℝ} (c : BoundedCoefficients lo up) :
    PDE.actualBirkhoffTop38.Rbar38 c.val =ᵐ[fullWeightSequenceGaussian c.val]
      I.sequenceRemainder (weight c.val) :=
  I.actual_remainder_ae_eq lo up c

/-- The same normalizer and physical law as the concrete PDE realization. -/
theorem unit_actual_ensemble {lo up : ℝ} (c : BoundedCoefficients lo up) :
    PDE.actualBirkhoffTop38.ZW38 c.val = unitTargetZ c ∧
    PDE.actualBirkhoffTop38.muHatW38 c.val = unitWeightedGaussianRaw c ∧
    PDE.actualMuW c.val = unitTargetLawL2 c :=
  ⟨(I.actual_ensemble_eq_I lo up c).1,
    (I.actual_ensemble_eq_I lo up c).2.1,
    (I.actual_ensemble_eq_I lo up c).2.2.1⟩

/-- The ratio uses the full energy integral and all 2N+1 complex free factors. -/
theorem unitRelativeZ_full_energy {lo up : ℝ} (c : BoundedCoefficients lo up) (N : ℕ) :
    unitRelativeZ c N =
      (∫ z, Real.exp (-fullEnergy38 c N z) ∂planeVolume N) /
        (∏ i : Fin (2 * N + 1), Real.pi / fullWeightRate c.val (modeIndex N i)) := rfl

/-- The finite law is literally the normalized full-energy Fourier-plane law. -/
theorem unitFourierLawL2_full_energy {lo up : ℝ} (c : BoundedCoefficients lo up) (N : ℕ) :
    unitFourierLawL2 c N = ENNReal.ofReal (1 / fullPartition38 c N) •
      (((planeVolume N).withDensity
        (fun z => ENNReal.ofReal (Real.exp (-fullEnergy38 c N z)))).map (planeL2 N)) := rfl

/-- Integrability is available for every plane, before using the normalized laws. -/
theorem unit_full_energy_integrable {lo up : ℝ} (c : BoundedCoefficients lo up) (N : ℕ) :
    Integrable (fun z => Real.exp (-fullEnergy38 c N z)) (planeVolume N) :=
  integrable_exp_neg_fullEnergy38 c N

/-- The real energy is the sum of the complete (not charge-truncated) series. -/
theorem unit_full_energy_hasSum {lo up : ℝ} (c : BoundedCoefficients lo up)
    (N : ℕ) (z : FourierPlane N) :
    HasSum (fun j : ℕ => c.val j / (j.factorial : ℝ) ^ 4 *
      localCharge38 (planeReal N z) j) (fullEnergy38 c N z) :=
  (fullEnergy38_summable c N z).hasSum

end LiebLiniger.FixedPeriod.Conditional.NlsUnit
