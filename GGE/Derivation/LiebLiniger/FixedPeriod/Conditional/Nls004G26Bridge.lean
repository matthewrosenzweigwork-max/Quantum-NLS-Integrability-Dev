import LiebLiniger.FixedPeriod.Conditional.Nls004G26Defs
import NlsGge.Birkhoff.F09Limit38

/-!
# NLS-004 G26g (i), (ii): bridges between the period-one physical carriers (SUPPORT-ONLY, author Nls004G26g)

Part (iii) (the `EENN` form) is not in this file.

* (i) `physicalHaarL2Equiv_periodFourierFieldL2_one`: at period one the Haar image of the physical-volume
  finite Fourier field `periodFourierFieldL2 1 N w` is the NLS finite plane field `planeL2 N w`
  (`FourierField 1 N w` of the plan). With `periodRescaledPhysicalPotential_periodFourierFieldL2` (G26J) this gives
  `G25_SL L (FourierField L N z) = FourierField 1 N (√L z)` (see `G25_SL_periodFourierFieldL2`).
* (ii) `nuWN38_eq_map_nuN_one`: the NLS law `nuWN38 c N` equals `(nuN 1 c.val N).map (planeL2 N)`; the
  supporting identities `geomEnergy_one`, `rawZ_one` identify the geometric energy and raw integral at `b = 1`
  with `fullEnergy38` and `fullPartition38`.
-/

set_option autoImplicit false
noncomputable section

namespace LiebLiniger.FixedPeriod.Conditional.Nls004

open MeasureTheory NlsGge NlsGge.Pilot NlsGge.Weights NlsGge.HierarchyRiccati.Core NlsGge.Birkhoff
open LiebLiniger.FixedPeriod.Quantum
open scoped ENNReal

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- **G26g (i).** The Haar image of the period-one physical-volume Fourier field is the NLS plane field. -/
theorem physicalHaarL2Equiv_periodFourierFieldL2_one (N : ℕ) (w : FourierPlane N) :
    physicalHaarL2Equiv 1 (periodFourierFieldL2 1 N w) = planeL2 N w := by
  apply Lp.ext
  have hae : MeasureTheory.ae (volume : Measure (AddCircle (1 : ℝ))) =
      MeasureTheory.ae (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))) :=
    congrArg (fun μ : Measure (AddCircle (1 : ℝ)) => MeasureTheory.ae μ) periodOne_volume_eq_haar
  have h2 := periodFourierFieldL2_coeFn_ae 1 N w
  rw [hae] at h2
  filter_upwards [physicalHaarL2Equiv_coeFn 1 (periodFourierFieldL2 1 N w), h2,
    planeL2_ae N w] with x h1 h3 h4
  refine h1.trans ?_
  rw [h3]
  refine Eq.trans ?_ h4.symm
  simp only [planeField, Real.sqrt_one, Complex.ofReal_one, inv_one, one_mul]

/-- The `G25_SL` form: the unit-period physical-volume image of the period-`L` Fourier field. -/
theorem G25_SL_periodFourierFieldL2 (L : ℝ) [Fact (0 < L)] (N : ℕ) (z : FourierPlane N) :
    physicalHaarL2Equiv 1 (G25_SL L (periodFourierFieldL2 L N z)) =
      planeL2 N (fun i => (Real.sqrt L : ℂ) * z i) := by
  rw [G25_SL, (physicalHaarL2Equiv 1).apply_symm_apply,
    periodRescaledPhysicalPotential_periodFourierFieldL2]

/-- At `b = 1` the geometric energy is the NLS full energy. -/
theorem geomEnergy_one {lo up : ℝ} (c : BoundedCoefficients lo up) (N : ℕ) (z : FourierPlane N) :
    geomEnergy 1 c.val N z = fullEnergy38 c N z := by
  unfold geomEnergy geomEnergyTerm fullEnergy38 alpha
  simp

/-- At `b = 1` the geometric raw integral is the NLS full partition function. -/
theorem rawZ_one {lo up : ℝ} (c : BoundedCoefficients lo up) (N : ℕ) :
    rawZ 1 c.val N = fullPartition38 c N := by
  unfold rawZ fullPartition38
  simp only [geomEnergy_one]

/-- **G26g (ii).** The NLS law `ν_{W,N}` is the image of the geometric plane law at `b = 1`. -/
theorem nuWN38_eq_map_nuN_one {lo up : ℝ} (c : BoundedCoefficients lo up) (N : ℕ) :
    nuWN38 c N = (nuN 1 c.val N).map (planeL2 N) := by
  have hZ := fullPartition38_pos c N
  have hden : Measurable (fun z : FourierPlane N => ENNReal.ofReal (Real.exp (-fullEnergy38 c N z))) :=
    (continuous_fullEnergy38 c N).neg.rexp.measurable.ennreal_ofReal
  have hinner : nuN 1 c.val N =
      ENNReal.ofReal (1 / fullPartition38 c N) •
        (planeVolume N).withDensity (fun z => ENNReal.ofReal (Real.exp (-fullEnergy38 c N z))) := by
    rw [nuN_def, ← withDensity_smul _ hden]
    congr 1
    funext z
    simp only [geomEnergy_one, rawZ_one, Pi.smul_apply, smul_eq_mul]
    rw [← ENNReal.ofReal_mul (one_div_pos.2 hZ).le, one_div_mul_eq_div]
  rw [hinner, Measure.map_smul]
  · rfl
  · exact (measurableEmbedding_planeL2_38 N).measurable.aemeasurable

end LiebLiniger.FixedPeriod.Conditional.Nls004

end
