import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_007FixedSector
import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_009ReuseHilbertRealization

/-! Identification of the accepted A-007 vector with the physical Fourier
contact wave, including the quotient seam and the actual coordinate transport. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace LiebLiniger.FixedPeriod
open LLFP.A009Reuse

variable (L : ℝ) [Fact (0 < L)]

/-- The Ioc and Ico representatives agree even at the contact seam. -/
theorem contactCircleProfile_eq_bethe (k C : ℝ) :
    (fun x => (contactCircleProfile L k C x : ℂ)) =
      bethePhysicalPeriodicProfile L C k := by
  have he : (fun r : ℝ => ((contactCosineProfile k L C r : ℝ) : ℂ)) 0 =
      (fun r : ℝ => ((contactCosineProfile k L C r : ℝ) : ℂ)) (0 + L) := by
    simp only [zero_add]
    exact congrArg Complex.ofReal (contactCosineProfile_endpoints k L C)
  rw [bethePhysicalPeriodicProfile, AddCircle.liftIoc_eq_liftIco he]
  rfl

/-- Equality of actual Hilbert vectors, without a normalization or root assumption. -/
theorem contactTwoParticleLp_eq_bethe (k C : ℝ) :
    contactTwoParticleLp L k C = bethePhysicalTwoParticleLp L C k := by
  apply Lp.ext
  have hc := ContinuousMap.coeFn_toLp (p := 2)
    (volume : Measure (AddCircle L × AddCircle L)) (𝕜 := ℂ)
    (contactTwoParticleContinuous L k C)
  filter_upwards [hc, bethePhysicalTwoParticleLp_ae L C k] with z hz hb
  change contactTwoParticleLp L k C z = _ at hz
  rw [hz, hb]
  change (contactCircleProfile L k C (z.2 - z.1) : ℂ) = _
  exact congrFun (contactCircleProfile_eq_bethe L k C) (z.2 - z.1)

/-- The underlying A-007 symmetric-sector vector is the canonical physical
coordinate transport of exactly the same Bethe L² vector. -/
theorem contactSymmetricSector_coe_eq_bethe_transport (k C : ℝ) :
    (contactSymmetricSector L k C :
      Quantum.ProductL2 (volume : Measure (AddCircle L)) (Fin 2)) =
    (Lp.compMeasurePreservingₗᵢ ℂ
      (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => AddCircle L))
      (measurePreserving_piFinTwo (fun _ : Fin 2 =>
        (volume : Measure (AddCircle L)))))
      (bethePhysicalTwoParticleLp L C k) := by
  change contactFinTwoDirectLp L k C = _
  rw [contactFinTwoDirectLp_eq_transport]
  unfold contactFinTwoLp
  rw [contactTwoParticleLp_eq_bethe]

/-- Positive unit normalization fixes exactly the research amplitude; there
is no extra factorial or probability-Haar factor in the accepted vector. -/
theorem contact_normalized_amplitude_eq_bethe (k C : ℝ)
    (hk : k ∈ Set.Ioo 0 (Real.pi / L)) (hC : 0 < C)
    (hn : ‖contactSymmetricSector L k C‖ = 1) :
    C = bethePhysicalContactAmplitude k L := by
  have hA := bethePhysicalContactAmplitude_pos k L Fact.out hk.1 hk.2
  have hbase : 0 < ‖contactTwoParticleLp L k 1‖ :=
    norm_pos_iff.mpr (contactTwoParticleLp_ne_zero L k hk)
  rw [contactSymmetricSector_norm, contactTwoParticleLp_amplitude,
    norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hC] at hn
  have ha : ‖contactTwoParticleLp L k (bethePhysicalContactAmplitude k L)‖ = 1 := by
    rw [contactTwoParticleLp_eq_bethe]
    exact bethePhysicalTwoParticleLp_norm_one L k Fact.out hk.1 hk.2
  rw [contactTwoParticleLp_amplitude, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hA] at ha
  exact mul_right_cancel₀ (ne_of_gt hbase) (hn.trans ha.symm)

end LiebLiniger.FixedPeriod
