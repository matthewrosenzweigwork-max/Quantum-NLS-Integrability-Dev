import NlsGge.Signed.FourierPartitionBoundSchurEnergy
import NlsGge.Birkhoff.S04Moments38e
import NlsGge.Spectral.ChargeJensenSobolev38
import NlsGge.Spectral.ActualTraceFormulaE02_38
import NlsGge.Hierarchy.A01Spectral38
import NlsGge.Atomic.I.I010
import NlsGge.Signed.EnsembleTransportSpectral
import NlsGge.Signed.PhysicalPeriodPartitionsUnit

/-! CP7 FP-13 item (4a): the charge-series / height-integral identity for general-sign coefficients with absolutely
summable charge series.  `hasSum_charge_signed` is the signed variant of `I038C.hasSum_charge` in which integrability of
`W(2t) v_u(t)` is DERIVED from `∑ |β_j| Q_j < ∞` instead of being assumed. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped ENNReal ContDiff
open NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.Birkhoff NlsGge.Sobolev38 NlsGge.HierarchyRiccati.Core NlsGge.Schur
open NlsGge.Atomic.I010 (spectralEnergy)

namespace NlsGge.Signed.Periodic

local instance spatialFiniteFP13 : IsFiniteMeasure spatialMeasure := by
  unfold spatialMeasure; infer_instance

theorem chargeFn_eq_local_fp13 (u : PhysicalL2) (hall : ∀ m : ℕ, SobolevSquareSummable (m : ℝ) (physicalFourier u))
    (U : ℝ → ℂ) (hU : ContDiff ℝ ∞ U) (hper : Function.Periodic U 1) (hUu : smoothL2_38 U hU hper = u)
    (m j : ℕ) (hm : 2 ≤ m) (hjm : j ≤ m) :
    chargeFn38 m j u = localCharge38 U j := by
  have hmem : (fun n => physicalFourier u n) ∈ seqSobolev38 (((m - 1 : ℕ) : ℝ)) :=
    (mem_seqSobolev38_iff _ _).2 (hall (m - 1))
  set x : SobolevHilbert ((m - 1 : ℕ) : ℝ) := ofCarrier38 ((m - 1 : ℕ) : ℝ) (physC38 (m - 1) u)
    with hx
  have hsource : ∀ n : ℤ,
      (show WeightedHilbert (sobolevModeWeight ((m - 1 : ℕ) : ℝ)) from x) n =
        physicalFourier (ContinuousMap.toLp 2 spatialMeasure ℂ
          (riccatiSmoothPeriodicLiftContinuousMapRecovery30First U hU.continuous hper)) n := by
    intro n
    have e : (ContinuousMap.toLp 2 spatialMeasure ℂ
          (riccatiSmoothPeriodicLiftContinuousMapRecovery30First U hU.continuous hper) : PhysicalL2) = u :=
      hUu
    rw [e]
    have : x = carrierMk38 ((m - 1 : ℕ) : ℝ) _ hmem := by
      rw [hx]; exact physC38_of_mem (m - 1) u hmem
    rw [this]
    rfl
  rw [show chargeFn38 m j u = chargeSobolev38 m j x from rfl]
  exact chargeSobolev38_smooth m j hm hjm U hU hper x hsource

theorem hasSum_charge_signed (W : ℝ → ℝ) (β : ℕ → ℝ)
    (hW : ∀ r : ℝ, HasSum (fun j : ℕ => β j * r ^ (2 * j)) (W r))
    (u : PhysicalL2) (hall : ∀ m : ℕ, SobolevSquareSummable (m : ℝ) (physicalFourier u))
    (hsumm : Summable (fun j : ℕ => |β j * chargeFn38 (j + 2) j u|)) :
    Integrable (fun t : ℝ => W (2 * t) * actualGapHeightE02_38 u t) ∧
    HasSum (fun j : ℕ => β j * chargeFn38 (j + 2) j u) (spectralEnergy W u) := by
  obtain ⟨U, hU, hper, hUu⟩ := exists_smooth_rep38 u hall
  have hQ : ∀ j, chargeFn38 (j + 2) j u = localCharge38 U j := fun j =>
    chargeFn_eq_local_fp13 u hall U hU hper hUu (j + 2) j (by omega) (by omega)
  have hu1 : SobolevSquareSummable 1 (physicalFourier u) := by simpa using hall 1
  have hae := smoothL2_38_cover_ae U hU hper
  rw [hUu] at hae
  have htr := fun j => actualTraceFormula_E02_38 u hu1 U hU hper hae j
  have hv0 := actualGapHeightE02_38_nonneg u
  have hloc : ∀ j, localCharge38 U j = (2 / Real.pi) * ∫ t : ℝ, (2 * t) ^ (2 * j) * actualGapHeightE02_38 u t :=
    fun j => (htr j).2
  have hG0 : ∀ j t, 0 ≤ (2 * t) ^ (2 * j) * actualGapHeightE02_38 u t := fun j t =>
    mul_nonneg (by rw [pow_mul]; positivity) (hv0 t)
  set F : ℕ → ℝ → ℝ := fun j t => β j * ((2 * t) ^ (2 * j) * actualGapHeightE02_38 u t) with hF
  have hFint : ∀ j, Integrable (F j) := fun j => (htr j).1.const_mul _
  have hnorm : ∀ j, ∫ t, ‖F j t‖ = (Real.pi / 2) * |β j * localCharge38 U j| := by
    intro j
    have : ∀ t, ‖F j t‖ = |β j| * ((2 * t) ^ (2 * j) * actualGapHeightE02_38 u t) := by
      intro t
      show ‖β j * ((2 * t) ^ (2 * j) * actualGapHeightE02_38 u t)‖ = _
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hG0 j t)]
    have hl0 : 0 ≤ localCharge38 U j := by
      rw [hloc j]
      exact mul_nonneg (by positivity) (integral_nonneg (hG0 j))
    simp_rw [this]
    rw [integral_const_mul, abs_mul, abs_of_nonneg hl0, hloc j]
    field_simp
  have hsumm' : Summable (fun j : ℕ => |β j * localCharge38 U j|) := by
    simpa only [hQ] using hsumm
  have hsumN : Summable (fun j : ℕ => ∫ t, ‖F j t‖) := by
    simp_rw [hnorm]; exact hsumm'.mul_left _
  have hpt : ∀ t, HasSum (fun j => F j t) (W (2 * t) * actualGapHeightE02_38 u t) := by
    intro t
    refine ((hW (2 * t)).mul_right (actualGapHeightE02_38 u t)).congr_fun ?_
    intro j; simp only [hF]; ring
  have hsumF := hasSum_integral_of_summable_integral_norm hFint hsumN
  have htsum : (fun t => ∑' j, F j t) = fun t => W (2 * t) * actualGapHeightE02_38 u t :=
    funext fun t => (hpt t).tsum_eq
  rw [htsum] at hsumF
  have hmeas : AEStronglyMeasurable (fun t => W (2 * t) * actualGapHeightE02_38 u t) volume := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n t => ∑ j ∈ Finset.range n, F j t) (fun n => ?_)
      (ae_of_all _ fun t => (hpt t).tendsto_sum_nat)
    have h := Finset.aestronglyMeasurable_sum (Finset.range n) fun j _ => (hFint j).1
    convert h using 1
    funext t
    simp [Finset.sum_apply]
  have hfin : ∑' j, ∫⁻ t, ‖F j t‖ₑ ≠ ⊤ := by
    have hE : ∀ j, ∫⁻ t, ‖F j t‖ₑ = ENNReal.ofReal (∫ t, ‖F j t‖) := fun j => by
      have := ofReal_integral_eq_lintegral_ofReal (hFint j).norm (ae_of_all _ fun _ => norm_nonneg _)
      simp only [ofReal_norm_eq_enorm] at this
      exact this.symm
    simp_rw [hE]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => integral_nonneg fun _ => norm_nonneg _) hsumN]
    exact ENNReal.ofReal_ne_top
  have hint : Integrable (fun t => W (2 * t) * actualGapHeightE02_38 u t) := by
    refine ⟨hmeas, ?_⟩
    unfold HasFiniteIntegral
    calc ∫⁻ t, ‖W (2 * t) * actualGapHeightE02_38 u t‖ₑ
        = ∫⁻ t, ‖∑' j, F j t‖ₑ := by
          refine lintegral_congr fun t => ?_
          rw [(hpt t).tsum_eq]
      _ ≤ ∫⁻ t, ∑' j, ‖F j t‖ₑ := lintegral_mono fun t => enorm_tsum_le_tsum_enorm
      _ = ∑' j, ∫⁻ t, ‖F j t‖ₑ := lintegral_tsum fun j => (hFint j).1.enorm
      _ < ⊤ := lt_top_iff_ne_top.2 hfin
  refine ⟨hint, ?_⟩
  have hB := hsumF.mul_left (2 / Real.pi)
  have e : ∀ j, (2 / Real.pi) * ∫ t, F j t = β j * chargeFn38 (j + 2) j u := by
    intro j
    simp only [hF]
    rw [integral_const_mul, hQ j, hloc j]
    ring
  simp only [e] at hB
  exact hB

open NlsGge.Schur NlsGge.Analysis NlsGge.Signed.EnsembleAux CP7PhysicalPeriodProbe in
theorem smoothL2_planeReal (N : ℕ) (z : FourierPlane N) :
    smoothL2_38 (planeReal N z) (planeReal_smooth38 N z) (planeReal_periodic N z) = planeL2 N z := by
  unfold smoothL2_38 planeL2
  congr 1
  ext x
  simp [riccatiSmoothPeriodicLiftContinuousMapRecovery30First, AddCircle.liftIoc, planeContinuous, planeReal,
    AddCircle.coe_equivIoc]

theorem carrier_eq_planeL2 (N : ℕ) (y : ModeIdx N → ℝ) :
    physicalH1ComplexCarrierToL2Actual22 (embE N y) = planeL2 N (realToPlane N y) := by
  apply physicalFourierL2.injective
  apply lp.ext
  funext k
  rw [physicalFourierL2_apply, physicalFourierL2_apply,
    physicalH1ComplexCarrierToL2Actual22_fourier, physicalFourier_planeL2]
  have hc := embE_coeff N y k
  by_cases hk : k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)
  · rw [dif_pos hk] at hc
    set i : Fin (2 * N + 1) := (eFin N).symm ⟨k, hk⟩ with hi
    have hmi : modeIndex N i = k := by
      have := congrArg Subtype.val ((eFin N).apply_symm_apply ⟨k, hk⟩)
      rw [← hi] at this
      exact this
    have h1 := physicalFourier_planeField N (realToPlane N y) i
    rw [hmi] at h1
    rw [h1]
    show ((embE N y : SchurH1) : ℤ → ℂ) k = _
    rw [hc]
    have he : eFin N i = ⟨k, hk⟩ := (eFin N).apply_symm_apply ⟨k, hk⟩
    simp only [realToPlane, he]
  · rw [dif_neg hk] at hc
    have hout : k < -(N : ℤ) ∨ (N : ℤ) < k := by
      simp only [Finset.mem_Icc, not_and_or, not_le] at hk
      exact hk
    rw [physicalFourier_planeField_outside N _ k hout]
    exact hc

theorem sobolev_all_planeL2 (N : ℕ) (z : FourierPlane N) (m : ℕ) :
    SobolevSquareSummable (m : ℝ) (physicalFourier (planeL2 N z)) := by
  refine summable_of_ne_finset_zero (s := Finset.Icc (-(N : ℤ)) (N : ℤ)) fun n hn => ?_
  have hout : n < -(N : ℤ) ∨ (N : ℤ) < n := by
    simp only [Finset.mem_Icc] at hn
    omega
  have h0 : physicalFourier (planeL2 N z) n = 0 := by
    rw [physicalFourier_planeL2]; exact physicalFourier_planeField_outside N z n hout
  show _ * ‖physicalFourier (planeL2 N z) n‖ ^ 2 = 0
  rw [h0]; simp

open CP7PhysicalPeriodProbe NlsGge.Hierarchy.Positive NlsGge.Signed in
/-- **Charge series = height integral on plane fields** (PlaneSpectralLower item (a)).  For a convex reference `s`
and the Fourier-plane field `u = embE y`, `S(2l) v_u(l)` is integrable and
`E¹_s(u) = ∑_j s_j Q_j(u) = (2/π) ∫ S(2l) v_u(l) dl`, `S = evenSeries s`. -/
theorem plane_energy_eq_height_integral {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {s : ℕ → ℝ}
    (hs : IsConvexReference p b s) (N : ℕ) (y : ModeIdx N → ℝ) :
    Integrable (fun t : ℝ => evenSeries s (2 * t) *
      actualGapHeightE02_38 (physicalH1ComplexCarrierToL2Actual22 (embE N y)) t) ∧
    unitPlaneEnergy s N (realToPlane N y) = (2 / Real.pi) * ∫ t : ℝ, evenSeries s (2 * t) *
      actualGapHeightE02_38 (physicalH1ComplexCarrierToL2Actual22 (embE N y)) t := by
  rw [carrier_eq_planeL2]
  set z := realToPlane N y with hz
  obtain ⟨B, η, hW⟩ := hs
  have hbd : ∀ j, |s j| ≤ B * factorialWeight p b j := hW.2.2.1
  have hall := sobolev_all_planeL2 N z
  have hWs : ∀ r : ℝ, HasSum (fun j : ℕ => s j * r ^ (2 * j)) (evenSeries s r) := fun r =>
    (evenSeries_summable_of_bound (by linarith) hbd r).hasSum
  have hQ : ∀ j, chargeFn38 (j + 2) j (planeL2 N z) = periodCharge j 1 (planeField 1 N z) := by
    intro j
    rw [chargeFn_eq_local_fp13 (planeL2 N z) hall (planeReal N z) (planeReal_smooth38 N z)
      (planeReal_periodic N z) (smoothL2_planeReal N z) (j + 2) j (by omega) (by omega),
      plane_localCharge_eq_periodCharge, planeField_one_eq]
  have hsumm : Summable (fun j : ℕ => |s j * chargeFn38 (j + 2) j (planeL2 N z)|) := by
    obtain ⟨M, hM, hb'⟩ := plane_bound_physical hp hb 1 one_pos s B hbd N (∑ i, ‖z i‖)
    refine Summable.of_nonneg_of_le (fun j => abs_nonneg _) (fun j => ?_) hM
    rw [hQ j]
    exact hb' z le_rfl j
  obtain ⟨hint, hHS⟩ := hasSum_charge_signed (evenSeries s) s hWs (planeL2 N z) hall hsumm
  refine ⟨hint, ?_⟩
  have h1 : unitPlaneEnergy s N z = ∑' j : ℕ, s j * chargeFn38 (j + 2) j (planeL2 N z) := by
    unfold unitPlaneEnergy
    simp_rw [hQ]
  rw [h1, hHS.tsum_eq]
  rfl

#print axioms plane_energy_eq_height_integral

end NlsGge.Signed.Periodic
