import NlsGge.Signed.PeriodicGaussian
import NlsGge.NLS38.FlowMeasure38
import NlsGge.NLS38.ClassicalSolution38
import NlsGge.Birkhoff.S01Equivariance38b

/-! Unit-period smooth flow assembled from the actual NLS38 flow.
Supporting work for CP7 IN-PERIODIC-NLS-FLOW; physical-period transport is separate.
The smooth representative is chosen from proved existence and is unique by its L² class. -/

set_option autoImplicit false
open MeasureTheory
open NlsGge.Pilot NlsGge.Sobolev38 NlsGge.Birkhoff NlsGge.NLS38
open NlsGge.HierarchyRiccati.Core
open scoped ContDiff
noncomputable section
namespace NlsGge.Signed.Periodic.NlsFlow

/-- Literal scaling in the independently approved flow statement. -/
def unitize (L : ℝ) (u : SmoothPeriodic L) : SmoothPeriodic 1 :=
  ⟨NlsGge.InfiniteVolume.SmoothField.ofContDiff
    (fun y => (L : ℂ) * u.val.toFun (L * y))
    (contDiff_const.mul ((smoothPeriodic_contDiff L u).comp
      (contDiff_const.mul contDiff_id))), by
    intro y
    change (L : ℂ) * u.val.toFun (L * (y + 1)) = (L : ℂ) * u.val.toFun (L * y)
    rw [mul_add, mul_one, u.property (L * y)]⟩

/-- The normalized-Haar physical L² class of the scaled field. -/
def unitL2 (L : ℝ) (u : SmoothPeriodic L) : PhysicalL2 :=
  ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (smoothCircle 1 (unitize L u))

theorem unitize_one (u : SmoothPeriodic 1) : unitize 1 u = u := by
  apply Subtype.ext
  apply NlsGge.InfiniteVolume.SmoothField.ext
  funext x
  change (1 : ℂ) * u.val.toFun (1 * x) = u.val.toFun x
  rw [one_mul, one_mul]

/-- Unscaled unit-period class. -/
def unitClass (u : SmoothPeriodic 1) : PhysicalL2 :=
  ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (smoothCircle 1 u)

theorem unitL2_one (u : SmoothPeriodic 1) : unitL2 1 u = unitClass u := by
  unfold unitL2
  rw [unitize_one]
  rfl

theorem unitClass_injective : Function.Injective unitClass := by
  intro u v h
  have hc : smoothCircle 1 u = smoothCircle 1 v :=
    ContinuousMap.toLp_injective AddCircle.haarAddCircle h
  apply Subtype.ext
  apply NlsGge.InfiniteVolume.SmoothField.ext
  funext x
  exact congrArg (fun f : C(AddCircle (1 : ℝ), ℂ) => f (x : AddCircle (1 : ℝ))) hc

/-- Carrier agreement with the existing smooth physical L² construction. -/
theorem unitClass_eq_smoothL2 (u : SmoothPeriodic 1) :
    unitClass u = smoothL2_38 u.val.toFun (smoothPeriodic_contDiff 1 u) u.property := by
  unfold unitClass smoothL2_38 spatialMeasure
  congr 1
  ext x
  obtain ⟨y, hy, rfl⟩ : ∃ y ∈ Set.Ioc (0 : ℝ) (0 + 1),
      ((y : AddCircle (1 : ℝ))) = x :=
    ⟨_, (AddCircle.equivIoc 1 0 x).2, AddCircle.coe_equivIoc⟩
  rw [smoothCircle_coe]
  show u.val.toFun y = AddCircle.liftIoc 1 0 u.val.toFun y
  rw [AddCircle.liftIoc_coe_apply hy]

theorem unitClass_sobolev (u : SmoothPeriodic 1) (m : ℕ) :
    SobolevSquareSummable (m : ℝ) (physicalFourier (unitClass u)) := by
  rw [unitClass_eq_smoothL2]
  obtain ⟨x, hx⟩ := riccatiSmoothPeriodic_hasSobolevCarrierWithExactFourierCoefficientsRecovery30
    m u.val.toFun (smoothPeriodic_contDiff 1 u) u.property
  have hs := (weightedHilbert_hasSum (sobolevModeWeight (m : ℝ))
    (show WeightedHilbert (sobolevModeWeight (m : ℝ)) from x)).summable
  unfold SobolevSquareSummable
  exact hs.congr (fun n => by rw [hx n]; rfl)

theorem unitClass_h1 (u : SmoothPeriodic 1) :
    SobolevSquareSummable 1 (physicalFourier (unitClass u)) := by
  simpa only [Nat.cast_one] using unitClass_sobolev u 1

theorem exists_unit_rep (w : PhysicalL2)
    (hw : ∀ m : ℕ, SobolevSquareSummable (m : ℝ) (physicalFourier w)) :
    ∃ u : SmoothPeriodic 1, unitClass u = w := by
  obtain ⟨U, hU, hp, he⟩ := exists_smooth_rep38 w hw
  let u : SmoothPeriodic 1 := ⟨NlsGge.InfiniteVolume.SmoothField.ofContDiff U hU, hp⟩
  exact ⟨u, (unitClass_eq_smoothL2 u).trans he⟩

theorem flow_all_sobolev (t : ℝ) (u : SmoothPeriodic 1) (m : ℕ) :
    SobolevSquareSummable (m : ℝ) (physicalFourier (nlsFlowL2 t (unitClass u))) := by
  by_cases hm : 1 ≤ m
  · exact nlsFlowL2_mem m hm (unitClass_sobolev u m) t
  · have hm0 : m = 0 := by omega
    subst m
    have h := nlsFlowL2_mem 1 le_rfl (unitClass_sobolev u 1) t
    exact (mem_seqSobolev38_iff _ _).1
      (seqSobolev38_mono (by norm_num : ((0 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ))
        ((mem_seqSobolev38_iff _ _).2 h))

/-- The actual smooth unit-period flow, pinned by its physical L² class. -/
def smoothFlow (t : ℝ) (u : SmoothPeriodic 1) : SmoothPeriodic 1 :=
  Classical.choose (exists_unit_rep (nlsFlowL2 t (unitClass u)) (flow_all_sobolev t u))

theorem unitClass_smoothFlow (t : ℝ) (u : SmoothPeriodic 1) :
    unitClass (smoothFlow t u) = nlsFlowL2 t (unitClass u) :=
  Classical.choose_spec (exists_unit_rep (nlsFlowL2 t (unitClass u)) (flow_all_sobolev t u))

theorem smoothFlow_zero (u : SmoothPeriodic 1) : smoothFlow 0 u = u := by
  apply unitClass_injective
  rw [unitClass_smoothFlow, nlsFlowL2_zero]

theorem smoothFlow_add (s t : ℝ) (u : SmoothPeriodic 1) :
    smoothFlow (s + t) u = smoothFlow s (smoothFlow t u) := by
  apply unitClass_injective
  rw [unitClass_smoothFlow, unitClass_smoothFlow, unitClass_smoothFlow,
    nlsFlowL2_add (unitClass_h1 u)]

theorem unitL2_smoothFlow (t : ℝ) (u : SmoothPeriodic 1) :
    unitL2 1 (smoothFlow t u) = nlsFlowL2 (t / (1 : ℝ) ^ 2) (unitL2 1 u) := by
  simpa only [unitL2_one, one_pow, div_one] using unitClass_smoothFlow t u

/-- The chosen representative is the genuine convergent NLS38 series. -/
theorem unitClass_serU (u : SmoothPeriodic 1) (x : ℝ) :
    serU (physicalFourier (unitClass u)) x = u.val.toFun x := by
  rw [serU_eq_physicalH1Continuous (unitClass_h1 u)]
  have hc : NlsGge.Analysis.physicalH1Continuous (unitClass u) (unitClass_h1 u) =
      smoothCircle 1 u :=
    ContinuousMap.toLp_injective AddCircle.haarAddCircle
      (NlsGge.Analysis.physicalH1Continuous_toLp (unitClass u) (unitClass_h1 u))
  exact congrArg (fun f : C(AddCircle (1 : ℝ), ℂ) => f (x : AddCircle (1 : ℝ))) hc

theorem smoothFlow_eq_serU (t : ℝ) (u : SmoothPeriodic 1) :
    (smoothFlow t u).val.toFun = serU (nlsFlowSeq t (physicalFourier (unitClass u))) := by
  funext x
  rw [← unitClass_serU, unitClass_smoothFlow, physicalFourier_nlsFlowL2 (unitClass_h1 u)]

/-- Fixed-time measurability of the actual unprojected physical L² flow. -/
theorem measurable_unit_physical_flow (t : ℝ) : Measurable (nlsFlowL2 t) :=
  measurable_nlsFlowL2 t

/-- Joint classical regularity and the actual normalized cubic PDE. -/
theorem smoothFlow_classical (u : SmoothPeriodic 1) :
    (Continuous (fun p : ℝ × ℝ => (smoothFlow p.1 u).val.toFun p.2) ∧
    Continuous (fun p : ℝ × ℝ => deriv (smoothFlow p.1 u).val.toFun p.2) ∧
    Continuous (fun p : ℝ × ℝ => iteratedDeriv 2 (smoothFlow p.1 u).val.toFun p.2) ∧
    Continuous (fun p : ℝ × ℝ =>
      -Complex.I * (-iteratedDeriv 2 (smoothFlow p.1 u).val.toFun p.2 +
        2 * ((‖(smoothFlow p.1 u).val.toFun p.2‖ ^ 2 : ℝ) : ℂ) *
          (smoothFlow p.1 u).val.toFun p.2))) ∧
    (∀ t x : ℝ, HasDerivAt (fun s => (smoothFlow s u).val.toFun x)
      (-Complex.I * (-iteratedDeriv 2 (smoothFlow t u).val.toFun x +
        2 * ((‖(smoothFlow t u).val.toFun x‖ ^ 2 : ℝ) : ℂ) *
          (smoothFlow t u).val.toFun x)) t) := by
  have hu3 := (mem_seqSobolev38_iff _ _).2 (unitClass_sobolev u 3)
  obtain ⟨Ux, Uxx, Ut, hc, hcx, hcxx, hct, hx, hxx, ht, hpde, _⟩ :=
    classical_solution (physicalFourier (unitClass u)) hu3
  have hdx (t : ℝ) : deriv (smoothFlow t u).val.toFun = Ux t := by
    rw [smoothFlow_eq_serU]
    funext x
    exact (hx t x).deriv
  have hdxx (t : ℝ) : iteratedDeriv 2 (smoothFlow t u).val.toFun = Uxx t := by
    rw [show 2 = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hdx]
    funext x
    exact (hxx t x).deriv
  have htime (t x : ℝ) : Ut t x =
      -Complex.I * (-iteratedDeriv 2 (smoothFlow t u).val.toFun x +
        2 * ((‖(smoothFlow t u).val.toFun x‖ ^ 2 : ℝ) : ℂ) *
          (smoothFlow t u).val.toFun x) := by
    rw [hdxx, smoothFlow_eq_serU, ← hpde]
    simp only [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  constructor
  · refine ⟨?_, ?_, ?_, ?_⟩
    · exact hc.congr (fun p => (congrFun (smoothFlow_eq_serU p.1 u) p.2).symm)
    · exact hcx.congr (fun p => (congrFun (hdx p.1) p.2).symm)
    · exact hcxx.congr (fun p => (congrFun (hdxx p.1) p.2).symm)
    · exact hct.congr (fun p => htime p.1 p.2)
  · intro t x
    simpa only [smoothFlow_eq_serU] using (ht t x).congr_deriv (htime t x)

/-- The two unit-period Fourier coordinate conventions agree exactly. -/
theorem smoothFourier_eq_physical (u : SmoothPeriodic 1) :
    smoothFourierCoefficients 1 u = physicalFourier (unitClass u) := by
  funext n
  change smoothFourierCoefficients 1 u n =
    fourierCoeff (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (smoothCircle 1 u)) n
  rw [fourierCoeff_toLp, smoothCircle_fourierCoeff 1 one_pos]
  simp only [Real.sqrt_one, Complex.ofReal_one, inv_one, one_mul]

theorem sobolevWeight_nat (m : ℕ) (n : ℤ) :
    sobolevModeWeight (m : ℝ) n = (1 + (n : ℝ) ^ 2) ^ m := by
  rw [sobolevModeWeight_natCast_eq, pow_mul, japaneseBracket_sq]

theorem unit_weight_lower (m : ℕ) (n : ℤ) :
    sobolevModeWeight (m : ℝ) n ≤ 1 * physicalSobolevWeight 1 m n := by
  rw [sobolevWeight_nat, one_mul]
  unfold physicalSobolevWeight physicalFrequency
  rw [div_one, mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have hp : 1 ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.pi_gt_three]
  exact add_le_add (le_refl 1) (le_mul_of_one_le_left (sq_nonneg (n : ℝ)) hp)

theorem unit_weight_upper (m : ℕ) (n : ℤ) :
    physicalSobolevWeight 1 m n ≤
      (1 + (2 * Real.pi) ^ 2) ^ m * sobolevModeWeight (m : ℝ) n := by
  rw [sobolevWeight_nat, ← mul_pow]
  unfold physicalSobolevWeight physicalFrequency
  rw [div_one, mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  nlinarith only [sq_nonneg (n : ℝ), sq_nonneg (2 * Real.pi)]

/-- Same coefficients, from the physical norm to the NLS38 Sobolev norm. -/
def toUnitSobolev (m : ℕ) : PeriodicSobolev 1 m →L[ℝ] SobolevCarrier38 (m : ℝ) :=
  (idToCarrier38 (m : ℝ)).comp
    (weightedRealComparisonContinuous (physicalSobolevWeight 1 m) (sobolevModeWeight (m : ℝ))
      1 zero_le_one (unit_weight_lower m))

/-- Same coefficients, from the NLS38 norm to the physical Sobolev norm. -/
def fromUnitSobolev (m : ℕ) (v : SobolevCarrier38 (m : ℝ)) : PeriodicSobolev 1 m :=
  weightedRealComparisonContinuous (sobolevModeWeight (m : ℝ)) (physicalSobolevWeight 1 m)
    ((1 + (2 * Real.pi) ^ 2) ^ m) (by positivity) (unit_weight_upper m)
    (ofCarrier38 (m : ℝ) v)

theorem continuous_fromUnitSobolev (m : ℕ) : Continuous (fromUnitSobolev m) :=
  (weightedRealComparisonContinuous (sobolevModeWeight (m : ℝ)) (physicalSobolevWeight 1 m)
    ((1 + (2 * Real.pi) ^ 2) ^ m) (by positivity) (unit_weight_upper m)).continuous.comp
      (continuous_ofCarrier38 (m : ℝ))

/-- Continuous fixed-time map on the full physical H^m carrier. -/
def unitSobolevFlow (m : ℕ) (hm : 1 ≤ m) (t : ℝ) (v : PeriodicSobolev 1 m) :
    PeriodicSobolev 1 m :=
  fromUnitSobolev m (nlsFlowC m hm t (toUnitSobolev m v))

theorem continuous_unitSobolevFlow (m : ℕ) (hm : 1 ≤ m) (t : ℝ) :
    Continuous (unitSobolevFlow m hm t) :=
  (continuous_fromUnitSobolev m).comp
    (((continuous_nlsFlowC_uncurry m hm).comp (continuous_const.prodMk continuous_id)).comp
      (toUnitSobolev m).continuous)

theorem unitSobolevFlow_embedding (m : ℕ) (hm : 1 ≤ m) (t : ℝ) (u : SmoothPeriodic 1) :
    unitSobolevFlow m hm t (physicalSobolevEmbedding 1 one_pos m u) =
      physicalSobolevEmbedding 1 one_pos m (smoothFlow t u) := by
  apply Subtype.ext
  change nlsFlowSeq t (smoothFourierCoefficients 1 u) =
    smoothFourierCoefficients 1 (smoothFlow t u)
  rw [smoothFourier_eq_physical, smoothFourier_eq_physical, unitClass_smoothFlow,
    physicalFourier_nlsFlowL2 (unitClass_h1 u)]

/-- Exactly the unit-period Sobolev-extension clause in the approved interface. -/
theorem unit_sobolev_clause (m : ℕ) (hm : 1 ≤ m) :
    ∃ F : ℝ → PeriodicSobolev 1 m → PeriodicSobolev 1 m,
      (∀ t, Continuous (F t)) ∧
      (∀ t u, F t (physicalSobolevEmbedding 1 one_pos m u) =
        physicalSobolevEmbedding 1 one_pos m (smoothFlow t u)) :=
  ⟨unitSobolevFlow m hm, continuous_unitSobolevFlow m hm, unitSobolevFlow_embedding m hm⟩

end NlsGge.Signed.Periodic.NlsFlow
