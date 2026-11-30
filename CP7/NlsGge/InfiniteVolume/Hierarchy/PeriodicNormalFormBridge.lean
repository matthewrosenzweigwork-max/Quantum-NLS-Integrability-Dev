import NlsGge.Atomic.G6.G6013
import NlsGge.Atomic.G6.G6015
import NlsGge.Atomic.G6.G6021
import NlsGge.Atomic.G6.G6028
import NlsGge.Spectral.ActualTraceFormulaE02_38
import NlsGge.Spectral.TraceFormulaHk38
import NlsGge.Spectral.NonlinRiccatiAllK38
import NlsGge.Spectral.ChargeJensenSobolev38
import NlsGge.Hierarchy.Positive.Densities
import NlsGge.Hierarchy.A01Spectral38
import NlsGge.Signed.PeriodicGaussian

/-!
# IN-HIERARCHY-NORMAL-FORM: unit-period action-dependence bridge (helper lemmas)

CP7 hard-chain helper file, round 24.  NOT the IN-HIERARCHY-NORMAL-FORM theorem (statement pending review).
For the SAME concrete Birkhoff map `physicalBirkhoff`:

1. equal actions `|Φ(u)_n|² = |Φ(v)_n|²` (all `n`) force `u, v` isospectral (`G6021` torus bijection,
   `G6013` injectivity, `G6028` action normalization);
2. isospectral fields have the same gap-height function (`G6015Aux.halfTrace_eq_of_isospectral`);
3. every unit-period charge is a moment of the gap height: smooth fields, all `j`
   (`actualTraceFormula_E02_38`, `periodCharge_eq_riccati`); Sobolev extension `chargeSobolev38 m j` on
   `H^{m-1}`, `1 ≤ j ≤ m-1` (`actualTraceFormula_Hk38` with `nonlinRiccatiSmoothBound38_all`,
   `chargeSobolev38_cross_m`);
4. hence every charge depends only on the actions (equivalently is invariant under coordinatewise
   phase rotations of `Φ`).

No new hypotheses; uses no IN-BIRKHOFF / IN-PHYSICAL-PERIOD / IN-SPECTRAL-TRACE conclusion as hypothesis.
-/

set_option autoImplicit false

open MeasureTheory NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.GKDefinitionDesign NlsGge.Sobolev38
open NlsGge.HierarchyRiccati.Core
open scoped ContDiff

namespace NlsGge.InfiniteVolume.Hierarchy.NormalFormBridge

/-- Equal Birkhoff actions force isospectrality. -/
theorem isospectral_of_birkhoff_norm_eq (u v : PhysicalL2)
    (h : ∀ n : ℤ, ‖physicalBirkhoff u n‖ ^ 2 = ‖physicalBirkhoff v n‖ ^ 2) :
    isospectral u v := by
  have hT : physicalBirkhoff v ∈ physicalActionTorus (actionSequence u) := by
    intro n
    rw [g6_actionSequence_apply, (G6028.1 u n).2.2, h n]
  obtain ⟨w, hw, hwv⟩ := (G6021 u).2.surjOn hT
  have hwv' : w = v := G6013.2.1.1 hwv
  rw [← hwv']
  exact hw

/-- Isospectral fields have the same gap-height function. -/
theorem gapHeight_eq_of_isospectral {u v : PhysicalL2} (h : isospectral u v) :
    actualGapHeightE02_38 v = actualGapHeightE02_38 u := by
  funext x
  simp only [actualGapHeightE02_38, G6015Aux.halfTrace_eq_of_isospectral h]

/-- Equal Birkhoff actions give the same gap-height function. -/
theorem gapHeight_eq_of_birkhoff_norm_eq (u v : PhysicalL2)
    (h : ∀ n : ℤ, ‖physicalBirkhoff u n‖ ^ 2 = ‖physicalBirkhoff v n‖ ^ 2) :
    actualGapHeightE02_38 v = actualGapHeightE02_38 u :=
  gapHeight_eq_of_isospectral (isospectral_of_birkhoff_norm_eq u v h)

theorem charge_integrand_eq (U : ℝ → ℂ) (j : ℕ) (x : ℝ) :
    riccatiJetEvaluation U x (formalChargeIntegrand j) =
      (-1 : ℂ) ^ (j + 1) * (U x * NlsGge.Hierarchy.Positive.riccatiCoefficient U (2 * j + 1) x) := by
  simp [formalChargeIntegrand, NlsGge.Hierarchy.Positive.riccatiCoefficient, riccatiJetEvaluation,
    polynomialEvaluation, mul_assoc]
  left
  simp [riccatiJetFunction]

/-- Smooth unit-period trace identity: `Q_{2j}(U) = (2/π) ∫ (2t)^{2j} v_u(t) dt`, every `j`. -/
theorem periodCharge_eq_moment (U : ℝ → ℂ) (hU : ContDiff ℝ ∞ U) (hper : Function.Periodic U 1)
    (j : ℕ) :
    NlsGge.Hierarchy.Positive.periodCharge j 1 U =
      (2 / Real.pi) * ∫ t : ℝ, (2 * t) ^ (2 * j) *
        actualGapHeightE02_38 (smoothL2_38 U hU hper) t := by
  obtain ⟨-, hq⟩ := actualTraceFormula_E02_38 (smoothL2_38 U hU hper)
    (smoothL2_38_sobolev U hU hper) U hU hper (smoothL2_38_cover_ae U hU hper) j
  have hP := NlsGge.Hierarchy.Positive.periodCharge_eq_riccati (j := j) (L := 1) (u := U)
    one_pos hU hper
  rw [← hq]
  have : (∫ x in (0 : ℝ)..1, riccatiJetEvaluation U x (formalChargeIntegrand j)) =
      (-1 : ℂ) ^ (j + 1) * ∫ x in (0 : ℝ)..1,
        U x * NlsGge.Hierarchy.Positive.riccatiCoefficient U (2 * j + 1) x := by
    simp_rw [charge_integrand_eq]
    rw [intervalIntegral.integral_const_mul]
  rw [this, ← hP, Complex.ofReal_re]

/-- Unit-period all-charge action dependence on smooth fields (every `j ≥ 0`). -/
theorem periodCharge_eq_of_birkhoff_norm_eq
    (U : ℝ → ℂ) (hU : ContDiff ℝ ∞ U) (hUp : Function.Periodic U 1)
    (V : ℝ → ℂ) (hV : ContDiff ℝ ∞ V) (hVp : Function.Periodic V 1)
    (h : ∀ n : ℤ, ‖physicalBirkhoff (smoothL2_38 U hU hUp) n‖ ^ 2 =
      ‖physicalBirkhoff (smoothL2_38 V hV hVp) n‖ ^ 2) (j : ℕ) :
    NlsGge.Hierarchy.Positive.periodCharge j 1 U = NlsGge.Hierarchy.Positive.periodCharge j 1 V := by
  rw [periodCharge_eq_moment U hU hUp j, periodCharge_eq_moment V hV hVp j,
    gapHeight_eq_of_birkhoff_norm_eq _ _ h]

/-- Phase-rotation form: if `Φ(V)_n = e^{iθ_n} Φ(U)_n` for all `n`, every charge agrees. -/
theorem periodCharge_eq_of_phase_rotation
    (U : ℝ → ℂ) (hU : ContDiff ℝ ∞ U) (hUp : Function.Periodic U 1)
    (V : ℝ → ℂ) (hV : ContDiff ℝ ∞ V) (hVp : Function.Periodic V 1) (θ : ℤ → ℝ)
    (h : ∀ n : ℤ, physicalBirkhoff (smoothL2_38 V hV hVp) n =
      Complex.exp ((θ n : ℂ) * Complex.I) * physicalBirkhoff (smoothL2_38 U hU hUp) n) (j : ℕ) :
    NlsGge.Hierarchy.Positive.periodCharge j 1 U = NlsGge.Hierarchy.Positive.periodCharge j 1 V := by
  refine periodCharge_eq_of_birkhoff_norm_eq U hU hUp V hV hVp (fun n => ?_) j
  rw [h n, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Sobolev trace identity for the continuous charge extension, `1 ≤ j ≤ m - 1`. -/
theorem chargeSobolev38_eq_moment (m j : ℕ) (hj : 1 ≤ j) (hjm : j + 1 ≤ m) (u : PhysicalL2)
    (y : SobolevHilbert ((m - 1 : ℕ) : ℝ))
    (hy : ∀ n : ℤ, (show WeightedHilbert (sobolevModeWeight ((m - 1 : ℕ) : ℝ)) from y) n =
      physicalFourier u n) :
    chargeSobolev38 m j y =
      (2 / Real.pi) * ∫ t : ℝ, (2 * t) ^ (2 * j) * actualGapHeightE02_38 u t := by
  have hle : (((j + 1 - 1 : ℕ) : ℝ)) ≤ ((m - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show j + 1 - 1 ≤ m - 1 by omega)
  set y' : SobolevHilbert ((j + 1 - 1 : ℕ) : ℝ) :=
    ofCarrier38 _ (NlsGge.Birkhoff.carrierIncl38 hle (toCarrier38 _ y)) with hy'def
  have hy' : ∀ n : ℤ, (show WeightedHilbert (sobolevModeWeight ((j + 1 - 1 : ℕ) : ℝ)) from y') n =
      physicalFourier u n := by
    intro n
    have h1 := congrFun (NlsGge.Birkhoff.carrierCoe38_incl38 hle (toCarrier38 _ y)) n
    rw [← hy n]
    exact h1
  have hT := actualTraceFormula_Hk38 j hj (nonlinRiccatiSmoothBound38_all j hj) u y' hy'
  have hX := chargeSobolev38_cross_m (j + 1) m j (by omega) hjm (by omega) y y'
    (fun n => by rw [hy n, hy' n])
  rw [hX, ← hT.2]

/-- Sobolev all-charge action dependence: for `1 ≤ j ≤ m - 1`, the continuous extension of `Q_{2j}` to
`H^{m-1}` takes equal values on fields with equal Birkhoff actions. -/
theorem chargeSobolev38_eq_of_birkhoff_norm_eq (m j : ℕ) (hj : 1 ≤ j) (hjm : j + 1 ≤ m)
    (u v : PhysicalL2) (y yv : SobolevHilbert ((m - 1 : ℕ) : ℝ))
    (hy : ∀ n : ℤ, (show WeightedHilbert (sobolevModeWeight ((m - 1 : ℕ) : ℝ)) from y) n =
      physicalFourier u n)
    (hyv : ∀ n : ℤ, (show WeightedHilbert (sobolevModeWeight ((m - 1 : ℕ) : ℝ)) from yv) n =
      physicalFourier v n)
    (h : ∀ n : ℤ, ‖physicalBirkhoff u n‖ ^ 2 = ‖physicalBirkhoff v n‖ ^ 2) :
    chargeSobolev38 m j y = chargeSobolev38 m j yv := by
  rw [chargeSobolev38_eq_moment m j hj hjm u y hy, chargeSobolev38_eq_moment m j hj hjm v yv hyv,
    gapHeight_eq_of_birkhoff_norm_eq u v h]

/-- Carrier adapter: the normalized-Haar `L²` class of a smooth period-one `SmoothPeriodic 1` field is the
`smoothL2_38` class of its underlying function. -/
theorem toLp_smoothCircle_one_eq_smoothL2 (u : NlsGge.Signed.Periodic.SmoothPeriodic 1) :
    ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (NlsGge.Signed.Periodic.smoothCircle 1 u) =
      smoothL2_38 u.val.toFun (NlsGge.Signed.Periodic.smoothPeriodic_contDiff 1 u) u.property := by
  unfold smoothL2_38 spatialMeasure
  congr 1
  ext x
  obtain ⟨y, hy, rfl⟩ : ∃ y ∈ Set.Ioc (0 : ℝ) (0 + 1), ((y : AddCircle (1 : ℝ))) = x :=
    ⟨_, (AddCircle.equivIoc 1 0 x).2, AddCircle.coe_equivIoc⟩
  rw [NlsGge.Signed.Periodic.smoothCircle_coe]
  show u.val.toFun y = AddCircle.liftIoc 1 0 u.val.toFun y
  rw [AddCircle.liftIoc_coe_apply hy]

/-- Unit-period all-charge action dependence on `SmoothPeriodic 1` fields, with the normalized-Haar
`L²` class (the carrier used by the IN-PERIODIC-NLS-FLOW / IN-PHYSICAL-PERIOD probes at `L = 1`). -/
theorem periodCharge_eq_of_birkhoff_norm_eq_smoothPeriodic
    (u v : NlsGge.Signed.Periodic.SmoothPeriodic 1)
    (h : ∀ n : ℤ,
      ‖physicalBirkhoff (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ
          (NlsGge.Signed.Periodic.smoothCircle 1 u)) n‖ ^ 2 =
        ‖physicalBirkhoff (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ
          (NlsGge.Signed.Periodic.smoothCircle 1 v)) n‖ ^ 2) (j : ℕ) :
    NlsGge.Hierarchy.Positive.periodCharge j 1 u.val.toFun =
      NlsGge.Hierarchy.Positive.periodCharge j 1 v.val.toFun := by
  rw [toLp_smoothCircle_one_eq_smoothL2, toLp_smoothCircle_one_eq_smoothL2] at h
  exact periodCharge_eq_of_birkhoff_norm_eq _ _ _ _ _ _ h j

end NlsGge.InfiniteVolume.Hierarchy.NormalFormBridge
