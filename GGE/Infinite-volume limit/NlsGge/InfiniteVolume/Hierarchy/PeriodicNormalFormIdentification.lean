import NlsGge.InfiniteVolume.Hierarchy.PeriodicNormalFormAnalytic
import NlsGge.Birkhoff.S04Moments38d
import NlsGge.Signed.FiniteGapChart
import NlsGge.Hierarchy.RiccatiSmoothDenseSobolev38
import NlsGge.Hierarchy.RiccatiSmoothPeriodicSobolevCarrierFromFourierDecayRecovery30Third

/-!
# IN-HIERARCHY-NORMAL-FORM: checked identification of the transform `z ↦ Q_{2j,L}(Φ_L⁻¹ z)` on `h^m`

CP7 hard-chain, round 31 (answering Terra r29 BLOCKED_SOURCE_IDENTIFICATION).  The transform is the genuine
composition, with no fallback branch ever reached:

`chargeTransform L j m z = L^{-(2j+1)} · Q_{2j,1}^{H^m}(Y z)`, where `Y z ∈ H^m` is the (unreflected) Fourier coefficient
vector of `Φ⁻¹(√L · z)` (actual inverse Birkhoff restriction `inverseBirkhoffSobolev m`, `G6027`/clause B1) and
`Q_{2j,1}^{H^m} = chargeSobolev38 (m+1) j` is the existing continuous extension of the unit charge.

Proved here (no hypotheses): real-analyticity, action dependence, cross-order agreement, smooth-field identification
(at unit level), and uniqueness among continuous functionals agreeing on finitely supported coordinates.
-/

set_option autoImplicit false
noncomputable section

open NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.GKDefinitionDesign NlsGge.Sobolev38 NlsGge.Birkhoff
open NlsGge.HierarchyRiccati.Core NlsGge.Atomic.Common
open scoped ContDiff

namespace NlsGge.InfiniteVolume.Hierarchy.NormalFormIdentification

/-! ### Reflection `x ↦ (n ↦ -x(-n))` from reflected (`𝓕`) to ordinary Fourier coefficients on `H^r` -/

theorem sobolevModeWeight_neg (r : ℝ) (n : ℤ) : sobolevModeWeight r (-n) = sobolevModeWeight r n := by
  unfold sobolevModeWeight japaneseBracket
  push_cast
  rw [neg_sq]

theorem reflect_mem (r : ℝ) (x : SobolevCarrier38 r) :
    reflect38 (carrierCoe38 r x) ∈ seqSobolev38 r := by
  rw [mem_seqSobolev38_iff]
  have h := (carrier_hasSum_norm_sq38 r x).summable
  have h' := h.comp_injective neg_injective
  refine h'.congr fun n => ?_
  simp only [Function.comp_apply, reflect38, norm_neg, sobolevModeWeight_neg]
  unfold sobolevModeWeight
  rfl

/-- The reflection as a real-linear map of the Sobolev carrier into the ordinary-coefficient Sobolev space. -/
def reflectLinear (r : ℝ) : SobolevCarrier38 r →ₗ[ℝ] SobolevHilbert r where
  toFun x := ofCarrier38 r (carrierMk38 r (reflect38 (carrierCoe38 r x)) (reflect_mem r x))
  map_add' x y := by
    apply carrierExt38
    funext n
    show reflect38 (carrierCoe38 r (x + y)) n =
      reflect38 (carrierCoe38 r x) n + reflect38 (carrierCoe38 r y) n
    simp only [reflect38]
    change -((x + y : SobolevCarrier38 r) : WeightedHilbert (sobolevModeWeight r)).val (-n) = _
    rw [show ((x + y : SobolevCarrier38 r) : WeightedHilbert (sobolevModeWeight r)).val =
      (x : WeightedHilbert (sobolevModeWeight r)).val + (y : WeightedHilbert (sobolevModeWeight r)).val from rfl]
    simp only [Pi.add_apply, neg_add]
    rfl
  map_smul' c x := by
    apply carrierExt38
    funext n
    show reflect38 (carrierCoe38 r (c • x)) n = c • reflect38 (carrierCoe38 r x) n
    simp only [reflect38]
    change -((c • x : SobolevCarrier38 r) : WeightedHilbert (sobolevModeWeight r)).val (-n) = _
    rw [show ((c • x : SobolevCarrier38 r) : WeightedHilbert (sobolevModeWeight r)).val =
      (c : ℂ) • (x : WeightedHilbert (sobolevModeWeight r)).val from rfl]
    simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul]
    ring_nf
    rfl

theorem reflectLinear_coe (r : ℝ) (x : SobolevCarrier38 r) (n : ℤ) :
    (show WeightedHilbert (sobolevModeWeight r) from reflectLinear r x) n = -carrierCoe38 r x (-n) := rfl

theorem norm_reflectLinear (r : ℝ) (x : SobolevCarrier38 r) : ‖reflectLinear r x‖ = ‖x‖ := by
  have h1 := carrier_hasSum_norm_sq38 r x
  have h2 := weightedHilbert_hasSum (sobolevModeWeight r)
    (show WeightedHilbert (sobolevModeWeight r) from reflectLinear r x)
  have h3 : HasSum (fun n : ℤ => sobolevModeWeight r n *
      ‖(show WeightedHilbert (sobolevModeWeight r) from reflectLinear r x) n‖ ^ 2) (‖x‖ ^ 2) := by
    have := (Equiv.neg ℤ).hasSum_iff.mpr h1
    refine this.congr_fun fun n => ?_
    simp only [Function.comp_apply, Equiv.neg_apply, reflectLinear_coe, norm_neg, sobolevModeWeight_neg]
  have h4 : ‖reflectLinear r x‖ ^ 2 = ‖x‖ ^ 2 := h2.unique h3
  have := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h4
  exact this

/-- The reflection as a continuous linear map. -/
def reflectCLM (r : ℝ) : SobolevCarrier38 r →L[ℝ] SobolevHilbert r :=
  (reflectLinear r).mkContinuous 1 fun x => le_of_eq (by rw [one_mul]; exact norm_reflectLinear r x)

/-! ### The transform -/

theorem sequenceSobolevEmbed_smul (m : ℕ) (c : ℝ) (z : SobolevCarrier38 (m : ℝ)) :
    sequenceSobolevEmbed m (c • z) = (c : ℂ) • sequenceSobolevEmbed m z := by
  apply lp.ext
  funext n
  rw [lp.coeFn_smul, Pi.smul_apply, congrFun (sequenceSobolevEmbed_coe m (c • z)) n,
    congrFun (sequenceSobolevEmbed_coe m z) n]
  rfl

/-- `Φ⁻¹(√L · z)` for `z ∈ h^m` (the physical-period inverse chart at unit period). -/
def invField (L : ℝ) (m : ℕ) (z : SobolevCarrier38 (m : ℝ)) : PhysicalL2 :=
  physicalInverseBirkhoff (sequenceSobolevEmbed m (Real.sqrt L • z))

/-- The ordinary Fourier coefficient vector of `Φ⁻¹(√L · z)` in `H^m`, through the actual restriction `inverseBirkhoffSobolev m`. -/
def coeffVec (L : ℝ) (m : ℕ) (z : SobolevCarrier38 (m : ℝ)) : SobolevHilbert (m : ℝ) :=
  reflectCLM (m : ℝ) (physicalSobolevFourierEquiv38 (m : ℝ) (inverseBirkhoffSobolev m (Real.sqrt L • z)))

theorem coeffVec_apply (L : ℝ) (m : ℕ) (z : SobolevCarrier38 (m : ℝ)) (n : ℤ) :
    (show WeightedHilbert (sobolevModeWeight (m : ℝ)) from coeffVec L m z) n =
      physicalFourier (invField L m z) n := by
  show -carrierCoe38 (m : ℝ) (physicalSobolevFourierEquiv38 (m : ℝ)
    (inverseBirkhoffSobolev m (Real.sqrt L • z))) (-n) = _
  rw [← physicalSobolevEmbed_fourier, (NlsGge.Signed.Retained.BirkhoffClauses.clauseB1 m).2.2.2.2.2,
    physicalFourier_eq_neg_fourierSeq38]
  rfl

/-- **The transform** `z ↦ Q_{2j,L}(Φ_L⁻¹ z) = L^{-(2j+1)} Q_{2j,1}(Φ⁻¹(√L z))` on `h^m`. -/
def chargeTransform (L : ℝ) (j m : ℕ) (z : SobolevCarrier38 (m : ℝ)) : ℝ :=
  (L ^ (2 * j + 1))⁻¹ * chargeSobolev38 (m + 1) j (coeffVec L m z)

theorem physicalBirkhoff_invField (L : ℝ) (m : ℕ) (z : SobolevCarrier38 (m : ℝ)) :
    physicalBirkhoff (invField L m z) = (Real.sqrt L : ℂ) • sequenceSobolevEmbed m z := by
  rw [invField, G6013.2.2.2.2.2, sequenceSobolevEmbed_smul]

/-- (iv) real-analyticity on `h^m` (`j ≤ m`). -/
theorem chargeTransform_analytic (L : ℝ) (j m : ℕ) (hj : j ≤ m) :
    AnalyticOnNhd ℝ (chargeTransform L j m) Set.univ := by
  intro z _
  have hQ := NlsGge.InfiniteVolume.Hierarchy.NormalFormAnalytic.chargeSobolev38_analyticOnNhd (m + 1) j
    (by omega) (coeffVec L m z) (Set.mem_univ _)
  have hR := (reflectCLM (m : ℝ)).analyticAt
    (physicalSobolevFourierEquiv38 (m : ℝ) (inverseBirkhoffSobolev m (Real.sqrt L • z)))
  have hE := ((physicalSobolevFourierEquiv38 (m : ℝ)).toContinuousLinearEquiv.toContinuousLinearMap).analyticAt
    (inverseBirkhoffSobolev m (Real.sqrt L • z))
  have hI := (NlsGge.Signed.Retained.BirkhoffClauses.clauseB1 m).2.1 (Real.sqrt L • z) (Set.mem_univ _)
  have hS : AnalyticAt ℝ (fun z : SobolevCarrier38 (m : ℝ) => Real.sqrt L • z) z :=
    (Real.sqrt L • ContinuousLinearMap.id ℝ (SobolevCarrier38 (m : ℝ))).analyticAt z
  have h1 : AnalyticAt ℝ (fun z : SobolevCarrier38 (m : ℝ) => inverseBirkhoffSobolev m (Real.sqrt L • z)) z :=
    AnalyticAt.comp (g := inverseBirkhoffSobolev m) (f := fun z => Real.sqrt L • z) hI hS
  have h2 : AnalyticAt ℝ (fun z : SobolevCarrier38 (m : ℝ) =>
      physicalSobolevFourierEquiv38 (m : ℝ) (inverseBirkhoffSobolev m (Real.sqrt L • z))) z :=
    AnalyticAt.comp (g := fun v => physicalSobolevFourierEquiv38 (m : ℝ) v)
      (f := fun z => inverseBirkhoffSobolev m (Real.sqrt L • z)) hE h1
  have hY : AnalyticAt ℝ (coeffVec L m) z :=
    AnalyticAt.comp (g := fun x => reflectCLM (m : ℝ) x)
      (f := fun z => physicalSobolevFourierEquiv38 (m : ℝ) (inverseBirkhoffSobolev m (Real.sqrt L • z))) hR h2
  have hC : AnalyticAt ℝ (fun z => chargeSobolev38 (m + 1) j (coeffVec L m z)) z :=
    AnalyticAt.comp (g := chargeSobolev38 (m + 1) j) (f := coeffVec L m) hQ hY
  exact analyticAt_const.mul hC

theorem chargeTransform_continuous (L : ℝ) (j m : ℕ) (hj : j ≤ m) :
    Continuous (chargeTransform L j m) :=
  continuous_iff_continuousAt.mpr fun z =>
    (chargeTransform_analytic L j m hj z (Set.mem_univ z)).continuousAt

/-- (v) action dependence: equal `|z_n|` ⇒ equal transform (`1 ≤ m`, `j ≤ m`). -/
theorem chargeTransform_action (L : ℝ) (j m : ℕ) (hm : 1 ≤ m) (hj : j ≤ m)
    (z w : SobolevCarrier38 (m : ℝ))
    (h : ∀ n : ℤ, ‖sequenceSobolevEmbed m z n‖ = ‖sequenceSobolevEmbed m w n‖) :
    chargeTransform L j m z = chargeTransform L j m w := by
  unfold chargeTransform
  congr 1
  refine NlsGge.InfiniteVolume.Hierarchy.NormalFormAnalytic.chargeSobolev38_eq_of_birkhoff_norm_eq_all
    (m + 1) j (by omega) (by omega) (invField L m z) (invField L m w) (coeffVec L m z) (coeffVec L m w)
    (coeffVec_apply L m z) (coeffVec_apply L m w) ?_
  intro n
  rw [physicalBirkhoff_invField, physicalBirkhoff_invField, lp.coeFn_smul, lp.coeFn_smul,
    Pi.smul_apply, Pi.smul_apply, norm_smul, norm_smul, h n]

/-- (vi) cross-order agreement on common elements (`1 ≤ m ≤ m'`, `j ≤ m`). -/
theorem chargeTransform_cross (L : ℝ) (j m m' : ℕ) (hm : 1 ≤ m) (hmm : m ≤ m') (hj : j ≤ m)
    (z : SobolevCarrier38 (m : ℝ)) (z' : SobolevCarrier38 (m' : ℝ))
    (h : sequenceSobolevEmbed m' z' = sequenceSobolevEmbed m z) :
    chargeTransform L j m' z' = chargeTransform L j m z := by
  unfold chargeTransform
  congr 1
  have hinv : invField L m' z' = invField L m z := by
    unfold invField
    rw [sequenceSobolevEmbed_smul, sequenceSobolevEmbed_smul, h]
  refine chargeSobolev38_cross_m (m + 1) (m' + 1) j (by omega) (by omega) (by omega)
    (coeffVec L m' z') (coeffVec L m z) fun n => ?_
  rw [coeffVec_apply, coeffVec_apply, hinv]

/-! ### Smooth-field identification (unit level, no hypotheses) -/

open NlsGge.Signed.Periodic in
/-- Local charge = DEF-GRADED-CHARGES charge at unit period, for smooth period-one fields. -/
theorem localCharge38_eq_periodCharge (U : ℝ → ℂ) (hU : ContDiff ℝ ∞ U) (hper : Function.Periodic U 1) (j : ℕ) :
    localCharge38 U j = NlsGge.Hierarchy.Positive.periodCharge j 1 U := by
  have hP := NlsGge.Hierarchy.Positive.periodCharge_eq_riccati (j := j) (L := 1) (u := U) one_pos hU hper
  unfold localCharge38
  have : (∫ x in (0 : ℝ)..1, riccatiJetEvaluation U x (formalChargeIntegrand j)) =
      (-1 : ℂ) ^ (j + 1) * ∫ x in (0 : ℝ)..1,
        U x * NlsGge.Hierarchy.Positive.riccatiCoefficient U (2 * j + 1) x := by
    simp_rw [NlsGge.InfiniteVolume.Hierarchy.NormalFormBridge.charge_integrand_eq]
    rw [intervalIntegral.integral_const_mul]
  rw [this, ← hP, Complex.ofReal_re]

open NlsGge.Signed.Periodic in
/-- (ii, unit level) If `z ∈ h^m` are the transported coordinates `(√L)⁻¹ Φ(V)` of a smooth unit field `V`, then the transform is
`L^{-(2j+1)} Q_{2j,1}(V)`. (`V` will be the unitization `L u(L·)` of a smooth `L`-periodic `u`.) -/
theorem chargeTransform_smooth_unit (L : ℝ) (hL : 0 < L) (j m : ℕ) (hm : 1 ≤ m) (hj : j ≤ m)
    (V : SmoothPeriodic 1) (z : SobolevCarrier38 (m : ℝ))
    (hz : (sequenceSobolevEmbed m z : ℤ → ℂ) = fun n => (Real.sqrt L : ℂ)⁻¹ *
      physicalBirkhoff (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (smoothCircle 1 V)) n) :
    chargeTransform L j m z =
      (L ^ (2 * j + 1))⁻¹ * NlsGge.Hierarchy.Positive.periodCharge j 1 V.val.toFun := by
  set w := ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (smoothCircle 1 V) with hw
  have hs : (Real.sqrt L : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hL).ne'
  have hemb : sequenceSobolevEmbed m (Real.sqrt L • z) = physicalBirkhoff w := by
    rw [sequenceSobolevEmbed_smul]
    apply lp.ext
    funext n
    rw [lp.coeFn_smul, Pi.smul_apply, congrFun hz n, smul_eq_mul, mul_inv_cancel_left₀ hs]
  have hinv : invField L m z = w := by
    unfold invField
    rw [hemb]
    exact G6013.2.2.2.2.1 w
  have hwsm : w = smoothL2_38 V.val.toFun (smoothPeriodic_contDiff 1 V) V.property :=
    NlsGge.InfiniteVolume.Hierarchy.NormalFormBridge.toLp_smoothCircle_one_eq_smoothL2 V
  unfold chargeTransform
  congr 1
  rw [← localCharge38_eq_periodCharge V.val.toFun (smoothPeriodic_contDiff 1 V) V.property j]
  refine chargeSobolev38_smooth (m + 1) j (by omega) (by omega) V.val.toFun
    (smoothPeriodic_contDiff 1 V) V.property (coeffVec L m z) fun n => ?_
  rw [coeffVec_apply, hinv, hwsm]
  rfl

/-! ### Finitely supported coordinates have smooth chart preimages -/

open NlsGge.Signed.Periodic NlsGge.Signed.Periodic.FiniteGap in
/-- Every finitely supported `z ∈ h^m` is the transported coordinate vector of a smooth `L`-periodic field (the finite-gap
chart), in the unit-level form used by `chargeTransform_smooth_unit`. -/
theorem exists_chart_of_finite_support (L : ℝ) (hL : 0 < L) (m : ℕ) (z : SobolevCarrier38 (m : ℝ))
    (hfin : (Function.support (sequenceSobolevEmbed m z : ℤ → ℂ)).Finite) :
    ∃ u : SmoothPeriodic L, ∀ V : SmoothPeriodic 1,
      (∀ y : ℝ, V.val.toFun y = (L : ℂ) * u.val.toFun (L * y)) →
      (sequenceSobolevEmbed m z : ℤ → ℂ) = fun n => (Real.sqrt L : ℂ)⁻¹ *
        physicalBirkhoff (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (smoothCircle 1 V)) n := by
  classical
  set Λ : Finset ℤ := hfin.toFinset
  set z' : Λ → ℂ := fun i => (sequenceSobolevEmbed m z : ℤ → ℂ) i
  refine ⟨finiteGapChart L hL Λ z', fun V hV => ?_⟩
  rw [toLp_unitize_finiteGapChart L hL Λ z' V hV]
  funext n
  rw [chart_coordinates L hL Λ z' n]
  unfold extZeroFun
  by_cases hn : n ∈ Λ
  · rw [dif_pos hn]
  · rw [dif_neg hn]
    have : n ∉ Function.support (sequenceSobolevEmbed m z : ℤ → ℂ) := by
      simpa [Λ] using hn
    simpa using this

/-! ### Density: continuous functionals agreeing on finitely supported coordinates coincide -/

theorem eq_of_agree_finite_support (m : ℕ) (G H : SobolevCarrier38 (m : ℝ) → ℝ)
    (hG : Continuous G) (hH : Continuous H)
    (hagree : ∀ z : SobolevCarrier38 (m : ℝ),
      (Function.support (sequenceSobolevEmbed m z : ℤ → ℂ)).Finite → G z = H z) :
    G = H := by
  funext x
  set y : SobolevHilbert (m : ℝ) := ofCarrier38 _ x
  have hT := tendsto_truncSobolev38 (m : ℝ) y
  have hT' : Filter.Tendsto (fun N : ℕ => toCarrier38 _ (truncSobolev38 (m : ℝ) N y)) Filter.atTop
      (nhds x) := ((continuous_toCarrier38 _).tendsto _).comp hT
  have h1 := (hG.tendsto x).comp hT'
  have h2 := (hH.tendsto x).comp hT'
  refine tendsto_nhds_unique h1 (h2.congr fun N => ?_)
  simp only [Function.comp_apply]
  refine (hagree _ ?_).symm
  refine (Finset.Icc (-(N : ℤ)) N).finite_toSet.subset ?_
  intro n hn
  by_contra hNn
  apply hn
  rw [congrFun (sequenceSobolevEmbed_coe m _) n]
  have := truncSobolev38_apply (m : ℝ) N y n
  rw [Finset.mem_coe] at hNn
  rw [if_neg hNn] at this
  exact this

end NlsGge.InfiniteVolume.Hierarchy.NormalFormIdentification
