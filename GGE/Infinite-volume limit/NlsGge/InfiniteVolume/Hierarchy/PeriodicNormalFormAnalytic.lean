import NlsGge.Spectral.ChargeJensenSobolev38
import NlsGge.Spectral.TraceFormulaHk38
import NlsGge.InfiniteVolume.Hierarchy.PeriodicNormalFormBridge
import NlsGge.Atomic.G6.G6028
import NlsGge.Sobolev.PeriodicBridge
import NlsGge.Signed.Retained.BirkhoffClauses

/-!
# IN-HIERARCHY-NORMAL-FORM generic helpers: analyticity, mass case, cross-order agreement

CP7 hard-chain helper file, round 26.  Statement-shape-independent lemmas for the (pending) root
`periodic_charges_depend_on_actions`:

1. `chargeSobolev38_analyticOnNhd`: the existing continuous extension `chargeSobolev38 m j` of `Q_{2j}` to
   `H^{m-1}` is real-analytic for every `j ≤ m - 1` (quadratic Fourier part = difference of squared norms
   of continuous linear maps; remainder = finite sum of diagonals of continuous multilinear maps,
   `localRemainderMonomialValue38_polynomial`).  Generalizes the `j = 1` route of `G6031`.
2. `chargeSobolev38_zero_eq_norm_sq` / `chargeSobolev38_zero_eq_of_birkhoff_norm_eq`: the mass `Q_0` on
   `H^{m-1}` is `‖u‖²`, hence `Σ_n |Φ(u)_n|²`, hence depends only on the actions.
3. `chargeSobolev38_eq_of_birkhoff_norm_eq_all`: all `j ≤ m - 1` (j = 0 here, `1 ≤ j` from the bridge).
4. `physical_inverse_cross_order`: the inverse Birkhoff restrictions at orders `m ≤ m'` give the SAME
   physical field on common elements (with `chargeSobolev38_cross_m` this is clause (c)).
No new hypotheses.
-/

set_option autoImplicit false

open NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.GKDefinitionDesign NlsGge.Sobolev38
open NlsGge.HierarchyRiccati.Core

namespace NlsGge.InfiniteVolume.Hierarchy.NormalFormAnalytic

/-- `x ↦ ‖x‖²` is real-analytic on any real inner product space. -/
theorem analyticOnNhd_norm_sq {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] :
    AnalyticOnNhd ℝ (fun x : F => ‖x‖ ^ 2) Set.univ := by
  intro x _
  have h : (fun x : F => ‖x‖ ^ 2) = fun x : F => (innerSL ℝ : F →L[ℝ] F →L[ℝ] ℝ) x x := by
    funext y
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]
  rw [h]
  have hb := (innerSL ℝ : F →L[ℝ] F →L[ℝ] ℝ).analyticAt_bilinear (x, x)
  exact hb.comp (f := fun y : F => (y, y)) (analyticAt_id.prod analyticAt_id)

/-- The quadratic Fourier part `Σ (2πn)^{2j}|y_n|²` is real-analytic on `H^k` for `j ≤ k`. -/
theorem chargeQuad38_analyticOnNhd (k j : ℕ) (hj : j ≤ k) :
    AnalyticOnNhd ℝ (chargeQuad38 (k : ℝ) j) Set.univ := by
  set w := sobolevModeWeight (k : ℝ) with hw
  set v : ℤ → ℝ := fun n => 1 + (2 * Real.pi * (n : ℝ)) ^ (2 * j) with hv
  have hvpos : ∀ n : ℤ, 0 < v n := fun n => by
    have : 0 ≤ (2 * Real.pi * (n : ℝ)) ^ (2 * j) := by
      rw [pow_mul]; positivity
    simp only [hv]; linarith
  have : Fact (∀ n : ℤ, 0 < v n) := ⟨hvpos⟩
  set u : ℤ → ℝ := fun _ => 1 with hu
  have : Fact (∀ n : ℤ, 0 < u n) := ⟨fun _ => one_pos⟩
  have hC : 0 ≤ 1 + (2 * Real.pi) ^ (2 * j) := by positivity
  let Lv := weightedRealComparisonContinuous w v _ hC (chargeQuad_weight_le38 k j hj)
  have hu1 : ∀ n : ℤ, u n ≤ 1 * w n := fun n => by
    simp only [hu, hw, sobolevModeWeight_nat38, one_mul]
    exact one_le_pow₀ (by nlinarith [sq_nonneg (n : ℝ)])
  let Lu := weightedRealComparisonContinuous w u 1 zero_le_one hu1
  have heq : chargeQuad38 (k : ℝ) j = fun y => ‖Lv y‖ ^ 2 - ‖Lu y‖ ^ 2 := by
    funext y
    have h1 := weightedHilbert_hasSum v (show WeightedHilbert v from Lv y)
    have h2 := weightedHilbert_hasSum u (show WeightedHilbert u from Lu y)
    have h3 := h1.sub h2
    refine (h3.tsum_eq).symm ▸ ?_
    unfold chargeQuad38
    refine tsum_congr (fun n => ?_)
    show _ = v n * ‖(show WeightedHilbert w from y) n‖ ^ 2 -
      u n * ‖(show WeightedHilbert w from y) n‖ ^ 2
    simp only [hv, hu]; ring
  rw [heq]
  intro y _
  have hv' := (analyticOnNhd_norm_sq (F := WeightedRealHilbert v) (Lv y) (Set.mem_univ _)).comp
    (Lv.analyticAt y)
  have hu' := (analyticOnNhd_norm_sq (F := WeightedRealHilbert u) (Lu y) (Set.mem_univ _)).comp
    (Lu.analyticAt y)
  exact hv'.sub hu'

/-- `toCarrier38` as a continuous linear map (identity on the underlying type). -/
def toCarrierCLM38 (r : ℝ) : SobolevHilbert r →L[ℝ] SobolevCarrier38 r where
  toFun := toCarrier38 r
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_toCarrier38 r

/-- Each realized remainder monomial is real-analytic on `H^{M-1}`. -/
theorem localRemainderMonomialValue38_analyticOnNhd (M j : ℕ) (q : Jet →₀ ℕ) :
    AnalyticOnNhd ℝ (localRemainderMonomialValue38 M j q) Set.univ := by
  obtain ⟨n, -, L, hL⟩ := localRemainderMonomialValue38_polynomial M j q
  have h : localRemainderMonomialValue38 M j q = fun y => L (fun _ => y) := funext hL
  rw [h]
  intro y _
  let D : SobolevCarrier38 ((M - 1 : ℕ) : ℝ) →L[ℝ]
      (Fin n → SobolevCarrier38 ((M - 1 : ℕ) : ℝ)) :=
    ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ _
  show AnalyticAt ℝ (fun y => L (D y)) y
  exact L.analyticAt.comp (D.analyticAt y)

/-- **Analyticity of the charge extension**: `chargeSobolev38 m j` is real-analytic on `H^{m-1}`, `j ≤ m - 1`. -/
theorem chargeSobolev38_analyticOnNhd (m j : ℕ) (hj : j ≤ m - 1) :
    AnalyticOnNhd ℝ (chargeSobolev38 m j) Set.univ := by
  intro y _
  unfold chargeSobolev38
  refine (chargeQuad38_analyticOnNhd (m - 1) j hj y (Set.mem_univ _)).add ?_
  have hsum : ∀ q ∈ (normalizedRemainder38 j).support,
      AnalyticAt ℝ (fun y : SobolevHilbert ((m - 1 : ℕ) : ℝ) =>
        localRemainderMonomialValue38 m j q (toCarrier38 _ y)) y := fun q _ =>
    (localRemainderMonomialValue38_analyticOnNhd m j q _ (Set.mem_univ _)).comp
      ((toCarrierCLM38 _).analyticAt y)
  have := Finset.analyticAt_fun_sum (N := (normalizedRemainder38 j).support) hsum
  exact this

/-- `normalizedRemainder38 0` has empty support (copy of `NlsGge.Birkhoff.normalizedRemainder38_zero`, whose
module is not built in q1). -/
theorem normalizedRemainder38_zero' : (normalizedRemainder38 0).support = ∅ := by
  have h : formalChargeNonlinearRemainder 0 = 0 := by
    unfold formalChargeNonlinearRemainder formalChargeIntegrand formalChargeQuadraticMainTerm
    simp [p]
  unfold normalizedRemainder38 formalChargeRemainderNormalizedUniformNativeRecovery29Fourth
  rw [h]
  simp

/-- The mass extension is the squared `ℓ²` norm of the coefficients. -/
theorem chargeSobolev38_zero_eq_tsum (m : ℕ) (y : SobolevHilbert ((m - 1 : ℕ) : ℝ)) :
    chargeSobolev38 m 0 y = ∑' n : ℤ,
      ‖(show WeightedHilbert (sobolevModeWeight ((m - 1 : ℕ) : ℝ)) from y) n‖ ^ 2 := by
  unfold chargeSobolev38
  rw [normalizedRemainder38_zero']
  simp [chargeQuad38]

/-- On `H^{m-1}` elements representing `u ∈ L²`, the mass is `‖u‖²`. -/
theorem chargeSobolev38_zero_eq_norm_sq (m : ℕ) (u : PhysicalL2)
    (y : SobolevHilbert ((m - 1 : ℕ) : ℝ))
    (hy : ∀ n : ℤ, (show WeightedHilbert (sobolevModeWeight ((m - 1 : ℕ) : ℝ)) from y) n =
      physicalFourier u n) :
    chargeSobolev38 m 0 y = ‖u‖ ^ 2 := by
  rw [chargeSobolev38_zero_eq_tsum]
  have hS := lp.hasSum_norm (p := 2) (by norm_num) (NlsGge.Pilot.physicalFourierL2 u)
  rw [LinearIsometryEquiv.norm_map] at hS
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hS
  have hS' : HasSum (fun n : ℤ => ‖physicalFourier u n‖ ^ 2) (‖u‖ ^ 2) := by
    simpa only [NlsGge.Pilot.physicalFourierL2_apply] using hS
  rw [← hS'.tsum_eq]
  exact tsum_congr fun n => by rw [hy n]

/-- The mass on `H^{m-1}` depends only on the Birkhoff actions. -/
theorem chargeSobolev38_zero_eq_of_birkhoff_norm_eq (m : ℕ) (u v : PhysicalL2)
    (y yv : SobolevHilbert ((m - 1 : ℕ) : ℝ))
    (hy : ∀ n : ℤ, (show WeightedHilbert (sobolevModeWeight ((m - 1 : ℕ) : ℝ)) from y) n =
      physicalFourier u n)
    (hyv : ∀ n : ℤ, (show WeightedHilbert (sobolevModeWeight ((m - 1 : ℕ) : ℝ)) from yv) n =
      physicalFourier v n)
    (h : ∀ n : ℤ, ‖physicalBirkhoff u n‖ ^ 2 = ‖physicalBirkhoff v n‖ ^ 2) :
    chargeSobolev38 m 0 y = chargeSobolev38 m 0 yv := by
  rw [chargeSobolev38_zero_eq_norm_sq m u y hy, chargeSobolev38_zero_eq_norm_sq m v yv hyv]
  have hu := (G6028.2.1 u)
  have hv := (G6028.2.1 v)
  have eu : (fun n : ℤ => actualGapActionAllE02_38 u n) = fun n => ‖physicalBirkhoff u n‖ ^ 2 :=
    funext fun n => (G6028.1 u n).2.2
  have ev : (fun n : ℤ => actualGapActionAllE02_38 v n) = fun n => ‖physicalBirkhoff v n‖ ^ 2 :=
    funext fun n => (G6028.1 v n).2.2
  rw [eu] at hu
  rw [ev] at hv
  have e : (fun n : ℤ => ‖physicalBirkhoff u n‖ ^ 2) = fun n => ‖physicalBirkhoff v n‖ ^ 2 :=
    funext h
  rw [e] at hu
  exact hu.unique hv

/-- Action dependence of every charge extension `chargeSobolev38 m j`, `j ≤ m - 1`, `2 ≤ m`. -/
theorem chargeSobolev38_eq_of_birkhoff_norm_eq_all (m j : ℕ) (hm : 2 ≤ m) (hj : j ≤ m - 1)
    (u v : PhysicalL2) (y yv : SobolevHilbert ((m - 1 : ℕ) : ℝ))
    (hy : ∀ n : ℤ, (show WeightedHilbert (sobolevModeWeight ((m - 1 : ℕ) : ℝ)) from y) n =
      physicalFourier u n)
    (hyv : ∀ n : ℤ, (show WeightedHilbert (sobolevModeWeight ((m - 1 : ℕ) : ℝ)) from yv) n =
      physicalFourier v n)
    (h : ∀ n : ℤ, ‖physicalBirkhoff u n‖ ^ 2 = ‖physicalBirkhoff v n‖ ^ 2) :
    chargeSobolev38 m j y = chargeSobolev38 m j yv := by
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · exact chargeSobolev38_zero_eq_of_birkhoff_norm_eq m u v y yv hy hyv h
  · exact NormalFormBridge.chargeSobolev38_eq_of_birkhoff_norm_eq m j hj1 (by omega) u v y yv
      hy hyv h

/-- Cross-order agreement of the physical inverse images: for `m ≤ m'` and `z ∈ h^m`, `z' ∈ h^{m'}` with
the same `ℓ²` sequence, the inverse Birkhoff restrictions give the same physical field. -/
theorem physical_inverse_cross_order (m m' : ℕ) (z : SobolevCarrier38 (m : ℝ))
    (z' : SobolevCarrier38 (m' : ℝ)) (h : sequenceSobolevEmbed m' z' = sequenceSobolevEmbed m z) :
    physicalSobolevEmbed m' (inverseBirkhoffSobolev m' z') =
      physicalSobolevEmbed m (inverseBirkhoffSobolev m z) := by
  rw [(NlsGge.Signed.Retained.BirkhoffClauses.clauseB1 m').2.2.2.2.2 z',
    (NlsGge.Signed.Retained.BirkhoffClauses.clauseB1 m).2.2.2.2.2 z, h]

end NlsGge.InfiniteVolume.Hierarchy.NormalFormAnalytic
