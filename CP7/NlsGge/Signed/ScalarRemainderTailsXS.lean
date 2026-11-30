import NlsGge.Signed.ScalarRemainderTailsBridge
import NlsGge.Signed.ScalarRemainderTailsUniform
import NlsGge.InfiniteVolume.PositiveEnergy.SlotBounds
import NlsGge.Sobolev.WeightedProjection
import NlsGge.Signed.ScalarRemainderTailsG2
import NlsGge.InfiniteVolume.PositiveEnergy.Conjunct3

/-!
# FP-10 clause (1) on the physical weighted space `X_{S,s,L}` (hard-chain, round 37)

`scalarTails_XS`: for `cS·F ≤ S`, `0 ≤ a_j ≤ B ω_j`, `1/2 < s < 1 − 1/p`:
`∀ M ∀ ε > 0 ∃ J₀ ∀ J ≥ J₀ ∀ L ≥ 1 ∀ c ∈ X_{S,s,L}, ‖c‖ ≤ M → Σ_{j>J} a_j |Q_{2j,L}(u_c) − ∫|u_c^{(j)}|²| ≤ ε` (ENNReal sum), and the same for
every Fourier projection `P_N c`.  Proof = MO-15 `conjunct_one` pattern with the periodic inputs `periodicG1_XS` and
`uniform_tail_periodic` (convex reference `F_{p,b}`), slot norms through `inclF` (`slot_norm_le`, `weightedComparison_norm_sq_le`).
-/

set_option autoImplicit false
open scoped ENNReal ContDiff

namespace NlsGge.Signed.Periodic.ScalarTails

open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.PositiveEnergy NlsGge.InfiniteVolume.PositiveEnergy.MO15Analytic
open NlsGge.Hierarchy.Positive.WordSymbol NlsGge.Signed

noncomputable section

theorem scalarTails_XS_main {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {S : ℝ → ℝ} {cS : ℝ} (hcS : 0 < cS)
    (hlow : ∀ r, cS * factorialSymbol p b r ≤ S r) (hSpos : ∀ r, 0 < S r)
    {B : ℝ} {a : ℕ → ℝ} (ha0 : ∀ j, 0 ≤ a j) (haB : ∀ j, a j ≤ B * factorialWeight p b j)
    {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p) :
    ∀ M : ℝ, ∀ ε : ℝ, 0 < ε → ∃ J₀ : ℕ, ∀ J : ℕ, J₀ ≤ J → ∀ L : ℝ, 1 ≤ L →
      ∀ c : WeightedCircle (sobolevWeight S hSpos s) L, ‖c‖ ≤ M →
        ∑' j : ℕ, (if J < j then ENNReal.ofReal (a j *
          |NlsGge.Hierarchy.Positive.periodCharge j L (fourierSeriesTsum L (c : ℤ → ℂ)) -
            ∫ x in (0 : ℝ)..L, ‖iteratedDeriv j (fourierSeriesTsum L (c : ℤ → ℂ)) x‖ ^ 2|) else 0)
          ≤ ENNReal.ofReal ε := by
  intro M ε hε
  have hp0 : 0 < p := by linarith
  have hF := isConvexReference_factorialWeight p b
  set M' : ℝ := Real.sqrt (2 * cS⁻¹) * max M 1 with hM'
  obtain ⟨_, hut⟩ := uniform_tail_periodic hp hb hF (s := s) (by linarith) hs2 (B := B)
    (fun j => ⟨ha0 j, haB j⟩) 4 M' (by norm_num)
  obtain ⟨J₀, hJ₀⟩ := hut ε hε
  refine ⟨J₀, fun J hJ L hL c hc => ?_⟩
  have hL0 : 0 < L := by linarith
  set bc : ℤ → ℝ := fun t => max ‖(c : ℤ → ℂ) t‖ ‖(c : ℤ → ℂ) (-t)‖ with hbc
  have hcoe : ((inclF hp0 hcS hlow hSpos s L c : WeightedCircle
      (convexSobolevWeight hp0 hF s) L) : ℤ → ℂ) = (c : ℤ → ℂ) :=
    funext fun n => NlsGge.Pilot.weightedComparison_apply _ _ cS⁻¹ (inv_nonneg.mpr hcS.le)
      (weight_comparison hp0 hcS hlow hSpos s L) c n
  have hslot : ∑' t : ℤ, ENNReal.ofReal ((convexSobolevWeight hp0 hF s).toFun (freq L t) *
      bc t ^ 2) ≤ ENNReal.ofReal (M' ^ 2) := by
    have h1 := slot_norm_le hp0 hF s (inclF hp0 hcS hlow hSpos s L c)
    rw [hcoe] at h1
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    have h2 := NlsGge.Pilot.weightedComparison_norm_sq_le _ _ cS⁻¹ (inv_nonneg.mpr hcS.le)
      (weight_comparison hp0 hcS hlow hSpos s L) c
    have h3 : ‖c‖ ^ 2 ≤ (max M 1) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hc.trans (le_max_left _ _)) 2
    have h4 : M' ^ 2 = 2 * cS⁻¹ * (max M 1) ^ 2 := by
      rw [hM', mul_pow, Real.sq_sqrt (by positivity)]
    have hci : 0 ≤ cS⁻¹ := inv_nonneg.mpr hcS.le
    have h5 : ‖(inclF hp0 hcS hlow hSpos s L c : WeightedCircle (convexSobolevWeight hp0 hF s) L)‖ ^ 2
        ≤ cS⁻¹ * ‖c‖ ^ 2 := h2
    rw [h4]
    nlinarith [mul_le_mul_of_nonneg_left h3 hci]
  refine le_trans (ENNReal.tsum_le_tsum fun j => ?_)
    (hJ₀ J hJ L hL (fun k => Paths k) (fun k => by
        have := card_paths_le k
        calc (Fintype.card (Paths k) : ℝ) ≤ (4 : ℝ) ^ k := by exact_mod_cast this
          _ ≤ (4 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega))
      (fun k _ _ t => bc t)
      (fun k x i t => le_trans (norm_nonneg _) (le_max_left _ _))
      (fun k x i => hslot))
  by_cases hj : J < j
  · simp only [if_pos hj]
    rw [ENNReal.ofReal_mul (ha0 j)]
    refine mul_le_mul' le_rfl ?_
    exact periodicG1_XS hp0 hb hcS hlow hSpos s hL0 j c
  · simp [hj]

/-- **FP-10 clause (1) on `X_{S,s,L}`**, including every Fourier projection. -/
theorem scalarTails_XS {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {S : ℝ → ℝ} {cS : ℝ} (hcS : 0 < cS)
    (hlow : ∀ r, cS * factorialSymbol p b r ≤ S r) (hSpos : ∀ r, 0 < S r)
    {B : ℝ} {a : ℕ → ℝ} (ha0 : ∀ j, 0 ≤ a j) (haB : ∀ j, a j ≤ B * factorialWeight p b j)
    {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p) :
    ∀ M : ℝ, ∀ ε : ℝ, 0 < ε → ∃ J₀ : ℕ, ∀ J : ℕ, J₀ ≤ J → ∀ L : ℝ, 1 ≤ L →
      ∀ c : WeightedCircle (sobolevWeight S hSpos s) L, ‖c‖ ≤ M →
        (∑' j : ℕ, (if J < j then ENNReal.ofReal (a j *
          |NlsGge.Hierarchy.Positive.periodCharge j L (fourierSeriesTsum L (c : ℤ → ℂ)) -
            ∫ x in (0 : ℝ)..L, ‖iteratedDeriv j (fourierSeriesTsum L (c : ℤ → ℂ)) x‖ ^ 2|) else 0)
          ≤ ENNReal.ofReal ε) ∧
        ∀ N : ℕ, ∑' j : ℕ, (if J < j then ENNReal.ofReal (a j *
          |NlsGge.Hierarchy.Positive.periodCharge j L (fourierSeriesTsum L
              (NlsGge.Pilot.weightedProjection _ (NlsGge.Pilot.symmetricModes N) c : ℤ → ℂ)) -
            ∫ x in (0 : ℝ)..L, ‖iteratedDeriv j (fourierSeriesTsum L
              (NlsGge.Pilot.weightedProjection _ (NlsGge.Pilot.symmetricModes N) c : ℤ → ℂ)) x‖ ^ 2|)
            else 0) ≤ ENNReal.ofReal ε := by
  intro M ε hε
  obtain ⟨J₀, hJ₀⟩ := scalarTails_XS_main hp hb hcS hlow hSpos ha0 haB hs1 hs2 M ε hε
  refine ⟨J₀, fun J hJ L hL c hc => ⟨hJ₀ J hJ L hL c hc, fun N => ?_⟩⟩
  exact hJ₀ J hJ L hL _ ((NlsGge.Pilot.weightedProjection_norm_le _ _ c).trans hc)

/-! ### Clause (2)/(2'): differentiability and common-direction derivative tails on `X_{S,s,L}` -/

/-- `inclF` as a real continuous linear map `X_{S,s,L} → X_{F,s,L}`. -/
def inclFCLM {p b : ℝ} (hp : 0 < p) {S : ℝ → ℝ} {cS : ℝ} (hcS : 0 < cS)
    (hlow : ∀ r, cS * factorialSymbol p b r ≤ S r) (hSpos : ∀ r, 0 < S r) (s L : ℝ) :
    WeightedCircle (sobolevWeight S hSpos s) L →L[ℝ]
      WeightedCircle (convexSobolevWeight hp (isConvexReference_factorialWeight p b) s) L :=
  ((inclF hp hcS hlow hSpos s L).restrictScalars ℝ).mkContinuous (Real.sqrt cS⁻¹) fun c => by
    have h2 := NlsGge.Pilot.weightedComparison_norm_sq_le _ _ cS⁻¹ (inv_nonneg.mpr hcS.le)
      (weight_comparison hp hcS hlow hSpos s L) c
    have h2' : ‖inclF hp hcS hlow hSpos s L c‖ ^ 2 ≤ (Real.sqrt cS⁻¹ * ‖c‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr hcS.le)]; exact h2
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2'

theorem inclFCLM_coe {p b : ℝ} (hp : 0 < p) {S : ℝ → ℝ} {cS : ℝ} (hcS : 0 < cS)
    (hlow : ∀ r, cS * factorialSymbol p b r ≤ S r) (hSpos : ∀ r, 0 < S r) (s L : ℝ)
    (c : WeightedCircle (sobolevWeight S hSpos s) L) :
    ((inclFCLM hp hcS hlow hSpos s L c : WeightedCircle
      (convexSobolevWeight hp (isConvexReference_factorialWeight p b) s) L) : ℤ → ℂ) = (c : ℤ → ℂ) :=
  funext fun n => NlsGge.Pilot.weightedComparison_apply _ _ cS⁻¹ (inv_nonneg.mpr hcS.le)
    (weight_comparison hp hcS hlow hSpos s L) c n

/-- The remainder on `X_{S,s,L}` factors through the convex carrier. -/
theorem remainderXS_eq {p b : ℝ} (hp : 0 < p) (hb : 0 < b) {S : ℝ → ℝ} {cS : ℝ} (hcS : 0 < cS)
    (hlow : ∀ r, cS * factorialSymbol p b r ≤ S r) (hSpos : ∀ r, 0 < S r) (s : ℝ) {L : ℝ} (hL : 0 < L)
    (j : ℕ) :
    (fun c : WeightedCircle (sobolevWeight S hSpos s) L =>
      NlsGge.Hierarchy.Positive.periodCharge j L (fourierSeriesTsum L (c : ℤ → ℂ)) -
        ∫ x in (0 : ℝ)..L, ‖iteratedDeriv j (fourierSeriesTsum L (c : ℤ → ℂ)) x‖ ^ 2) =
      fun c => weightedRemainder hp hb (isConvexReference_factorialWeight p b) s hL j (fun _ => (1 : ℝ))
        (inclFCLM hp hcS hlow hSpos s L c) := by
  funext c
  rw [scalarRemainder_eq_localized (fieldOf_contDiff hp hb hcS hlow hSpos s hL c) j L,
    fieldOf_eq_convexField hp hb hcS hlow hSpos s hL c]
  rfl

theorem remainderXS_contDiff {p b : ℝ} (hp : 0 < p) (hb : 0 < b) {S : ℝ → ℝ} {cS : ℝ} (hcS : 0 < cS)
    (hlow : ∀ r, cS * factorialSymbol p b r ≤ S r) (hSpos : ∀ r, 0 < S r) (s : ℝ) {L : ℝ} (hL : 0 < L)
    (j : ℕ) :
    ContDiff ℝ 1 (fun c : WeightedCircle (sobolevWeight S hSpos s) L =>
      NlsGge.Hierarchy.Positive.periodCharge j L (fourierSeriesTsum L (c : ℤ → ℂ)) -
        ∫ x in (0 : ℝ)..L, ‖iteratedDeriv j (fourierSeriesTsum L (c : ℤ → ℂ)) x‖ ^ 2) := by
  rw [remainderXS_eq hp hb hcS hlow hSpos s hL j]
  exact (weightedRemainder_contDiff hp hb (isConvexReference_factorialWeight p b) s hL (fun _ => (1 : ℝ))
    continuous_const j).comp
    (inclFCLM hp hcS hlow hSpos s L).contDiff

/-- Fréchet derivative bound on `X_{S,s,L}` (periodic `weighted_G2` through `inclF`). -/
theorem derivBoundXS {p b : ℝ} (hp : 0 < p) (hb : 0 < b) {S : ℝ → ℝ} {cS : ℝ} (hcS : 0 < cS)
    (hlow : ∀ r, cS * factorialSymbol p b r ≤ S r) (hSpos : ∀ r, 0 < S r) (s : ℝ) {L : ℝ} (hL : 0 < L)
    (j : ℕ) (c h : WeightedCircle (sobolevWeight S hSpos s) L) :
    ENNReal.ofReal |fderiv ℝ (fun c : WeightedCircle (sobolevWeight S hSpos s) L =>
      NlsGge.Hierarchy.Positive.periodCharge j L (fourierSeriesTsum L (c : ℤ → ℂ)) -
        ∫ x in (0 : ℝ)..L, ‖iteratedDeriv j (fourierSeriesTsum L (c : ℤ → ℂ)) x‖ ^ 2) c h| ≤
      ∑ k ∈ Finset.Icc 1 j, ENNReal.ofReal ((L ^ k)⁻¹) *
        ∑ x : Paths k × Fin (2 * k + 2), sectorT j k L 0
          (betaPol (fun t => max ‖(c : ℤ → ℂ) t‖ ‖(c : ℤ → ℂ) (-t)‖)
            (fun t => max ‖(h : ℤ → ℂ) t‖ ‖(h : ℤ → ℂ) (-t)‖) x.2) := by
  rw [remainderXS_eq hp hb hcS hlow hSpos s hL j]
  set I := inclFCLM hp hcS hlow hSpos s L
  have hR := (weightedRemainder_contDiff hp hb (isConvexReference_factorialWeight p b) s hL
    (fun _ => (1 : ℝ)) continuous_const j).differentiable one_ne_zero (I c)
  have hcomp := hR.hasFDerivAt.comp c I.hasFDerivAt
  have key : fderiv ℝ (fun c' => weightedRemainder hp hb (isConvexReference_factorialWeight p b) s hL j
      (fun _ => (1 : ℝ)) (I c')) c h =
      fderiv ℝ (fun v => weightedRemainder hp hb (isConvexReference_factorialWeight p b) s hL j
        (fun _ => (1 : ℝ)) v) (I c) (I h) := by
    have hf := hcomp.fderiv
    exact congrArg (fun T => T h) hf
  rw [key]
  have hb2 := periodicWeighted_G2 hp hb (isConvexReference_factorialWeight p b) s hL j (I c) (I h)
    hR.hasFDerivAt
  rw [inclFCLM_coe, inclFCLM_coe] at hb2
  exact hb2

/-- **FP-10 clause (2') on `X_{S,s,L}`**: common-direction derivative tails (MO-15 `conjunct_three` pattern, periodic inputs). -/
theorem derivTails_XS_main {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {S : ℝ → ℝ} {cS : ℝ} (hcS : 0 < cS)
    (hlow : ∀ r, cS * factorialSymbol p b r ≤ S r) (hSpos : ∀ r, 0 < S r)
    {B : ℝ} {a : ℕ → ℝ} (ha0 : ∀ j, 0 ≤ a j) (haB : ∀ j, a j ≤ B * factorialWeight p b j)
    {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p) :
    ∀ M : ℝ, ∀ ε : ℝ, 0 < ε → ∃ J₀ : ℕ, ∀ J : ℕ, J₀ ≤ J → ∀ L : ℝ, 1 ≤ L →
      ∀ c h : WeightedCircle (sobolevWeight S hSpos s) L, ‖c‖ ≤ M → ‖h‖ ≤ 1 →
        ∑' j : ℕ, (if J < j then ENNReal.ofReal (a j *
          |fderiv ℝ (fun c : WeightedCircle (sobolevWeight S hSpos s) L =>
            NlsGge.Hierarchy.Positive.periodCharge j L (fourierSeriesTsum L (c : ℤ → ℂ)) -
              ∫ x in (0 : ℝ)..L, ‖iteratedDeriv j (fourierSeriesTsum L (c : ℤ → ℂ)) x‖ ^ 2) c h|) else 0)
          ≤ ENNReal.ofReal ε := by
  intro M ε hε
  have hp0 : 0 < p := by linarith
  have hF := isConvexReference_factorialWeight p b
  set M' : ℝ := Real.sqrt (2 * cS⁻¹) * max M 1 with hM'
  obtain ⟨_, hut⟩ := uniform_tail_periodic hp hb hF (s := s) (by linarith) hs2 (B := B)
    (fun j => ⟨ha0 j, haB j⟩) 8 M' (by norm_num)
  obtain ⟨J₀, hJ₀⟩ := hut ε hε
  refine ⟨J₀, fun J hJ L hL c h hc hh => ?_⟩
  have hL0 : 0 < L := by linarith
  set bc : ℤ → ℝ := fun t => max ‖(c : ℤ → ℂ) t‖ ‖(c : ℤ → ℂ) (-t)‖ with hbc
  set bh : ℤ → ℝ := fun t => max ‖(h : ℤ → ℂ) t‖ ‖(h : ℤ → ℂ) (-t)‖ with hbh
  have hslot : ∀ (v : WeightedCircle (sobolevWeight S hSpos s) L), ‖v‖ ≤ max M 1 →
      ∑' t : ℤ, ENNReal.ofReal ((convexSobolevWeight hp0 hF s).toFun (freq L t) *
        (max ‖(v : ℤ → ℂ) t‖ ‖(v : ℤ → ℂ) (-t)‖) ^ 2) ≤ ENNReal.ofReal (M' ^ 2) := by
    intro v hv
    have h1 := slot_norm_le hp0 hF s (inclF hp0 hcS hlow hSpos s L v)
    have hcoe : ((inclF hp0 hcS hlow hSpos s L v : WeightedCircle
        (convexSobolevWeight hp0 hF s) L) : ℤ → ℂ) = (v : ℤ → ℂ) :=
      funext fun n => NlsGge.Pilot.weightedComparison_apply _ _ cS⁻¹ (inv_nonneg.mpr hcS.le)
        (weight_comparison hp0 hcS hlow hSpos s L) v n
    rw [hcoe] at h1
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    have h2 := NlsGge.Pilot.weightedComparison_norm_sq_le _ _ cS⁻¹ (inv_nonneg.mpr hcS.le)
      (weight_comparison hp0 hcS hlow hSpos s L) v
    have h3 : ‖v‖ ^ 2 ≤ (max M 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv 2
    have h4 : M' ^ 2 = 2 * cS⁻¹ * (max M 1) ^ 2 := by
      rw [hM', mul_pow, Real.sq_sqrt (by positivity)]
    have hci : 0 ≤ cS⁻¹ := inv_nonneg.mpr hcS.le
    have h5 : ‖(inclF hp0 hcS hlow hSpos s L v : WeightedCircle (convexSobolevWeight hp0 hF s) L)‖ ^ 2
        ≤ cS⁻¹ * ‖v‖ ^ 2 := h2
    rw [h4]
    nlinarith [mul_le_mul_of_nonneg_left h3 hci]
  have hcc := hslot c (hc.trans (le_max_left _ _))
  have hhh := hslot h (hh.trans (le_max_right _ _))
  refine le_trans (ENNReal.tsum_le_tsum fun j => ?_)
    (hJ₀ J hJ L hL (fun k => Paths k × Fin (2 * k + 2)) (fun k => card_slot_family_le k)
      (fun k x i t => betaPol bc bh x.2 i t)
      (fun k x i t => by
        unfold betaPol; split_ifs <;> exact (norm_nonneg _).trans (le_max_left _ _))
      (fun k x i => by
        unfold betaPol
        by_cases hix : i = x.2
        · simp only [hix, if_true]; exact hhh
        · simp only [hix, if_false]; exact hcc))
  by_cases hj : J < j
  · simp only [if_pos hj]
    rw [ENNReal.ofReal_mul (ha0 j)]
    refine mul_le_mul' le_rfl ?_
    exact derivBoundXS hp0 hb hcS hlow hSpos s hL0 j c h
  · simp [hj]

end

end NlsGge.Signed.Periodic.ScalarTails
