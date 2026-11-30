import NlsGge.Signed.ScalarRemainderTailsXS
import NlsGge.Signed.PhysicalPeriodIdentities
import NlsGge.Signed.PhysicalPeriodSymbols

/-!
# FP-10 clause (4): a fixed period `0 < L < 1` by exact rescaling (hard-chain, round 38)


exact rescaling with period-dependent constants" (`thm:FP-10` statement; `proof:FP-10` last line, via
IN-PHYSICAL-PERIOD).  No new lattice lemma.  For `v(y) = L u(Ly)` (period one, the literal IN-PHYSICAL-PERIOD
scaling `periodUnitize`):
* coefficients: `ĉ'_n = √L ĉ_n` (`fourierSeriesTsum_rescale`);
* remainders: `R_{j,1}(v) = L^{2j+1} R_{j,L}(u)` (`scalarRemainder_unit_scaling`: `periodCharge_unit_scaling`
  of IN-PHYSICAL-PERIOD plus the chain rule for `∫|u^{(j)}|²`);
* symbol: `S'(r) = S(r/L)` satisfies `cS F_{p,b/L} ≤ S'` (`factorialSymbol_div_period`), coefficients
  `a_j L^{-2j-1} ≤ (B/L) ω_{p,b/L}(j)` (`factorialWeight_div_period`);
* norms: `‖v‖_{S',s,1} ≤ √L (L²)^{-s/2} ‖u‖_{S,s,L}` for `L ≤ 1` (`rescaleCLM`).
The period-one case of the uniform theorems (`scalarTails_XS_main`, `derivTails_XS_main`) with the changed
constants then gives the two tails at period `L`.
-/

set_option autoImplicit false
open scoped ENNReal ContDiff
open MeasureTheory

namespace NlsGge.Signed.Periodic.ScalarTails

open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.PositiveEnergy NlsGge.InfiniteVolume.PositiveEnergy.MO15Analytic
open NlsGge.Hierarchy.Positive.WordSymbol NlsGge.Signed

noncomputable section

/-- `∫₀¹|v^{(j)}|² = L^{2j+1} ∫₀ᴸ |u^{(j)}|²` for `v(y) = L u(Ly)`. -/
theorem gradient_unit_scaling {L : ℝ} (hL : 0 < L) (u : ℝ → ℂ) (hu : ContDiff ℝ ∞ u) (j : ℕ) :
    (∫ x in (0 : ℝ)..1, ‖iteratedDeriv j (fun y => (L : ℂ) * u (L * y)) x‖ ^ 2) =
      L ^ (2 * j + 1) * ∫ x in (0 : ℝ)..L, ‖iteratedDeriv j u x‖ ^ 2 := by
  have hd : ∀ x, iteratedDeriv j (fun y => (L : ℂ) * u (L * y)) x =
      (L : ℂ) * ((L ^ j : ℝ) • iteratedDeriv j u (L * x)) := by
    intro x
    rw [iteratedDeriv_const_mul_field (L : ℂ) (fun y => u (L * y)),
      iteratedDeriv_comp_const_smul (hu.of_le (by exact_mod_cast le_top)) L]
  simp_rw [hd]
  have hn : ∀ x, ‖(L : ℂ) * ((L ^ j : ℝ) • iteratedDeriv j u (L * x))‖ ^ 2 =
      L ^ (2 * j + 2) * ‖iteratedDeriv j u (L * x)‖ ^ 2 := by
    intro x
    rw [norm_mul, norm_smul, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hL, abs_of_pos (pow_pos hL j)]
    ring
  simp_rw [hn]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun x => ‖iteratedDeriv j u x‖ ^ 2) hL.ne']
  simp only [mul_zero, mul_one, smul_eq_mul]
  rw [show 2 * j + 2 = (2 * j + 1) + 1 by omega, pow_succ]
  field_simp

/-- `R_{j,1}(v) = L^{2j+1} R_{j,L}(u)` for `v(y) = L u(Ly)`. -/
theorem scalarRemainder_unit_scaling {L : ℝ} (hL : 0 < L) (u : ℝ → ℂ) (hu : ContDiff ℝ ∞ u) (j : ℕ) :
    NlsGge.Hierarchy.Positive.periodCharge j 1 (fun y => (L : ℂ) * u (L * y)) -
        ∫ x in (0 : ℝ)..1, ‖iteratedDeriv j (fun y => (L : ℂ) * u (L * y)) x‖ ^ 2 =
      L ^ (2 * j + 1) * (NlsGge.Hierarchy.Positive.periodCharge j L u -
        ∫ x in (0 : ℝ)..L, ‖iteratedDeriv j u x‖ ^ 2) := by
  rw [(periodCharge_unit_scaling L hL u hu j).2.2, gradient_unit_scaling hL u hu j]
  ring

theorem freq_one_div {L : ℝ} (hL : 0 < L) (n : ℤ) : freq 1 n / L = freq L n := by
  unfold freq; field_simp

/-- Weight comparison for the rescaled symbol `S(·/L)` at period one, `0 < L ≤ 1`. -/
theorem rescale_weight_le {S : ℝ → ℝ} (hSpos : ∀ r, 0 < S r) {s : ℝ} (hs : 0 ≤ s) {L : ℝ} (hL : 0 < L)
    (hL1 : L ≤ 1) (n : ℤ) :
    (sobolevWeight (fun r => S (r / L)) (fun r => hSpos (r / L)) s).toFun (freq 1 n) ≤
      (L ^ 2) ^ (-s) * (sobolevWeight S hSpos s).toFun (freq L n) := by
  change S (freq 1 n / L) * (1 + freq 1 n ^ 2) ^ (-s) ≤ (L ^ 2) ^ (-s) * (S (freq L n) * (1 + freq L n ^ 2) ^ (-s))
  rw [freq_one_div hL]
  have h1 : freq 1 n = L * freq L n := by unfold freq; field_simp
  have h2 : (L ^ 2) ^ (-s) * (1 + freq L n ^ 2) ^ (-s) = (L ^ 2 * (1 + freq L n ^ 2)) ^ (-s) :=
    (Real.mul_rpow (by positivity) (by positivity)).symm
  have h3 : (1 + freq 1 n ^ 2) ^ (-s) ≤ (L ^ 2 * (1 + freq L n ^ 2)) ^ (-s) := by
    apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
    rw [h1]
    nlinarith [sq_nonneg (freq L n), mul_pos hL hL]
  calc S (freq L n) * (1 + freq 1 n ^ 2) ^ (-s)
      ≤ S (freq L n) * ((L ^ 2) ^ (-s) * (1 + freq L n ^ 2) ^ (-s)) := by
        rw [h2]; exact mul_le_mul_of_nonneg_left h3 (hSpos _).le
    _ = (L ^ 2) ^ (-s) * (S (freq L n) * (1 + freq L n ^ 2) ^ (-s)) := by ring

/-- The rescaling `c ↦ √L c : X_{S,s,L} → X_{S(·/L),s,1}` (`0 < L ≤ 1`) as a real continuous linear map. -/
def rescaleCLM {S : ℝ → ℝ} (hSpos : ∀ r, 0 < S r) {s : ℝ} (hs : 0 ≤ s) {L : ℝ} (hL : 0 < L) (hL1 : L ≤ 1) :
    WeightedCircle (sobolevWeight S hSpos s) L →L[ℝ]
      WeightedCircle (sobolevWeight (fun r => S (r / L)) (fun r => hSpos (r / L)) s) 1 :=
  (((Real.sqrt L : ℂ)) • NlsGge.Pilot.weightedComparisonContinuous _ _ ((L ^ 2) ^ (-s))
    (Real.rpow_nonneg (sq_nonneg L) _) (rescale_weight_le hSpos hs hL hL1)).restrictScalars ℝ

theorem rescaleCLM_coe {S : ℝ → ℝ} (hSpos : ∀ r, 0 < S r) {s : ℝ} (hs : 0 ≤ s) {L : ℝ} (hL : 0 < L)
    (hL1 : L ≤ 1) (c : WeightedCircle (sobolevWeight S hSpos s) L) (n : ℤ) :
    ((rescaleCLM hSpos hs hL hL1 c : WeightedCircle
      (sobolevWeight (fun r => S (r / L)) (fun r => hSpos (r / L)) s) 1) : ℤ → ℂ) n =
      (Real.sqrt L : ℂ) * (c : ℤ → ℂ) n := rfl

theorem rescaleCLM_norm_le {S : ℝ → ℝ} (hSpos : ∀ r, 0 < S r) {s : ℝ} (hs : 0 ≤ s) {L : ℝ} (hL : 0 < L)
    (hL1 : L ≤ 1) (c : WeightedCircle (sobolevWeight S hSpos s) L) :
    ‖rescaleCLM hSpos hs hL hL1 c‖ ≤ Real.sqrt L * Real.sqrt ((L ^ 2) ^ (-s)) * ‖c‖ := by
  change ‖(Real.sqrt L : ℂ) • NlsGge.Pilot.weightedComparisonContinuous _ _ ((L ^ 2) ^ (-s))
    (Real.rpow_nonneg (sq_nonneg L) _) (rescale_weight_le hSpos hs hL hL1) c‖ ≤ _
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
  exact mul_le_mul_of_nonneg_left (NlsGge.Pilot.weightedComparison_norm_le _ _ _
    (Real.rpow_nonneg (sq_nonneg L) _) (rescale_weight_le hSpos hs hL hL1) c) (Real.sqrt_nonneg _)

/-- The period-one field of the rescaled coefficients is `y ↦ L u(Ly)`. -/
theorem fourierSeriesTsum_rescale {L : ℝ} (hL : 0 < L) (c : ℤ → ℂ) :
    fourierSeriesTsum 1 (fun n => (Real.sqrt L : ℂ) * c n) =
      fun y => (L : ℂ) * fourierSeriesTsum L c (L * y) := by
  funext y
  unfold fourierSeriesTsum
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have hsq : (Real.sqrt L : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hL).ne'
  have hLsq : (L : ℂ) = (Real.sqrt L : ℂ) * (Real.sqrt L : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hL.le]
  have hph : (freq 1 n : ℂ) * (y : ℂ) = (freq L n : ℂ) * ((L * y : ℝ) : ℂ) := by
    have : freq 1 n * y = freq L n * (L * y) := by unfold freq; field_simp
    exact_mod_cast this
  have hexp : Complex.exp (Complex.I * (freq 1 n : ℂ) * (y : ℂ)) =
      Complex.exp (Complex.I * (freq L n : ℂ) * ((L * y : ℝ) : ℂ)) := by
    rw [mul_assoc, hph, ← mul_assoc]
  simp only [Real.sqrt_one, Complex.ofReal_one, inv_one, one_mul]
  rw [hexp, hLsq]
  field_simp


/-- The remainder at period `L` is `L^{-2j-1}` times the period-one remainder of the rescaled field. -/
theorem remainder_rescale {p b : ℝ} (hp0 : 0 < p) (hb : 0 < b) {S : ℝ → ℝ} {cS : ℝ} (hcS : 0 < cS)
    (hlow : ∀ r, cS * factorialSymbol p b r ≤ S r) (hSpos : ∀ r, 0 < S r) {s : ℝ} (hs : 0 ≤ s)
    {L : ℝ} (hL : 0 < L) (hL1 : L ≤ 1) (j : ℕ) :
    (fun c : WeightedCircle (sobolevWeight S hSpos s) L =>
      NlsGge.Hierarchy.Positive.periodCharge j L (fourierSeriesTsum L (c : ℤ → ℂ)) -
        ∫ x in (0 : ℝ)..L, ‖iteratedDeriv j (fourierSeriesTsum L (c : ℤ → ℂ)) x‖ ^ 2) =
      fun c => (L ^ (2 * j + 1))⁻¹ *
        (fun v : WeightedCircle (sobolevWeight (fun r => S (r / L)) (fun r => hSpos (r / L)) s) 1 =>
          NlsGge.Hierarchy.Positive.periodCharge j 1 (fourierSeriesTsum 1 (v : ℤ → ℂ)) -
            ∫ x in (0 : ℝ)..1, ‖iteratedDeriv j (fourierSeriesTsum 1 (v : ℤ → ℂ)) x‖ ^ 2)
          (rescaleCLM hSpos hs hL hL1 c) := by
  funext c
  have hcoef : ((rescaleCLM hSpos hs hL hL1 c : WeightedCircle
      (sobolevWeight (fun r => S (r / L)) (fun r => hSpos (r / L)) s) 1) : ℤ → ℂ) =
      fun n => (Real.sqrt L : ℂ) * (c : ℤ → ℂ) n := funext (rescaleCLM_coe hSpos hs hL hL1 c)
  simp only
  rw [hcoef, fourierSeriesTsum_rescale hL,
    scalarRemainder_unit_scaling hL _ (fieldOf_contDiff hp0 hb hcS hlow hSpos s hL c) j]
  have : (L ^ (2 * j + 1)) ≠ 0 := pow_ne_zero _ hL.ne'
  field_simp

/-- Derivative transport under the rescaling. -/
theorem fderiv_remainder_rescale {p b : ℝ} (hp0 : 0 < p) (hb : 0 < b) {S : ℝ → ℝ} {cS : ℝ} (hcS : 0 < cS)
    (hlow : ∀ r, cS * factorialSymbol p b r ≤ S r) (hSpos : ∀ r, 0 < S r) {s : ℝ} (hs : 0 ≤ s)
    {L : ℝ} (hL : 0 < L) (hL1 : L ≤ 1) (j : ℕ) (c h : WeightedCircle (sobolevWeight S hSpos s) L) :
    fderiv ℝ (fun c : WeightedCircle (sobolevWeight S hSpos s) L =>
      NlsGge.Hierarchy.Positive.periodCharge j L (fourierSeriesTsum L (c : ℤ → ℂ)) -
        ∫ x in (0 : ℝ)..L, ‖iteratedDeriv j (fourierSeriesTsum L (c : ℤ → ℂ)) x‖ ^ 2) c h =
      (L ^ (2 * j + 1))⁻¹ *
        fderiv ℝ (fun v : WeightedCircle (sobolevWeight (fun r => S (r / L)) (fun r => hSpos (r / L)) s) 1 =>
          NlsGge.Hierarchy.Positive.periodCharge j 1 (fourierSeriesTsum 1 (v : ℤ → ℂ)) -
            ∫ x in (0 : ℝ)..1, ‖iteratedDeriv j (fourierSeriesTsum 1 (v : ℤ → ℂ)) x‖ ^ 2)
          (rescaleCLM hSpos hs hL hL1 c) (rescaleCLM hSpos hs hL hL1 h) := by
  have hb' : 0 < b / L := div_pos hb hL
  have hlow' : ∀ r, cS * factorialSymbol p (b / L) r ≤ S (r / L) := fun r => by
    rw [factorialSymbol_div_period L hL hp0]; exact hlow _
  rw [remainder_rescale hp0 hb hcS hlow hSpos hs hL hL1 j]
  set T := rescaleCLM hSpos hs hL hL1
  have hR1 := (remainderXS_contDiff hp0 hb' hcS hlow' (fun r => hSpos (r / L)) s one_pos j).differentiable
    one_ne_zero (T c)
  have hcomp := (hR1.hasFDerivAt.comp c T.hasFDerivAt).const_mul ((L ^ (2 * j + 1))⁻¹)
  refine (congrArg (fun F => F h) hcomp.fderiv).trans ?_
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]

/-- **FP-10 clause (4) for `0 < L ≤ 1`** by exact rescaling (period-dependent constants). -/
theorem fixedPeriodTails_small {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {S : ℝ → ℝ} {cS : ℝ} (hcS : 0 < cS)
    (hlow : ∀ r, cS * factorialSymbol p b r ≤ S r) (hSpos : ∀ r, 0 < S r)
    {B : ℝ} {a : ℕ → ℝ} (ha0 : ∀ j, 0 ≤ a j) (haB : ∀ j, a j ≤ B * factorialWeight p b j)
    {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p) {L : ℝ} (hL : 0 < L) (hL1 : L ≤ 1) :
    ∀ M : ℝ, ∀ ε : ℝ, 0 < ε → ∃ J₀ : ℕ, ∀ J : ℕ, J₀ ≤ J →
      ∀ c h : WeightedCircle (sobolevWeight S hSpos s) L, ‖c‖ ≤ M → ‖h‖ ≤ 1 →
        (∑' j : ℕ, (if J < j then ENNReal.ofReal (a j *
          |NlsGge.Hierarchy.Positive.periodCharge j L (fourierSeriesTsum L (c : ℤ → ℂ)) -
            ∫ x in (0 : ℝ)..L, ‖iteratedDeriv j (fourierSeriesTsum L (c : ℤ → ℂ)) x‖ ^ 2|) else 0)
          ≤ ENNReal.ofReal ε) ∧
        ∑' j : ℕ, (if J < j then ENNReal.ofReal (a j *
          |fderiv ℝ (fun c : WeightedCircle (sobolevWeight S hSpos s) L =>
            NlsGge.Hierarchy.Positive.periodCharge j L (fourierSeriesTsum L (c : ℤ → ℂ)) -
              ∫ x in (0 : ℝ)..L, ‖iteratedDeriv j (fourierSeriesTsum L (c : ℤ → ℂ)) x‖ ^ 2) c h|) else 0)
          ≤ ENNReal.ofReal ε := by
  intro M ε hε
  have hp0 : 0 < p := by linarith
  have hs0 : 0 ≤ s := by linarith
  have hb' : 0 < b / L := div_pos hb hL
  have hlow' : ∀ r, cS * factorialSymbol p (b / L) r ≤ S (r / L) := fun r => by
    rw [factorialSymbol_div_period L hL hp0]; exact hlow _
  set K : ℝ := Real.sqrt L * Real.sqrt ((L ^ 2) ^ (-s)) with hK
  have hK0 : 0 ≤ K := by positivity
  set K' : ℝ := max K 1 with hK'
  have hK'1 : 1 ≤ K' := le_max_right _ _
  have hK'0 : 0 < K' := lt_of_lt_of_le one_pos hK'1
  set A : ℕ → ℝ := fun j => a j / L ^ (2 * j + 1) with hA
  have hA0 : ∀ j, 0 ≤ A j := fun j => div_nonneg (ha0 j) (pow_nonneg hL.le _)
  have hAB : ∀ j, A j ≤ (B / L) * factorialWeight p (b / L) j := fun j => by
    rw [factorialWeight_div_period L hL]
    calc A j ≤ (B * factorialWeight p b j) / L ^ (2 * j + 1) :=
          div_le_div_of_nonneg_right (haB j) (pow_nonneg hL.le _)
      _ = (B / L) * (factorialWeight p b j / L ^ (2 * j)) := by rw [pow_succ]; field_simp
  have hA'0 : ∀ j, 0 ≤ K' * A j := fun j => mul_nonneg hK'0.le (hA0 j)
  have hA'B : ∀ j, K' * A j ≤ (K' * (B / L)) * factorialWeight p (b / L) j := fun j => by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hAB j) hK'0.le
  obtain ⟨J1, hJ1⟩ := scalarTails_XS_main hp hb' hcS hlow' (fun r => hSpos (r / L)) hA0 hAB hs1 hs2
    (K * M) ε hε
  obtain ⟨J2, hJ2⟩ := derivTails_XS_main hp hb' hcS hlow' (fun r => hSpos (r / L)) hA'0 hA'B hs1 hs2
    (K * M) ε hε
  refine ⟨max J1 J2, fun J hJ c h hc hh => ⟨?_, ?_⟩⟩
  · have hTc : ‖rescaleCLM hSpos hs0 hL hL1 c‖ ≤ K * M :=
      (rescaleCLM_norm_le hSpos hs0 hL hL1 c).trans (mul_le_mul_of_nonneg_left hc hK0)
    refine le_trans (le_of_eq (tsum_congr fun j => ?_))
      (hJ1 J ((le_max_left _ _).trans hJ) 1 le_rfl _ hTc)
    split_ifs
    · congr 1
      have := congrFun (remainder_rescale hp0 hb hcS hlow hSpos hs0 hL hL1 j) c
      simp only at this
      rw [this, abs_mul, abs_of_pos (inv_pos.2 (pow_pos hL _)), hA]
      simp only
      ring
    · rfl
  · have hTc : ‖rescaleCLM hSpos hs0 hL hL1 c‖ ≤ K * M :=
      (rescaleCLM_norm_le hSpos hs0 hL hL1 c).trans (mul_le_mul_of_nonneg_left hc hK0)
    have hTh : ‖K'⁻¹ • rescaleCLM hSpos hs0 hL hL1 h‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hK'0)]
      have h1 : ‖rescaleCLM hSpos hs0 hL hL1 h‖ ≤ K := (rescaleCLM_norm_le hSpos hs0 hL hL1 h).trans
        (by simpa using mul_le_mul_of_nonneg_left hh hK0)
      rw [inv_mul_le_iff₀ hK'0, mul_one]
      exact h1.trans (le_max_left _ _)
    refine le_trans (le_of_eq (tsum_congr fun j => ?_))
      (hJ2 J ((le_max_right _ _).trans hJ) 1 le_rfl _ _ hTc hTh)
    split_ifs
    · congr 1
      rw [fderiv_remainder_rescale hp0 hb hcS hlow hSpos hs0 hL hL1 j c h, map_smul, smul_eq_mul,
        abs_mul, abs_mul, abs_of_pos (inv_pos.2 (pow_pos hL _)), abs_of_pos (inv_pos.2 hK'0), hA]
      simp only
      field_simp
    · rfl


end

end NlsGge.Signed.Periodic.ScalarTails
