import LiebLiniger.FixedPeriod.Conditional.Nls004G08Gap
import NlsGge.Schur.ActualSchurGapEnergyLower38V1

/-! NLS-004 G08 P2: source per-gap Schur energy bound for the literal geometric symbol.
Support only; no canonicality of Schur coordinates is asserted. -/

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional.Nls004
open NlsGge NlsGge.Weights NlsGge.Pilot NlsGge.Schur
open NlsGge.Analysis NlsGge.SpectralFoundations

/-- Uniform per-gap geometric energy domination above the source high-mode threshold. -/
theorem geom_schurGapEnergyLower (b lo up : ℝ) (hb : 0 < b) (hlo : 0 < lo) (hlu : lo ≤ up) :
    ∃ K C : ℝ, 0 < K ∧ 0 < C ∧ ∀ d : BoundedCoefficients lo up,
      ∀ R : ℝ, 1 ≤ R → ∀ n : ℤ, K * R ^ 3 ≤ |(n : ℝ)| →
      ∀ w : WeightedHilbert (sobolevModeWeight (1 : ℝ)), ‖w‖ ≤ R →
        actualSchurRho38 C R n * rate b d.val n *
            ‖actualSchurQn38 R n (w, actualH1Conj38 w)‖ ^ 2 ≤
          (2 / Real.pi) * ∫ lam in
              actualGapLowerE02_38 (physicalH1ComplexCarrierToL2Actual22 w) (-n)..
              actualGapUpperE02_38 (physicalH1ComplexCarrierToL2Actual22 w) (-n),
            V b d.val (2 * lam) *
              actualGapHeightE02_38 (physicalH1ComplexCarrierToL2Actual22 w) lam := by
  obtain ⟨Kp, hKp, hp⟩ := actualSchurF03Package38V1
  obtain ⟨Cg, hCg, hg⟩ := V_gap_lower b lo up hb hlo hlu
  set C0 : ℝ := actualSchurGapLocalConstant38 with hC0
  set C2 : ℝ := freeResolventComplementaryInverseUniformConstant22 ^ 2 *
    freeResolventSchurUniformConstant ^ 2 with hC2
  have hC2nn : 0 ≤ C2 := by positivity
  set C1 : ℝ := 2 * Cg * |C0| * Real.pi ^ (-1 / 2 : ℝ) with hC1
  have hC1nn : 0 ≤ C1 := by positivity
  refine ⟨Kp + 1 + |C0|, C1 + 4 * C2 + 1, by positivity, by positivity, ?_⟩
  intro d R hR n hn w hwR
  have hKn : Kp * R ^ 3 ≤ |(n : ℝ)| := by
    have : 0 ≤ R ^ 3 := by positivity
    nlinarith [abs_nonneg C0]
  have hR3 : 1 ≤ R ^ 3 := one_le_pow₀ hR
  have hn1 : 1 ≤ |(n : ℝ)| := by
    have : 0 ≤ R ^ 3 := by positivity
    nlinarith [abs_nonneg C0]
  have hC0n : |C0| * R ^ 3 ≤ |(n : ℝ)| := by
    have : 0 ≤ R ^ 3 := by positivity
    nlinarith [abs_nonneg C0]
  have hnpos : 0 < |(n : ℝ)| := by linarith
  have hn0 : n ≠ 0 := by
    intro h; rw [h] at hnpos; simp at hnpos
  obtain ⟨⟨lp, lm, hlp, hlm⟩, hrest⟩ := hp R hR n hKn w hwR
  obtain ⟨-, ⟨-, hqgap⟩, ⟨hcl, hcu⟩, hact⟩ :=
    hrest lp lm hlp.1 hlp.2 hlm.1 hlm.2
  set U := physicalH1ComplexCarrierToL2Actual22 w with hU
  set gapLo := actualGapLowerE02_38 U (-n) with hgapLo
  set hi := actualGapUpperE02_38 U (-n) with hhi
  set q := actualSchurQn38 R n (w, actualH1Conj38 w) with hq
  set gapD := actualSchurGapParameter38 R n with hd
  have hd0 : 0 ≤ gapD := by rw [hd, actualSchurGapParameter38]; positivity
  have hd2 : gapD = C2 * (R ^ 4 / (n : ℝ) ^ 2) := by
    rw [hd, actualSchurGapParameter38, hC2, sq_abs]; ring
  have hlohi : gapLo ≤ hi := by
    have h0 : 0 ≤ 2 * ‖q‖ / (1 + 2 * gapD) := by positivity
    linarith
  set δ : ℝ := |C0| * R ^ 3 / |(n : ℝ)| with hδ
  have hδ2 : 2 * δ ≤ Real.pi * |(n : ℝ)| := by
    have h1 : δ ≤ 1 := by
      rw [hδ, div_le_one hnpos]; exact hC0n
    have := Real.pi_gt_three
    nlinarith
  have hCl : |gapLo + n * Real.pi| ≤ δ := hcl.trans (by
    rw [hδ]; exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) hnpos.le)
  have hCu : |hi + n * Real.pi| ≤ δ := hcu.trans (by
    rw [hδ]; exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) hnpos.le)
  -- exponent
  set A : ℝ := Cg * (Real.pi * |(n : ℝ)|) ^ (-1 / 2 : ℝ) * (2 * δ) with hA
  have hAeq : A = C1 * (R ^ 3 * |(n : ℝ)| ^ (-(3 / 2) : ℝ)) := by
    have h1 : (Real.pi * |(n : ℝ)|) ^ (-1 / 2 : ℝ) =
        Real.pi ^ (-1 / 2 : ℝ) * |(n : ℝ)| ^ (-1 / 2 : ℝ) :=
      Real.mul_rpow Real.pi_pos.le hnpos.le
    have h2 : |(n : ℝ)| ^ (-(3 / 2) : ℝ) = |(n : ℝ)| ^ (-1 / 2 : ℝ) * |(n : ℝ)|⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hnpos]; norm_num
    rw [hA, h1, h2, hC1, hδ]
    field_simp
  have hpoint : ∀ lam ∈ Set.uIcc gapLo hi,
      rate b d.val n * Real.exp (-A) ≤
        V b d.val (2 * lam) := by
    intro lam hlam
    rw [Set.uIcc_of_le hlohi] at hlam
    have hlamδ : |lam + n * Real.pi| ≤ δ := by
      rw [abs_le] at hCl hCu ⊢
      constructor <;> linarith [hlam.1, hlam.2]
    exact hg d n lam δ hn0 hlamδ hδ2
  have hcont : Continuous (fun lam : ℝ => V b d.val (2 * lam)) := by
    have hc : Continuous (weight d.val) := continuous_iff_continuousAt.mpr fun x =>
      (weight_hasDerivAt lo up d.val hlo (fun j => (d.property.2.2 j).1)
        (fun j => (d.property.2.2 j).2) x).continuousAt
    exact hc.comp (continuous_const.mul (continuous_const.mul continuous_id))
  have hh := continuous_actualGapHeightE02_38 U
  have hI1 : IntervalIntegrable (fun lam => rate b d.val n *
      Real.exp (-A) * actualGapHeightE02_38 U lam) MeasureTheory.volume gapLo hi :=
    (continuous_const.mul hh).intervalIntegrable _ _
  have hI2 : IntervalIntegrable (fun lam => V b d.val (2 * lam) *
      actualGapHeightE02_38 U lam) MeasureTheory.volume gapLo hi :=
    (hcont.mul hh).intervalIntegrable _ _
  have hmono : ∫ lam in gapLo..hi, rate b d.val n * Real.exp (-A) *
        actualGapHeightE02_38 U lam ≤
      ∫ lam in gapLo..hi, V b d.val (2 * lam) * actualGapHeightE02_38 U lam := by
    apply intervalIntegral.integral_mono_on hlohi hI1 hI2
    intro lam hlam
    exact mul_le_mul_of_nonneg_right (hpoint lam (by rw [Set.uIcc_of_le hlohi]; exact hlam))
      (actualGapHeightE02_38_nonneg U lam)
  rw [intervalIntegral.integral_const_mul] at hmono
  have hapos : 0 ≤ rate b d.val n :=
    (V_pos lo up b hlo hlu d _).le
  have hact' : Real.exp (-4 * gapD) * ‖q‖ ^ 2 ≤
      (2 / Real.pi) * ∫ x in gapLo..hi, actualGapHeightE02_38 U x := hact
  have hexpA : 0 ≤ Real.exp (-A) := (Real.exp_pos _).le
  have hexpexp : actualSchurRho38 (C1 + 4 * C2 + 1) R n ≤ Real.exp (-A) * Real.exp (-4 * gapD) := by
    rw [← Real.exp_add, actualSchurRho38]
    apply Real.exp_le_exp.mpr
    have hT1 : 0 ≤ R ^ 3 * |(n : ℝ)| ^ (-(3 / 2) : ℝ) := by positivity
    have hT2 : 0 ≤ R ^ 4 / (n : ℝ) ^ 2 := by positivity
    rw [hAeq, hd2]
    nlinarith only [mul_nonneg hC1nn hT2, mul_nonneg hC2nn hT1, hT1, hT2]
  have hq2 : 0 ≤ ‖q‖ ^ 2 := by positivity
  calc actualSchurRho38 (C1 + 4 * C2 + 1) R n * rate b d.val n * ‖q‖ ^ 2
      ≤ (Real.exp (-A) * Real.exp (-4 * gapD)) * rate b d.val n * ‖q‖ ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ hq2
        exact mul_le_mul_of_nonneg_right hexpexp hapos
    _ = rate b d.val n * Real.exp (-A) *
          (Real.exp (-4 * gapD) * ‖q‖ ^ 2) := by ring
    _ ≤ rate b d.val n * Real.exp (-A) *
          ((2 / Real.pi) * ∫ x in gapLo..hi, actualGapHeightE02_38 U x) :=
        mul_le_mul_of_nonneg_left hact' (mul_nonneg hapos hexpA)
    _ = (2 / Real.pi) * (rate b d.val n * Real.exp (-A) *
          ∫ x in gapLo..hi, actualGapHeightE02_38 U x) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hmono (by positivity)


end LiebLiniger.FixedPeriod.Conditional.Nls004
