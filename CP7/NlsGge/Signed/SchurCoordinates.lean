import NlsGge.Schur.ActualSchurF03Package38V1
import NlsGge.Schur.ActualSchurCanonicalAndGapLocal38V1
import NlsGge.Schur.ActualSchurOwnModeDerivative38V1
import NlsGge.Schur.ActualSchurQnRealDerivative38V1
import NlsGge.Schur.ActualSchurCenterAnalytic38V1
import NlsGge.Spectral.ActualGapLabelsAgreeE02_38
import NlsGge.Spectral.ActualHalfTraceUniformBox38Assembly

/-!



convention (spec :948-957): the reflected gap/action of index `n` are the original gap (negated) /
action at index `-n`.  `q_n` is an auxiliary coordinate, NOT a Birkhoff coordinate; no canonicity.
-/

set_option autoImplicit false

open Filter Topology
open NlsGge.Schur NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.Analysis

namespace NlsGge.Signed.Periodic

abbrev SchurH1 : Type := WeightedHilbert (sobolevModeWeight (1 : ℝ))

theorem physical_schur_estimates :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → ∀ n : ℤ, C * R ^ 3 ≤ |(n : ℝ)| →
      (∃ U : Set (WeightedHilbert (sobolevModeWeight (1 : ℝ))), IsOpen U ∧
        Metric.closedBall (0 : WeightedHilbert (sobolevModeWeight (1 : ℝ))) R ⊆ U ∧
        AnalyticOnNhd ℝ (fun v : WeightedHilbert (sobolevModeWeight (1 : ℝ)) =>
          actualSchurQnCanonical38 n (v, actualH1Conj38 v)) U) ∧
      ∀ u : WeightedHilbert (sobolevModeWeight (1 : ℝ)), ‖u‖ ≤ R →
        (∃! σ : ℂ, σ ∈ Metric.closedBall (spectralCenter n) (1 / 2) ∧
          σ = spectralCenter n + actualSchurAlpha38 n (u, actualH1Conj38 u) σ) ∧
        ‖actualSchurQnCanonical38 n (u, actualH1Conj38 u) - (u : ℤ → ℂ) n‖ ≤ C * R ^ 4 / |(n : ℝ)| ^ 2 ∧
        ‖fderiv ℝ (fun v : WeightedHilbert (sobolevModeWeight (1 : ℝ)) =>
            actualSchurQnCanonical38 n (v, actualH1Conj38 v) - (v : ℤ → ℂ) n) u‖ ≤
          C * R ^ 3 / |(n : ℝ)| ^ 2 ∧
        ‖fderiv ℂ (actualSchurQnCanonical38 n) (u, actualH1Conj38 u)
            (actualH1ModeVector38 n, 0) - 1‖ ≤ C * R ^ 4 / |(n : ℝ)| ^ 2 ∧
        (|-(actualGapLowerAllE02_38 (physicalH1ComplexCarrierToL2Actual22 u) (-n)) - Real.pi * n| ≤
            C * R ^ 3 / |(n : ℝ)| ∧
          |-(actualGapUpperAllE02_38 (physicalH1ComplexCarrierToL2Actual22 u) (-n)) - Real.pi * n| ≤
            C * R ^ 3 / |(n : ℝ)|) ∧
        Real.exp (-(C * R ^ 4 / |(n : ℝ)| ^ 2)) *
            ‖actualSchurQnCanonical38 n (u, actualH1Conj38 u)‖ ^ 2 ≤
          actualGapActionAllE02_38 (physicalH1ComplexCarrierToL2Actual22 u) (-n) := by
  obtain ⟨K1, hK1, hF03⟩ := actualSchurF03Package38V1
  obtain ⟨Kw, hKw, hwin_u⟩ := actualQuasimomentumWindow_uniform38
  obtain ⟨Kb, Cb, hKb, hCb, hbox_u⟩ := actualHalfTraceBox_uniform38
  obtain ⟨hTK, hB0, -, hT0⟩ := actualSchurShiftedRootsConstant38_ge
  set T := actualSchurCenterThresholdConstant38 with hT
  set B := actualSchurBremConstant38 with hB
  set G := actualSchurGapLocalConstant38 with hG
  set c0 : ℝ := freeResolventComplementaryInverseUniformConstant22 ^ 2 *
    freeResolventSchurUniformConstant ^ 2 with hc0
  have hc0nn : 0 ≤ c0 := by positivity
  have hG0 : 0 ≤ G := by
    have hI : 0 < freeResolventComplementaryInverseUniformConstant22 :=
      freeResolventComplementaryInverseUniformConstant22_posV2_31
    have hM := physicalH1MultiplierConstant_pos
    have hS : 0 ≤ freeResolventSchurUniformConstant := by
      unfold freeResolventSchurUniformConstant; positivity
    rw [hG]; unfold actualSchurGapLocalConstant38
    have := hB0
    positivity
  refine ⟨256 * B + 64 * T + K1 + G + 32 * c0 + 4 * c0 + Kw + Kb + 1000 * Cb + 1, by positivity, ?_⟩
  intro R hR n hn
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hR3 : 0 < R ^ 3 := by positivity
  set C : ℝ := 256 * B + 64 * T + K1 + G + 32 * c0 + 4 * c0 + Kw + Kb + 1000 * Cb + 1 with hC
  have hNpos : 0 < |(n : ℝ)| := by
    have : 0 < C * R ^ 3 := by positivity
    exact lt_of_lt_of_le this hn
  have thr : ∀ a : ℝ, 0 ≤ a → a ≤ C → a * R ^ 3 ≤ |(n : ℝ)| := fun a _ ha =>
    le_trans (mul_le_mul_of_nonneg_right ha hR3.le) hn
  have hthr1 : T * R ^ 3 ≤ |(n : ℝ)| := thr T hT0 (by rw [hC]; linarith [hB0, hK1, hG0, hc0nn])
  have hthr2 : T * (2 * R) ^ 3 ≤ |(n : ℝ)| := by
    have := thr (8 * T) (by positivity) (by rw [hC]; linarith [hB0, hK1, hG0, hc0nn, hT0, hKw, hKb, hCb])
    nlinarith
  have hthr4 : T * (4 * R) ^ 3 ≤ |(n : ℝ)| := by
    have := thr (64 * T) (by positivity) (by rw [hC]; linarith [hB0, hK1, hG0, hc0nn, hT0, hKw, hKb, hCb])
    nlinarith
  have hthrK : K1 * R ^ 3 ≤ |(n : ℝ)| := thr K1 hK1.le (by rw [hC]; linarith [hB0, hG0, hc0nn, hT0, hKw, hKb, hCb])
  have hR2 : 1 ≤ 2 * R := by linarith
  have hR4 : 1 ≤ 4 * R := by linarith
  -- analyticity on the open ball of radius 2R
  have hana : ∀ v : SchurH1, ‖v‖ < 2 * R →
      AnalyticAt ℝ (fun w : SchurH1 => actualSchurQnCanonical38 n (w, actualH1Conj38 w)) v := by
    intro v hv
    have h1 := actualSchurQnRealRemainder38_analyticAt (2 * R) hR2 n hthr2 v hv
    have h2 : AnalyticAt ℝ (fun w : SchurH1 => actualH1CoordinateCLM38 n w) v :=
      ((actualH1CoordinateCLM38 n).restrictScalars ℝ).analyticAt v
    have h3 := h1.add h2
    refine h3.congr ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds (show v ∈ Metric.ball (0 : SchurH1) (2 * R) by
      simpa using hv)] with w hw
    have hw' : ‖w‖ ≤ 2 * R := by
      have : ‖w‖ < 2 * R := by simpa using hw
      exact this.le
    have hq := actualSchurQnCanonical38_eq (2 * R) hR2 n hthr2 (w, actualH1Conj38 w) hw'
      (by show ‖actualH1Conj38 w‖ ≤ 2 * R; rw [actualH1Conj38_norm]; exact hw')
    show actualSchurQnRealRemainder38 (2 * R) n w + actualH1CoordinateCLM38 n w = _
    rw [actualH1CoordinateCLM38_apply]
    unfold actualSchurQnRealRemainder38
    rw [hq]; ring
  refine ⟨⟨Metric.ball (0 : SchurH1) (2 * R), Metric.isOpen_ball, ?_, ?_⟩, ?_⟩
  · intro v hv
    have : ‖v‖ ≤ R := by simpa using hv
    simpa using (by linarith : ‖v‖ < 2 * R)
  · intro v hv
    exact hana v (by simpa using hv)
  intro u hu
  have hu' : ‖actualH1Conj38 u‖ ≤ R := by rw [actualH1Conj38_norm]; exact hu
  set p : ActualSchurEffectiveH1PairV3_30 := (u, actualH1Conj38 u) with hp
  have hQ : actualSchurQnCanonical38 n p = actualSchurQn38 R n p :=
    actualSchurQnCanonical38_eq R hR n hthr1 p hu hu'
  obtain ⟨⟨lp, lm, hlp, hlm⟩, hall⟩ := hF03 R hR n hthrK u hu
  -- window/box at index -n (discharged inside the proof) and the comparison with the global labelling
  have hsqu := physicalH1ComplexCarrierToL2Actual22_sobolevSquareSummable u
  have hnormu : ‖physicalSobolevL2 1 (physicalH1ComplexCarrierToL2Actual22 u) hsqu‖ ≤ R := by
    rw [physicalSobolevL2_norm_h1Carrier38]; exact hu
  have hnabs : |((-n : ℤ) : ℝ)| = |(n : ℝ)| := by rw [Int.cast_neg, abs_neg]
  have hnw : Kw * R ^ 2 ≤ |((-n : ℤ) : ℝ)| := by
    rw [hnabs]
    have hR2 : R ^ 2 ≤ R ^ 3 := pow_le_pow_right₀ hR (by norm_num)
    have := thr Kw hKw.le (by rw [hC]; linarith [hB0, hK1, hG0, hc0nn, hT0, hKb, hCb])
    nlinarith [mul_le_mul_of_nonneg_left hR2 hKw.le]
  have hnb : Kb * R ^ 2 ≤ |((-n : ℤ) : ℝ)| := by
    rw [hnabs]
    have hR2 : R ^ 2 ≤ R ^ 3 := pow_le_pow_right₀ hR (by norm_num)
    have := thr Kb hKb.le (by rw [hC]; linarith [hB0, hK1, hG0, hc0nn, hT0, hKw, hCb])
    nlinarith [mul_le_mul_of_nonneg_left hR2 hKb.le]
  have hwinu := hwin_u R hR _ hsqu hnormu (-n) hnw
  have hboxu := hbox_u R hR _ hsqu hnormu (-n) hnb
  have hδ0 : 0 ≤ Cb * R ^ 2 / |((-n : ℤ) : ℝ)| := by positivity
  have hδ : Cb * R ^ 2 / |((-n : ℤ) : ℝ)| ≤ 1 / 1000 := by
    rw [hnabs, div_le_iff₀ hNpos]
    have hR2 : R ^ 2 ≤ R ^ 3 := pow_le_pow_right₀ hR (by norm_num)
    have := thr (1000 * Cb) (by positivity) (by rw [hC]; linarith [hB0, hK1, hG0, hc0nn, hT0, hKw, hKb])
    nlinarith [mul_le_mul_of_nonneg_left hR2 hCb.le]
  obtain ⟨hagL, hagU, hagA⟩ := actualGapLabels_agree_E02_38 _ (-n) _ hδ0 hδ hboxu hwinu
  obtain ⟨-, -, ⟨hgl1, hgl2⟩, hexp⟩ := hall lp lm hlp.1 hlp.2 hlm.1 hlm.2
  have hGC : G * R ^ 3 / |(n : ℝ)| ≤ C * R ^ 3 / |(n : ℝ)| :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by rw [hC]; linarith [hB0, hK1, hc0nn, hT0, hKw, hKb, hCb]) hR3.le) hNpos.le
  refine ⟨actualSchurCenter_existsUnique38V1 R hR n hthr1 p hu hu', ?_, ?_, ?_, ?_, ?_⟩
  · rw [hQ]
    refine (actualSchurQn38_sub_fourier_bound R hR n hthr1 p hu hu').trans ?_
    have hs : 0 ≤ R ^ 4 / |(n : ℝ)| ^ 2 := by positivity
    have : B * R ^ 4 / |(n : ℝ)| ^ 2 = B * (R ^ 4 / |(n : ℝ)| ^ 2) := by ring
    have h2 : C * R ^ 4 / |(n : ℝ)| ^ 2 = C * (R ^ 4 / |(n : ℝ)| ^ 2) := by ring
    rw [this, h2]
    exact mul_le_mul_of_nonneg_right (by rw [hC]; linarith [hB0, hK1, hG0, hc0nn, hT0, hKw, hKb, hCb]) hs
  · -- derivative of q_n - u_n
    have hball : ∀ᶠ w in 𝓝 u, w ∈ Metric.ball (0 : SchurH1) (4 * R) :=
      Metric.isOpen_ball.mem_nhds (by simpa using (by linarith : ‖u‖ < 4 * R))
    have heq : (fun v : SchurH1 => actualSchurQnCanonical38 n (v, actualH1Conj38 v) - (v : ℤ → ℂ) n)
        =ᶠ[𝓝 u] actualSchurQnRealRemainder38 (4 * R) n := by
      filter_upwards [hball] with w hw
      have hw' : ‖w‖ ≤ 4 * R := by
        have : ‖w‖ < 4 * R := by simpa using hw
        exact this.le
      have hw'' : ‖actualH1Conj38 w‖ ≤ 4 * R := by rw [actualH1Conj38_norm]; exact hw'
      unfold actualSchurQnRealRemainder38
      rw [actualSchurQnCanonical38_eq (4 * R) hR4 n hthr4 (w, actualH1Conj38 w) hw' hw'']
    rw [heq.fderiv_eq]
    refine (actualSchurQnRealRemainder38_fderiv_norm_le R hR n hthr4 u hu).trans ?_
    have e : B * (4 * R) ^ 4 / |(n : ℝ)| ^ 2 / R = (256 * B) * R ^ 3 / |(n : ℝ)| ^ 2 := by
      field_simp; ring
    rw [e]
    have h2 : C * R ^ 3 / |(n : ℝ)| ^ 2 = C * R ^ 3 / |(n : ℝ)| ^ 2 := rfl
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by rw [hC]; linarith [hB0, hK1, hG0, hc0nn, hT0, hKw, hKb, hCb]) hR3.le)
      (by positivity)
  · -- own-mode derivative
    have hopen : IsOpen {q : ActualSchurEffectiveH1PairV3_30 |
        q.1 ∈ Metric.ball (0 : SchurH1) (2 * R) ∧ q.2 ∈ Metric.ball (0 : SchurH1) (2 * R)} :=
      (Metric.isOpen_ball.preimage continuous_fst).inter (Metric.isOpen_ball.preimage continuous_snd)
    have hmem : p ∈ {q : ActualSchurEffectiveH1PairV3_30 |
        q.1 ∈ Metric.ball (0 : SchurH1) (2 * R) ∧ q.2 ∈ Metric.ball (0 : SchurH1) (2 * R)} := by
      refine ⟨?_, ?_⟩
      · simpa using (by linarith : ‖u‖ < 2 * R)
      · simpa using (by linarith : ‖actualH1Conj38 u‖ < 2 * R)
    have heqp : actualSchurQnCanonical38 n =ᶠ[𝓝 p] actualSchurQn38 (2 * R) n := by
      filter_upwards [hopen.mem_nhds hmem] with q hq
      have h1 : ‖q.1‖ ≤ 2 * R := by
        have := hq.1; rw [mem_ball_zero_iff] at this; exact this.le
      have h2 : ‖q.2‖ ≤ 2 * R := by
        have := hq.2; rw [mem_ball_zero_iff] at this; exact this.le
      exact actualSchurQnCanonical38_eq (2 * R) hR2 n hthr2 q h1 h2
    rw [heqp.fderiv_eq]
    refine (actualSchurQn38_ownMode_derivative R hR n hthr2 p hu hu').trans ?_
    unfold actualSchurOwnModeScale38
    have e : 2 * (freeResolventComplementaryInverseUniformConstant22 ^ 2 *
        freeResolventSchurUniformConstant ^ 2 * (2 * R) ^ 4 / |(n : ℝ)| ^ 2) =
        (32 * c0) * (R ^ 4 / |(n : ℝ)| ^ 2) := by rw [hc0]; ring
    rw [e]
    have h2 : C * R ^ 4 / |(n : ℝ)| ^ 2 = C * (R ^ 4 / |(n : ℝ)| ^ 2) := by ring
    rw [h2]
    exact mul_le_mul_of_nonneg_right (by rw [hC]; linarith [hB0, hK1, hG0, hc0nn, hT0, hKw, hKb, hCb])
      (by positivity)
  · -- gap endpoints and action from the F03 package
    refine ⟨?_, ?_⟩
    · have e : -(actualGapLowerAllE02_38 (physicalH1ComplexCarrierToL2Actual22 u) (-n)) - Real.pi * n =
          -(actualGapLowerAllE02_38 (physicalH1ComplexCarrierToL2Actual22 u) (-n) + n * Real.pi) := by ring
      rw [e, abs_neg, ← hagL]; exact hgl1.trans hGC
    · have e : -(actualGapUpperAllE02_38 (physicalH1ComplexCarrierToL2Actual22 u) (-n)) - Real.pi * n =
          -(actualGapUpperAllE02_38 (physicalH1ComplexCarrierToL2Actual22 u) (-n) + n * Real.pi) := by ring
      rw [e, abs_neg, ← hagU]; exact hgl2.trans hGC
  · rw [hQ, ← hagA]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) hexp
    apply Real.exp_le_exp.2
    have e : actualSchurGapParameter38 R n = c0 * (R ^ 4 / |(n : ℝ)| ^ 2) := by
      unfold actualSchurGapParameter38; rw [hc0]; ring
    rw [e]
    have h2 : C * R ^ 4 / |(n : ℝ)| ^ 2 = C * (R ^ 4 / |(n : ℝ)| ^ 2) := by ring
    rw [h2]
    have hs : 0 ≤ R ^ 4 / |(n : ℝ)| ^ 2 := by positivity
    have h4 : 4 * c0 ≤ C := by rw [hC]; linarith [hB0, hK1, hG0, hc0nn, hT0, hKw, hKb, hCb]
    have h5 := mul_le_mul_of_nonneg_right h4 hs
    linarith

end NlsGge.Signed.Periodic
