import NlsGge.Signed.SpectralRemainderUnitClauses23
import NlsGge.Signed.SpectralRemainderPhysicalAssembly
import NlsGge.Signed.PhysicalGapTransport

/-! R49: FP-03 physical clauses (2) continuity, (3') bounded-H¹ summand bound on every unit class `w`, and (3) its
smooth-field physical normalization.  Same (proved, uncertified) IN-WEIGHTED-BIRKHOFF / IN-BIRKHOFF inputs. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Filter Set
open NlsGge.Pilot NlsGge.Birkhoff NlsGge.Sobolev38
open NlsGge.Signed NlsGge.Signed.Periodic NlsGge.InfiniteVolume NlsGge.SpectralFoundations
open NlsGge.Hierarchy.Positive NlsGge.Signed.Periodic.CP7PhysicalPeriodProbe NlsGge.GKDefinitionDesign

namespace NlsGge.InfiniteVolume.Moments.ReferenceReserves

theorem sq_norm_sub_le_two (a b : ℂ) : ‖a - b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have h := norm_sub_le a b
  have h3 : ‖a - b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

/-- Termwise comparison (`K = max(1,4π²/L²)^s`). -/
theorem phys_term_le {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {sc : ℕ → ℝ}
    (hS : IsConvexReference p b sc) {s : ℝ} (hs : 0 < s) (L : ℝ) (hL : 0 < L)
    (hσ₁ : IsConvexReference p (b / L) (scaledCoefficients L sc)) (n : ℤ) (z : ℂ) :
    (convexEWeight (lt_trans zero_lt_two hp) hσ₁ s).toFun (freq 1 n) * ‖z‖ ^ 2 ≤
      (max 1 (4 * Real.pi ^ 2 / L ^ 2)) ^ s *
        ((convexSobolevWeight (lt_trans zero_lt_two hp) hS s).toFun (freq L (-n)) *
          ‖-((Real.sqrt L : ℂ)⁻¹ * z)‖ ^ 2) := by
  have hSpos := IsConvexReference.evenSeries_pos (lt_trans zero_lt_two hp) hS
  have hS0 := hS
  obtain ⟨B, η, hW⟩ := hS0
  have hsc := (convexReference_physical_period L hL p b hp hb sc B η hW).1
  set M : ℝ := max 1 (4 * Real.pi ^ 2 / L ^ 2) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM2 : 4 * Real.pi ^ 2 / L ^ 2 ≤ M := le_max_right _ _
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hz : ‖-((Real.sqrt L : ℂ)⁻¹ * z)‖ ^ 2 = L⁻¹ * ‖z‖ ^ 2 := by
    rw [norm_neg, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt hL.le]
  have hfreq1 : freq 1 n = 2 * Real.pi * n := by simp [freq]
  have hfreqL : freq L (-n) = -(freq L n) := by simp [freq]; ring
  have hX : (convexEWeight (lt_trans zero_lt_two hp) hσ₁ s).toFun (freq 1 n) =
      L⁻¹ * evenSeries sc (freq L n) * (1 + (n : ℝ) ^ 2) ^ (-s) := by
    show evenSeries (scaledCoefficients L sc) (freq 1 n) * (1 + (freq 1 n / (2 * Real.pi)) ^ 2) ^ (-s) = _
    rw [hsc, hfreq1]
    have h1 : 2 * Real.pi * (n : ℝ) / L = freq L n := rfl
    have h2 : 2 * Real.pi * (n : ℝ) / (2 * Real.pi) = n := by field_simp
    rw [h1, h2]
  have hY : (convexSobolevWeight (lt_trans zero_lt_two hp) hS s).toFun (freq L (-n)) =
      evenSeries sc (freq L n) * (1 + (freq L n) ^ 2) ^ (-s) := by
    show evenSeries sc (freq L (-n)) * (1 + (freq L (-n)) ^ 2) ^ (-s) = _
    rw [hfreqL, NlsGge.Signed.WeightedAux.evenSeries_neg, neg_sq]
  have hcM : 1 + (freq L n) ^ 2 ≤ M * (1 + (n : ℝ) ^ 2) := by
    have h3 : (freq L n) ^ 2 = 4 * Real.pi ^ 2 / L ^ 2 * (n : ℝ) ^ 2 := by
      simp only [freq]; field_simp; ring
    rw [h3]
    have h4 : 4 * Real.pi ^ 2 / L ^ 2 * (n : ℝ) ^ 2 ≤ M * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hM2 (sq_nonneg _)
    nlinarith
  have hapos : 0 < 1 + (n : ℝ) ^ 2 := by positivity
  have hcpos : 0 < 1 + (freq L n) ^ 2 := by positivity
  have key : (1 + (n : ℝ) ^ 2) ^ (-s) ≤ M ^ s * (1 + (freq L n) ^ 2) ^ (-s) := by
    have h5 : (1 + (freq L n) ^ 2) ^ s ≤ M ^ s * (1 + (n : ℝ) ^ 2) ^ s := by
      rw [← Real.mul_rpow hM0.le hapos.le]
      exact Real.rpow_le_rpow hcpos.le hcM hs.le
    rw [Real.rpow_neg hapos.le, Real.rpow_neg hcpos.le]
    have hcs : 0 < (1 + (freq L n) ^ 2) ^ s := Real.rpow_pos_of_pos hcpos _
    have has : 0 < (1 + (n : ℝ) ^ 2) ^ s := Real.rpow_pos_of_pos hapos _
    have hMs : 0 < M ^ s := Real.rpow_pos_of_pos hM0 _
    calc ((1 + (n : ℝ) ^ 2) ^ s)⁻¹ = M ^ s * (M ^ s * (1 + (n : ℝ) ^ 2) ^ s)⁻¹ := by
          field_simp
      _ ≤ M ^ s * ((1 + (freq L n) ^ 2) ^ s)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ hcs h5) hMs.le
  rw [hX, hY, hz]
  have hSn : 0 ≤ evenSeries sc (freq L n) := (hSpos _).le
  calc L⁻¹ * evenSeries sc (freq L n) * (1 + (n : ℝ) ^ 2) ^ (-s) * ‖z‖ ^ 2
      = (L⁻¹ * evenSeries sc (freq L n) * ‖z‖ ^ 2) * (1 + (n : ℝ) ^ 2) ^ (-s) := by ring
    _ ≤ (L⁻¹ * evenSeries sc (freq L n) * ‖z‖ ^ 2) *
        (M ^ s * (1 + (freq L n) ^ 2) ^ (-s)) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = _ := by ring

/-- FP-03 physical clause (2). -/
theorem physical_clause_two {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {sc : ℕ → ℝ}
    (hS : IsConvexReference p b sc) {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p)
    (L : ℝ) (hL : 0 < L) :
    ∀ w : PhysicalL2,
      Summable (fun n : ℤ => (convexSobolevWeight (lt_trans zero_lt_two hp) hS s).toFun (freq L n) *
        ‖-((Real.sqrt L : ℂ)⁻¹ * fourierSeq38 w (-n))‖ ^ 2) →
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ v : PhysicalL2,
        Summable (fun n : ℤ => (convexSobolevWeight (lt_trans zero_lt_two hp) hS s).toFun (freq L n) *
          ‖-((Real.sqrt L : ℂ)⁻¹ * fourierSeq38 v (-n))‖ ^ 2) →
        ∑' n : ℤ, (convexSobolevWeight (lt_trans zero_lt_two hp) hS s).toFun (freq L n) *
          ‖-((Real.sqrt L : ℂ)⁻¹ * fourierSeq38 (v - w) (-n))‖ ^ 2 < δ →
        |remainderLFP (evenSeries sc) L v - remainderLFP (evenSeries sc) L w| < ε := by
  intro w hw ε hε
  obtain ⟨B, η, hW⟩ := hS
  have hS : IsConvexReference p b sc := ⟨B, η, hW⟩
  have hσ₁ : IsConvexReference p (b / L) (scaledCoefficients L sc) :=
    ⟨B / L, η / L, (convexReference_physical_period L hL p b hp hb sc B η hW).2.1⟩
  have : Fact (∀ n : ℤ, 0 < (convexEWeight (lt_trans zero_lt_two hp) hσ₁ s).toFun (freq 1 n)) :=
    ⟨fun n => (convexEWeight (lt_trans zero_lt_two hp) hσ₁ s).pos _⟩
  have hs0 : 0 < s := by linarith
  have hu1 := physical_weight_comparison hp hb hS hs0 L hL hσ₁ w hw
  obtain ⟨xw, hxw⟩ := exists_convexE_carrier hp (div_pos hb hL) hσ₁ s w hu1
  have hc := (physical_weighted_remainder_continuous_conditional @weighted_birkhoff_smoothing
    actual_birkhoff_interface hp hb B η hW L hL hs1 hs2).2
  obtain ⟨δ', hδ', h⟩ := Metric.continuousAt_iff.1 (hc.continuousAt (x := xw)) ε hε
  set K : ℝ := (max 1 (4 * Real.pi ^ 2 / L ^ 2)) ^ s with hK
  have hKpos : 0 < K := Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _
  refine ⟨δ' ^ 2 / K, by positivity, fun v hv hsmall => ?_⟩
  have hv1 := physical_weight_comparison hp hb hS hs0 L hL hσ₁ v hv
  obtain ⟨xv, hxv⟩ := exists_convexE_carrier hp (div_pos hb hL) hσ₁ s v hv1
  set D : ℤ → ℝ := fun n => (convexSobolevWeight (lt_trans zero_lt_two hp) hS s).toFun (freq L n) *
    ‖-((Real.sqrt L : ℂ)⁻¹ * fourierSeq38 (v - w) (-n))‖ ^ 2 with hD
  have hDsum : Summable D := by
    have hwt := fun n => ((convexSobolevWeight (lt_trans zero_lt_two hp) hS s).pos (freq L n)).le
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (hwt n) (sq_nonneg _)) (fun n => ?_)
      ((hv.add hw).mul_left 2)
    have e : -((Real.sqrt L : ℂ)⁻¹ * fourierSeq38 (v - w) (-n)) =
        -((Real.sqrt L : ℂ)⁻¹ * fourierSeq38 v (-n)) - -((Real.sqrt L : ℂ)⁻¹ * fourierSeq38 w (-n)) := by
      rw [fourierSeq38_sub]; simp only [Pi.sub_apply]; ring
    simp only [hD]
    rw [e]
    have h2 := sq_norm_sub_le_two (-((Real.sqrt L : ℂ)⁻¹ * fourierSeq38 v (-n)))
      (-((Real.sqrt L : ℂ)⁻¹ * fourierSeq38 w (-n)))
    calc _ ≤ (convexSobolevWeight (lt_trans zero_lt_two hp) hS s).toFun (freq L n) * (2 * _) :=
          mul_le_mul_of_nonneg_left h2 (hwt n)
      _ = 2 * ((convexSobolevWeight (lt_trans zero_lt_two hp) hS s).toFun (freq L n) *
            ‖-((Real.sqrt L : ℂ)⁻¹ * fourierSeq38 v (-n))‖ ^ 2 +
          (convexSobolevWeight (lt_trans zero_lt_two hp) hS s).toFun (freq L n) *
            ‖-((Real.sqrt L : ℂ)⁻¹ * fourierSeq38 w (-n))‖ ^ 2) := by ring
  have hcoe : ∀ (x : WeightedCircle (convexEWeight (lt_trans zero_lt_two hp) hσ₁ s) 1) (w' : PhysicalL2),
      convexEField hp (div_pos hb hL) hσ₁ s x = w' → (x : ℤ → ℂ) = fourierSeq38 w' := by
    intro x w' hw'
    rw [← hw', fourierSeq_convexEField]
  have hnormsq : ‖xv - xw‖ ^ 2 = ∑' n : ℤ,
      (convexEWeight (lt_trans zero_lt_two hp) hσ₁ s).toFun (freq 1 n) * ‖fourierSeq38 (v - w) n‖ ^ 2 := by
    rw [weightedHilbert_norm_sq]
    refine tsum_congr fun n => ?_
    rw [fourierSeq38_sub]
    have h1 : ((xv - xw : WeightedCircle (convexEWeight (lt_trans zero_lt_two hp) hσ₁ s) 1) : ℤ → ℂ) n =
        (xv : ℤ → ℂ) n - (xw : ℤ → ℂ) n := rfl
    rw [h1, hcoe xv v hxv, hcoe xw w hxw]
    rfl
  have hle : ‖xv - xw‖ ^ 2 ≤ K * ∑' n : ℤ, D n := by
    rw [hnormsq]
    have hsumL := (weightedHilbert_hasSum
      (fun n : ℤ => (convexEWeight (lt_trans zero_lt_two hp) hσ₁ s).toFun (freq 1 n)) (xv - xw))
    have hcongr : (fun n : ℤ => (convexEWeight (lt_trans zero_lt_two hp) hσ₁ s).toFun (freq 1 n) *
        ‖((xv - xw : WeightedCircle (convexEWeight (lt_trans zero_lt_two hp) hσ₁ s) 1) : ℤ → ℂ) n‖ ^ 2) =
        fun n : ℤ => (convexEWeight (lt_trans zero_lt_two hp) hσ₁ s).toFun (freq 1 n) *
          ‖fourierSeq38 (v - w) n‖ ^ 2 := by
      funext n
      have h1 : ((xv - xw : WeightedCircle (convexEWeight (lt_trans zero_lt_two hp) hσ₁ s) 1) : ℤ → ℂ) n =
          (xv : ℤ → ℂ) n - (xw : ℤ → ℂ) n := rfl
      rw [h1, hcoe xv v hxv, hcoe xw w hxw, fourierSeq38_sub]; rfl
    rw [hcongr] at hsumL
    have hDneg : Summable (fun n : ℤ => D (-n)) := (Equiv.neg ℤ).summable_iff.2 hDsum
    have hterm : ∀ n : ℤ, (convexEWeight (lt_trans zero_lt_two hp) hσ₁ s).toFun (freq 1 n) *
        ‖fourierSeq38 (v - w) n‖ ^ 2 ≤ K * D (-n) := fun n => by
      have := phys_term_le hp hb hS hs0 L hL hσ₁ n (fourierSeq38 (v - w) n)
      simpa [hD, hK, neg_neg] using this
    calc _ ≤ ∑' n : ℤ, K * D (-n) := hsumL.summable.tsum_le_tsum hterm (hDneg.mul_left K)
      _ = K * ∑' n : ℤ, D n := by
        rw [tsum_mul_left]
        exact congrArg _ ((Equiv.neg ℤ).tsum_eq D)
  have hlt : ‖xv - xw‖ < δ' := by
    by_contra hge
    push_neg at hge
    have h2 := pow_le_pow_left₀ hδ'.le hge 2
    have h3 : K * ∑' n : ℤ, D n < δ' ^ 2 := by
      have := mul_lt_mul_of_pos_left hsmall hKpos
      rwa [mul_div_cancel₀ _ hKpos.ne'] at this
    linarith
  have := h (by rw [dist_eq_norm]; exact hlt)
  rw [Real.dist_eq, hxv, hxw] at this
  exact this



theorem physGap_term_eq_remainderTerm (S : ℝ → ℝ) (L : ℝ) (hL : 0 < L) (w : PhysicalL2) (n : ℤ) :
    (2 * L / Real.pi) * ∫ lam in (actualGapLowerAllE02_38 w n / L)..(actualGapUpperAllE02_38 w n / L),
        (S (2 * lam) - S (2 * Real.pi * n / L)) * (L⁻¹ * actualGapHeightE02_38 w (L * lam)) =
      remainderTermFP S L w n :=
  physGapTerm_eq S L hL (fun n => actualGapLowerAllE02_38 w n) (fun n => actualGapUpperAllE02_38 w n)
    (actualGapHeightE02_38 w) n

/-- Bound of the period-`L` summand on bounded `H¹` sets (constant before the field and the label). -/
theorem remainderTerm_bound_L {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {sc : ℕ → ℝ}
    (hS : IsConvexReference p b sc) (L : ℝ) (hL : 0 < L) (B : ℝ) :
    ∃ C : ℝ, ∀ w : PhysicalL2,
      SobolevSquareSummable 1 (physicalFourier w) →
      ∑' n : ℤ, sobolevModeWeight 1 n * ‖physicalFourier w n‖ ^ 2 ≤ B ^ 2 →
      ∀ n : ℤ, |remainderTermFP (evenSeries sc) L w n| ≤
        C * evenSeries sc (2 * Real.pi * n / L) * (‖physicalBirkhoff w n‖ ^ 2 / L) *
          Real.rpow (japaneseBracket n) (2 / p - 2) := by
  obtain ⟨B', η, hW⟩ := hS
  have hS : IsConvexReference p b sc := ⟨B', η, hW⟩
  have hσ₁ : IsConvexReference p (b / L) (scaledCoefficients L sc) :=
    ⟨B' / L, η / L, (convexReference_physical_period L hL p b hp hb sc B' η hW).2.1⟩
  have hsc := (convexReference_physical_period L hL p b hp hb sc B' η hW).1
  obtain ⟨C, h⟩ := unit_clause_three hp (div_pos hb hL) hσ₁ B
  refine ⟨C, fun w hu hB n => ?_⟩
  have h1 := h w hu hB n
  have he : remainderTermFP (evenSeries sc) L w n =
      gapRemainderTermE02_38 (evenSeries (scaledCoefficients L sc)) w n := by
    rw [← remainderTerm_scaledCoefficients hp hS L hL w n]
    simp only [remainderTermFP, gapRemainderTermE02_38, mul_one, div_one]
  have hact := actual_birkhoff_interface.2.2.2.2.2.2.1 w n
  rw [he]
  refine h1.trans (le_of_eq ?_)
  rw [hsc (2 * Real.pi * n), ← hact]
  have : 2 * Real.pi * (n : ℝ) / L = 2 * Real.pi * (n : ℝ) / L := rfl
  ring

/-- FP-03 physical clause (3'). -/
theorem physical_clause_three_prime {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {sc : ℕ → ℝ}
    (hS : IsConvexReference p b sc) (L : ℝ) (hL : 0 < L) (B : ℝ) :
    ∃ C : ℝ, ∀ w : PhysicalL2,
      SobolevSquareSummable 1 (physicalFourier w) →
      ∑' n : ℤ, sobolevModeWeight 1 n * ‖physicalFourier w n‖ ^ 2 ≤ B ^ 2 →
      ∀ n : ℤ, |(2 * L / Real.pi) * ∫ lam in (actualGapLowerAllE02_38 w n / L)..(actualGapUpperAllE02_38 w n / L),
          (evenSeries sc (2 * lam) - evenSeries sc (2 * Real.pi * n / L)) *
            (L⁻¹ * actualGapHeightE02_38 w (L * lam))| ≤
        C * evenSeries sc (2 * Real.pi * n / L) * (‖physicalBirkhoff w n‖ ^ 2 / L) *
          Real.rpow (japaneseBracket n) (2 / p - 2) := by
  obtain ⟨C, h⟩ := remainderTerm_bound_L hp hb hS L hL B
  refine ⟨C, fun w hu hB n => ?_⟩
  have hbr := physGap_term_eq_remainderTerm (evenSeries sc) L hL w n
  rw [hbr]
  exact h w hu hB n


/-- FP-03 physical clause (3), physical normalization (smooth fields). -/
theorem physical_clause_three {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {sc : ℕ → ℝ}
    (hS : IsConvexReference p b sc) (L : ℝ) (hL : 0 < L) (B : ℝ) :
    ∃ C : ℝ, ∀ u : SmoothPeriodic L,
      SobolevSquareSummable 1 (physicalFourier (unitL2 L u)) →
      ∑' n : ℤ, sobolevModeWeight 1 n * ‖physicalFourier (unitL2 L u) n‖ ^ 2 ≤ B ^ 2 →
      ∀ n : ℤ, |(2 * L / Real.pi) * ∫ lam in (gapLower L u n)..(gapUpper L u n),
          (evenSeries sc (2 * lam) - evenSeries sc (2 * Real.pi * n / L)) * physicalHeight L u lam| ≤
        C * evenSeries sc (2 * Real.pi * n / L) * physicalAction L u n *
          Real.rpow (japaneseBracket n) (2 / p - 2) := by
  obtain ⟨C, h⟩ := remainderTerm_bound_L hp hb hS L hL B
  have hS' : Continuous (evenSeries sc) := by
    obtain ⟨BS, η, hσW⟩ := hS
    exact (contDiff_evenSeries sc (summable_abs_mul_pow_of_bound (B := BS)
      (by linarith : 0 < p) sc hσW.2.2.1)).continuous
  refine ⟨C, fun u hu hB n => ?_⟩
  rw [(physical_remainderTerm_transport (evenSeries sc) hS' L hL u n).2]
  have h1 := h (unitL2 L u) hu hB n
  have hact : physicalAction L u n = ‖physicalBirkhoff (unitL2 L u) n‖ ^ 2 / L := by
    unfold physicalAction physicalPhi
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, inv_pow, Real.sq_sqrt hL.le, div_eq_inv_mul]
  rw [hact]
  exact h1

end NlsGge.InfiniteVolume.Moments.ReferenceReserves
