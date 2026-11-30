import NlsGge.Signed.SpectralRemainderUnitAssembly

/-! R49: FP-03 unit clauses (2) continuity and (3) bounded-H¹ summand bound, in the rev5 `u`-form.
Same inputs as `SpectralRemainderUnitAssembly` (proved-but-uncertified IN-WEIGHTED-BIRKHOFF and IN-BIRKHOFF). -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Filter Set
open NlsGge.Pilot NlsGge.Birkhoff NlsGge.Sobolev38
open NlsGge.Signed NlsGge.Signed.Periodic NlsGge.InfiniteVolume NlsGge.SpectralFoundations
open NlsGge.Hierarchy.Positive

namespace NlsGge.InfiniteVolume.Moments.ReferenceReserves

theorem remainderLFP_one_eq (S : ℝ → ℝ) (u : PhysicalL2) :
    remainderLFP S 1 u = ∑' n : ℤ, gapRemainderTermE02_38 S u n := by
  have he : ∀ n, remainderTermFP S 1 u n = gapRemainderTermE02_38 S u n :=
    fun n => by simp only [remainderTermFP, gapRemainderTermE02_38, mul_one, div_one]
  simp only [remainderLFP, he]

/-- FP-03 unit clause (2): continuity of `R_S` for the `𝓔_s` topology. -/
theorem unit_clause_two {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {sc : ℕ → ℝ}
    (hS : IsConvexReference p b sc) {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p) :
    ∀ u : PhysicalL2,
      Summable (fun n : ℤ => (convexEWeight (lt_trans zero_lt_two hp) hS s).toFun (freq 1 n) *
        ‖fourierSeq38 u n‖ ^ 2) →
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ v : PhysicalL2,
        Summable (fun n : ℤ => (convexEWeight (lt_trans zero_lt_two hp) hS s).toFun (freq 1 n) *
          ‖fourierSeq38 v n‖ ^ 2) →
        ∑' n : ℤ, (convexEWeight (lt_trans zero_lt_two hp) hS s).toFun (freq 1 n) *
          ‖fourierSeq38 (v - u) n‖ ^ 2 < δ →
        |∑' n : ℤ, gapRemainderTermE02_38 (evenSeries sc) v n -
          ∑' n : ℤ, gapRemainderTermE02_38 (evenSeries sc) u n| < ε := by
  intro u hu ε hε
  have : Fact (∀ n : ℤ, 0 < (convexEWeight (lt_trans zero_lt_two hp) hS s).toFun (freq 1 n)) :=
    ⟨fun n => (convexEWeight (lt_trans zero_lt_two hp) hS s).pos _⟩
  obtain ⟨xu, hxu⟩ := exists_convexE_carrier hp hb hS s u hu
  have hc := (weighted_remainder_continuous_conditional @weighted_birkhoff_smoothing
    actual_birkhoff_interface hp hb hS hs1 hs2).2
  obtain ⟨δ', hδ', h⟩ := Metric.continuousAt_iff.1 (hc.continuousAt (x := xu)) ε hε
  refine ⟨δ' ^ 2, by positivity, fun v hv hsmall => ?_⟩
  obtain ⟨xv, hxv⟩ := exists_convexE_carrier hp hb hS s v hv
  have hcoe : ∀ (x : WeightedCircle (convexEWeight (lt_trans zero_lt_two hp) hS s) 1) (w : PhysicalL2),
      convexEField hp hb hS s x = w → (x : ℤ → ℂ) = fourierSeq38 w := by
    intro x w hw
    rw [← hw, fourierSeq_convexEField]
  have hnorm : ‖xv - xu‖ ^ 2 = ∑' n : ℤ, (convexEWeight (lt_trans zero_lt_two hp) hS s).toFun (freq 1 n) *
      ‖fourierSeq38 (v - u) n‖ ^ 2 := by
    rw [weightedHilbert_norm_sq]
    refine tsum_congr fun n => ?_
    rw [fourierSeq38_sub]
    have h1 : ((xv - xu : WeightedCircle (convexEWeight (lt_trans zero_lt_two hp) hS s) 1) : ℤ → ℂ) n =
        (xv : ℤ → ℂ) n - (xu : ℤ → ℂ) n := rfl
    rw [h1, hcoe xv v hxv, hcoe xu u hxu]
    rfl
  have hlt : ‖xv - xu‖ < δ' := by
    by_contra hge
    push_neg at hge
    have := pow_le_pow_left₀ hδ'.le hge 2
    linarith
  have := h (by rw [dist_eq_norm]; exact hlt)
  rw [Real.dist_eq, hxv, hxu, remainderLFP_one_eq, remainderLFP_one_eq] at this
  exact this

/-- FP-03 unit clause (3): summand bound on every bounded `H¹` set (`B` arbitrary real). -/
theorem unit_clause_three {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {sc : ℕ → ℝ}
    (hS : IsConvexReference p b sc) (B : ℝ) :
    ∃ C : ℝ, ∀ u : PhysicalL2,
      SobolevSquareSummable 1 (physicalFourier u) →
      ∑' n : ℤ, sobolevModeWeight 1 n * ‖physicalFourier u n‖ ^ 2 ≤ B ^ 2 →
      ∀ n : ℤ, |gapRemainderTermE02_38 (evenSeries sc) u n| ≤
        C * evenSeries sc (2 * Real.pi * n) * actualGapActionAllE02_38 u n *
          Real.rpow (japaneseBracket n) (2 / p - 2) := by
  obtain ⟨C, -, h⟩ := convex_remainder_summand_bound hp hb hS |B|
  refine ⟨C, fun u hu hB n => ?_⟩
  refine h u hu ?_ n
  have hsq := physicalSobolevL2_norm_sq 1 u hu
  have hsq' : ‖physicalSobolevL2 1 u hu‖ ^ 2 ≤ |B| ^ 2 := by
    rw [hsq, sq_abs]
    simpa only [sobolevModeWeight, mul_one] using hB
  exact abs_le_of_sq_le_sq' hsq' (abs_nonneg B) |>.2

end NlsGge.InfiniteVolume.Moments.ReferenceReserves
