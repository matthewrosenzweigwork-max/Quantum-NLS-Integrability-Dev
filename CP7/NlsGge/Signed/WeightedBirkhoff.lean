import NlsGge.Signed.WeightedBirkhoffRate
import NlsGge.Signed.WeightedBirkhoffCM
import NlsGge.InfiniteVolume.Fields.Weighted
import NlsGge.ThirdConsultation.PDE.BirkhoffRaw
import NlsGge.ThirdConsultation.PDE.OneSmoothing
import NlsGge.ThirdConsultation.PDE.BirkhoffRealization
import NlsGge.Birkhoff.S01Equivariance38
import NlsGge.Measure.CountableSupport

/-!


`NlsGge.Signed.Periodic.weighted_birkhoff_smoothing`.  Statement = the independently approved probe

convex reference (`WeightedBirkhoffRate`, `GeneralWeightSmoothing`), comparison with the coordinate
Cameron–Martin space and basis-independent Hilbert–Schmidt summability (`WeightedBirkhoffCM`),
equivariance on `h⁰` of the concrete Birkhoff input.
-/

set_option autoImplicit false

open NlsGge.Signed NlsGge.InfiniteVolume NlsGge.Birkhoff NlsGge.ThirdConsultation.PDE

namespace NlsGge.Signed.Periodic

/-- Weight of `𝓔_t` at unit period: `S(ξ)(1 + (ξ/2π)²)^{-t}`; at `ξ = 2πn` this is `S(2πn)⟨n⟩^{-2t}`
(`⟨n⟩ = (1+n²)^{1/2}`). -/
noncomputable def convexEWeight {p b : ℝ} (hp : 0 < p) {sc : ℕ → ℝ} (hS : IsConvexReference p b sc)
    (t : ℝ) : PositiveWeight where
  toFun ξ := evenSeries sc ξ * (1 + (ξ / (2 * Real.pi)) ^ 2) ^ (-t)
  pos ξ := mul_pos (IsConvexReference.evenSeries_pos hp hS ξ) (Real.rpow_pos_of_pos (by positivity) _)

/-- Weight of the (coordinate model of the) real Cameron–Martin space: `2 S(ξ)`. -/
noncomputable def convexCMWeight {p b : ℝ} (hp : 0 < p) {sc : ℕ → ℝ} (hS : IsConvexReference p b sc) :
    PositiveWeight where
  toFun ξ := 2 * evenSeries sc ξ
  pos ξ := mul_pos two_pos (IsConvexReference.evenSeries_pos hp hS ξ)

/-- The real Hilbert-space structure (real part of the complex inner product) on the weighted
coefficient space, used only to state Hilbert–Schmidt-ness over real scalars. -/
noncomputable instance (w : PositiveWeight) (T : ℝ) : InnerProductSpace ℝ (WeightedCircle w T) :=
  InnerProductSpace.rclikeToReal ℂ (WeightedCircle w T)

/-- The same real structure on a weighted Hilbert space of an arbitrary positive weight (used by the
proof; `WeightedCircle` is an `abbrev` of this). -/
noncomputable instance weightedHilbertRealInner (w : ℤ → ℝ) [Fact (∀ n : ℤ, 0 < w n)] :
    InnerProductSpace ℝ (NlsGge.Pilot.WeightedHilbert w) :=
  InnerProductSpace.rclikeToReal ℂ (NlsGge.Pilot.WeightedHilbert w)

theorem convexEWeight_eq {p b : ℝ} (hp : 0 < p) {sc : ℕ → ℝ} (hS : IsConvexReference p b sc)
    (R : RateData) (hR : ∀ n : ℤ, R.a n = evenSeries sc (2 * Real.pi * (n : ℝ))) (t : ℝ) :
    (fun n : ℤ => (convexEWeight hp hS t).toFun (freq 1 n)) = rateWeight R t := by
  funext n
  have hf : freq 1 n = 2 * Real.pi * (n : ℝ) := by simp [freq]
  have hq : freq 1 n / (2 * Real.pi) = (n : ℝ) := by
    rw [hf]; field_simp
  show evenSeries sc (freq 1 n) * (1 + (freq 1 n / (2 * Real.pi)) ^ 2) ^ (-t) =
    R.a n * Real.rpow (NlsGge.Pilot.japaneseBracket n) (-2 * t)
  rw [hq, hf, hR]
  congr 1
  have hx : 0 ≤ 1 + (n : ℝ) ^ 2 := by positivity
  show (1 + (n : ℝ) ^ 2) ^ (-t) = (Real.sqrt (1 + (n : ℝ) ^ 2)) ^ (-2 * t)
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
  congr 1; ring

theorem convexCMWeight_eq {p b : ℝ} (hp : 0 < p) {sc : ℕ → ℝ} (hS : IsConvexReference p b sc)
    (R : RateData) (hR : ∀ n : ℤ, R.a n = evenSeries sc (2 * Real.pi * (n : ℝ))) :
    (fun n : ℤ => (convexCMWeight hp hS).toFun (freq 1 n)) = fun n => 2 * R.a n := by
  funext n
  have hf : freq 1 n = 2 * Real.pi * (n : ℝ) := by simp [freq]
  show 2 * evenSeries sc (freq 1 n) = 2 * R.a n
  rw [hf, hR]

open NlsGge.Pilot in
theorem weighted_birkhoff_aux {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {sc : ℕ → ℝ}
    (hS : IsConvexReference p b sc) {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p)
    (w1 w0 wH : ℤ → ℝ) [Fact (∀ n : ℤ, 0 < w1 n)] [Fact (∀ n : ℤ, 0 < w0 n)]
    [Fact (∀ n : ℤ, 0 < wH n)]
    (h1 : w1 = rateWeight (convexRateData hp hb hS) s)
    (h0 : w0 = rateWeight (convexRateData hp hb hS) (s - 1))
    (hH : wH = fun n => 2 * (convexRateData hp hb hS).a n) :
    (∃ T Tinv : WeightedHilbert w1 → WeightedHilbert w1,
      (∀ x n, T x n = actualT38 x n) ∧ (∀ x n, Tinv x n = actualTinv38 x n) ∧
      AnalyticOnNhd ℝ T Set.univ ∧ AnalyticOnNhd ℝ Tinv Set.univ ∧
      Function.LeftInverse Tinv T ∧ Function.RightInverse Tinv T) ∧
    (∃ K Kinv : WeightedHilbert w1 → WeightedHilbert w0,
      (∀ x n, K x n = actualT38 x n - x n) ∧ (∀ x n, Kinv x n = actualTinv38 x n - x n) ∧
      AnalyticOnNhd ℝ K Set.univ ∧ AnalyticOnNhd ℝ Kinv Set.univ) ∧
    (∃ J : WeightedHilbert w0 →L[ℝ] WeightedHilbert wH, ∀ y n, J y n = y n) ∧
    (∃ J : WeightedHilbert wH →L[ℝ] WeightedHilbert w1,
      (∀ x n, J x n = x n) ∧
      ∀ (ι : Type) (e : HilbertBasis ι ℝ (WeightedHilbert wH)), Summable fun i => ‖J (e i)‖ ^ 2) ∧
    ((∀ x ∈ seqSobolev38 0, ∀ θ : ℝ, actualT38 (rotSeq38 θ x) = rotSeq38 θ (actualT38 x)) ∧
      (∀ x ∈ seqSobolev38 0, ∀ θ : ℝ,
        actualTinv38 (rotSeq38 θ x) = rotSeq38 θ (actualTinv38 x))) := by
  subst h1 h0 hH
  set R := convexRateData hp hb hS with hRdef
  set B := actualBirkhoffInput38 with hB
  set O := actualOneSmoothingInput38 with hO
  have hs0 : 0 ≤ s := by linarith
  have hs1' : s < 1 := by
    have : 0 < 1 / p := by have : (0 : ℝ) < p := by linarith
                           positivity
    linarith
  refine ⟨⟨fun x => B.weightedHomeoEG38 O R s x, fun x => (B.weightedHomeoEG38 O R s).symm x,
      fun x n => ?_, fun x n => ?_, B.analytic_weightedHomeoEG38 O R s,
      B.analytic_weightedHomeoEG38_symm O R s, (B.weightedHomeoEG38 O R s).left_inv,
      (B.weightedHomeoEG38 O R s).right_inv⟩,
    ⟨fun x => eMapG38 R s (s - 1) (fun y => B.T y - y) (B.K_mem_EG38 O R s) x,
      fun x => eMapG38 R s (s - 1) (fun y => B.Tinv y - y) (B.Kinv_mem_EG38 O R s) x,
      fun x n => ?_, fun x n => ?_, B.analytic_K_EG38 O R s, B.analytic_Kinv_EG38 O R s⟩,
    ?_, ?_, ⟨fun x hx θ => B.T_rotSeq38 x hx θ, fun x hx θ => B.Tinv_rotSeq38 x hx θ⟩⟩
  · exact congrFun (B.weightedHomeoEG38_apply O R s x) n
  · exact congrFun (B.weightedHomeoEG38_symm_apply O R s x) n
  · exact congrFun (eCoe38_eMapG38 R s (s - 1) (fun y => B.T y - y) (B.K_mem_EG38 O R s) x) n
  · exact congrFun (eCoe38_eMapG38 R s (s - 1) (fun y => B.Tinv y - y) (B.Kinv_mem_EG38 O R s) x) n
  · have hj : ∀ n : ℤ, 1 ≤ Real.rpow (japaneseBracket n) (-2 * (s - 1)) := fun n =>
      Real.one_le_rpow (japaneseBracket_one_le n) (by linarith)
    refine ⟨weightedRealComparisonContinuous (rateWeight R (s - 1)) (fun n => 2 * R.a n) 2
      (by norm_num) (fun n => ?_), fun y n => rfl⟩
    show 2 * R.a n ≤ 2 * (R.a n * Real.rpow (japaneseBracket n) (-2 * (s - 1)))
    have := R.pos n
    nlinarith [hj n]
  · have hcmp : ∀ n : ℤ, rateWeight R s n ≤ 1 / 2 * (2 * R.a n) := by
      intro n
      have hl : Real.rpow (japaneseBracket n) (-2 * s) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (japaneseBracket_one_le n) (by linarith)
      have := R.pos n
      show R.a n * Real.rpow (japaneseBracket n) (-2 * s) ≤ _
      nlinarith
    refine ⟨weightedRealComparisonContinuous (fun n => 2 * R.a n) (rateWeight R s) (1 / 2)
      (by norm_num) hcmp, fun x n => rfl, fun ι e => ?_⟩
    have hsum : Summable fun n : ℤ => rateWeight R s n / (2 * R.a n) := by
      refine ((NlsGge.Measure.summable_japaneseBracket_sobolev_decay s hs1).div_const 2).congr
        (fun n => ?_)
      have := (R.pos n).ne'
      show Real.rpow (japaneseBracket n) (-2 * s) / 2 =
        R.a n * Real.rpow (japaneseBracket n) (-2 * s) / (2 * R.a n)
      field_simp
    exact comparison_hilbertSchmidt_summable (fun n => 2 * R.a n) (rateWeight R s) (1 / 2)
      (by norm_num) hcmp hsum e

/-- **`thm:IN-WEIGHTED-BIRKHOFF`** (weighted one-smoothing for the reference precision). -/
theorem weighted_birkhoff_smoothing {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {sc : ℕ → ℝ}
    (hS : IsConvexReference p b sc) {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p) :
    -- T, T⁻¹ restrict to inverse real-analytic bijections of 𝓔_s
    (∃ T Tinv : WeightedCircle (convexEWeight (by linarith) hS s) 1 →
        WeightedCircle (convexEWeight (by linarith) hS s) 1,
      (∀ x n, T x n = actualT38 x n) ∧ (∀ x n, Tinv x n = actualTinv38 x n) ∧
      AnalyticOnNhd ℝ T Set.univ ∧ AnalyticOnNhd ℝ Tinv Set.univ ∧
      Function.LeftInverse Tinv T ∧ Function.RightInverse Tinv T) ∧
    -- T - I, T⁻¹ - I : 𝓔_s → 𝓔_{s-1} real analytic
    (∃ K Kinv : WeightedCircle (convexEWeight (by linarith) hS s) 1 →
        WeightedCircle (convexEWeight (by linarith) hS (s - 1)) 1,
      (∀ x n, K x n = actualT38 x n - x n) ∧ (∀ x n, Kinv x n = actualTinv38 x n - x n) ∧
      AnalyticOnNhd ℝ K Set.univ ∧ AnalyticOnNhd ℝ Kinv Set.univ) ∧
    -- the target 𝓔_{s-1} embeds continuously in the real Cameron–Martin space H
    (∃ J : WeightedCircle (convexEWeight (by linarith) hS (s - 1)) 1 →L[ℝ]
        WeightedCircle (convexCMWeight (by linarith) hS) 1, ∀ y n, J y n = y n) ∧
    -- H ↪ 𝓔_s is Hilbert–Schmidt (finite sum of squared images over every real Hilbert basis)
    (∃ J : WeightedCircle (convexCMWeight (by linarith) hS) 1 →L[ℝ]
        WeightedCircle (convexEWeight (by linarith) hS s) 1,
      (∀ x n, J x n = x n) ∧
      ∀ (ι : Type) (e : HilbertBasis ι ℝ (WeightedCircle (convexCMWeight (by linarith) hS) 1)),
        Summable fun i => ‖J (e i)‖ ^ 2) ∧
    -- T and T⁻¹ commute with the rotations S_θ x = (e^{inθ} x_n)
    ((∀ x ∈ seqSobolev38 0, ∀ θ : ℝ, actualT38 (rotSeq38 θ x) = rotSeq38 θ (actualT38 x)) ∧
      (∀ x ∈ seqSobolev38 0, ∀ θ : ℝ,
        actualTinv38 (rotSeq38 θ x) = rotSeq38 θ (actualTinv38 x))) :=
  weighted_birkhoff_aux hp hb hS hs1 hs2 _ _ _
    (convexEWeight_eq (by linarith) hS (convexRateData hp hb hS) (fun n => rfl) s)
    (convexEWeight_eq (by linarith) hS (convexRateData hp hb hS) (fun n => rfl) (s - 1))
    (convexCMWeight_eq (by linarith) hS (convexRateData hp hb hS) (fun n => rfl))

end NlsGge.Signed.Periodic
