import NlsGge.InfiniteVolume.Moments.ReferenceReservesRemainderNonnegative
import NlsGge.InfiniteVolume.Moments.ReferenceReservesRemainderTransport
import NlsGge.Signed.WeightedBirkhoff
import NlsGge.Signed.Retained.Birkhoff

/-! R48 (FP-03 unit clause (1), `u`-level): for every unit class `u` with `∑ w(2πn)‖û_n‖² < ∞`,
(a) every gap integrand is interval integrable (continuity, unconditional), (b) the gap terms are absolutely
summable and (c) their sum is nonnegative.  (b),(c) are the carrier-level hierarchy theorems
`weighted_remainder_continuous_conditional` / `weighted_remainder_nonneg_conditional` with their two
interface hypotheses discharged by the PROVED `weighted_birkhoff_smoothing` (IN-WEIGHTED-BIRKHOFF) and
`actual_birkhoff_interface` (IN-BIRKHOFF); the bridge `exists_convexE_carrier` identifies `u` with a carrier
element.  No new hypothesis. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Filter Set
open NlsGge.Pilot NlsGge.Birkhoff NlsGge.Sobolev38
open NlsGge.Signed NlsGge.Signed.Periodic NlsGge.InfiniteVolume NlsGge.SpectralFoundations
open NlsGge.Hierarchy.Positive

namespace NlsGge.InfiniteVolume.Moments.ReferenceReserves

/-- Every unit class whose weighted Fourier series is summable is the physical field of a carrier element. -/
theorem exists_convexE_carrier {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {σ : ℕ → ℝ}
    (hσ : IsConvexReference p b σ) (s : ℝ) (u : PhysicalL2)
    (hu : Summable (fun n : ℤ => (convexEWeight (lt_trans zero_lt_two hp) hσ s).toFun (freq 1 n) *
      ‖fourierSeq38 u n‖ ^ 2)) :
    ∃ x : WeightedCircle (convexEWeight (lt_trans zero_lt_two hp) hσ s) 1,
      convexEField hp hb hσ s x = u := by
  have : Fact (∀ n : ℤ, 0 < (convexEWeight (lt_trans zero_lt_two hp) hσ s).toFun (freq 1 n)) :=
    ⟨fun n => (convexEWeight (lt_trans zero_lt_two hp) hσ s).pos _⟩
  have hmem : (fourierSeq38 u : ℤ → ℂ) ∈ weightedSubmodule
      (fun n => (convexEWeight (lt_trans zero_lt_two hp) hσ s).toFun (freq 1 n)) := by
    change Memℓp (weightedCoordinates
      (fun n => (convexEWeight (lt_trans zero_lt_two hp) hσ s).toFun (freq 1 n)) (fourierSeq38 u)) 2
    rw [memℓp_gen_iff (by norm_num)]
    refine hu.congr fun n => ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    rw [weightedCoordinates_norm_sq _ (fun n => ((convexEWeight (lt_trans zero_lt_two hp) hσ s).pos _).le)]
  refine ⟨⟨fourierSeq38 u, hmem⟩, fourierSeq38_injective ?_⟩
  exact fourierSeq_convexEField hp hb hσ s ⟨fourierSeq38 u, hmem⟩

/-- Continuity of every gap integrand: interval integrability, with no hypothesis on the field or label. -/
theorem gap_integrand_intervalIntegrable {p b : ℝ} (hp : 2 < p) {sc : ℕ → ℝ}
    (hS : IsConvexReference p b sc) (u : PhysicalL2) (n : ℤ) :
    IntervalIntegrable (fun x : ℝ => (evenSeries sc (2 * x) - evenSeries sc (2 * Real.pi * n)) *
      actualGapHeightE02_38 u x) volume (actualGapLowerAllE02_38 u n) (actualGapUpperAllE02_38 u n) := by
  obtain ⟨BS, η, hσW⟩ := hS
  have hS' : Continuous (evenSeries sc) :=
    (contDiff_evenSeries sc (summable_abs_mul_pow_of_bound (B := BS)
      (by linarith : 0 < p) sc hσW.2.2.1)).continuous
  exact (((hS'.comp (continuous_const.mul continuous_id)).sub continuous_const).mul
    (continuous_actualGapHeightE02_38 u)).intervalIntegrable _ _

/-- FP-03 unit clause (1) at the `u` level. -/
theorem unit_clause_one {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {sc : ℕ → ℝ}
    (hS : IsConvexReference p b sc) {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p)
    (u : PhysicalL2)
    (hu : Summable (fun n : ℤ => (convexEWeight (lt_trans zero_lt_two hp) hS s).toFun (freq 1 n) *
      ‖fourierSeq38 u n‖ ^ 2)) :
    (∀ n : ℤ, IntervalIntegrable (fun x : ℝ => (evenSeries sc (2 * x) - evenSeries sc (2 * Real.pi * n)) *
      actualGapHeightE02_38 u x) volume (actualGapLowerAllE02_38 u n) (actualGapUpperAllE02_38 u n)) ∧
    Summable (fun n : ℤ => |gapRemainderTermE02_38 (evenSeries sc) u n|) ∧
    0 ≤ ∑' n : ℤ, gapRemainderTermE02_38 (evenSeries sc) u n := by
  obtain ⟨x, hx⟩ := exists_convexE_carrier hp hb hS s u hu
  have hsum := (weighted_remainder_continuous_conditional @weighted_birkhoff_smoothing
    actual_birkhoff_interface hp hb hS hs1 hs2).1 x
  have hnn := weighted_remainder_nonneg_conditional @weighted_birkhoff_smoothing
    actual_birkhoff_interface hp hb hS hs1 hs2 x
  rw [hx] at hsum hnn
  have he : ∀ n, remainderTermFP (evenSeries sc) 1 u n = gapRemainderTermE02_38 (evenSeries sc) u n :=
    fun n => by simp only [remainderTermFP, gapRemainderTermE02_38, mul_one, div_one]
  refine ⟨gap_integrand_intervalIntegrable hp hS u, ?_, ?_⟩
  · simpa only [he] using hsum
  · have : remainderLFP (evenSeries sc) 1 u = ∑' n : ℤ, gapRemainderTermE02_38 (evenSeries sc) u n := by
      simp only [remainderLFP, he]
    rw [← this]; exact hnn

end NlsGge.InfiniteVolume.Moments.ReferenceReserves
