import NlsGge.InfiniteVolume.Fields.Weighted
import NlsGge.Signed.SymbolDefinitions

/-!
# FP-10 generic carrier helpers (hard-chain, round 34; statement-shape independent)

* `isConvexReference_factorialWeight`: `F_{p,b} = evenSeries ω` is itself a convex reference (constants `B_S = η = 1`).
* `factorialSymbol_pos`: `F_{p,b} > 0`.
* `fieldOf_eq_convexField`: for a symbol `S ≥ cS F`, every coefficient vector `c ∈ X_{S,s,L}` lies in `X_{F,s,L}` and its orthonormal
  Fourier series `fourierSeriesTsum L c` is the smooth `L`-periodic field `convexFieldOfCoeffs … F … (incl c)` (smooth, periodic, exact
  Fourier recovery from the existing DEF-WEIGHTED theorems).  So the field of every `c ∈ X_S` is genuine; no fallback.
-/

set_option autoImplicit false
noncomputable section

open NlsGge.InfiniteVolume NlsGge.Signed
open scoped ContDiff

namespace NlsGge.Signed.Periodic.ScalarTails

theorem factorialSymbol_pos {p : ℝ} (hp : 0 < p) (b r : ℝ) : 0 < factorialSymbol p b r := by
  have hs := factorialSymbol_summable hp b r
  have h0 : factorialWeight p b 0 * r ^ (2 * 0) ≤ factorialSymbol p b r := by
    unfold factorialSymbol evenSeries
    exact hs.le_tsum 0 (fun j _ => mul_nonneg (factorialWeight_nonneg p b j)
      (by rw [pow_mul]; exact pow_nonneg (sq_nonneg r) _))
  rw [factorialWeight_zero] at h0
  simp at h0
  linarith

theorem evenSeries_factorialWeight_zero (p b : ℝ) : evenSeries (factorialWeight p b) 0 = 1 := by
  unfold evenSeries
  rw [tsum_eq_single 0 (fun j hj => by
    rw [zero_pow (by omega), mul_zero])]
  simp [factorialWeight_zero]

/-- `F_{p,b}` is a convex reference at `(p, b)` (constants `B_S = η = 1`). -/
theorem isConvexReference_factorialWeight (p b : ℝ) : IsConvexReference p b (factorialWeight p b) :=
  ⟨1, 1, one_pos, one_pos, fun j => by
      rw [abs_of_nonneg (factorialWeight_nonneg p b j), one_mul],
    by rw [evenSeries_factorialWeight_zero],
    fun r => by rw [one_mul]; rfl⟩

/-- Coefficient-wise comparison `F(ξ)(1+ξ²)^{-s} ≤ cS⁻¹ · S(ξ)(1+ξ²)^{-s}`. -/
theorem weight_comparison {p b : ℝ} (hp : 0 < p) {S : ℝ → ℝ} {cS : ℝ} (hcS : 0 < cS)
    (hlow : ∀ r, cS * factorialSymbol p b r ≤ S r) (hSpos : ∀ r, 0 < S r) (s L : ℝ) (n : ℤ) :
    (convexSobolevWeight hp (isConvexReference_factorialWeight p b) s).toFun (freq L n) ≤
      cS⁻¹ * (sobolevWeight S hSpos s).toFun (freq L n) := by
  show factorialSymbol p b (freq L n) * (1 + freq L n ^ 2) ^ (-s) ≤
    cS⁻¹ * (S (freq L n) * (1 + freq L n ^ 2) ^ (-s))
  have hw : 0 ≤ (1 + freq L n ^ 2) ^ (-s) := Real.rpow_nonneg (by positivity) _
  have h1 : factorialSymbol p b (freq L n) ≤ cS⁻¹ * S (freq L n) := by
    rw [le_inv_mul_iff₀ hcS]; exact hlow _
  calc factorialSymbol p b (freq L n) * (1 + freq L n ^ 2) ^ (-s)
      ≤ (cS⁻¹ * S (freq L n)) * (1 + freq L n ^ 2) ^ (-s) := mul_le_mul_of_nonneg_right h1 hw
    _ = cS⁻¹ * (S (freq L n) * (1 + freq L n ^ 2) ^ (-s)) := by ring

/-- The inclusion `X_{S,s,L} → X_{F,s,L}` (identity on coefficients). -/
def inclF {p b : ℝ} (hp : 0 < p) {S : ℝ → ℝ} {cS : ℝ} (hcS : 0 < cS)
    (hlow : ∀ r, cS * factorialSymbol p b r ≤ S r) (hSpos : ∀ r, 0 < S r) (s L : ℝ) :
    WeightedCircle (sobolevWeight S hSpos s) L →ₗ[ℂ]
      WeightedCircle (convexSobolevWeight hp (isConvexReference_factorialWeight p b) s) L :=
  NlsGge.Pilot.weightedComparison _ _ cS⁻¹ (inv_nonneg.mpr hcS.le)
    (weight_comparison hp hcS hlow hSpos s L)

/-- The orthonormal Fourier series of `c ∈ X_{S,s,L}` is the smooth periodic realization of `c` viewed in `X_{F,s,L}`. -/
theorem fieldOf_eq_convexField {p b : ℝ} (hp : 0 < p) (hb : 0 < b) {S : ℝ → ℝ} {cS : ℝ} (hcS : 0 < cS)
    (hlow : ∀ r, cS * factorialSymbol p b r ≤ S r) (hSpos : ∀ r, 0 < S r) (s : ℝ) {L : ℝ} (hL : 0 < L)
    (c : WeightedCircle (sobolevWeight S hSpos s) L) :
    fourierSeriesTsum L (c : ℤ → ℂ) =
      convexFieldOfCoeffs hp hb (isConvexReference_factorialWeight p b) s hL
        (inclF hp hcS hlow hSpos s L c) := by
  have hcoe : ((inclF hp hcS hlow hSpos s L c : WeightedCircle
      (convexSobolevWeight hp (isConvexReference_factorialWeight p b) s) L) : ℤ → ℂ) = (c : ℤ → ℂ) :=
    funext fun n => NlsGge.Pilot.weightedComparison_apply _ _ cS⁻¹ (inv_nonneg.mpr hcS.le)
      (weight_comparison hp hcS hlow hSpos s L) c n
  unfold convexFieldOfCoeffs
  rw [hcoe]

theorem fieldOf_contDiff {p b : ℝ} (hp : 0 < p) (hb : 0 < b) {S : ℝ → ℝ} {cS : ℝ} (hcS : 0 < cS)
    (hlow : ∀ r, cS * factorialSymbol p b r ≤ S r) (hSpos : ∀ r, 0 < S r) (s : ℝ) {L : ℝ} (hL : 0 < L)
    (c : WeightedCircle (sobolevWeight S hSpos s) L) :
    ContDiff ℝ ∞ (fourierSeriesTsum L (c : ℤ → ℂ)) := by
  rw [fieldOf_eq_convexField hp hb hcS hlow hSpos s hL c]
  exact convexFieldOfCoeffs_contDiff hp hb _ s hL _

theorem fieldOf_periodic {p b : ℝ} (hp : 0 < p) (hb : 0 < b) {S : ℝ → ℝ} {cS : ℝ} (hcS : 0 < cS)
    (hlow : ∀ r, cS * factorialSymbol p b r ≤ S r) (hSpos : ∀ r, 0 < S r) (s : ℝ) {L : ℝ} (hL : 0 < L)
    (c : WeightedCircle (sobolevWeight S hSpos s) L) :
    Function.Periodic (fourierSeriesTsum L (c : ℤ → ℂ)) L := by
  rw [fieldOf_eq_convexField hp hb hcS hlow hSpos s hL c]
  exact convexFieldOfCoeffs_periodic hp hb _ s hL _

theorem fieldOf_fourier {p b : ℝ} (hp : 0 < p) (hb : 0 < b) {S : ℝ → ℝ} {cS : ℝ} (hcS : 0 < cS)
    (hlow : ∀ r, cS * factorialSymbol p b r ≤ S r) (hSpos : ∀ r, 0 < S r) (s : ℝ) {L : ℝ} (hL : 0 < L)
    (c : WeightedCircle (sobolevWeight S hSpos s) L) (n : ℤ) :
    periodicFourierCoeff L (fourierSeriesTsum L (c : ℤ → ℂ)) n = (c : ℤ → ℂ) n := by
  rw [fieldOf_eq_convexField hp hb hcS hlow hSpos s hL c]
  exact periodicFourierCoeff_convexFieldOfCoeffs hp hb _ s hL _ n

end NlsGge.Signed.Periodic.ScalarTails
