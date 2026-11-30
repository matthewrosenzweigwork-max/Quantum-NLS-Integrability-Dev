import NlsGge.InfiniteVolume.Fields.LocalSpacesWeightedPolishClosed
import NlsGge.InfiniteVolume.Fields.LogWeighted

/-!
# ST-06 (static block): realization interfaces for the convex and logarithmic weights, and the Polish
theorems for `LocalWeighted` and `LocalLogWeighted`

* `sobolev_le_const_mul_logSobolev`: the smoothness lemma for the logarithmic weight.  For every real
  `q`, the Sobolev weight `S(ξ)(1+ξ²)^{-(1/2+|q|)}` is dominated by a constant multiple of the logarithmic
  weight `S(ξ)(1+ξ²)^{-1/2} log(e+|ξ|)^{-q}` (same `S`).
* `convex_periodicRealization` / `logPeriodicRealization`: `PeriodicRealization` for convex Sobolev and
  logarithmic weights with `S = evenSeries sc`, `sc` a convex reference with `b > 0`.
* `ConvexMultiplierST07 → CutoffMultiplier`: the ST-07 clause-1 form of the multiplier (action on
  `convexFieldOfCoeffs`) implies the field-coefficient form used by the generic closed-range theorem, by
  uniqueness of continuous periodic fields with given coefficients.
-/

set_option autoImplicit false
open scoped ENNReal ContDiff Topology

namespace NlsGge.InfiniteVolume

open NlsGge.Signed

/-- Smoothness/domination lemma for the logarithmic weight. -/
theorem sobolev_le_const_mul_logSobolev (S : ℝ → ℝ) (hS : ∀ r, 0 < S r) (q : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ : ℝ,
      (sobolevWeight S hS (1 / 2 + |q|)).toFun ξ ≤ C * (logSobolevWeight S hS q).toFun ξ := by
  refine ⟨(Real.exp 1 + 1) ^ |q|, by positivity, fun ξ => ?_⟩
  set r : ℝ := 1 + ξ ^ 2 with hr
  have hr0 : 0 < r := by positivity
  have hr1 : 1 ≤ r := by nlinarith [sq_nonneg ξ]
  set ℓ : ℝ := logWeightL ξ with hℓ
  have hℓ1 : 1 ≤ ℓ := one_le_logWeightL ξ
  have hℓ0 : 0 < ℓ := logWeightL_pos ξ
  have hsr : 1 ≤ Real.sqrt r := by rw [Real.one_le_sqrt]; exact hr1
  have habs : |ξ| ≤ Real.sqrt r := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ξ])
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hℓle : ℓ ≤ (Real.exp 1 + 1) * Real.sqrt r := by
    have h1 : ℓ ≤ Real.exp 1 + |ξ| := by
      have := Real.log_le_sub_one_of_pos (by positivity : 0 < Real.exp 1 + |ξ|)
      simp only [hℓ, logWeightL]
      linarith
    nlinarith
  have hqabs : 0 ≤ |q| := abs_nonneg q
  -- ℓ^q ≤ C r^|q|
  have hkey : ℓ ^ q ≤ (Real.exp 1 + 1) ^ |q| * r ^ |q| := by
    calc ℓ ^ q ≤ ℓ ^ |q| := Real.rpow_le_rpow_of_exponent_le hℓ1 (le_abs_self q)
      _ ≤ ((Real.exp 1 + 1) * Real.sqrt r) ^ |q| :=
          Real.rpow_le_rpow hℓ0.le hℓle hqabs
      _ = (Real.exp 1 + 1) ^ |q| * (Real.sqrt r) ^ |q| :=
          Real.mul_rpow (by positivity) (Real.sqrt_nonneg _)
      _ ≤ (Real.exp 1 + 1) ^ |q| * r ^ |q| := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc (Real.sqrt r) ^ |q| = r ^ ((1 / 2 : ℝ) * |q|) := by
                rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hr0.le]
            _ ≤ r ^ |q| := by
                apply Real.rpow_le_rpow_of_exponent_le hr1
                nlinarith
  have hrq : 0 < r ^ |q| := Real.rpow_pos_of_pos hr0 _
  have hℓq : 0 < ℓ ^ q := Real.rpow_pos_of_pos hℓ0 _
  have hCpos : 0 < (Real.exp 1 + 1) ^ |q| := by positivity
  have hmain : r ^ (-|q|) ≤ (Real.exp 1 + 1) ^ |q| * ℓ ^ (-q) := by
    rw [Real.rpow_neg hr0.le, Real.rpow_neg hℓ0.le]
    have h1 : (Real.exp 1 + 1) ^ |q| * (ℓ ^ q)⁻¹ = (Real.exp 1 + 1) ^ |q| / ℓ ^ q := by
      rw [div_eq_mul_inv]
    rw [h1, inv_eq_one_div, div_le_div_iff₀ hrq hℓq]
    linarith
  show S ξ * r ^ (-(1 / 2 + |q|)) ≤ (Real.exp 1 + 1) ^ |q| * (S ξ * r ^ (-(1 / 2 : ℝ)) * ℓ ^ (-q))
  have hsplit : r ^ (-(1 / 2 + |q|)) = r ^ (-(1 / 2 : ℝ)) * r ^ (-|q|) := by
    rw [← Real.rpow_add hr0]; ring_nf
  rw [hsplit]
  have hS0 := hS ξ
  have hh : 0 < r ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hr0 _
  calc S ξ * (r ^ (-(1 / 2 : ℝ)) * r ^ (-|q|))
      ≤ S ξ * (r ^ (-(1 / 2 : ℝ)) * ((Real.exp 1 + 1) ^ |q| * ℓ ^ (-q))) := by gcongr
    _ = _ := by ring

/-- Convex Sobolev weights admit smooth periodic realizations of all coefficient vectors. -/
theorem convex_periodicRealization {σ : ℝ} (sys : GevreyCutoffSystem σ) {p b : ℝ} (hp : 0 < p)
    (hb : 0 < b) {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc) (s : ℝ) :
    PeriodicRealization sys (convexSobolevWeight hp hsc s) := by
  intro m c
  exact ⟨convexFieldOfCoeffs hp hb hsc s (sys.T_pos m) c,
    convexFieldOfCoeffs_contDiff hp hb hsc s (sys.T_pos m) c,
    convexFieldOfCoeffs_periodic hp hb hsc s (sys.T_pos m) c,
    periodicFourierCoeff_convexFieldOfCoeffs hp hb hsc s (sys.T_pos m) c⟩

/-- Logarithmic weights (with `S = evenSeries sc`) admit smooth periodic realizations: the
logarithmic carrier embeds in a convex Sobolev carrier by weight domination. -/
theorem logPeriodicRealization {σ : ℝ} (sys : GevreyCutoffSystem σ) {p b : ℝ} (hp : 0 < p)
    (hb : 0 < b) {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc) (q : ℝ) :
    PeriodicRealization sys
      (logSobolevWeight (evenSeries sc) (IsConvexReference.evenSeries_pos hp hsc) q) := by
  intro m c
  obtain ⟨C, hC, hdom⟩ := sobolev_le_const_mul_logSobolev (evenSeries sc)
    (IsConvexReference.evenSeries_pos hp hsc) q
  have hsum : Summable (fun n : ℤ =>
      (convexSobolevWeight hp hsc (1 / 2 + |q|)).toFun (freq (sys.T m) n) *
        ‖(c : ℤ → ℂ) n‖ ^ 2) := by
    have hs := (NlsGge.Pilot.weightedHilbert_hasSum
      (fun n : ℤ => (logSobolevWeight (evenSeries sc)
        (IsConvexReference.evenSeries_pos hp hsc) q).toFun (freq (sys.T m) n)) c).summable.mul_left C
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg
      ((convexSobolevWeight hp hsc (1 / 2 + |q|)).nonneg _) (sq_nonneg _)) (fun n => ?_) hs
    calc _ ≤ (C * (logSobolevWeight (evenSeries sc) (IsConvexReference.evenSeries_pos hp hsc) q).toFun
            (freq (sys.T m) n)) * ‖(c : ℤ → ℂ) n‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (hdom _) (sq_nonneg _)
      _ = _ := by ring
  have hmem : (c : ℤ → ℂ) ∈ NlsGge.Pilot.weightedSubmodule
      (fun n : ℤ => (convexSobolevWeight hp hsc (1 / 2 + |q|)).toFun (freq (sys.T m) n)) :=
    (NlsGge.Pilot.weightedCoordinates_mem_l2_iff _
      (fun n => (convexSobolevWeight hp hsc (1 / 2 + |q|)).nonneg _) _).2 hsum
  let c' : WeightedCircle (convexSobolevWeight hp hsc (1 / 2 + |q|)) (sys.T m) :=
    (⟨(c : ℤ → ℂ), hmem⟩ : NlsGge.Pilot.weightedSubmodule _)
  exact ⟨convexFieldOfCoeffs hp hb hsc (1 / 2 + |q|) (sys.T_pos m) c',
    convexFieldOfCoeffs_contDiff hp hb hsc _ (sys.T_pos m) c',
    convexFieldOfCoeffs_periodic hp hb hsc _ (sys.T_pos m) c',
    periodicFourierCoeff_convexFieldOfCoeffs hp hb hsc _ (sys.T_pos m) c'⟩

/-- ST-07 clause 1 (`χ = ζ_m`, `L = T_{m+1}`, `T = T_m`, `h = 0`), read on the actual realization
`convexFieldOfCoeffs`:  `(A c)_n = cellFourierCoeff T_m (ζ_m · convexFieldOfCoeffs c (· + 0))`. -/
def ConvexMultiplierST07 {σ : ℝ} (sys : GevreyCutoffSystem σ) {p b : ℝ} (hp : 0 < p) (hb : 0 < b)
    {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc) (s : ℝ)
    (A : ∀ m : ℕ, WeightedCircle (convexSobolevWeight hp hsc s) (sys.T (m + 1)) →L[ℂ]
      WeightedCircle (convexSobolevWeight hp hsc s) (sys.T m)) : Prop :=
  ∀ (m : ℕ) (c : WeightedCircle (convexSobolevWeight hp hsc s) (sys.T (m + 1))) (n : ℤ),
    ((A m c : WeightedCircle (convexSobolevWeight hp hsc s) (sys.T m)) : ℤ → ℂ) n =
      cellFourierCoeff (sys.T m)
        (fun x => (sys.ζ m x : ℂ) *
          convexFieldOfCoeffs hp hb hsc s (sys.T_pos (m + 1)) c (x + 0)) n

/-- The ST-07 form of the multiplier implies the field-coefficient form. -/
theorem ConvexMultiplierST07.cutoffMultiplier {σ : ℝ} {sys : GevreyCutoffSystem σ} {p b : ℝ}
    {hp : 0 < p} {hb : 0 < b} {sc : ℕ → ℝ} {hsc : IsConvexReference p b sc} {s : ℝ}
    {A : ∀ m : ℕ, WeightedCircle (convexSobolevWeight hp hsc s) (sys.T (m + 1)) →L[ℂ]
      WeightedCircle (convexSobolevWeight hp hsc s) (sys.T m)}
    (h : ConvexMultiplierST07 sys hp hb hsc s A) :
    CutoffMultiplier sys (convexSobolevWeight hp hsc s) A := by
  intro m f hf hper c hc n
  have hT := sys.T_pos (m + 1)
  have heq : f = convexFieldOfCoeffs hp hb hsc s hT c := by
    refine periodic_eq_of_coeff hT f _ hf.continuous hper
      (convexFieldOfCoeffs_contDiff hp hb hsc s hT c).continuous
      (convexFieldOfCoeffs_periodic hp hb hsc s hT c) (fun n => ?_)
    rw [periodicFourierCoeff_convexFieldOfCoeffs, hc n]
  rw [h m c n, ← heq]
  simp only [add_zero]
  rfl

/-- `LocalWeighted`/convex case: the local weighted space is Polish, given the ST-07 multiplier maps. -/
theorem localConvexWeighted_polishSpace {σ : ℝ} (sys : GevreyCutoffSystem σ) {p b : ℝ} (hp : 0 < p)
    (hb : 0 < b) {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc) (s : ℝ)
    (A : ∀ m : ℕ, WeightedCircle (convexSobolevWeight hp hsc s) (sys.T (m + 1)) →L[ℂ]
      WeightedCircle (convexSobolevWeight hp hsc s) (sys.T m))
    (hA : ConvexMultiplierST07 sys hp hb hsc s A) :
    PolishSpace (LocalSpace sys (convexSobolevWeight hp hsc s)) :=
  localSpace_polishSpace sys _ (convex_periodicRealization sys hp hb hsc s) A hA.cutoffMultiplier

/-- Logarithmic case: the local logarithmic space is Polish, given the (ST-08 multiplier) maps in the
field-coefficient form `CutoffMultiplier`. -/
theorem localLogWeighted_polishSpace {σ : ℝ} (sys : GevreyCutoffSystem σ) {p b : ℝ} (hp : 0 < p)
    (hb : 0 < b) {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc) (q : ℝ)
    (A : ∀ m : ℕ, WeightedCircle (logSobolevWeight (evenSeries sc)
        (IsConvexReference.evenSeries_pos hp hsc) q) (sys.T (m + 1)) →L[ℂ]
      WeightedCircle (logSobolevWeight (evenSeries sc)
        (IsConvexReference.evenSeries_pos hp hsc) q) (sys.T m))
    (hA : CutoffMultiplier sys
      (logSobolevWeight (evenSeries sc) (IsConvexReference.evenSeries_pos hp hsc) q) A) :
    PolishSpace (LocalLogWeighted (evenSeries sc) (IsConvexReference.evenSeries_pos hp hsc) q sys) :=
  localSpace_polishSpace sys _ (logPeriodicRealization sys hp hb hsc q) A hA

end NlsGge.InfiniteVolume
