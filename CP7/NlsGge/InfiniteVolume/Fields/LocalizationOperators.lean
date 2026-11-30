import NlsGge.InfiniteVolume.Fields.LocalizationCommutator
import NlsGge.InfiniteVolume.Fields.WeightedSchur

/-! Fourier-side operator assembly for `proof:ST-07`.
All row series converge on the actual weighted Hilbert carriers. -/

set_option autoImplicit false
open MeasureTheory Set
noncomputable section
namespace NlsGge.Thermodynamic.GaussianLocalization
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.Analysis
  NlsGge.InfiniteVolume.PositiveEnergy NlsGge.Signed

/-- Shifting a Sobolev exponent gives precisely the stated square root weight gain. -/
theorem sqrt_sobolevWeight_shift (S : ℝ → ℝ) (hS : ∀ x, 0 < S x) (t d x : ℝ) :
    Real.sqrt ((sobolevWeight S hS (t - d)).toFun x) =
      Real.sqrt ((sobolevWeight S hS t).toFun x) * (1 + x ^ 2) ^ (d / 2) := by
  change Real.sqrt (S x * (1 + x ^ 2) ^ (-(t - d))) =
    Real.sqrt (S x * (1 + x ^ 2) ^ (-t)) * (1 + x ^ 2) ^ (d / 2)
  have hx : 0 < S x := hS x
  have hsqrt : Real.sqrt ((1 + x ^ 2) ^ d) = (1 + x ^ 2) ^ (d / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity : 0 ≤ 1 + x ^ 2)]
    congr 1
    ring
  rw [show -(t - d) = -t + d by ring, Real.rpow_add (by positivity : 0 < 1 + x ^ 2),
    ← mul_assoc, Real.sqrt_mul (by positivity : 0 ≤ S x * (1 + x ^ 2) ^ (-t)),
    hsqrt]

/-- The exact commutator matrix, conjugated by the actual input and output weights,
has a stretched-exponential displacement envelope. -/
theorem convex_commutator_fourier_envelope {p b σ : ℝ} (hp : 2 < p) (hb : 0 < b)
    {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc)
    (hσ : 0 < σ) (hσp : σ < p / 2) {χ : ℝ → ℝ}
    (hχ : IsGevrey σ χ) (hc : HasCompactSupport χ) (t : ℝ) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ x y : ℝ,
      (Real.sqrt ((convexSobolevWeight (lt_trans (by norm_num) hp) hsc (t - (1 - 2 / p))).toFun x) /
        Real.sqrt ((convexSobolevWeight (lt_trans (by norm_num) hp) hsc t).toFun y)) *
        |(evenSeries sc x - evenSeries sc y) / evenSeries sc x| *
        ‖multiplierFT χ (x - y)‖ ≤ K * Real.exp (-c * |x - y| ^ (1 / σ)) := by
  have hp0 : 0 < p := by linarith
  have hS : ∀ x, 0 < evenSeries sc x := hsc.evenSeries_pos hp0
  obtain ⟨C₁, a₁, B₁, hC₁, ha₁, hB₁, hrat⟩ := convex_sqrt_weight_ratio_bound hp hb hsc t
  obtain ⟨C₂, a₂, B₂, hC₂, ha₂, hB₂, hcomm⟩ :=
    convex_reference_commutator_symbol_bound hp hb hsc
  have hρ : 0 < 2 / p := div_pos (by norm_num) hp0
  have hρσ : 2 / p < 1 / σ := by
    apply (div_lt_div_iff₀ hp0 hσ).2
    linarith
  obtain ⟨K, c, hK, hc0, henv⟩ := compact_gevrey_fourier_envelope hσ hρ hρσ
    (add_nonneg ha₁ ha₂) (add_nonneg hB₁ hB₂) hχ hc
  refine ⟨C₁ * C₂ * K, c, by positivity, hc0, fun x y => ?_⟩
  have hSx : 0 < evenSeries sc x := hS x
  have heq :
      (Real.sqrt ((convexSobolevWeight hp0 hsc (t - (1 - 2 / p))).toFun x) /
        Real.sqrt ((convexSobolevWeight hp0 hsc t).toFun y)) *
        |(evenSeries sc x - evenSeries sc y) / evenSeries sc x| =
      (Real.sqrt ((convexSobolevWeight hp0 hsc t).toFun x) /
        Real.sqrt ((convexSobolevWeight hp0 hsc t).toFun y)) *
        ((1 + x ^ 2) ^ ((1 - 2 / p) / 2) *
          |evenSeries sc x - evenSeries sc y| / evenSeries sc x) := by
    dsimp only [convexSobolevWeight]
    rw [sqrt_sobolevWeight_shift, abs_div, abs_of_pos (hS x)]
    ring
  rw [heq]
  calc
    _ ≤ ((C₁ * (1 + |x - y|) ^ a₁ * Real.exp (B₁ * |x - y| ^ (2 / p))) *
        (C₂ * (1 + |x - y|) ^ a₂ * Real.exp (B₂ * |x - y| ^ (2 / p)))) *
        ‖multiplierFT χ (x - y)‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact mul_le_mul (hrat x y) (hcomm x y) (by positivity) (by positivity)
    _ = (C₁ * C₂) * (‖multiplierFT χ (x - y)‖ * (1 + |x - y|) ^ (a₁ + a₂) *
        Real.exp ((B₁ + B₂) * |x - y| ^ (2 / p))) := by
      rw [Real.rpow_add (by positivity : 0 < 1 + |x - y|), add_mul, Real.exp_add]
      ring
    _ ≤ (C₁ * C₂) * (K * Real.exp (-c * |x - y| ^ (1 / σ))) :=
      mul_le_mul_of_nonneg_left (henv (x - y)) (by positivity)
    _ = _ := by ring

/-- An exponentially decaying conjugated Fourier matrix acts on the genuine
weighted circles, at any two positive lengths. No lower cutoff on lengths is needed. -/
theorem exists_decaying_weighted_operator (v w : PositiveWeight) {T L : ℝ}
    (hT : 0 < T) (hL : 0 < L) (A : ℤ → ℤ → ℂ) {K c β : ℝ}
    (hK : 0 ≤ K) (hc : 0 < c) (hβ : 0 < β)
    (hA : ∀ m n,
      ‖(Real.sqrt (v.toFun (freq T m)) : ℂ) * A m n /
        (Real.sqrt (w.toFun (freq L n)) : ℂ)‖ ≤
          K * Real.exp (-c * |freq T m - freq L n| ^ β)) :
    ∃ B : WeightedCircle w L →L[ℂ] WeightedCircle v T,
      ∀ (z : WeightedCircle w L) (m : ℤ),
        HasSum (fun n : ℤ => A m n * (z : ℤ → ℂ) n) ((B z : ℤ → ℂ) m) := by
  let I : ℝ := ∫ u in Ioi (0 : ℝ), Real.exp (-c * u ^ β)
  have hI : 0 ≤ I := setIntegral_nonneg measurableSet_Ioi fun u _ => (Real.exp_pos _).le
  let R : ℝ := K * (2 + 2 * I / (2 * Real.pi / L))
  let C : ℝ := K * (2 + 2 * I / (2 * Real.pi / T))
  let M : ℤ → ℤ → ℝ := fun m n => K * Real.exp (-c * |freq T m - freq L n| ^ β)
  have hrow (m : ℤ) : Summable (M m) ∧ (∑' n, M m n) ≤ R := by
    obtain ⟨hs, hb⟩ := translated_stretched_exponential_lattice hc hβ
      (h := 2 * Real.pi / L) (div_pos (mul_pos (by norm_num) Real.pi_pos) hL) (freq T m)
    have heq (n : ℤ) : (2 * Real.pi / L) * n = freq L n := by dsimp only [freq]; ring
    simp_rw [heq] at hs hb
    refine ⟨hs.mul_left K, ?_⟩
    change (∑' n, K * Real.exp (-c * |freq T m - freq L n| ^ β)) ≤ R
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hb hK
  have hcol (n : ℤ) : Summable (fun m => M m n) ∧ (∑' m, M m n) ≤ C := by
    obtain ⟨hs, hb⟩ := translated_stretched_exponential_lattice hc hβ
      (h := 2 * Real.pi / T) (div_pos (mul_pos (by norm_num) Real.pi_pos) hT) (freq L n)
    have heq (m : ℤ) : (2 * Real.pi / T) * m = freq T m := by dsimp only [freq]; ring
    simp_rw [heq, abs_sub_comm (freq L n)] at hs hb
    refine ⟨hs.mul_left K, ?_⟩
    change (∑' m, K * Real.exp (-c * |freq T m - freq L n| ^ β)) ≤ C
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hb hK
  obtain ⟨B, _hB, hsum⟩ := exists_weighted_schur_operator v w T L A M R C
    (by dsimp only [R]; positivity) (by dsimp only [C]; positivity)
    (fun m n => mul_nonneg hK (Real.exp_pos _).le) hA
    (fun m => (hrow m).1) (fun m => (hrow m).2)
    (fun n => (hcol n).1) (fun n => (hcol n).2)
  exact ⟨B, hsum⟩

/-- The concrete bounded precision commutator, with its genuinely convergent
defining series and the exact gain `d = 1 - 2/p`. -/
theorem exists_convex_commutator {p b σ : ℝ} (hp : 2 < p) (hb : 0 < b)
    {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc)
    (hσ : 0 < σ) (hσp : σ < p / 2) {χ : ℝ → ℝ}
    (hχ : IsGevrey σ χ) (hc : HasCompactSupport χ) {T : ℝ} (hT : 0 < T) (t : ℝ) :
    ∃ A : WeightedCircle (convexSobolevWeight (lt_trans (by norm_num) hp) hsc t) T →L[ℂ]
        WeightedCircle (convexSobolevWeight (lt_trans (by norm_num) hp) hsc (t - (1 - 2 / p))) T,
      ∀ (z : WeightedCircle (convexSobolevWeight (lt_trans (by norm_num) hp) hsc t) T) (m : ℤ),
        HasSum (fun n : ℤ =>
          (((evenSeries sc (freq T m) - evenSeries sc (freq T n)) /
              evenSeries sc (freq T m) : ℝ) : ℂ) *
            ((T⁻¹ : ℝ) : ℂ) * multiplierFT χ (freq T m - freq T n) *
              (z : ℤ → ℂ) n) ((A z : ℤ → ℂ) m) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨K, c, hK, hc0, henv⟩ := convex_commutator_fourier_envelope hp hb hsc hσ hσp hχ hc t
  let v := convexSobolevWeight hp0 hsc (t - (1 - 2 / p))
  let w := convexSobolevWeight hp0 hsc t
  let A : ℤ → ℤ → ℂ := fun m n =>
    (((evenSeries sc (freq T m) - evenSeries sc (freq T n)) /
      evenSeries sc (freq T m) : ℝ) : ℂ) *
      ((T⁻¹ : ℝ) : ℂ) * multiplierFT χ (freq T m - freq T n)
  apply exists_decaying_weighted_operator v w hT hT A (K := T⁻¹ * K)
    (by positivity) hc0 (by positivity : 0 < 1 / σ)
  intro m n
  have hnorm : ‖(Real.sqrt (v.toFun (freq T m)) : ℂ) * A m n /
        (Real.sqrt (w.toFun (freq T n)) : ℂ)‖ =
      T⁻¹ * ((Real.sqrt (v.toFun (freq T m)) / Real.sqrt (w.toFun (freq T n))) *
        |(evenSeries sc (freq T m) - evenSeries sc (freq T n)) /
          evenSeries sc (freq T m)| * ‖multiplierFT χ (freq T m - freq T n)‖) := by
    dsimp only [A]
    simp only [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (inv_pos.mpr hT), abs_div]
    ring
  rw [hnorm]
  calc
    _ ≤ T⁻¹ * (K * Real.exp (-c * |freq T m - freq T n| ^ (1 / σ))) :=
      mul_le_mul_of_nonneg_left (henv (freq T m) (freq T n)) (inv_nonneg.mpr hT.le)
    _ = _ := by ring

end NlsGge.Thermodynamic.GaussianLocalization
