import NlsGge.Signed.GaussianWordDefinitions
import NlsGge.InfiniteVolume.Moments.CovarianceMoments

/-!
# Source-domain finiteness of the Gaussian word covariance moments

The lower symbol bound alone suffices: no coefficient upper bound is needed for finiteness.
The lattice comparison is MO-16's positive-spacing comparison, so this file allows every `L > 0`.
All infinite sums remain nonnegative extended sums until finiteness is established.
-/

set_option autoImplicit false
open MeasureTheory
open scoped ENNReal

noncomputable section
namespace NlsGge.Signed.Periodic

open NlsGge.InfiniteVolume.Moments

theorem sourceSymbol_pos {p b η : ℝ} {S : ℝ → ℝ}
    (hp : 2 < p) (hb : 0 < b) (hη : 0 < η)
    (hS : ∀ r : ℝ, η * factorialSymbol p b r ≤ S r) (r : ℝ) : 0 < S r := by
  obtain ⟨c, C, hc, _, hF⟩ := factorialSymbol_two_sided hp hb
  have hFpos : 0 < factorialSymbol p b r :=
    lt_of_lt_of_le (mul_pos hc (mul_pos (Real.rpow_pos_of_pos (by positivity) _)
      (Real.exp_pos _))) (hF r).1
  exact lt_of_lt_of_le (mul_pos hη hFpos) (hS r)

private theorem summable_gHat_lattice {p b L : ℝ}
    (hp : 2 < p) (hb : 0 < b) (hL : 0 < L) (j : ℕ) :
    Summable (fun m : ℕ =>
      gHat p j ((b * |physicalFrequency L (m : ℤ)|) ^ (2 / p))) := by
  have hh : 0 < 2 * Real.pi * b / L := by positivity
  have hs : Summable (fun m : ℕ =>
      gHat p j (((2 * Real.pi * b / L) * (m : ℝ)) ^ (2 / p))) :=
    summable_of_sum_range_le
      (fun m => gHat_nonneg (Real.rpow_nonneg (by positivity) _) j)
      (fun K => unit_sum_bound hp j hh K)
  convert hs using 1
  ext m
  have hm : 0 ≤ physicalFrequency L (m : ℤ) := by
    dsimp [physicalFrequency]; positivity
  rw [abs_of_nonneg hm]
  congr 2
  simp only [physicalFrequency, Int.cast_natCast]
  ring

/-- Summability of every even source covariance sequence, with no restriction `L ≥ 1`. -/
theorem summable_source_even_covariance {p b η L : ℝ} {S : ℝ → ℝ}
    (hp : 2 < p) (hb : 0 < b) (hη : 0 < η) (hL : 0 < L)
    (hS : ∀ r : ℝ, η * factorialSymbol p b r ≤ S r) (j : ℕ) :
    Summable (fun m : ℕ =>
      |physicalFrequency L (m : ℤ)| ^ (2 * j) / S (physicalFrequency L (m : ℤ))) := by
  obtain ⟨cZ, CZ, hcZ, _, hZ⟩ := poissonPowSum_two_sided (p := p) (by linarith)
  have hZ' := fun t ht => (hZ t ht).1
  have hbound := (summable_gHat_lattice hp hb hL j).mul_left
    (((j.factorial : ℝ) ^ p * (b ^ (2 * j))⁻¹) / (η * cZ))
  apply Summable.of_nonneg_of_le
    (fun m => div_nonneg (by positivity) (sourceSymbol_pos hp hb hη hS _).le) _ hbound
  intro m
  let r := physicalFrequency L (m : ℤ)
  have hterm := (term_le hp hb hη (sc := fun k => η * factorialWeight p b k)
    (fun x => by
      change η * (∑' k, factorialWeight p b k * x ^ (2 * k)) ≤
        ∑' k, (η * factorialWeight p b k) * x ^ (2 * k)
      rw [← tsum_mul_left]
      simp only [mul_assoc]
      exact le_rfl) j r hcZ hZ').2
  have heq : evenSeries (fun k => η * factorialWeight p b k) r =
      η * factorialSymbol p b r := by
    unfold factorialSymbol evenSeries
    simp only [mul_assoc, tsum_mul_left]
  rw [heq] at hterm
  exact (div_le_div_of_nonneg_left (by positivity)
    (mul_pos hη (sourceSymbol_pos hp hb (η := 1) (S := factorialSymbol p b)
      (by norm_num) (by intro x; simp) r)) (hS r)).trans hterm

/-- Every natural moment of the positive lattice weights is summable, including degree zero. -/
theorem summable_source_covariance {p b η L : ℝ} {S : ℝ → ℝ}
    (hp : 2 < p) (hb : 0 < b) (hη : 0 < η) (hL : 0 < L)
    (hS : ∀ r : ℝ, η * factorialSymbol p b r ≤ S r) (d : ℕ) :
    Summable (fun m : ℕ =>
      physicalFrequency L (m : ℤ) ^ d / S (physicalFrequency L (m : ℤ))) := by
  have hs := (summable_source_even_covariance hp hb hη hL hS 0).add
    (summable_source_even_covariance hp hb hη hL hS d)
  apply Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_) hs
  · apply div_nonneg _ (sourceSymbol_pos hp hb hη hS _).le
    apply pow_nonneg
    dsimp [physicalFrequency]; positivity
  · have hr : 0 ≤ physicalFrequency L (m : ℤ) := by
      dsimp [physicalFrequency]; positivity
    rw [← add_div, pow_zero, abs_of_nonneg hr, mul_comm 2 d, pow_mul]
    apply div_le_div_of_nonneg_right _ (sourceSymbol_pos hp hb hη hS _).le
    nlinarith [sq_nonneg (physicalFrequency L (m : ℤ) ^ d - 1)]

/-- The full nonnegative integral is finite; restriction to the half-line is handled below. -/
theorem lintegral_halfLineCovarianceMeasure_pow_lt_top {p b η L : ℝ} {S : ℝ → ℝ}
    (hp : 2 < p) (hb : 0 < b) (hη : 0 < η) (hL : 0 < L)
    (hS : ∀ r : ℝ, η * factorialSymbol p b r ≤ S r) (d : ℕ) :
    (∫⁻ x : ℝ, ENNReal.ofReal (x ^ d) ∂halfLineCovarianceMeasure S L) < ⊤ := by
  have hs := ((summable_source_covariance hp hb hη hL hS d).comp_injective
    (i := Nat.succ) Nat.succ_injective).mul_left (2 / L)
  have hseries : (∑' m : ℕ, ENNReal.ofReal
      (2 / (L * S (physicalFrequency L ((m : ℤ) + 1))) *
        physicalFrequency L ((m : ℤ) + 1) ^ d)) < ⊤ := by
    apply Summable.tsum_ofReal_lt_top
    convert hs using 1
    ext m
    simp only [Function.comp_apply, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
    ring
  unfold halfLineCovarianceMeasure
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_dirac,
    lintegral_sum_measure]
  apply ENNReal.add_lt_top.2
  constructor
  · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  · convert hseries using 1
    apply tsum_congr
    intro m
    rw [lintegral_smul_measure, lintegral_dirac]
    exact (ENNReal.ofReal_mul (by
      exact (div_pos (by norm_num) (mul_pos hL (sourceSymbol_pos hp hb hη hS _))).le)).symm

/-- Every extended source-domain covariance moment is finite before any real conversion. -/
theorem covarianceMoment_lt_top {p b η L : ℝ} {S : ℝ → ℝ}
    (hp : 2 < p) (hb : 0 < b) (hη : 0 < η) (hL : 0 < L)
    (hS : ∀ r : ℝ, η * factorialSymbol p b r ≤ S r) (d : ℕ) :
    covarianceMoment S L d < ⊤ := by
  exact (lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)).trans_lt
    (lintegral_halfLineCovarianceMeasure_pow_lt_top hp hb hη hL hS d)

/-- The positive half-line covariance measure has finite total mass. -/
theorem halfLineCovarianceMeasure_finite {p b η L : ℝ} {S : ℝ → ℝ}
    (hp : 2 < p) (hb : 0 < b) (hη : 0 < η) (hL : 0 < L)
    (hS : ∀ r : ℝ, η * factorialSymbol p b r ≤ S r) :
    IsFiniteMeasure (halfLineCovarianceMeasure S L) := by
  constructor
  simpa only [pow_zero, ENNReal.ofReal_one, lintegral_one] using
    lintegral_halfLineCovarianceMeasure_pow_lt_top hp hb hη hL hS 0

end NlsGge.Signed.Periodic
