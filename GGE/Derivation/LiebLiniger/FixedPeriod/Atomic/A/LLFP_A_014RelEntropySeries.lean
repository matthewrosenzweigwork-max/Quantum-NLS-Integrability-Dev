import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_014SpectralRelativeEntropy
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! Nonnegative Lindblad series. This is a scalar series theorem, not an
identification of quantum relative entropy of operators. Zero populations of
rho are retained. The reference populations are strictly positive. -/
set_option autoImplicit false
noncomputable section
open scoped ENNReal BigOperators
namespace LLFP_A_014RelEntropy

/-- The nonnegative scalar Lindblad integrand, including its value q at p=0. -/
def klein (p q : ℝ) : ℝ := p * Real.log p - p * Real.log q - p + q

 theorem klein_nonneg (p q : ℝ) (hp : 0 ≤ p) (hq : 0 < q) :
    0 ≤ klein p q := by
  by_cases h : p = 0
  · simp [klein, h, hq.le]
  have hp' : 0 < p := lt_of_le_of_ne hp (Ne.symm h)
  have hl := Real.log_le_sub_one_of_pos (div_pos hq hp')
  rw [Real.log_div (ne_of_gt hq) (ne_of_gt hp')] at hl
  have hm := mul_le_mul_of_nonneg_left hl hp
  have hd : p * (q / p - 1) = q - p := by field_simp
  rw [hd] at hm
  dsimp [klein]
  nlinarith only [hm]

/-- State entropy as a nonnegative extended sum. -/
def entropy {ι : Type*} (p : ι → ℝ) : ℝ≥0∞ :=
  ∑' i, ENNReal.ofReal (-(p i * Real.log (p i)))

/-- Double spectral cross entropy. -/
def cross {ι κ : Type*} (p : ι → ℝ) (q : κ → ℝ)
    (w : ι → κ → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' i, ∑' j, w i j * ENNReal.ofReal (p i * (-Real.log (q j)))

/-- Nonnegative double Lindblad series, defined without subtracting entropies. -/
def relative {ι κ : Type*} (p : ι → ℝ) (q : κ → ℝ)
    (w : ι → κ → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' i, ∑' j, w i j * ENNReal.ofReal (klein (p i) (q j))

 theorem klein_balance (p q : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hq : 0 < q) (hq1 : q ≤ 1) :
    ENNReal.ofReal (klein p q) + ENNReal.ofReal (-(p * Real.log p)) +
        ENNReal.ofReal p = ENNReal.ofReal (p * (-Real.log q)) + ENNReal.ofReal q := by
  have he := LLFP.A014.spectralPopulation_entropy_nonneg p hp hp1
  have hc := mul_nonneg hp (LLFP.A014.faithfulSpectrum_neg_log_nonneg q hq hq1)
  rw [← ENNReal.ofReal_add (klein_nonneg p q hp hq) he,
    ← ENNReal.ofReal_add (add_nonneg (klein_nonneg p q hp hq) he) hp,
    ← ENNReal.ofReal_add hc hq.le]
  congr 1
  dsimp [klein]
  ring

/-- Exact mass balance of the nonnegative series, before any subtraction.
Both row and column sums are needed; they hold for two complete Hilbert bases. -/
 theorem relative_add_entropy {ι κ : Type*}
    (p : ι → ℝ) (q : κ → ℝ) (w : ι → κ → ℝ≥0∞)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (hq : ∀ j, 0 < q j) (hq1 : ∀ j, q j ≤ 1)
    (hpn : (∑' i, ENNReal.ofReal (p i)) = 1)
    (hqn : (∑' j, ENNReal.ofReal (q j)) = 1)
    (hrow : ∀ i, (∑' j, w i j) = 1)
    (hcol : ∀ j, (∑' i, w i j) = 1) :
    relative p q w + entropy p = cross p q w := by
  have hsum (a : ι → ℝ≥0∞) :
      (∑' i, ∑' j, w i j * a i) = ∑' i, a i := by
    simp_rw [ENNReal.tsum_mul_right, hrow, one_mul]
  have hsum' (a : κ → ℝ≥0∞) :
      (∑' i, ∑' j, w i j * a j) = ∑' j, a j := by
    rw [ENNReal.tsum_comm]
    simp_rw [ENNReal.tsum_mul_right, hcol, one_mul]
  have hb : relative p q w + entropy p + 1 = cross p q w + 1 := by
    calc
      _ = (∑' i, ∑' j, w i j * ENNReal.ofReal (klein (p i) (q j))) +
          (∑' i, ∑' j, w i j * ENNReal.ofReal (-(p i * Real.log (p i)))) +
          (∑' i, ∑' j, w i j * ENNReal.ofReal (p i)) := by
            rw [hsum, hsum, hpn]; rfl
      _ = ∑' i, ∑' j, w i j * (ENNReal.ofReal (klein (p i) (q j)) +
          ENNReal.ofReal (-(p i * Real.log (p i))) + ENNReal.ofReal (p i)) := by
            simp_rw [mul_add, ENNReal.tsum_add]
      _ = ∑' i, ∑' j, w i j * (ENNReal.ofReal (p i * (-Real.log (q j))) +
          ENNReal.ofReal (q j)) := by
            apply tsum_congr; intro i
            apply tsum_congr; intro j
            rw [klein_balance (p i) (q j) (hp i) (hp1 i) (hq j) (hq1 j)]
      _ = cross p q w + 1 := by
            simp_rw [mul_add, ENNReal.tsum_add]
            rw [hsum', hqn]; rfl
  exact (ENNReal.add_left_inj (by norm_num : (1 : ℝ≥0∞) ≠ ∞)).mp hb

 theorem relative_eq_cross_sub_entropy {ι κ : Type*}
    (p : ι → ℝ) (q : κ → ℝ) (w : ι → κ → ℝ≥0∞)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (hq : ∀ j, 0 < q j) (hq1 : ∀ j, q j ≤ 1)
    (hpn : (∑' i, ENNReal.ofReal (p i)) = 1)
    (hqn : (∑' j, ENNReal.ofReal (q j)) = 1)
    (hrow : ∀ i, (∑' j, w i j) = 1)
    (hcol : ∀ j, (∑' i, w i j) = 1)
    (hfinite : entropy p ≠ ∞) :
    relative p q w = cross p q w - entropy p := by
  rw [← relative_add_entropy p q w hp hp1 hq hq1 hpn hqn hrow hcol]
  exact (ENNReal.add_sub_cancel_right hfinite).symm

 theorem relative_eq_top_of_cross_eq_top {ι κ : Type*}
    (p : ι → ℝ) (q : κ → ℝ) (w : ι → κ → ℝ≥0∞)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (hq : ∀ j, 0 < q j) (hq1 : ∀ j, q j ≤ 1)
    (hpn : (∑' i, ENNReal.ofReal (p i)) = 1)
    (hqn : (∑' j, ENNReal.ofReal (q j)) = 1)
    (hrow : ∀ i, (∑' j, w i j) = 1)
    (hcol : ∀ j, (∑' i, w i j) = 1)
    (hfinite : entropy p ≠ ∞) (hinf : cross p q w = ∞) :
    relative p q w = ∞ := by
  have h := relative_add_entropy p q w hp hp1 hq hq1 hpn hqn hrow hcol
  rw [hinf, ENNReal.add_eq_top] at h
  exact h.resolve_right hfinite

end LLFP_A_014RelEntropy
