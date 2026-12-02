import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_002SectorMain

/-! LLFP-A-002, sector energy estimates.  In one momentum sector the mode equation
`w_n c_n + (2ε/L) Σ c = f_n` with `ε ≥ 0` gives the a priori bound
`Σ w_n |c_n|² ≤ ½(λ Σ|c_n|² + λ⁻¹ Σ|f_n|²)` (the delta term is a nonnegative rank one form),
and hence `K⁴ Σ|c_n|² ≤ 4 Σ|f_n|²`, `K² Σ k_n²|c_n|² ≤ (5/2) Σ|f_n|²`.  These bounds convert the
sector `H²` regularity into a global `H²` norm estimate. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped Real ComplexConjugate

namespace LiebLiniger.FixedPeriod.A002

variable {L : ℝ}

theorem wt_ge_half (M n : ℤ) : (freq L M) ^ 2 / 2 ≤ wt L M n := by
  unfold wt; nlinarith [sq_nonneg (freq L M - 2 * freq L n)]

theorem freq_sq_le_wt (M n : ℤ) : (freq L n) ^ 2 ≤ wt L M n := by
  unfold wt; nlinarith [sq_nonneg (freq L M - freq L n)]

theorem wt_le (M n : ℤ) : wt L M n ≤ 2 * (freq L M) ^ 2 + 3 * (freq L n) ^ 2 := by
  unfold wt; nlinarith [sq_nonneg (freq L M + freq L n)]

theorem wt_nonneg (M n : ℤ) : 0 ≤ wt L M n := by unfold wt; positivity

theorem summable_wt_mul (M : ℤ) {c : ℤ → ℂ}
    (hc1 : Summable fun n => (freq L n) ^ 2 * ‖c n‖ ^ 2) (hc0 : Summable fun n => ‖c n‖ ^ 2) :
    Summable fun n => wt L M n * ‖c n‖ ^ 2 := by
  have hb : Summable fun n => 2 * (freq L M) ^ 2 * ‖c n‖ ^ 2 + 3 * ((freq L n) ^ 2 * ‖c n‖ ^ 2) :=
    (hc0.mul_left _).add (hc1.mul_left _)
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (wt_nonneg M n) (sq_nonneg _))
    (fun n => ?_) hb
  nlinarith [wt_le (L := L) M n, sq_nonneg ‖c n‖]

theorem sector_energy (hL : 0 < L) {ε : ℝ} (hε : 0 ≤ ε) (M : ℤ) {c fh : ℤ → ℂ}
    (hc1 : Summable fun n => (freq L n) ^ 2 * ‖c n‖ ^ 2) (hc0 : Summable fun n => ‖c n‖ ^ 2)
    (hf : Summable fun n => ‖fh n‖ ^ 2)
    (heq : ∀ n, (wt L M n : ℂ) * c n + (2 * ε / L : ℂ) * ∑' m, c m = fh n)
    {lam : ℝ} (hlam : 0 < lam) :
    ∑' n, wt L M n * ‖c n‖ ^ 2 ≤
      (1 / 2) * (lam * ∑' n, ‖c n‖ ^ 2 + (1 / lam) * ∑' n, ‖fh n‖ ^ 2) := by
  have habs : Summable fun n => ‖c n‖ := summable_norm_of_freq hL hc1
  set S : ℂ := ∑' m, c m with hS
  have hSsum : HasSum c S := habs.of_norm.hasSum
  have hT : HasSum (fun n => (conj (c n) * S).re) ((conj S * S).re) :=
    Complex.hasSum_re ((Complex.hasSum_conj'.mpr hSsum).mul_right S)
  have hT0 : 0 ≤ (conj S * S).re := by
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]; positivity
  have hsw := summable_wt_mul M hc1 hc0
  have hpt : ∀ n, wt L M n * ‖c n‖ ^ 2 + (2 * ε / L) * (conj (c n) * S).re ≤
      (1 / 2) * (lam * ‖c n‖ ^ 2 + (1 / lam) * ‖fh n‖ ^ 2) := by
    intro n
    have h1 : (conj (c n) * fh n).re =
        wt L M n * ‖c n‖ ^ 2 + (2 * ε / L) * (conj (c n) * S).re := by
      rw [← heq n]
      have : conj (c n) * ((wt L M n : ℂ) * c n + (2 * ε / L : ℂ) * S) =
          (wt L M n : ℂ) * (((‖c n‖ ^ 2 : ℝ) : ℂ)) + ((2 * ε / L : ℝ) : ℂ) * (conj (c n) * S) := by
        have e : ((‖c n‖ ^ 2 : ℝ) : ℂ) = conj (c n) * c n := by
          rw [Complex.conj_mul']; push_cast; ring
        rw [e]; push_cast; ring
      rw [this]
      simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]
    have h2 : (conj (c n) * fh n).re ≤ ‖c n‖ * ‖fh n‖ := by
      calc (conj (c n) * fh n).re ≤ ‖conj (c n) * fh n‖ := Complex.re_le_norm _
        _ = ‖c n‖ * ‖fh n‖ := by rw [norm_mul, RCLike.norm_conj]
    nlinarith [sq_nonneg (lam * ‖c n‖ - ‖fh n‖), mul_pos hlam hlam, one_div_pos.mpr hlam,
      mul_one_div_cancel hlam.ne']
  have hsum_le : ∑' n, (wt L M n * ‖c n‖ ^ 2 + (2 * ε / L) * (conj (c n) * S).re) ≤
      ∑' n, (1 / 2) * (lam * ‖c n‖ ^ 2 + (1 / lam) * ‖fh n‖ ^ 2) :=
    Summable.tsum_le_tsum hpt (hsw.add (hT.summable.mul_left _))
      (((hc0.mul_left lam).add (hf.mul_left (1 / lam))).mul_left _)
  rw [Summable.tsum_add hsw (hT.summable.mul_left _), tsum_mul_left, hT.tsum_eq,
    tsum_mul_left, Summable.tsum_add (hc0.mul_left lam) (hf.mul_left (1 / lam)), tsum_mul_left,
    tsum_mul_left] at hsum_le
  have hnn : 0 ≤ (2 * ε / L) * (conj S * S).re := by
    have : 0 ≤ 2 * ε / L := by positivity
    positivity
  linarith

/-- Consequences of the sector energy inequality. -/
theorem energy_consequences {K a b E F : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hE : 0 ≤ E) (hF : 0 ≤ F)
    (hKa : K ^ 2 / 2 * a ≤ E) (hbE : b ≤ E)
    (hen : ∀ lam : ℝ, 0 < lam → E ≤ (1 / 2) * (lam * a + (1 / lam) * F)) :
    K ^ 4 * a ≤ 4 * F ∧ K ^ 2 * b ≤ 5 / 2 * F := by
  by_cases hK : K = 0
  · subst hK; simp; positivity
  have hK2 : 0 < K ^ 2 := by positivity
  have h1 := hen (K ^ 2 / 2) (by positivity)
  have h2 := hen (K ^ 2) hK2
  have hF1 : K ^ 4 * a ≤ 4 * F := by
    have : K ^ 2 / 2 * a ≤ (1 / 2) * (K ^ 2 / 2 * a + (1 / (K ^ 2 / 2)) * F) := hKa.trans h1
    have h3 : 1 / (K ^ 2 / 2) = 2 / K ^ 2 := by field_simp
    rw [h3] at this
    have h4 : K ^ 2 / 4 * a ≤ F / K ^ 2 := by
      have : K ^ 2 / 4 * a ≤ (1 / 2) * (2 / K ^ 2) * F := by linarith
      calc K ^ 2 / 4 * a ≤ (1 / 2) * (2 / K ^ 2) * F := this
        _ = F / K ^ 2 := by field_simp
    have h5 : K ^ 2 / 4 * a * K ^ 2 ≤ F := by
      calc K ^ 2 / 4 * a * K ^ 2 ≤ F / K ^ 2 * K ^ 2 := by gcongr
        _ = F := by field_simp
    nlinarith
  refine ⟨hF1, ?_⟩
  have h6 : K ^ 2 * b ≤ K ^ 2 * E := mul_le_mul_of_nonneg_left hbE hK2.le
  have h7 : K ^ 2 * E ≤ (1 / 2) * (K ^ 4 * a + F) := by
    have : K ^ 2 * E ≤ K ^ 2 * ((1 / 2) * (K ^ 2 * a + (1 / K ^ 2) * F)) :=
      mul_le_mul_of_nonneg_left h2 hK2.le
    calc K ^ 2 * E ≤ _ := this
      _ = (1 / 2) * (K ^ 4 * a + F) := by field_simp
  linarith

end LiebLiniger.FixedPeriod.A002
