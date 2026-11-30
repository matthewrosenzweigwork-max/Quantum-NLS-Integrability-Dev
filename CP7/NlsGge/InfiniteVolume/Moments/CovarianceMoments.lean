import Mathlib
import NlsGge.Weights.PoissonMoments
import NlsGge.Signed.SymbolEstimates

set_option autoImplicit false
open MeasureTheory Set
open scoped Real


/-!
# MO-16: Gaussian covariance moments at the unchanged radius




Proof route (all certified inputs; no Gamma-Stirling asymptotics): the factorial-symbol Poisson
rewriting gives `|ξ|^{2j}/S(ξ) ≤ K_j · ĝ_j((b|ξ|)^{2/p})` with `ĝ_j(t) = (1+t)^{(p-1)/2} P_j(t)^p`
(two-sided bound for `Z_t = ∑ P_t(k)^p` from `IN-SYMBOL-ESTIMATES`).  Then `P_j(t) ≤ (j+1)^{-1/2}`
(Stirling for `j!`), `ĝ_j` is monotone on `t ≤ j`, antitone on `t ≥ j+1/2`, bounded by `3^{(p-1)/2}`,
the lattice sum is compared with `∫ ĝ_j(s^{2/p}) ds ≤ C (j+1)^{p/2-1}` (substitution `s = t^{p/2}` and the
Gamma-moment bound `Γ(x+s) ≤ (x+s+1)^s Γ(x)` from log-convexity of `Γ`), and the lattice-versus-integral
comparison for piecewise monotone functions.
-/

namespace NlsGge.InfiniteVolume.Moments

theorem Gamma_add_nat_le {x : ℝ} (hx : 0 < x) (m : ℕ) :
    Real.Gamma (x + m) ≤ (x + m) ^ m * Real.Gamma x := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hpos : 0 < x + m := by positivity
    have : Real.Gamma (x + ((m + 1 : ℕ) : ℝ)) = (x + m) * Real.Gamma (x + m) := by
      rw [← Real.Gamma_add_one hpos.ne']
      congr 1; push_cast; ring
    rw [this]
    have h1 : (x + m) * Real.Gamma (x + m) ≤ (x + m) * ((x + m) ^ m * Real.Gamma x) :=
      mul_le_mul_of_nonneg_left ih hpos.le
    refine h1.trans ?_
    have h2 : (x + m) ^ (m + 1) ≤ (x + ((m + 1 : ℕ) : ℝ)) ^ (m + 1) := by
      gcongr; exact Nat.le_succ m
    calc (x + m) * ((x + m) ^ m * Real.Gamma x) = (x + m) ^ (m + 1) * Real.Gamma x := by ring
      _ ≤ _ := by gcongr

/-- Wendel-type bound `Γ(x+s) ≤ (x+s+1)^s Γ(x)` for `x > 0`, `s ≥ 0`. -/
theorem Gamma_add_le {x : ℝ} (hx : 0 < x) {s : ℝ} (hs : 0 ≤ s) :
    Real.Gamma (x + s) ≤ (x + s + 1) ^ s * Real.Gamma x := by
  have hG := Real.Gamma_pos_of_pos hx
  rcases hs.eq_or_lt with h0 | hspos
  · subst h0; simp
  set m : ℕ := ⌈s⌉₊ with hm
  have hms : s ≤ m := Nat.le_ceil s
  have hmpos : (0 : ℝ) < m := lt_of_lt_of_le hspos hms
  have hsm : (m : ℝ) < s + 1 := Nat.ceil_lt_add_one hs
  have hxm := Gamma_add_nat_le hx m
  have hbound : (x + m) ^ s ≤ (x + s + 1) ^ s :=
    Real.rpow_le_rpow (by positivity) (by linarith) hs
  rcases hms.eq_or_lt with heq | hlt
  · have h1 : Real.Gamma (x + s) ≤ (x + m) ^ m * Real.Gamma x := by rw [heq]; exact hxm
    have h2 : ((x + m) ^ m : ℝ) = (x + m) ^ s := by rw [heq, Real.rpow_natCast]
    rw [h2] at h1
    exact h1.trans (by gcongr)
  · -- 0 < s < m: log-convexity
    set a : ℝ := 1 - s / m with ha
    set c : ℝ := s / m with hc
    have hc0 : 0 < c := by positivity
    have ha0 : 0 < a := by rw [ha]; have : s / m < 1 := (div_lt_one hmpos).2 hlt; linarith
    have hac : a + c = 1 := by rw [ha, hc]; ring
    have hconv := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma hx (by positivity : 0 < x + m)
      ha0 hc0 hac
    have e1 : a * x + c * (x + m) = x + s := by
      rw [ha, hc]; field_simp; ring
    rw [e1] at hconv
    have hGm : Real.Gamma (x + m) ≤ (x + m) ^ m * Real.Gamma x := hxm
    have h2 : Real.Gamma (x + m) ^ c ≤ ((x + m) ^ m * Real.Gamma x) ^ c :=
      Real.rpow_le_rpow (Real.Gamma_pos_of_pos (by positivity)).le hGm hc0.le
    have h3 : ((x + m) ^ m * Real.Gamma x) ^ c = (x + m) ^ s * Real.Gamma x ^ c := by
      rw [Real.mul_rpow (by positivity) hG.le, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 2
      rw [hc]; field_simp
    calc Real.Gamma (x + s) ≤ Real.Gamma x ^ a * Real.Gamma (x + m) ^ c := hconv
      _ ≤ Real.Gamma x ^ a * ((x + m) ^ s * Real.Gamma x ^ c) := by
          gcongr; exact h3 ▸ h2
      _ = (x + m) ^ s * (Real.Gamma x ^ a * Real.Gamma x ^ c) := by ring
      _ = (x + m) ^ s * Real.Gamma x := by
          rw [← Real.rpow_add hG, hac, Real.rpow_one]
      _ ≤ (x + s + 1) ^ s * Real.Gamma x := by gcongr

open NlsGge.Weights

theorem poissonTerm_le_peak {t : ℝ} (ht : 0 ≤ t) {j : ℕ} (hj : 1 ≤ j) :
    Real.exp (-t) * t ^ j ≤ Real.exp (-(j : ℝ)) * (j : ℝ) ^ j := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  rcases ht.eq_or_lt with h0 | hpos
  · subst h0; simp [zero_pow (by omega : j ≠ 0)]; positivity
  · have h1 : Real.log (t / j) ≤ t / j - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have h2 : (j : ℝ) * Real.log (t / j) ≤ t - j := by
      have := mul_le_mul_of_nonneg_left h1 hj0.le
      calc (j : ℝ) * Real.log (t / j) ≤ j * (t / j - 1) := this
        _ = t - j := by field_simp
    have h3 : (t / j) ^ j ≤ Real.exp (t - j) := by
      calc (t / j) ^ j = (Real.exp (Real.log (t / j))) ^ j := by
            rw [Real.exp_log (by positivity)]
        _ = Real.exp ((j : ℝ) * Real.log (t / j)) := by rw [← Real.exp_nat_mul]
        _ ≤ _ := Real.exp_le_exp.2 h2
    have h4 : t ^ j ≤ Real.exp (t - j) * (j : ℝ) ^ j := by
      have : t ^ j = (t / j) ^ j * (j : ℝ) ^ j := by rw [← mul_pow]; field_simp
      rw [this]; gcongr
    calc Real.exp (-t) * t ^ j ≤ Real.exp (-t) * (Real.exp (t - j) * (j : ℝ) ^ j) := by gcongr
      _ = Real.exp (-(j : ℝ)) * (j : ℝ) ^ j := by
          rw [← mul_assoc, ← Real.exp_add]; congr 2; ring

/-- `P_j(t) ≤ (j+1)^{-1/2}` for all `t ≥ 0`. -/
theorem poissonTerm_le_inv_sqrt {t : ℝ} (ht : 0 ≤ t) (j : ℕ) :
    poissonTerm t j ≤ ((j : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [poissonTerm, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one,
      Nat.cast_zero, zero_add, Real.one_rpow]
    exact Real.exp_le_one_iff.2 (by linarith)
  · have hj1 : 1 ≤ j := hj
    have hjr : (0 : ℝ) < j := by exact_mod_cast hj
    have hst := Stirling.le_factorial_stirling j
    have hpeak := poissonTerm_le_peak ht hj1
    have hfac : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
    have e1 : (j : ℝ) ^ j * Real.exp (-(j : ℝ)) = (j / Real.exp 1) ^ j := by
      rw [div_pow, ← Real.exp_nat_mul]
      simp only [div_eq_mul_inv, ← Real.exp_neg]
      congr 2 <;> simp
    have hq : 0 < (j / Real.exp 1) ^ j := by positivity
    have hsq : 0 < Real.sqrt (2 * π * j) := Real.sqrt_pos.2 (by positivity)
    unfold poissonTerm
    rw [div_le_iff₀ hfac]
    calc Real.exp (-t) * t ^ j ≤ Real.exp (-(j : ℝ)) * (j : ℝ) ^ j := hpeak
      _ = (j / Real.exp 1) ^ j := by rw [mul_comm]; exact e1
      _ ≤ ((j : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * (Real.sqrt (2 * π * j) * (j / Real.exp 1) ^ j) := by
          have hc : 1 ≤ ((j : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * Real.sqrt (2 * π * j) := by
            have h1 : ((j : ℝ) + 1) ^ (-(1 / 2 : ℝ)) = (Real.sqrt ((j : ℝ) + 1))⁻¹ := by
              rw [Real.rpow_neg (by positivity), Real.sqrt_eq_rpow]
            rw [h1, inv_mul_eq_div]
            refine (one_le_div (Real.sqrt_pos.2 (by positivity))).2 ?_
            apply Real.sqrt_le_sqrt
            have : (j : ℝ) + 1 ≤ 2 * j := by
              have : (1 : ℝ) ≤ j := by exact_mod_cast hj1
              linarith
            nlinarith [Real.pi_gt_three]
          calc (j / Real.exp 1) ^ j = 1 * (j / Real.exp 1) ^ j := (one_mul _).symm
            _ ≤ (((j : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * Real.sqrt (2 * π * j)) * (j / Real.exp 1) ^ j := by
                gcongr
            _ = _ := by ring
      _ ≤ ((j : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * (j.factorial : ℝ) := by gcongr

theorem poisson_moment {s : ℝ} (hs : 0 ≤ s) (j : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ s * poissonTerm t j) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), t ^ s * poissonTerm t j ≤ ((j : ℝ) + s + 2) ^ s := by
  have hfac : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have hpos : 0 < (j : ℝ) + 1 + s := by positivity
  have heq : ∀ t ∈ Ioi (0 : ℝ), t ^ s * poissonTerm t j =
      (Real.exp (-t) * t ^ ((j : ℝ) + 1 + s - 1)) / (j.factorial : ℝ) := by
    intro t ht
    have ht0 : 0 < t := ht
    unfold poissonTerm
    have : t ^ ((j : ℝ) + 1 + s - 1) = t ^ j * t ^ s := by
      rw [show (j : ℝ) + 1 + s - 1 = (j : ℝ) + s by ring, Real.rpow_add ht0, Real.rpow_natCast]
    rw [this]; ring
  have hint : IntegrableOn (fun t : ℝ => (Real.exp (-t) * t ^ ((j : ℝ) + 1 + s - 1)) /
      (j.factorial : ℝ)) (Ioi 0) :=
    (Real.GammaIntegral_convergent hpos).div_const _
  refine ⟨hint.congr_fun (fun t ht => (heq t ht).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_div, ← Real.Gamma_eq_integral hpos]
  rw [div_le_iff₀ hfac]
  have := Gamma_add_le (x := (j : ℝ) + 1) (by positivity) hs
  rw [show (j : ℝ) + 1 + s = (j : ℝ) + 1 + s from rfl] at this
  have h2 : Real.Gamma ((j : ℝ) + 1) = (j.factorial : ℝ) := Real.Gamma_nat_eq_factorial j
  rw [h2] at this
  calc Real.Gamma ((j : ℝ) + 1 + s) ≤ ((j : ℝ) + 1 + s + 1) ^ s * (j.factorial : ℝ) := this
    _ = ((j : ℝ) + s + 2) ^ s * (j.factorial : ℝ) := by ring_nf

/-- `ĝ_j(t) = (1+t)^{(p-1)/2} P_j(t)^p`. -/
noncomputable def gHat (p : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  (1 + t) ^ ((p - 1) / 2) * poissonTerm t j ^ p

theorem gHat_nonneg {p : ℝ} {t : ℝ} (ht : 0 ≤ t) (j : ℕ) : 0 ≤ gHat p j t :=
  mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (poissonTerm_nonneg t ht j) _)

theorem gHat_eq_exp {p : ℝ} {t : ℝ} (ht : 0 < t) (j : ℕ) :
    gHat p j t = Real.exp ((p - 1) / 2 * Real.log (1 + t) - p * t + p * j * Real.log t
      - p * Real.log (j.factorial : ℝ)) := by
  have hfac : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have hP : 0 < poissonTerm t j := by unfold poissonTerm; positivity
  have hlogP : Real.log (poissonTerm t j) = -t + j * Real.log t - Real.log (j.factorial : ℝ) := by
    unfold poissonTerm
    rw [Real.log_div (by positivity) hfac.ne', Real.log_mul (Real.exp_pos _).ne' (by positivity),
      Real.log_exp, Real.log_pow]
  unfold gHat
  rw [Real.rpow_def_of_pos (by linarith), Real.rpow_def_of_pos hP, hlogP, ← Real.exp_add]
  congr 1; ring

theorem gHat_monotoneOn {p : ℝ} (hp : 1 ≤ p) (j : ℕ) : MonotoneOn (gHat p j) (Icc 0 (j : ℝ)) := by
  intro t ht t' ht' htt'
  rcases ht.1.eq_or_lt with h0 | hpos
  · -- t = 0
    subst h0
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · have h2 : t' ≤ 0 := by simpa using ht'.2
      have : t' = 0 := le_antisymm h2 ht'.1
      subst this; exact le_rfl
    · have : gHat p j 0 = 0 := by
        unfold gHat poissonTerm
        simp [zero_pow (by omega : j ≠ 0), Real.zero_rpow (by linarith : p ≠ 0)]
      rw [this]; exact gHat_nonneg ht'.1 j
  · have ht'pos : 0 < t' := lt_of_lt_of_le hpos htt'
    rw [gHat_eq_exp hpos, gHat_eq_exp ht'pos]
    apply Real.exp_le_exp.2
    have hl1 : Real.log (1 + t) ≤ Real.log (1 + t') := Real.log_le_log (by linarith) (by linarith)
    have hl2 : 1 - t / t' ≤ Real.log t' - Real.log t := by
      have := Real.one_sub_inv_le_log_of_pos (x := t' / t) (by positivity)
      rw [inv_div, Real.log_div ht'pos.ne' hpos.ne'] at this
      exact this
    have hj : t' ≤ j := ht'.2
    have h3 : t' - t ≤ (j : ℝ) * (Real.log t' - Real.log t) := by
      have h4 : 1 - t / t' = (t' - t) / t' := by field_simp
      have h5 : (t' - t) ≤ j * ((t' - t) / t') := by
        rw [mul_div_assoc', le_div_iff₀ ht'pos]
        nlinarith [sub_nonneg.2 htt']
      calc t' - t ≤ j * ((t' - t) / t') := h5
        _ = j * (1 - t / t') := by rw [h4]
        _ ≤ j * (Real.log t' - Real.log t) := by gcongr
    have hp0 : (0 : ℝ) ≤ p := by linarith
    have h6 := mul_le_mul_of_nonneg_left h3 hp0
    have h7 : 0 ≤ (p - 1) / 2 * (Real.log (1 + t') - Real.log (1 + t)) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [h6, h7]

theorem key_ineq {p : ℝ} (hp : 1 ≤ p) {j : ℕ} {t : ℝ} (ht : (j : ℝ) + 1 / 2 ≤ t) :
    (p - 1) / 2 / (1 + t) + p * j / t ≤ p := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have ht0 : 0 < t := by linarith
  rw [div_add_div _ _ (by positivity) ht0.ne', div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ p) (by linarith : (0 : ℝ) ≤ t - j - 1 / 2),
    mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ p) (by linarith : (0 : ℝ) ≤ t - j - 1 / 2)) ht0.le]

theorem gHat_antitoneOn {p : ℝ} (hp : 1 ≤ p) (j : ℕ) :
    AntitoneOn (gHat p j) (Ici ((j : ℝ) + 1 / 2)) := by
  intro t ht t' ht' htt'
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hpos : 0 < t := by have := ht; simp only [mem_Ici] at this; linarith
  have ht'pos : 0 < t' := lt_of_lt_of_le hpos htt'
  rw [gHat_eq_exp hpos, gHat_eq_exp ht'pos]
  apply Real.exp_le_exp.2
  have h1 : Real.log (1 + t') - Real.log (1 + t) ≤ (t' - t) / (1 + t) := by
    rw [← Real.log_div (by linarith) (by linarith)]
    have := Real.log_le_sub_one_of_pos (x := (1 + t') / (1 + t)) (by positivity)
    refine this.trans (le_of_eq ?_)
    field_simp; ring
  have h2 : Real.log t' - Real.log t ≤ (t' - t) / t := by
    rw [← Real.log_div ht'pos.ne' hpos.ne']
    have := Real.log_le_sub_one_of_pos (x := t' / t) (by positivity)
    refine this.trans (le_of_eq ?_)
    field_simp
  have hK := key_ineq hp (j := j) (t := t) (by simpa using ht)
  have hd : 0 ≤ t' - t := by linarith
  have hp0 : (0 : ℝ) ≤ p := by linarith
  have h3 : (p - 1) / 2 * (Real.log (1 + t') - Real.log (1 + t)) ≤
      (p - 1) / 2 * ((t' - t) / (1 + t)) := mul_le_mul_of_nonneg_left h1 (by linarith)
  have h4 : p * j * (Real.log t' - Real.log t) ≤ p * j * ((t' - t) / t) :=
    mul_le_mul_of_nonneg_left h2 (mul_nonneg hp0 hj)
  have h5 : (p - 1) / 2 * ((t' - t) / (1 + t)) + p * j * ((t' - t) / t) ≤ p * (t' - t) := by
    have := mul_le_mul_of_nonneg_left hK hd
    calc (p - 1) / 2 * ((t' - t) / (1 + t)) + p * j * ((t' - t) / t)
        = (t' - t) * ((p - 1) / 2 / (1 + t) + p * j / t) := by ring
      _ ≤ (t' - t) * p := this
      _ = p * (t' - t) := by ring
  nlinarith [h3, h4, h5]

theorem gHat_le_of_le {p : ℝ} (hp : 1 ≤ p) {t : ℝ} (ht : 0 ≤ t) (j : ℕ)
    (htj : t ≤ 2 * ((j : ℝ) + 1)) :
    gHat p j t ≤ 3 ^ ((p - 1) / 2) * ((j : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
  have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have h1 : (1 + t) ^ ((p - 1) / 2) ≤ (3 * ((j : ℝ) + 1)) ^ ((p - 1) / 2) := by
    apply Real.rpow_le_rpow (by linarith) _ (by linarith)
    have : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    linarith
  have h2 : poissonTerm t j ^ p ≤ (((j : ℝ) + 1) ^ (-(1 / 2 : ℝ))) ^ p :=
    Real.rpow_le_rpow (poissonTerm_nonneg t ht j) (poissonTerm_le_inv_sqrt ht j) (by linarith)
  have h3 : (((j : ℝ) + 1) ^ (-(1 / 2 : ℝ))) ^ p = ((j : ℝ) + 1) ^ (-(p / 2)) := by
    rw [← Real.rpow_mul hj1.le]; congr 1; ring
  unfold gHat
  calc (1 + t) ^ ((p - 1) / 2) * poissonTerm t j ^ p
      ≤ (3 * ((j : ℝ) + 1)) ^ ((p - 1) / 2) * ((j : ℝ) + 1) ^ (-(p / 2)) := by
        rw [← h3]
        exact mul_le_mul h1 h2 (Real.rpow_nonneg (poissonTerm_nonneg t ht j) _)
          (Real.rpow_nonneg (by positivity) _)
    _ = 3 ^ ((p - 1) / 2) * ((j : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.mul_rpow (by norm_num) hj1.le, mul_assoc, ← Real.rpow_add hj1]
        congr 2; ring

theorem gHat_le_sup {p : ℝ} (hp : 1 ≤ p) {t : ℝ} (ht : 0 ≤ t) (j : ℕ) :
    gHat p j t ≤ 3 ^ ((p - 1) / 2) := by
  have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hle : ((j : ℝ) + 1) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hj1 (by norm_num)
  have hpos : (0 : ℝ) ≤ 3 ^ ((p - 1) / 2) := Real.rpow_nonneg (by norm_num) _
  have key : ∀ u : ℝ, 0 ≤ u → u ≤ 2 * ((j : ℝ) + 1) → gHat p j u ≤ 3 ^ ((p - 1) / 2) := by
    intro u hu huj
    calc gHat p j u ≤ 3 ^ ((p - 1) / 2) * ((j : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := gHat_le_of_le hp hu j huj
      _ ≤ 3 ^ ((p - 1) / 2) * 1 := by gcongr
      _ = _ := mul_one _
  by_cases h : t ≤ 2 * ((j : ℝ) + 1)
  · exact key t ht h
  · push_neg at h
    have h2 : (j : ℝ) + 1 / 2 ≤ 2 * ((j : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have := gHat_antitoneOn hp j (mem_Ici.2 h2) (mem_Ici.2 (by linarith : (j : ℝ) + 1 / 2 ≤ t)) h.le
    exact this.trans (key _ (by linarith [Nat.cast_nonneg (α := ℝ) j]) le_rfl)

theorem one_add_rpow_le {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) :
    (1 + t) ^ a ≤ 2 ^ a * (1 + t ^ a) := by
  have h1 : (1 + t) ≤ 2 * max 1 t := by
    rcases le_total 1 t with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have h2 : (1 + t) ^ a ≤ (2 * max 1 t) ^ a := Real.rpow_le_rpow (by linarith) h1 ha
  rw [Real.mul_rpow (by norm_num) (le_max_of_le_left zero_le_one)] at h2
  have h3 : (max 1 t) ^ a ≤ 1 + t ^ a := by
    rcases le_total 1 t with h | h
    · rw [max_eq_right h]; linarith [Real.one_le_rpow h ha]
    · rw [max_eq_left h, Real.one_rpow]; linarith [Real.rpow_nonneg ht a]
  calc (1 + t) ^ a ≤ 2 ^ a * (max 1 t) ^ a := h2
    _ ≤ 2 ^ a * (1 + t ^ a) := by gcongr

theorem gHat_le_dom {p : ℝ} (hp : 1 ≤ p) {t : ℝ} (ht : 0 < t) (j : ℕ) :
    gHat p j t ≤ 2 ^ ((p - 1) / 2) * ((j : ℝ) + 1) ^ (-((p - 1) / 2)) *
      ((1 + t ^ ((p - 1) / 2)) * poissonTerm t j) := by
  have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hP : 0 < poissonTerm t j := by unfold poissonTerm; positivity
  have hpp : poissonTerm t j ^ p = poissonTerm t j ^ (p - 1) * poissonTerm t j := by
    rw [← Real.rpow_add_one hP.ne']; congr 1; ring
  have h1 : poissonTerm t j ^ (p - 1) ≤ ((j : ℝ) + 1) ^ (-((p - 1) / 2)) := by
    have := Real.rpow_le_rpow hP.le (poissonTerm_le_inv_sqrt ht.le j) (by linarith : 0 ≤ p - 1)
    rw [← Real.rpow_mul hj1.le] at this
    refine this.trans (le_of_eq ?_)
    congr 1; ring
  have h2 := one_add_rpow_le (a := (p - 1) / 2) (by linarith) ht.le
  unfold gHat
  rw [hpp]
  calc (1 + t) ^ ((p - 1) / 2) * (poissonTerm t j ^ (p - 1) * poissonTerm t j)
      = ((1 + t) ^ ((p - 1) / 2) * poissonTerm t j) * poissonTerm t j ^ (p - 1) := by ring
    _ ≤ (2 ^ ((p - 1) / 2) * (1 + t ^ ((p - 1) / 2)) * poissonTerm t j) *
          ((j : ℝ) + 1) ^ (-((p - 1) / 2)) := by
        gcongr
    _ = _ := by ring

theorem measurable_gHat (p : ℝ) (j : ℕ) : Measurable (gHat p j) := by
  unfold gHat poissonTerm
  fun_prop

theorem pow_add_le_mul_pow {j : ℕ} {c s : ℝ} (hc : 1 ≤ c) (hs : 0 ≤ s) :
    ((j : ℝ) + c) ^ s ≤ (c * ((j : ℝ) + 1)) ^ s := by
  apply Real.rpow_le_rpow (by positivity) _ hs
  have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  nlinarith

/-- integral and integrability of the `s`-variable profile `G(s) = ĝ_j(s^{2/p})`. -/
theorem G_integral {p : ℝ} (hp : 2 < p) (j : ℕ) :
    IntegrableOn (fun s : ℝ => gHat p j (s ^ (2 / p))) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), gHat p j (s ^ (2 / p)) ≤
        (p / 2 * 2 ^ ((p - 1) / 2) *
          ((p / 2 + 1) ^ (p / 2 - 1) + (p / 2 + (p - 1) / 2 + 1) ^ (p / 2 - 1 + (p - 1) / 2))) *
        ((j : ℝ) + 1) ^ (p / 2 - 1) := by
  set q : ℝ := p / 2 with hq
  set a : ℝ := (p - 1) / 2 with ha
  have hq1 : 1 < q := by rw [hq]; linarith
  have ha0 : 0 < a := by rw [ha]; linarith
  have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  set c0 : ℝ := q * (2 ^ a * ((j : ℝ) + 1) ^ (-a)) with hc0
  have hc0pos : 0 < c0 := by positivity
  set dom : ℝ → ℝ := fun t => c0 * (t ^ (q - 1) * poissonTerm t j + t ^ (q - 1 + a) * poissonTerm t j)
    with hdom
  obtain ⟨hi1, hm1⟩ := poisson_moment (s := q - 1) (by linarith) j
  obtain ⟨hi2, hm2⟩ := poisson_moment (s := q - 1 + a) (by linarith) j
  have hdomint : IntegrableOn dom (Ioi 0) := by
    exact (hi1.add hi2).const_mul c0
  have hGt : ∀ t : ℝ, 0 < t → (t ^ q) ^ (2 / p) = t := by
    intro t ht
    rw [← Real.rpow_mul ht.le]
    have : q * (2 / p) = 1 := by rw [hq]; field_simp
    rw [this, Real.rpow_one]
  have hHle : ∀ t ∈ Ioi (0 : ℝ),
      ‖(|q| * t ^ (q - 1)) • gHat p j ((t ^ q) ^ (2 / p))‖ ≤ dom t := by
    intro t ht
    have ht0 : 0 < t := ht
    rw [hGt t ht0, smul_eq_mul, abs_of_pos (by linarith), Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg ht0.le _))
        (gHat_nonneg ht0.le j))]
    have := gHat_le_dom (p := p) (by linarith) ht0 j
    have h2 : q * t ^ (q - 1) * gHat p j t ≤ q * t ^ (q - 1) *
        (2 ^ a * ((j : ℝ) + 1) ^ (-a) * ((1 + t ^ a) * poissonTerm t j)) :=
      mul_le_mul_of_nonneg_left this (by positivity)
    refine h2.trans (le_of_eq ?_)
    simp only [hdom, hc0]
    rw [show t ^ (q - 1 + a) = t ^ (q - 1) * t ^ a by rw [Real.rpow_add ht0]]
    ring
  have hHint : IntegrableOn (fun t : ℝ => (|q| * t ^ (q - 1)) • gHat p j ((t ^ q) ^ (2 / p)))
      (Ioi 0) := by
    refine Integrable.mono' hdomint ?_ ?_
    · have : Measurable (fun t : ℝ => (|q| * t ^ (q - 1)) • gHat p j ((t ^ q) ^ (2 / p))) := by
        have := measurable_gHat p j
        fun_prop
      exact this.aestronglyMeasurable
    · exact (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall hHle)
  have hGint : IntegrableOn (fun s : ℝ => gHat p j (s ^ (2 / p))) (Ioi 0) := by
    have := (integrableOn_Ioi_comp_rpow_iff (fun s : ℝ => gHat p j (s ^ (2 / p)))
      (p := q) (by linarith)).1 hHint
    exact this
  refine ⟨hGint, ?_⟩
  have hint_eq := integral_comp_rpow_Ioi (fun s : ℝ => gHat p j (s ^ (2 / p))) (p := q) (by linarith)
  rw [← hint_eq]
  have hle : ∫ t in Ioi (0 : ℝ), (|q| * t ^ (q - 1)) • gHat p j ((t ^ q) ^ (2 / p)) ≤
      ∫ t in Ioi (0 : ℝ), dom t := by
    refine setIntegral_mono_on hHint hdomint measurableSet_Ioi (fun t ht => ?_)
    exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hHle t ht)
  refine hle.trans ?_
  have hint_dom : ∫ t in Ioi (0 : ℝ), dom t =
      c0 * ((∫ t in Ioi (0 : ℝ), t ^ (q - 1) * poissonTerm t j) +
        ∫ t in Ioi (0 : ℝ), t ^ (q - 1 + a) * poissonTerm t j) := by
    simp only [hdom]
    rw [integral_const_mul, integral_add hi1 hi2]
  rw [hint_dom]
  set X : ℝ := (j : ℝ) + 1 with hX
  have hX1 : 1 ≤ X := by rw [hX]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hX0 : 0 < X := by linarith
  have b1 : ∫ t in Ioi (0 : ℝ), t ^ (q - 1) * poissonTerm t j ≤
      (q + 1) ^ (q - 1) * X ^ (q - 1) := by
    refine hm1.trans ?_
    have := pow_add_le_mul_pow (j := j) (c := q + 1) (by linarith) (s := q - 1) (by linarith)
    rw [Real.mul_rpow (by linarith) hX0.le] at this
    refine le_trans (le_of_eq ?_) this
    congr 1; ring
  have b2 : ∫ t in Ioi (0 : ℝ), t ^ (q - 1 + a) * poissonTerm t j ≤
      (q + a + 1) ^ (q - 1 + a) * X ^ (q - 1 + a) := by
    refine hm2.trans ?_
    have := pow_add_le_mul_pow (j := j) (c := q + a + 1) (by linarith) (s := q - 1 + a)
      (by linarith)
    rw [Real.mul_rpow (by linarith) hX0.le] at this
    refine le_trans (le_of_eq ?_) this
    congr 1; ring
  have e1 : X ^ (-a) * X ^ (q - 1 + a) = X ^ (q - 1) := by
    rw [← Real.rpow_add hX0]; congr 1; ring
  have e2 : X ^ (-a) * X ^ (q - 1) ≤ X ^ (q - 1) := by
    have : X ^ (-a) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1 (by linarith)
    have h0 : 0 ≤ X ^ (q - 1) := Real.rpow_nonneg hX0.le _
    nlinarith
  have hq2a : 0 ≤ q * 2 ^ a := by positivity
  calc c0 * ((∫ t in Ioi (0 : ℝ), t ^ (q - 1) * poissonTerm t j) +
        ∫ t in Ioi (0 : ℝ), t ^ (q - 1 + a) * poissonTerm t j)
      ≤ c0 * ((q + 1) ^ (q - 1) * X ^ (q - 1) + (q + a + 1) ^ (q - 1 + a) * X ^ (q - 1 + a)) := by
        gcongr
    _ = q * 2 ^ a * ((q + 1) ^ (q - 1) * (X ^ (-a) * X ^ (q - 1)) +
          (q + a + 1) ^ (q - 1 + a) * (X ^ (-a) * X ^ (q - 1 + a))) := by
        simp only [hc0]; ring
    _ ≤ q * 2 ^ a * ((q + 1) ^ (q - 1) * X ^ (q - 1) +
          (q + a + 1) ^ (q - 1 + a) * X ^ (q - 1)) := by
        rw [e1]
        gcongr
    _ = _ := by ring

/-- Unit-lattice sum of a piecewise monotone nonnegative function: monotone on `[0, nA]`,
antitone on `[nB, ∞)`, bounded by `M`, integrable on `(0, ∞)`. -/
theorem sum_range_le_integral_of_piecewise {f : ℝ → ℝ} {nA nB : ℕ} {M : ℝ} (hAB : nA ≤ nB)
    (hf0 : ∀ x, 0 ≤ x → 0 ≤ f x) (hmono : MonotoneOn f (Icc 0 (nA : ℝ)))
    (hanti : AntitoneOn f (Ici (nB : ℝ))) (hM : ∀ x, 0 ≤ x → f x ≤ M)
    (hint : IntegrableOn f (Ioi 0)) (K : ℕ) :
    ∑ i ∈ Finset.range K, f i ≤ (∫ x in Ioi (0 : ℝ), f x) + ((nB : ℝ) - nA + 1) * M := by
  have hsub : Finset.range K ⊆ Finset.range nA ∪ Finset.Icc nA nB ∪
      (Finset.range K).image (fun i => nB + 1 + i) := by
    intro n hn
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc, Finset.mem_image] at hn ⊢
    by_cases h1 : n < nA
    · left; left; exact h1
    by_cases h2 : n ≤ nB
    · left; right; omega
    · right; exact ⟨n - nB - 1, by omega, by omega⟩
  have hnn : ∀ n : ℕ, 0 ≤ f n := fun n => hf0 n (Nat.cast_nonneg n)
  have hd1 : Disjoint (Finset.range nA) (Finset.Icc nA nB) := by
    rw [Finset.disjoint_left]; intro n h1 h2; simp at h1 h2; omega
  have hd2 : Disjoint (Finset.range nA ∪ Finset.Icc nA nB)
      ((Finset.range K).image (fun i => nB + 1 + i)) := by
    rw [Finset.disjoint_left]; intro n h1 h2
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc, Finset.mem_image] at h1 h2
    obtain ⟨i, _, rfl⟩ := h2; omega
  have hsum : ∑ i ∈ Finset.range K, f i ≤ ∑ i ∈ Finset.range nA, f i +
      ∑ i ∈ Finset.Icc nA nB, f i + ∑ i ∈ Finset.range K, f ((nB : ℝ) + ((i + 1 : ℕ) : ℝ)) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hnn n)).trans ?_
    rw [Finset.sum_union hd2, Finset.sum_union hd1,
      Finset.sum_image (fun a _ b _ h => by simpa using h)]
    refine le_of_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1; push_cast; ring
  -- the three pieces
  have h1 : ∑ i ∈ Finset.range nA, f i ≤ ∫ x in (0 : ℝ)..(nA : ℝ), f x := by
    have := MonotoneOn.sum_le_integral (f := f) (x₀ := 0) (a := nA) (by simpa using hmono)
    simpa using this
  have h2 : ∑ i ∈ Finset.Icc nA nB, f i ≤ ((nB : ℝ) - nA + 1) * M := by
    calc ∑ i ∈ Finset.Icc nA nB, f i ≤ ∑ i ∈ Finset.Icc nA nB, M :=
          Finset.sum_le_sum fun i _ => hM i (Nat.cast_nonneg i)
      _ = ((nB : ℝ) - nA + 1) * M := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          congr 1
          rw [Nat.cast_sub (by omega)]; push_cast; ring
  have h3 : ∑ i ∈ Finset.range K, f ((nB : ℝ) + ((i + 1 : ℕ) : ℝ)) ≤
      ∫ x in (nB : ℝ)..(nB : ℝ) + K, f x :=
    AntitoneOn.sum_le_integral (hanti.mono (fun x hx => hx.1))
  -- combine the integrals
  have hmeas : MeasurableSet (Ioc (nB : ℝ) (nB + K)) := measurableSet_Ioc
  have hdisj : Disjoint (Ioc (0 : ℝ) nA) (Ioc (nB : ℝ) (nB + K)) := by
    rw [Set.disjoint_left]; intro x hx hy
    have : (nA : ℝ) ≤ nB := by exact_mod_cast hAB
    linarith [hx.2, hy.1]
  have hsubI : Ioc (0 : ℝ) nA ∪ Ioc (nB : ℝ) (nB + K) ⊆ Ioi 0 := by
    intro x hx
    rcases hx with hx | hx
    · exact hx.1
    · have : (0 : ℝ) ≤ nB := Nat.cast_nonneg _
      exact lt_of_le_of_lt this hx.1
  have hi1 : IntegrableOn f (Ioc (0 : ℝ) nA) := hint.mono_set (fun x hx => hx.1)
  have hi2 : IntegrableOn f (Ioc (nB : ℝ) (nB + K)) := hint.mono_set (fun x hx => by
    have : (0 : ℝ) ≤ nB := Nat.cast_nonneg _
    exact lt_of_le_of_lt this hx.1)
  have hcomb : (∫ x in (0 : ℝ)..(nA : ℝ), f x) + ∫ x in (nB : ℝ)..(nB : ℝ) + K, f x ≤
      ∫ x in Ioi (0 : ℝ), f x := by
    rw [intervalIntegral.integral_of_le (Nat.cast_nonneg _),
      intervalIntegral.integral_of_le (by linarith [Nat.cast_nonneg (α := ℝ) K]),
      ← setIntegral_union hdisj hmeas hi1 hi2]
    exact setIntegral_mono_set hint
      (Filter.eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi)
        (fun x hx => hf0 x hx.le)) (Filter.Eventually.of_forall hsubI)
  calc _ ≤ _ := hsum
    _ ≤ (∫ x in (0 : ℝ)..(nA : ℝ), f x) + ((nB : ℝ) - nA + 1) * M +
          ∫ x in (nB : ℝ)..(nB : ℝ) + K, f x := add_le_add (add_le_add h1 h2) h3
    _ = ((∫ x in (0 : ℝ)..(nA : ℝ), f x) + ∫ x in (nB : ℝ)..(nB : ℝ) + K, f x) +
          ((nB : ℝ) - nA + 1) * M := by ring
    _ ≤ _ := add_le_add_left hcomb _

theorem sum_Icc_natAbs_le {F : ℕ → ℝ} (hF : ∀ i, 0 ≤ F i) (N : ℕ) :
    ∑ n ∈ Finset.Icc (-(N : ℤ)) N, F n.natAbs ≤ 2 * ∑ i ∈ Finset.range (N + 1), F i := by
  have hsub : Finset.Icc (-(N : ℤ)) N ⊆
      (Finset.range (N + 1)).image (fun i : ℕ => (i : ℤ)) ∪
        (Finset.range (N + 1)).image (fun i : ℕ => -(i : ℤ)) := by
    intro n hn
    simp only [Finset.mem_Icc] at hn
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range]
    rcases le_total 0 n with h | h
    · left; exact ⟨n.toNat, by omega, by omega⟩
    · right; exact ⟨(-n).toNat, by omega, by omega⟩
  have hnn : ∀ n : ℤ, 0 ≤ F n.natAbs := fun n => hF _
  calc ∑ n ∈ Finset.Icc (-(N : ℤ)) N, F n.natAbs
      ≤ ∑ n ∈ (Finset.range (N + 1)).image (fun i : ℕ => (i : ℤ)) ∪
          (Finset.range (N + 1)).image (fun i : ℕ => -(i : ℤ)), F n.natAbs :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hnn n)
    _ ≤ ∑ n ∈ (Finset.range (N + 1)).image (fun i : ℕ => (i : ℤ)), F n.natAbs +
          ∑ n ∈ (Finset.range (N + 1)).image (fun i : ℕ => -(i : ℤ)), F n.natAbs := by
        have := Finset.sum_union_inter (s₁ := (Finset.range (N + 1)).image (fun i : ℕ => (i : ℤ)))
          (s₂ := (Finset.range (N + 1)).image (fun i : ℕ => -(i : ℤ))) (f := fun n : ℤ => F n.natAbs)
        have h0 : 0 ≤ ∑ n ∈ (Finset.range (N + 1)).image (fun i : ℕ => (i : ℤ)) ∩
            (Finset.range (N + 1)).image (fun i : ℕ => -(i : ℤ)), F n.natAbs :=
          Finset.sum_nonneg fun n _ => hnn n
        linarith
    _ = 2 * ∑ i ∈ Finset.range (N + 1), F i := by
        rw [Finset.sum_image (fun a _ b _ h => by simpa using h),
          Finset.sum_image (fun a _ b _ h => by simpa using h)]
        simp only [Int.natAbs_natCast, Int.natAbs_neg]
        ring

theorem pow_half_sub_le {q : ℝ} (hq : 1 ≤ q) (j : ℕ) :
    ((j : ℝ) + 1 / 2) ^ q - (j : ℝ) ^ q ≤ q / 2 * ((j : ℝ) + 1) ^ (q - 1) := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  set y : ℝ := (j : ℝ) + 1 / 2 with hy
  have hy0 : 0 < y := by rw [hy]; linarith
  have hs : -1 ≤ -(1 / (2 * y)) := by
    have : 1 / (2 * y) ≤ 1 := by
      rw [div_le_one (by positivity)]; rw [hy]; linarith
    linarith
  have hb := one_add_mul_self_le_rpow_one_add hs hq
  have h1 : 1 + -(1 / (2 * y)) = (j : ℝ) / y := by
    rw [hy]; field_simp; ring
  rw [h1, Real.div_rpow hj hy0.le] at hb
  have hyq : 0 < y ^ q := Real.rpow_pos_of_pos hy0 q
  have h2 : y ^ q * (1 + q * -(1 / (2 * y))) ≤ (j : ℝ) ^ q := by
    calc y ^ q * (1 + q * -(1 / (2 * y))) ≤ y ^ q * ((j : ℝ) ^ q / y ^ q) :=
          mul_le_mul_of_nonneg_left hb hyq.le
      _ = (j : ℝ) ^ q := by field_simp
  have h3 : y ^ q * (q * (1 / (2 * y))) = q / 2 * y ^ (q - 1) := by
    have : y ^ q = y ^ (q - 1) * y := by
      rw [← Real.rpow_add_one hy0.ne']; congr 1; ring
    rw [this]; field_simp
  have h4 : y ^ (q - 1) ≤ ((j : ℝ) + 1) ^ (q - 1) :=
    Real.rpow_le_rpow hy0.le (by rw [hy]; linarith) (by linarith)
  nlinarith [h2, h3, h4]

theorem algebra_aux (L h0 I M D : ℝ) (hL : L ≠ 0) (hh : h0 ≠ 0) :
    (2 / L) * (h0⁻¹ * I + (D / h0 + 3) * M) = (2 / (L * h0)) * (I + D * M) + 6 * M / L := by
  field_simp
  ring

theorem final_aux (c I D CI Y M Q T pi pb K : ℝ) (hc : 0 ≤ c) (hM : 0 ≤ M) (hY : 1 ≤ Y)
    (hI : I ≤ CI * Y) (hD : D ≤ Q * Y) (hT : T ≤ 6 * M)
    (hK : K = c * (CI + Q * M + 6 * pi * pb * M)) (hcpb : c * (pi * pb) = 1) :
    c * (I + D * M) + T ≤ K * Y := by
  have h1 : c * I ≤ c * (CI * Y) := mul_le_mul_of_nonneg_left hI hc
  have h2 : c * (D * M) ≤ c * ((Q * Y) * M) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hD hM) hc
  have h3 : T ≤ 6 * M * Y := hT.trans (le_mul_of_one_le_right (by positivity) hY)
  have h4 : K * Y = c * (CI * Y) + c * ((Q * Y) * M) + 6 * M * Y := by
    rw [hK]; linear_combination (6 * M * Y) * hcpb
  rw [h4, mul_add]
  linarith

/-- The constant of the lattice bound. -/
noncomputable def covConstK (p b : ℝ) : ℝ :=
  (1 / (π * b)) * ((p / 2 * 2 ^ ((p - 1) / 2) *
    ((p / 2 + 1) ^ (p / 2 - 1) + (p / 2 + (p - 1) / 2 + 1) ^ (p / 2 - 1 + (p - 1) / 2))) +
    (p / 2 / 2) * 3 ^ ((p - 1) / 2) + 6 * π * b * 3 ^ ((p - 1) / 2))

theorem unit_sum_bound {p : ℝ} (hp : 2 < p) (j : ℕ) {h0 : ℝ} (hh0 : 0 < h0) (K : ℕ) :
    ∑ i ∈ Finset.range K, gHat p j ((h0 * (i : ℝ)) ^ (2 / p)) ≤
      h0⁻¹ * (∫ s in Ioi (0 : ℝ), gHat p j (s ^ (2 / p))) +
        ((((j : ℝ) + 1 / 2) ^ (p / 2) - (j : ℝ) ^ (p / 2)) / h0 + 3) * 3 ^ ((p - 1) / 2) := by
  set q : ℝ := p / 2 with hq
  set a : ℝ := (p - 1) / 2 with ha
  have hq1 : 1 < q := by rw [hq]; linarith
  have ha0 : 0 < a := by rw [ha]; linarith
  have hqρ : q * (2 / p) = 1 := by rw [hq]; field_simp
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  obtain ⟨hGint, hGval⟩ := G_integral hp j
  set Gs : ℝ → ℝ := fun s => gHat p j (s ^ (2 / p)) with hGs
  set f : ℝ → ℝ := fun x => Gs (h0 * x) with hf
  set A : ℝ := (j : ℝ) ^ q with hA
  set B : ℝ := ((j : ℝ) + 1 / 2) ^ q with hB
  have hAρ : A ^ (2 / p) = j := by
    rw [hA, ← Real.rpow_mul hj, hqρ, Real.rpow_one]
  have hBρ : B ^ (2 / p) = (j : ℝ) + 1 / 2 := by
    rw [hB, ← Real.rpow_mul (by linarith), hqρ, Real.rpow_one]
  have hA0 : 0 ≤ A := Real.rpow_nonneg hj _
  have hAB : A ≤ B := Real.rpow_le_rpow hj (by linarith) (by linarith)
  have hρ0 : 0 ≤ 2 / p := by positivity
  set nA : ℕ := ⌊A / h0⌋₊ with hnA
  set nB : ℕ := ⌈B / h0⌉₊ with hnB
  have hnAB : nA ≤ nB := (Nat.floor_mono (div_le_div_of_nonneg_right hAB hh0.le)).trans
    (Nat.floor_le_ceil _)
  have hnA1 : (nA : ℝ) * h0 ≤ A := by
    have := Nat.floor_le (div_nonneg hA0 hh0.le)
    rw [le_div_iff₀ hh0] at this; exact this
  have hnB1 : B ≤ (nB : ℝ) * h0 := by
    have := Nat.le_ceil (B / h0)
    rw [div_le_iff₀ hh0] at this; exact this
  -- monotone / antitone pieces of f
  have hmono : MonotoneOn f (Icc 0 (nA : ℝ)) := by
    intro x hx y hy hxy
    have h1 : h0 * x ≤ h0 * y := by gcongr
    have hyA : h0 * y ≤ A := by nlinarith [hy.2]
    have hxρ : (h0 * x) ^ (2 / p) ≤ (h0 * y) ^ (2 / p) :=
      Real.rpow_le_rpow (by nlinarith [hx.1]) h1 hρ0
    have hyρ : (h0 * y) ^ (2 / p) ≤ j := by
      rw [← hAρ]; exact Real.rpow_le_rpow (by nlinarith [hy.1]) hyA hρ0
    exact gHat_monotoneOn (by linarith) j
      ⟨Real.rpow_nonneg (by nlinarith [hx.1]) _, hxρ.trans hyρ⟩
      ⟨Real.rpow_nonneg (by nlinarith [hy.1]) _, hyρ⟩ hxρ
  have hB0 : 0 ≤ B := Real.rpow_nonneg (by linarith) _
  have hanti : AntitoneOn f (Ici (nB : ℝ)) := by
    intro x hx y hy hxy
    have hx1 : (nB : ℝ) ≤ x := hx
    have hx' : B ≤ h0 * x := by
      calc B ≤ (nB : ℝ) * h0 := hnB1
        _ = h0 * nB := mul_comm _ _
        _ ≤ h0 * x := by gcongr
    have hxρ : (j : ℝ) + 1 / 2 ≤ (h0 * x) ^ (2 / p) :=
      calc (j : ℝ) + 1 / 2 = B ^ (2 / p) := hBρ.symm
        _ ≤ (h0 * x) ^ (2 / p) := Real.rpow_le_rpow hB0 hx' hρ0
    have h1 : h0 * x ≤ h0 * y := by gcongr
    have hxρy : (h0 * x) ^ (2 / p) ≤ (h0 * y) ^ (2 / p) :=
      Real.rpow_le_rpow (by linarith) h1 hρ0
    exact gHat_antitoneOn (by linarith) j (mem_Ici.2 hxρ) (mem_Ici.2 (hxρ.trans hxρy)) hxρy
  have hx0 : ∀ x : ℝ, 0 ≤ x → 0 ≤ h0 * x := fun x hx => mul_nonneg hh0.le hx
  have hf0 : ∀ x : ℝ, 0 ≤ x → 0 ≤ f x := fun x hx =>
    gHat_nonneg (Real.rpow_nonneg (hx0 x hx) _) j
  have hfM : ∀ x : ℝ, 0 ≤ x → f x ≤ 3 ^ a := fun x hx =>
    gHat_le_sup (by linarith) (Real.rpow_nonneg (hx0 x hx) _) j
  have hfint : IntegrableOn f (Ioi 0) := by
    have := (integrableOn_Ioi_comp_mul_left_iff Gs 0 hh0).2 (by simpa using hGint)
    exact this
  have hLS := sum_range_le_integral_of_piecewise hnAB hf0 hmono hanti hfM hfint K
  have hfint_eq : ∫ x in Ioi (0 : ℝ), f x = h0⁻¹ * ∫ s in Ioi (0 : ℝ), Gs s := by
    have := integral_comp_mul_left_Ioi Gs 0 hh0
    simpa using this
  set M : ℝ := 3 ^ a with hM
  have hM0 : 0 ≤ M := Real.rpow_nonneg (by norm_num) _
  rw [hfint_eq] at hLS
  have hcnt : (nB : ℝ) - nA + 1 ≤ (B - A) / h0 + 3 := by
    have h1 : (nB : ℝ) < B / h0 + 1 := Nat.ceil_lt_add_one (div_nonneg hB0 hh0.le)
    have h2 : A / h0 < (nA : ℝ) + 1 := Nat.lt_floor_add_one (A / h0)
    have : (B - A) / h0 = B / h0 - A / h0 := sub_div B A h0
    linarith
  have : ((nB : ℝ) - nA + 1) * M ≤ ((B - A) / h0 + 3) * M :=
    mul_le_mul_of_nonneg_right hcnt hM0
  exact hLS.trans (add_le_add le_rfl this)

theorem lattice_G_bound {p b : ℝ} (hp : 2 < p) (hb : 0 < b) (j : ℕ) {L : ℝ} (hL : 1 ≤ L)
    (N : ℕ) :
    (1 / L) * ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
        gHat p j ((b * |2 * π * n / L|) ^ (2 / p)) ≤
      covConstK p b * ((j : ℝ) + 1) ^ (p / 2 - 1) := by
  have hq1 : 1 < p / 2 := by linarith
  have hL0 : 0 < L := by linarith
  have hπ : 0 < π := Real.pi_pos
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  obtain ⟨hGint, hGval⟩ := G_integral hp j
  set h0 : ℝ := 2 * π * b / L with hh0def
  have hh0 : 0 < h0 := by positivity
  have hLh : L * h0 = 2 * π * b := by rw [hh0def]; field_simp
  set I : ℝ := ∫ s in Ioi (0 : ℝ), gHat p j (s ^ (2 / p)) with hI
  set M : ℝ := 3 ^ ((p - 1) / 2) with hM
  have hM0 : 0 ≤ M := Real.rpow_nonneg (by norm_num) _
  have hLS := unit_sum_bound hp j hh0 (N + 1)
  set F : ℕ → ℝ := fun i => gHat p j ((h0 * (i : ℝ)) ^ (2 / p)) with hF
  have hF0 : ∀ i, 0 ≤ F i := fun i =>
    gHat_nonneg (Real.rpow_nonneg (mul_nonneg hh0.le (Nat.cast_nonneg i)) _) j
  have hterm : ∀ n : ℤ, gHat p j ((b * |2 * π * n / L|) ^ (2 / p)) = F n.natAbs := by
    intro n
    simp only [hF]
    congr 2
    have h1 : |((n : ℤ) : ℝ)| = (n.natAbs : ℝ) := by
      rw [← Int.cast_abs, Nat.cast_natAbs]
    have h2 : |2 * π * (n : ℝ) / L| = 2 * π * |(n : ℝ)| / L := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos hL0, abs_of_pos (by norm_num : (0:ℝ) < 2),
        abs_of_pos hπ]
    rw [h2, h1, hh0def]; ring
  have hsum1 : ∑ n ∈ Finset.Icc (-(N : ℤ)) N, gHat p j ((b * |2 * π * n / L|) ^ (2 / p)) =
      ∑ n ∈ Finset.Icc (-(N : ℤ)) N, F n.natAbs :=
    Finset.sum_congr rfl fun n _ => hterm n
  have hsym := sum_Icc_natAbs_le hF0 N
  have hBA := pow_half_sub_le hq1.le j
  set Y : ℝ := ((j : ℝ) + 1) ^ (p / 2 - 1) with hY
  have hY1 : 1 ≤ Y := Real.one_le_rpow (by linarith [hj]) (by linarith)
  have hIle : I ≤ ((p / 2) * 2 ^ ((p - 1) / 2) * ((p / 2 + 1) ^ (p / 2 - 1) +
      (p / 2 + (p - 1) / 2 + 1) ^ (p / 2 - 1 + (p - 1) / 2))) * Y := hGval
  have hc1 : 2 / (L * h0) = 1 / (π * b) := by rw [hLh]; field_simp
  have hmain : (1 / L) * ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
        gHat p j ((b * |2 * π * n / L|) ^ (2 / p)) ≤
      (2 / L) * (h0⁻¹ * I + ((((j : ℝ) + 1 / 2) ^ (p / 2) - (j : ℝ) ^ (p / 2)) / h0 + 3) * M) := by
    rw [hsum1]
    have h3 : (1 / L) * ∑ n ∈ Finset.Icc (-(N : ℤ)) N, F n.natAbs ≤
        (1 / L) * (2 * ∑ i ∈ Finset.range (N + 1), F i) :=
      mul_le_mul_of_nonneg_left hsym (by positivity)
    refine h3.trans ?_
    calc (1 / L) * (2 * ∑ i ∈ Finset.range (N + 1), F i)
        = (2 / L) * ∑ i ∈ Finset.range (N + 1), F i := by ring
      _ ≤ (2 / L) * (h0⁻¹ * I + ((((j : ℝ) + 1 / 2) ^ (p / 2) - (j : ℝ) ^ (p / 2)) / h0 + 3) * M) :=
        mul_le_mul_of_nonneg_left hLS (by positivity)
  refine hmain.trans ?_
  have hexp : (2 / L) * (h0⁻¹ * I + ((((j : ℝ) + 1 / 2) ^ (p / 2) - (j : ℝ) ^ (p / 2)) / h0 + 3) * M) =
      (1 / (π * b)) * (I + (((j : ℝ) + 1 / 2) ^ (p / 2) - (j : ℝ) ^ (p / 2)) * M) +
        6 * M / L := by
    rw [← hc1]
    exact algebra_aux L h0 I M _ hL0.ne' hh0.ne'
  rw [hexp]
  have h6 : 6 * M / L ≤ 6 * M := div_le_self (mul_nonneg (by norm_num) hM0) hL
  have hb' : 0 ≤ 1 / (π * b) := div_nonneg zero_le_one (mul_pos hπ hb).le
  have hcK : covConstK p b = (1 / (π * b)) * ((p / 2 * 2 ^ ((p - 1) / 2) *
      ((p / 2 + 1) ^ (p / 2 - 1) + (p / 2 + (p - 1) / 2 + 1) ^ (p / 2 - 1 + (p - 1) / 2))) +
      p / 2 / 2 * M + 6 * π * b * M) := rfl
  have hcpb : (1 / (π * b)) * (π * b) = 1 := by
    have : π * b ≠ 0 := (mul_pos hπ hb).ne'
    field_simp
  exact final_aux (1 / (π * b)) I _ _ Y M (p / 2 / 2) (6 * M / L) π b (covConstK p b) hb' hM0
    hY1 hIle hBA h6 hcK hcpb

open NlsGge.Signed

theorem term_le {p b η : ℝ} (hp : 2 < p) (hb : 0 < b) (hη : 0 < η) {sc : ℕ → ℝ}
    (hS : ∀ r : ℝ, η * factorialSymbol p b r ≤ evenSeries sc r) (j : ℕ) (r : ℝ) {cZ : ℝ}
    (hcZ : 0 < cZ)
    (hZ : ∀ t : ℝ, 0 ≤ t → cZ * (1 + t) ^ (-((p - 1) / 2)) ≤ poissonPowSum p t) :
    0 < evenSeries sc r ∧
      |r| ^ (2 * j) / evenSeries sc r ≤
        (((j.factorial : ℝ) ^ p * (b ^ (2 * j))⁻¹) / (η * cZ)) *
          gHat p j ((b * |r|) ^ (2 / p)) := by
  have hp0 : 0 < p := by linarith
  set t : ℝ := (b * |r|) ^ (2 / p) with ht
  have ht0 : 0 ≤ t := Real.rpow_nonneg (by positivity) _
  have hw := factorialWeight_mul_pow_eq hp0 hb r j
  have hF : factorialSymbol p b r = Real.exp (p * t) * poissonPowSum p t :=
    factorialSymbol_eq_exp_mul_tsum hp0 hb r
  have hZpos : 0 < poissonPowSum p t :=
    lt_of_lt_of_le (mul_pos hcZ (Real.rpow_pos_of_pos (by linarith) _)) (hZ t ht0)
  have hE : 0 < Real.exp (p * t) := Real.exp_pos _
  have hFpos : 0 < factorialSymbol p b r := by rw [hF]; positivity
  have hSpos : 0 < evenSeries sc r := lt_of_lt_of_le (mul_pos hη hFpos) (hS r)
  refine ⟨hSpos, ?_⟩
  have hfac : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have hfacp : 0 < (j.factorial : ℝ) ^ p := Real.rpow_pos_of_pos hfac _
  have hbj : 0 < b ^ (2 * j) := by positivity
  have hωpos : 0 < factorialWeight p b j := by unfold factorialWeight; positivity
  have hr : |r| ^ (2 * j) = r ^ (2 * j) := by rw [pow_mul, pow_mul, sq_abs]
  have hr2 : |r| ^ (2 * j) = (factorialWeight p b j)⁻¹ *
      (Real.exp (p * t) * poissonTerm t j ^ p) := by
    rw [← hw, ← mul_assoc, inv_mul_cancel₀ hωpos.ne', one_mul, hr]
  have hωinv : (factorialWeight p b j)⁻¹ = (j.factorial : ℝ) ^ p * (b ^ (2 * j))⁻¹ := by
    unfold factorialWeight; rw [inv_div, div_eq_mul_inv]
  have hPnn : 0 ≤ poissonTerm t j ^ p := Real.rpow_nonneg (poissonTerm_nonneg t ht0 j) _
  -- step 1: S ≥ η F
  have h1 : |r| ^ (2 * j) / evenSeries sc r ≤ |r| ^ (2 * j) / (η * factorialSymbol p b r) :=
    div_le_div_of_nonneg_left (by positivity) (mul_pos hη hFpos) (hS r)
  have h2 : |r| ^ (2 * j) / (η * factorialSymbol p b r) =
      ((j.factorial : ℝ) ^ p * (b ^ (2 * j))⁻¹ / η) *
        (poissonTerm t j ^ p / poissonPowSum p t) := by
    rw [hr2, hωinv, hF]
    field_simp
  have h3 : poissonTerm t j ^ p / poissonPowSum p t ≤ gHat p j t / cZ := by
    have h4 : (1 + t) ^ ((p - 1) / 2) * (cZ * (1 + t) ^ (-((p - 1) / 2))) = cZ := by
      rw [mul_comm cZ, ← mul_assoc, ← Real.rpow_add (by linarith), add_neg_cancel, Real.rpow_zero,
        one_mul]
    have h5 : poissonTerm t j ^ p / poissonPowSum p t ≤
        poissonTerm t j ^ p / (cZ * (1 + t) ^ (-((p - 1) / 2))) :=
      div_le_div_of_nonneg_left hPnn (mul_pos hcZ (Real.rpow_pos_of_pos (by linarith) _)) (hZ t ht0)
    refine h5.trans (le_of_eq ?_)
    unfold gHat
    have hpos : 0 < cZ * (1 + t) ^ (-((p - 1) / 2)) :=
      mul_pos hcZ (Real.rpow_pos_of_pos (by linarith) _)
    rw [div_eq_div_iff hpos.ne' hcZ.ne']
    calc poissonTerm t j ^ p * cZ = poissonTerm t j ^ p * ((1 + t) ^ ((p - 1) / 2) *
          (cZ * (1 + t) ^ (-((p - 1) / 2)))) := by rw [h4]
      _ = _ := by ring
  calc |r| ^ (2 * j) / evenSeries sc r ≤ _ := h1
    _ = _ := h2
    _ ≤ ((j.factorial : ℝ) ^ p * (b ^ (2 * j))⁻¹ / η) * (gHat p j t / cZ) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by field_simp

theorem covConstK_pos {p b : ℝ} (hp : 2 < p) (hb : 0 < b) : 0 < covConstK p b := by
  have hp0 : 0 < p := by linarith
  unfold covConstK
  have hπ : 0 < π := Real.pi_pos
  have h1 : 0 < p / 2 + (p - 1) / 2 + 1 := by linarith
  have h2 : 0 < p / 2 + 1 := by linarith
  refine mul_pos (by positivity) (add_pos (add_pos ?_ ?_) ?_)
  · exact mul_pos (mul_pos (by positivity) (by positivity))
      (add_pos (Real.rpow_pos_of_pos h2 _) (Real.rpow_pos_of_pos h1 _))
  · positivity
  · positivity

theorem covariance_moments_same_radius
    (p b η : ℝ) (hp : 2 < p) (hb : 0 < b) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (sc : ℕ → ℝ) (B_S : ℝ), (∀ j : ℕ, |sc j| ≤ B_S * factorialWeight p b j) →
        (∀ r : ℝ, η * factorialSymbol p b r ≤ evenSeries sc r) →
        ∀ (j : ℕ) (L : ℝ), 1 ≤ L →
          (∀ N : ℕ,
            (1 / L) * ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
                |2 * Real.pi * n / L| ^ (2 * j) / evenSeries sc (2 * Real.pi * n / L)
              ≤ C * (b ^ (2 * j))⁻¹ * ((j.factorial : ℝ) ^ p) * (((j : ℝ) + 1) ^ (p / 2 - 1))) ∧
          (Summable (fun n : ℤ =>
              |2 * Real.pi * n / L| ^ (2 * j) / evenSeries sc (2 * Real.pi * n / L)) ∧
            (1 / L) * ∑' n : ℤ,
                |2 * Real.pi * n / L| ^ (2 * j) / evenSeries sc (2 * Real.pi * n / L)
              ≤ C * (b ^ (2 * j))⁻¹ * ((j.factorial : ℝ) ^ p) * (((j : ℝ) + 1) ^ (p / 2 - 1))) := by
  obtain ⟨cZ, CZ, hcZ, hCZ, hZ⟩ := poissonPowSum_two_sided (p := p) (by linarith)
  have hZ' : ∀ t : ℝ, 0 ≤ t → cZ * (1 + t) ^ (-((p - 1) / 2)) ≤ poissonPowSum p t :=
    fun t ht => (hZ t ht).1
  have hCK := covConstK_pos hp hb
  refine ⟨covConstK p b / (η * cZ), by positivity, ?_⟩
  intro sc B_S _ hS j L hL
  have hL0 : 0 < L := by linarith
  set K0 : ℝ := (j.factorial : ℝ) ^ p * (b ^ (2 * j))⁻¹ / (η * cZ) with hK0
  have hK0nn : 0 ≤ K0 := by
    have : 0 < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
    positivity
  set T : ℝ := covConstK p b / (η * cZ) * (b ^ (2 * j))⁻¹ * ((j.factorial : ℝ) ^ p) *
    (((j : ℝ) + 1) ^ (p / 2 - 1)) with hT
  have hterm : ∀ n : ℤ, |2 * Real.pi * n / L| ^ (2 * j) / evenSeries sc (2 * Real.pi * n / L) ≤
      K0 * gHat p j ((b * |2 * Real.pi * n / L|) ^ (2 / p)) := by
    intro n
    have := (term_le hp hb hη hS j (2 * Real.pi * n / L) hcZ hZ').2
    simpa [hK0] using this
  have hnn : ∀ n : ℤ, 0 ≤ |2 * Real.pi * n / L| ^ (2 * j) / evenSeries sc (2 * Real.pi * n / L) :=
    fun n => (div_nonneg (by positivity) (term_le hp hb hη hS j (2 * Real.pi * n / L) hcZ hZ').1.le)
  have hfin : ∀ N : ℕ, (1 / L) * ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
      |2 * Real.pi * n / L| ^ (2 * j) / evenSeries sc (2 * Real.pi * n / L) ≤ T := by
    intro N
    have h1 : ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
        |2 * Real.pi * n / L| ^ (2 * j) / evenSeries sc (2 * Real.pi * n / L) ≤
        ∑ n ∈ Finset.Icc (-(N : ℤ)) N, K0 * gHat p j ((b * |2 * Real.pi * n / L|) ^ (2 / p)) :=
      Finset.sum_le_sum fun n _ => hterm n
    rw [← Finset.mul_sum] at h1
    have h2 := lattice_G_bound hp hb j hL N
    calc (1 / L) * ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
          |2 * Real.pi * n / L| ^ (2 * j) / evenSeries sc (2 * Real.pi * n / L)
        ≤ (1 / L) * (K0 * ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
            gHat p j ((b * |2 * Real.pi * n / L|) ^ (2 / p))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = K0 * ((1 / L) * ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
            gHat p j ((b * |2 * Real.pi * n / L|) ^ (2 / p))) := by ring
      _ ≤ K0 * (covConstK p b * ((j : ℝ) + 1) ^ (p / 2 - 1)) :=
          mul_le_mul_of_nonneg_left h2 hK0nn
      _ = T := by rw [hK0, hT]; ring
  have hsumle : ∀ u : Finset ℤ, ∑ n ∈ u,
      |2 * Real.pi * n / L| ^ (2 * j) / evenSeries sc (2 * Real.pi * n / L) ≤ L * T := by
    intro u
    set N : ℕ := u.sup Int.natAbs with hN
    have hsub : u ⊆ Finset.Icc (-(N : ℤ)) N := by
      intro n hn
      have : n.natAbs ≤ N := Finset.le_sup (f := Int.natAbs) hn
      simp only [Finset.mem_Icc]; omega
    calc ∑ n ∈ u, |2 * Real.pi * n / L| ^ (2 * j) / evenSeries sc (2 * Real.pi * n / L)
        ≤ ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
            |2 * Real.pi * n / L| ^ (2 * j) / evenSeries sc (2 * Real.pi * n / L) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hnn n)
      _ = L * ((1 / L) * ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
            |2 * Real.pi * n / L| ^ (2 * j) / evenSeries sc (2 * Real.pi * n / L)) := by
          field_simp
      _ ≤ L * T := mul_le_mul_of_nonneg_left (hfin N) hL0.le
  have hsum : Summable (fun n : ℤ =>
      |2 * Real.pi * n / L| ^ (2 * j) / evenSeries sc (2 * Real.pi * n / L)) :=
    summable_of_sum_le hnn hsumle
  refine ⟨fun N => ?_, hsum, ?_⟩
  · simpa [hT] using hfin N
  · have := Real.tsum_le_of_sum_le (fun n => hnn n) hsumle
    have h2 : (1 / L) * ∑' n : ℤ, |2 * Real.pi * n / L| ^ (2 * j) /
        evenSeries sc (2 * Real.pi * n / L) ≤ (1 / L) * (L * T) :=
      mul_le_mul_of_nonneg_left this (by positivity)
    have h3 : (1 / L) * (L * T) = T := by field_simp
    rw [h3] at h2
    simpa [hT] using h2

end NlsGge.InfiniteVolume.Moments
