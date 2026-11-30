import NlsGge.Signed.SymbolDefinitions
import NlsGge.Weights.PoissonBounds

/-!
# IN-SYMBOL-ESTIMATES: factorial symbol estimates (real `p > 2`)

Target `NlsGge.Signed.factorial_symbol_estimates` (`thm:IN-SYMBOL-ESTIMATES`), proved at the end
of this file.  Route: Poisson-probability rewriting `ω_j r^{2j} = e^{pt} P_t(j)^p` (the report's route)
for parts (1),(2),(4); part (3) uses the termwise iterated derivative formula and a single binomial-term
bound instead of the complex Cauchy estimate (same bound `B k! h^{-k} F(r+h)`, see


Reuse: `NlsGge.Weights.poissonTerm`, `poisson_uniform_upper`, `poisson_uniform_central_lower`,
`poisson_central_window_count`, `expSeries_hasSum` (project, `NlsGge/Weights/Poisson*.lean`).
-/
set_option autoImplicit false

noncomputable section

namespace NlsGge.Signed

open NlsGge.Weights Filter Topology Asymptotics
open scoped ContDiff

/-- The Poisson rewriting: with `t = (b|r|)^{2/p}`,
`ω_j r^{2j} = e^{p t} P_t(j)^p`, where `P_t(j) = e^{-t} t^j / j!`. -/
lemma factorialWeight_mul_pow_eq {p b : ℝ} (hp : 0 < p) (hb : 0 < b) (r : ℝ) (j : ℕ) :
    factorialWeight p b j * r ^ (2 * j) =
      Real.exp (p * (b * |r|) ^ (2 / p)) * poissonTerm ((b * |r|) ^ (2 / p)) j ^ p := by
  set x := b * |r| with hx
  have hx0 : 0 ≤ x := by positivity
  set t := x ^ (2 / p) with ht
  have ht0 : 0 ≤ t := Real.rpow_nonneg hx0 _
  have htp : t ^ p = x ^ 2 := by
    rw [ht, ← Real.rpow_mul hx0, div_mul_cancel₀ _ hp.ne']
    exact_mod_cast Real.rpow_two x
  have hpow : (t ^ j) ^ p = x ^ (2 * j) := by
    rw [← Real.rpow_natCast t j, ← Real.rpow_mul ht0, mul_comm, Real.rpow_mul ht0,
      Real.rpow_natCast, htp, ← pow_mul, mul_comm]
  have hfac : (0 : ℝ) ≤ (j.factorial : ℝ) := Nat.cast_nonneg _
  have hxr : b ^ (2 * j) * r ^ (2 * j) = x ^ (2 * j) := by
    rw [hx, mul_pow, pow_mul |r|, sq_abs, ← pow_mul]
  unfold poissonTerm factorialWeight
  rw [Real.div_rpow (mul_nonneg (Real.exp_pos _).le (pow_nonneg ht0 j)) hfac,
    Real.mul_rpow (Real.exp_pos _).le (pow_nonneg ht0 j), hpow, ← Real.exp_mul, ← hxr]
  have he : Real.exp (p * t) * Real.exp (-t * p) = 1 := by
    rw [← Real.exp_add]; ring_nf; simp
  calc b ^ (2 * j) / (j.factorial : ℝ) ^ p * r ^ (2 * j)
      = (Real.exp (p * t) * Real.exp (-t * p)) *
          (b ^ (2 * j) * r ^ (2 * j) / (j.factorial : ℝ) ^ p) := by
        rw [he]; ring
    _ = _ := by ring

/-- `F_{p,b}(r) = e^{p t} Z_t`, `Z_t = ∑_j P_t(j)^p`, `t = (b|r|)^{2/p}`.  No summability
needed (`tsum_mul_left` holds in a field). -/
lemma factorialSymbol_eq_exp_mul_tsum {p b : ℝ} (hp : 0 < p) (hb : 0 < b) (r : ℝ) :
    factorialSymbol p b r =
      Real.exp (p * (b * |r|) ^ (2 / p)) *
        ∑' j : ℕ, poissonTerm ((b * |r|) ^ (2 / p)) j ^ p := by
  unfold factorialSymbol evenSeries
  rw [← tsum_mul_left]
  exact tsum_congr fun j => factorialWeight_mul_pow_eq hp hb r j


/-! ### Termwise derivatives of even power series (part 3, smoothness and derivative formula) -/


/-- termwise `k`-th derivative series of `∑ a_j x^{2j}`. -/
def evenSeriesDeriv (a : ℕ → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  ∑' j : ℕ, a j * (((2 * j).descFactorial k : ℕ) : ℝ) * x ^ (2 * j - k)

lemma descFactorial_mul_pow_le (n k : ℕ) {r h : ℝ} (hr : 0 ≤ r) (hh : 0 ≤ h) :
    ((n.descFactorial k : ℕ) : ℝ) * r ^ (n - k) * h ^ k ≤ (k.factorial : ℝ) * (r + h) ^ n := by
  rcases Nat.lt_or_ge n k with hlt | hge
  · rw [Nat.descFactorial_of_lt hlt]
    simp only [Nat.cast_zero, zero_mul]
    positivity
  · have hc : ((n.descFactorial k : ℕ) : ℝ) = (k.factorial : ℝ) * (n.choose k : ℝ) := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]; push_cast; ring
    have hsum : h ^ k * r ^ (n - k) * (n.choose k : ℝ) ≤ (r + h) ^ n := by
      rw [add_comm r h, add_pow]
      exact Finset.single_le_sum (f := fun m => h ^ m * r ^ (n - m) * (n.choose m : ℝ))
        (fun m _ => by positivity) (Finset.mem_range.2 (Nat.lt_succ_of_le hge))
    rw [hc]
    calc (k.factorial : ℝ) * (n.choose k : ℝ) * r ^ (n - k) * h ^ k
        = (k.factorial : ℝ) * (h ^ k * r ^ (n - k) * (n.choose k : ℝ)) := by ring
      _ ≤ (k.factorial : ℝ) * (r + h) ^ n :=
        mul_le_mul_of_nonneg_left hsum (by positivity)

lemma term_abs_le (a : ℕ → ℝ) (k j : ℕ) (y : ℝ) :
    |a j * (((2 * j).descFactorial k : ℕ) : ℝ) * y ^ (2 * j - k)| ≤
      (k.factorial : ℝ) * (|a j| * (|y| + 1) ^ (2 * j)) := by
  have h := descFactorial_mul_pow_le (2 * j) k (r := |y|) (h := 1) (abs_nonneg y) zero_le_one
  rw [one_pow, mul_one] at h
  rw [abs_mul, abs_mul, abs_pow, Nat.abs_cast]
  calc |a j| * ((2 * j).descFactorial k : ℝ) * |y| ^ (2 * j - k)
      = |a j| * (((2 * j).descFactorial k : ℝ) * |y| ^ (2 * j - k)) := by ring
    _ ≤ |a j| * ((k.factorial : ℝ) * (|y| + 1) ^ (2 * j)) :=
        mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = _ := by ring

lemma summable_term (a : ℕ → ℝ) (hsum : ∀ ρ : ℝ, Summable (fun j => |a j| * |ρ| ^ (2 * j)))
    (k : ℕ) (y : ℝ) :
    Summable (fun j : ℕ => a j * (((2 * j).descFactorial k : ℕ) : ℝ) * y ^ (2 * j - k)) := by
  have hS : Summable (fun j : ℕ => (k.factorial : ℝ) * (|a j| * (|y| + 1) ^ (2 * j))) := by
    have := (hsum (|y| + 1)).mul_left (k.factorial : ℝ)
    simpa only [abs_of_nonneg (by positivity : (0:ℝ) ≤ |y| + 1)] using this
  exact Summable.of_norm_bounded hS fun j => by
    rw [Real.norm_eq_abs]; exact term_abs_le a k j y

lemma hasDerivAt_evenSeriesDeriv (a : ℕ → ℝ)
    (hsum : ∀ ρ : ℝ, Summable (fun j => |a j| * |ρ| ^ (2 * j))) (k : ℕ) (x : ℝ) :
    HasDerivAt (evenSeriesDeriv a k) (evenSeriesDeriv a (k + 1) x) x := by
  set R : ℝ := |x| + 1 with hR
  have hRpos : 0 < R := by positivity
  have hg : ∀ (j : ℕ) (y : ℝ), y ∈ Set.Ioo (-R) R →
      HasDerivAt (fun z : ℝ => a j * (((2 * j).descFactorial k : ℕ) : ℝ) * z ^ (2 * j - k))
        (a j * (((2 * j).descFactorial (k + 1) : ℕ) : ℝ) * y ^ (2 * j - (k + 1))) y := by
    intro j y _
    have h1 := (hasDerivAt_pow (2 * j - k) y).const_mul
      (a j * (((2 * j).descFactorial k : ℕ) : ℝ))
    refine h1.congr_deriv ?_
    rw [Nat.descFactorial_succ, Nat.sub_sub]
    push_cast
    ring
  have hbound : ∀ (j : ℕ) (y : ℝ), y ∈ Set.Ioo (-R) R →
      ‖a j * (((2 * j).descFactorial (k + 1) : ℕ) : ℝ) * y ^ (2 * j - (k + 1))‖ ≤
        ((k + 1).factorial : ℝ) * (|a j| * (R + 1) ^ (2 * j)) := by
    intro j y hy
    rw [Real.norm_eq_abs]
    refine (term_abs_le a (k + 1) j y).trans ?_
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (by positivity)
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have : |y| ≤ R := abs_le.2 ⟨hy.1.le, hy.2.le⟩
    linarith
  have hu : Summable (fun j : ℕ => ((k + 1).factorial : ℝ) * (|a j| * (R + 1) ^ (2 * j))) := by
    have := (hsum (R + 1)).mul_left ((k + 1).factorial : ℝ)
    simpa only [abs_of_nonneg (by positivity : (0:ℝ) ≤ R + 1)] using this
  have hx : x ∈ Set.Ioo (-R) R := ⟨by rw [hR]; linarith [neg_abs_le x], by rw [hR]; linarith [le_abs_self x]⟩
  have h0 : (0 : ℝ) ∈ Set.Ioo (-R) R := ⟨by linarith, hRpos⟩
  exact hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hg hbound h0
    (summable_term a hsum k 0) hx

lemma evenSeriesDeriv_zero (a : ℕ → ℝ) : evenSeriesDeriv a 0 = evenSeries a := by
  funext x
  simp [evenSeriesDeriv, evenSeries]

lemma iteratedDeriv_evenSeries (a : ℕ → ℝ)
    (hsum : ∀ ρ : ℝ, Summable (fun j => |a j| * |ρ| ^ (2 * j))) (k : ℕ) :
    iteratedDeriv k (evenSeries a) = evenSeriesDeriv a k := by
  induction k with
  | zero => rw [iteratedDeriv_zero, evenSeriesDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    exact (hasDerivAt_evenSeriesDeriv a hsum k x).deriv

lemma contDiff_evenSeries (a : ℕ → ℝ)
    (hsum : ∀ ρ : ℝ, Summable (fun j => |a j| * |ρ| ^ (2 * j))) :
    ContDiff ℝ ∞ (evenSeries a) := by
  refine contDiff_of_differentiable_iteratedDeriv (n := ⊤) fun m _ => ?_
  rw [iteratedDeriv_evenSeries a hsum m]
  exact fun x => (hasDerivAt_evenSeriesDeriv a hsum m x).differentiableAt


/-! ### Two-sided bound for the p-th power Poisson sum -/


/-- `Z_t = ∑_j P_t(j)^p`. -/
def poissonPowSum (p t : ℝ) : ℝ := ∑' j : ℕ, poissonTerm t j ^ p

lemma poissonTerm_pos' {t : ℝ} (ht : 0 < t) (j : ℕ) : 0 < poissonTerm t j := by
  unfold poissonTerm; positivity

lemma poissonTerm_rpow_le {p t : ℝ} (hp : 1 ≤ p) (ht : 0 ≤ t) (j : ℕ) :
    poissonTerm t j ^ p ≤ poissonTerm t j := by
  have h0 := poissonTerm_nonneg t ht j
  have h1 := poissonTerm_le_one t ht j
  calc poissonTerm t j ^ p = poissonTerm t j ^ (p - 1) * poissonTerm t j ^ (1 : ℝ) := by
        rcases h0.eq_or_lt with h | h
        · rw [← h]; simp [Real.zero_rpow, show p ≠ 0 by linarith]
        · rw [← Real.rpow_add h]; congr 1; ring
    _ ≤ 1 * poissonTerm t j := by
        rw [Real.rpow_one]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_one h0 h1 (by linarith)) h0
    _ = _ := one_mul _

lemma poissonPow_summable {p t : ℝ} (hp : 1 ≤ p) (ht : 0 ≤ t) :
    Summable (fun j : ℕ => poissonTerm t j ^ p) :=
  (poissonTerm_hasSum t ht).summable.of_nonneg_of_le
    (fun j => Real.rpow_nonneg (poissonTerm_nonneg t ht j) p) (poissonTerm_rpow_le hp ht)

lemma poissonPowSum_le_one {p t : ℝ} (hp : 1 ≤ p) (ht : 0 ≤ t) : poissonPowSum p t ≤ 1 := by
  have := (poissonPow_summable hp ht).tsum_le_tsum (poissonTerm_rpow_le hp ht)
    (poissonTerm_hasSum t ht).summable
  rwa [(poissonTerm_hasSum t ht).tsum_eq] at this

lemma poissonPowSum_ge_exp {p t : ℝ} (hp : 1 ≤ p) (ht : 0 ≤ t) :
    Real.exp (-(p * t)) ≤ poissonPowSum p t := by
  have h0 : poissonTerm t 0 ^ p = Real.exp (-(p * t)) := by
    simp only [poissonTerm, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
    rw [← Real.exp_mul]; congr 1; ring
  calc Real.exp (-(p * t)) = poissonTerm t 0 ^ p := h0.symm
    _ ≤ poissonPowSum p t := (poissonPow_summable hp ht).le_tsum 0
        (fun j _ => Real.rpow_nonneg (poissonTerm_nonneg t ht j) p)

lemma poissonPowSum_upper {p : ℝ} (hp : 1 ≤ p) : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t →
    poissonPowSum p t ≤ C * t ^ (-((p - 1) / 2)) := by
  obtain ⟨C0, hC0, hsup⟩ := poisson_uniform_upper
  refine ⟨C0 ^ (p - 1), Real.rpow_pos_of_pos hC0 _, fun t ht => ?_⟩
  have ht0 : 0 < t := by linarith
  have hK : ∀ j : ℕ, poissonTerm t j ^ p ≤ (C0 ^ (p - 1) * t ^ (-((p - 1) / 2))) * poissonTerm t j := by
    intro j
    have hP := poissonTerm_pos' ht0 j
    have h1 : poissonTerm t j ^ (p - 1) ≤ (C0 * t ^ (-1 / 2 : ℝ)) ^ (p - 1) :=
      Real.rpow_le_rpow hP.le (hsup t ht j) (by linarith)
    have h2 : (C0 * t ^ (-1 / 2 : ℝ)) ^ (p - 1) = C0 ^ (p - 1) * t ^ (-((p - 1) / 2)) := by
      rw [Real.mul_rpow hC0.le (Real.rpow_nonneg ht0.le _), ← Real.rpow_mul ht0.le]
      congr 2; ring
    calc poissonTerm t j ^ p = poissonTerm t j ^ (p - 1) * poissonTerm t j := by
          have : poissonTerm t j ^ p = poissonTerm t j ^ ((p - 1) + 1) := by congr 1; ring
          rw [this, Real.rpow_add hP, Real.rpow_one]
      _ ≤ (C0 ^ (p - 1) * t ^ (-((p - 1) / 2))) * poissonTerm t j :=
          mul_le_mul_of_nonneg_right (h2 ▸ h1) hP.le
  have hs := (poissonTerm_hasSum t ht0.le).summable.mul_left (C0 ^ (p - 1) * t ^ (-((p - 1) / 2)))
  have := (poissonPow_summable hp ht0.le).tsum_le_tsum hK hs
  rw [tsum_mul_left, (poissonTerm_hasSum t ht0.le).tsum_eq, mul_one] at this
  exact this

lemma poissonPowSum_lower {p : ℝ} (hp : 1 ≤ p) : ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 4 ≤ t →
    c * t ^ (-((p - 1) / 2)) ≤ poissonPowSum p t := by
  obtain ⟨δ, hδ, hlow⟩ := poisson_uniform_central_lower
  refine ⟨δ ^ p, Real.rpow_pos_of_pos hδ _, fun t ht => ?_⟩
  have ht0 : 0 < t := by linarith
  set W := Finset.Icc (Nat.ceil (t - Real.sqrt t)) (Nat.floor (t + Real.sqrt t)) with hW
  have hmem : ∀ j ∈ W, (δ * t ^ (-1 / 2 : ℝ)) ^ p ≤ poissonTerm t j ^ p := by
    intro j hj
    rw [hW, Finset.mem_Icc] at hj
    have h1 : (t - Real.sqrt t) ≤ (j : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hj.1)
    have h2 : (j : ℝ) ≤ t + Real.sqrt t := by
      have : (j : ℝ) ≤ (Nat.floor (t + Real.sqrt t) : ℝ) := by exact_mod_cast hj.2
      exact this.trans (Nat.floor_le (by positivity))
    have habs : |(j : ℝ) - t| ≤ Real.sqrt t := abs_le.2 ⟨by linarith, by linarith⟩
    exact Real.rpow_le_rpow (by positivity) (hlow t ht j habs) (by linarith)
  have hcount := poisson_central_window_count t ht
  have hsum : ∑ j ∈ W, poissonTerm t j ^ p ≤ poissonPowSum p t :=
    (poissonPow_summable hp ht0.le).sum_le_tsum W
      (fun j _ => Real.rpow_nonneg (poissonTerm_nonneg t ht0.le j) p)
  have hbelow : (W.card : ℝ) * (δ * t ^ (-1 / 2 : ℝ)) ^ p ≤ ∑ j ∈ W, poissonTerm t j ^ p := by
    calc (W.card : ℝ) * (δ * t ^ (-1 / 2 : ℝ)) ^ p = ∑ _j ∈ W, (δ * t ^ (-1 / 2 : ℝ)) ^ p := by
          simp
      _ ≤ _ := Finset.sum_le_sum hmem
  have hq : 0 ≤ (δ * t ^ (-1 / 2 : ℝ)) ^ p := Real.rpow_nonneg (by positivity) _
  have hval : Real.sqrt t * (δ * t ^ (-1 / 2 : ℝ)) ^ p = δ ^ p * t ^ (-((p - 1) / 2)) := by
    rw [Real.mul_rpow hδ.le (Real.rpow_nonneg ht0.le _), ← Real.rpow_mul ht0.le,
      Real.sqrt_eq_rpow]
    have h : t ^ (1 / 2 : ℝ) * t ^ (-1 / 2 * p) = t ^ (-((p - 1) / 2)) := by
      rw [← Real.rpow_add ht0]; congr 1; ring
    rw [← h]; ring
  calc δ ^ p * t ^ (-((p - 1) / 2)) = Real.sqrt t * (δ * t ^ (-1 / 2 : ℝ)) ^ p := hval.symm
    _ ≤ (W.card : ℝ) * (δ * t ^ (-1 / 2 : ℝ)) ^ p := mul_le_mul_of_nonneg_right hcount hq
    _ ≤ _ := hbelow.trans hsum

/-- two-sided bound for `Z_t` for all `t ≥ 0`. -/
lemma poissonPowSum_two_sided {p : ℝ} (hp : 1 ≤ p) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
    c * (1 + t) ^ (-((p - 1) / 2)) ≤ poissonPowSum p t ∧
    poissonPowSum p t ≤ C * (1 + t) ^ (-((p - 1) / 2)) := by
  obtain ⟨Cu, hCu, hup⟩ := poissonPowSum_upper hp
  obtain ⟨cl, hcl, hlo⟩ := poissonPowSum_lower hp
  have hs : 0 ≤ (p - 1) / 2 := by linarith
  refine ⟨min cl (Real.exp (-(p * 4))),
    max (Cu * 2 ^ ((p - 1) / 2)) (2 ^ ((p - 1) / 2)), lt_min hcl (Real.exp_pos _),
    lt_max_of_lt_right (by positivity), fun t ht => ⟨?_, ?_⟩⟩
  · -- lower
    have hpos : 0 < (1 + t) ^ (-((p - 1) / 2)) := by positivity
    have hle1 : (1 + t) ^ (-((p - 1) / 2)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    rcases le_or_gt 4 t with h4 | h4
    · have ht0 : 0 < t := by linarith
      have : (1 + t) ^ (-((p - 1) / 2)) ≤ t ^ (-((p - 1) / 2)) :=
        Real.rpow_le_rpow_of_nonpos ht0 (by linarith) (by linarith)
      calc min cl (Real.exp (-(p * 4))) * (1 + t) ^ (-((p - 1) / 2))
          ≤ cl * t ^ (-((p - 1) / 2)) :=
            mul_le_mul (min_le_left _ _) this hpos.le hcl.le
        _ ≤ _ := hlo t h4
    · have hex : Real.exp (-(p * 4)) ≤ Real.exp (-(p * t)) :=
        Real.exp_le_exp.2 (by nlinarith)
      calc min cl (Real.exp (-(p * 4))) * (1 + t) ^ (-((p - 1) / 2))
          ≤ Real.exp (-(p * 4)) * 1 :=
            mul_le_mul (min_le_right _ _) hle1 hpos.le (Real.exp_pos _).le
        _ ≤ Real.exp (-(p * t)) := by rw [mul_one]; exact hex
        _ ≤ _ := poissonPowSum_ge_exp hp ht
  · -- upper
    have h2 : ∀ x : ℝ, 0 < x → (1 + t) ^ (-((p - 1) / 2)) ≥ 0 := fun _ _ => by positivity
    rcases le_or_gt 1 t with h1 | h1
    · have ht0 : 0 < t := by linarith
      have hcmp : t ^ (-((p - 1) / 2)) ≤ 2 ^ ((p - 1) / 2) * (1 + t) ^ (-((p - 1) / 2)) := by
        have : (1 + t) ≤ 2 * t := by linarith
        have h3 : (2 * t) ^ (-((p - 1) / 2)) ≤ (1 + t) ^ (-((p - 1) / 2)) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) this (by linarith)
        rw [Real.mul_rpow (by norm_num) ht0.le] at h3
        have h4 : (2 : ℝ) ^ (-((p - 1) / 2)) * 2 ^ ((p - 1) / 2) = 1 := by
          rw [← Real.rpow_add (by norm_num)]; simp
        calc t ^ (-((p - 1) / 2)) = (2 ^ (-((p - 1) / 2)) * 2 ^ ((p - 1) / 2)) * t ^ (-((p - 1) / 2)) := by
              rw [h4, one_mul]
          _ = 2 ^ ((p - 1) / 2) * (2 ^ (-((p - 1) / 2)) * t ^ (-((p - 1) / 2))) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
      calc poissonPowSum p t ≤ Cu * t ^ (-((p - 1) / 2)) := hup t h1
        _ ≤ Cu * (2 ^ ((p - 1) / 2) * (1 + t) ^ (-((p - 1) / 2))) :=
            mul_le_mul_of_nonneg_left hcmp hCu.le
        _ = (Cu * 2 ^ ((p - 1) / 2)) * (1 + t) ^ (-((p - 1) / 2)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · have hcmp : (1 : ℝ) ≤ 2 ^ ((p - 1) / 2) * (1 + t) ^ (-((p - 1) / 2)) := by
        have : (1 + t) ≤ 2 := by linarith
        have h3 : (2 : ℝ) ^ (-((p - 1) / 2)) ≤ (1 + t) ^ (-((p - 1) / 2)) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) this (by linarith)
        have h4 : (2 : ℝ) ^ ((p - 1) / 2) * 2 ^ (-((p - 1) / 2)) = 1 := by
          rw [← Real.rpow_add (by norm_num)]; simp
        calc (1 : ℝ) = 2 ^ ((p - 1) / 2) * 2 ^ (-((p - 1) / 2)) := h4.symm
          _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
      calc poissonPowSum p t ≤ 1 := poissonPowSum_le_one hp ht
        _ ≤ 2 ^ ((p - 1) / 2) * (1 + t) ^ (-((p - 1) / 2)) := hcmp
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)



/-! ### Part (1): two-sided estimate of F -/


lemma one_add_rpow_bounds {p : ℝ} (hp : 0 < p) {u : ℝ} (hu : 0 ≤ u) :
    (1 + u) / 2 ≤ (1 + u ^ (2 / p)) ^ (p / 2) ∧
      (1 + u ^ (2 / p)) ^ (p / 2) ≤ 2 ^ (p / 2) * (1 + u) := by
  set t := u ^ (2 / p) with ht
  have ht0 : 0 ≤ t := Real.rpow_nonneg hu _
  have htp : t ^ (p / 2) = u := by
    rw [ht, ← Real.rpow_mul hu]
    have : 2 / p * (p / 2) = 1 := by field_simp
    rw [this, Real.rpow_one]
  have hp2 : 0 ≤ p / 2 := by positivity
  constructor
  · have h1 : u ≤ (1 + t) ^ (p / 2) := by
      rw [← htp]; exact Real.rpow_le_rpow ht0 (by linarith) hp2
    have h2 : 1 ≤ (1 + t) ^ (p / 2) := Real.one_le_rpow (by linarith) hp2
    linarith
  · have h2p : (1 : ℝ) ≤ 2 ^ (p / 2) := Real.one_le_rpow (by norm_num) hp2
    rcases le_or_gt t 1 with h | h
    · have : (1 + t) ^ (p / 2) ≤ 2 ^ (p / 2) := Real.rpow_le_rpow (by linarith) (by linarith) hp2
      nlinarith [this, h2p]
    · have h3 : (1 + t) ^ (p / 2) ≤ (2 * t) ^ (p / 2) :=
        Real.rpow_le_rpow (by linarith) (by linarith) hp2
      rw [Real.mul_rpow (by norm_num) ht0, htp] at h3
      nlinarith [h3, h2p]

/-- `(1+t)^{-(p-1)/2}` compared with `(1+u)^{-(p-1)/p}`, `t = u^{2/p}`. -/
lemma one_add_rpow_neg_bounds {p : ℝ} (hp : 1 < p) {u : ℝ} (hu : 0 ≤ u) :
    (2 : ℝ) ^ (-((p - 1) / 2)) * (1 + u) ^ (-((p - 1) / p)) ≤
        (1 + u ^ (2 / p)) ^ (-((p - 1) / 2)) ∧
      (1 + u ^ (2 / p)) ^ (-((p - 1) / 2)) ≤ (2 : ℝ) ^ ((p - 1) / p) * (1 + u) ^ (-((p - 1) / p)) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨hl, hr⟩ := one_add_rpow_bounds hp0 hu
  set t := u ^ (2 / p) with ht
  have ht0 : 0 ≤ t := Real.rpow_nonneg hu _
  have hq : 0 ≤ (p - 1) / p := by apply div_nonneg <;> linarith
  have hid : (1 + t) ^ (-((p - 1) / 2)) = ((1 + t) ^ (p / 2)) ^ (-((p - 1) / p)) := by
    rw [← Real.rpow_mul (by linarith)]
    congr 1; field_simp
  rw [hid]
  have hpos1 : 0 < (1 + u) / 2 := by positivity
  constructor
  · have h1 := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (1 + t) ^ (p / 2)) hr
      (by linarith : -((p - 1) / p) ≤ 0)
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num)] at h1
    have : p / 2 * -((p - 1) / p) = -((p - 1) / 2) := by field_simp
    rw [this] at h1
    exact h1
  · have h1 := Real.rpow_le_rpow_of_nonpos hpos1 hl (by linarith : -((p - 1) / p) ≤ 0)
    have h2 : ((1 + u) / 2) ^ (-((p - 1) / p)) =
        (2 : ℝ) ^ ((p - 1) / p) * (1 + u) ^ (-((p - 1) / p)) := by
      rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by norm_num),
        ← Real.rpow_neg (by norm_num), neg_neg]
      ring
    rw [h2] at h1
    exact h1

/-- Part (1) of `thm:IN-SYMBOL-ESTIMATES`. -/
lemma factorialSymbol_two_sided {p b : ℝ} (hp : 2 < p) (hb : 0 < b) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ r : ℝ,
      c * ((1 + b * |r|) ^ (-((p - 1) / p)) * Real.exp (p * (b * |r|) ^ (2 / p)))
          ≤ factorialSymbol p b r ∧
      factorialSymbol p b r ≤
        C * ((1 + b * |r|) ^ (-((p - 1) / p)) * Real.exp (p * (b * |r|) ^ (2 / p))) := by
  have hp1 : 1 ≤ p := by linarith
  obtain ⟨c, C, hc, hC, hZ⟩ := poissonPowSum_two_sided hp1
  refine ⟨c * 2 ^ (-((p - 1) / 2)), C * 2 ^ ((p - 1) / p), by positivity, by positivity,
    fun r => ?_⟩
  have hu : 0 ≤ b * |r| := by positivity
  have ht : 0 ≤ (b * |r|) ^ (2 / p) := Real.rpow_nonneg hu _
  obtain ⟨hz1, hz2⟩ := hZ _ ht
  obtain ⟨hk1, hk2⟩ := one_add_rpow_neg_bounds (by linarith : 1 < p) hu
  have hF : factorialSymbol p b r = Real.exp (p * (b * |r|) ^ (2 / p)) *
      poissonPowSum p ((b * |r|) ^ (2 / p)) := factorialSymbol_eq_exp_mul_tsum (by linarith) hb r
  have hE := (Real.exp_pos (p * (b * |r|) ^ (2 / p)))
  constructor
  · rw [hF]
    calc c * 2 ^ (-((p - 1) / 2)) * ((1 + b * |r|) ^ (-((p - 1) / p)) *
          Real.exp (p * (b * |r|) ^ (2 / p)))
        = Real.exp (p * (b * |r|) ^ (2 / p)) *
          (c * (2 ^ (-((p - 1) / 2)) * (1 + b * |r|) ^ (-((p - 1) / p)))) := by ring
      _ ≤ Real.exp (p * (b * |r|) ^ (2 / p)) * (c * (1 + (b * |r|) ^ (2 / p)) ^ (-((p - 1) / 2))) := by
          gcongr
      _ ≤ _ := by gcongr
  · rw [hF]
    calc Real.exp (p * (b * |r|) ^ (2 / p)) * poissonPowSum p ((b * |r|) ^ (2 / p))
        ≤ Real.exp (p * (b * |r|) ^ (2 / p)) * (C * (1 + (b * |r|) ^ (2 / p)) ^ (-((p - 1) / 2))) := by
          gcongr
      _ ≤ Real.exp (p * (b * |r|) ^ (2 / p)) *
          (C * (2 ^ ((p - 1) / p) * (1 + b * |r|) ^ (-((p - 1) / p)))) := by gcongr
      _ = _ := by ring



/-! ### Part (4): polynomials are o(F) -/


lemma tendsto_rpow_mul_exp_neg_rpow (m ρ c : ℝ) (hρ : 0 < ρ) (hc : 0 < c) :
    Tendsto (fun x : ℝ => x ^ m * Real.exp (-c * x ^ ρ)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (m / ρ) c hc).comp
    (tendsto_rpow_atTop hρ)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  simp only [Function.comp]
  rw [← Real.rpow_mul hx.le]
  congr 3
  field_simp

lemma polynomial_abs_le (P : Polynomial ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ n : ℕ, ∀ r : ℝ, |P.eval r| ≤ K * (1 + |r|) ^ n := by
  refine ⟨∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i|, Finset.sum_nonneg fun _ _ => abs_nonneg _,
    P.natDegree, fun r => ?_⟩
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [abs_mul, abs_pow]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hi' : i ≤ P.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  calc |r| ^ i ≤ (1 + |r|) ^ i := pow_le_pow_left₀ (abs_nonneg r) (by linarith) i
    _ ≤ (1 + |r|) ^ P.natDegree := pow_le_pow_right₀ (by linarith [abs_nonneg r]) hi'

/-- the decay function `(1+x)^n (1+bx)^q exp(-p (bx)^{2/p}) → 0`. -/
lemma tendsto_inv_G {p b : ℝ} (hp : 2 < p) (hb : 0 < b) (n : ℕ) :
    Tendsto (fun x : ℝ => (1 + x) ^ n *
      ((1 + b * x) ^ ((p - 1) / p) * Real.exp (-(p * (b * x) ^ (2 / p))))) atTop (𝓝 0) := by
  have hp0 : 0 < p := by linarith
  set q : ℝ := (p - 1) / p with hq
  have hq0 : 0 ≤ q := by rw [hq]; apply div_nonneg <;> linarith
  set m : ℝ := (n : ℝ) + q with hm
  have hm0 : 0 ≤ m := by positivity
  have hc : 0 < p * b ^ (2 / p) := by positivity
  have hT := (tendsto_rpow_mul_exp_neg_rpow m (2 / p) (p * b ^ (2 / p)) (by positivity) hc).const_mul
    ((max 1 b) ^ q * 2 ^ m)
  rw [mul_zero] at hT
  refine squeeze_zero' ?_ ?_ hT
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    have hbx : (b * x) ^ (2 / p) = b ^ (2 / p) * x ^ (2 / p) := Real.mul_rpow hb.le hx0.le
    have hexp : Real.exp (-(p * (b * x) ^ (2 / p))) = Real.exp (-(p * b ^ (2 / p)) * x ^ (2 / p)) := by
      rw [hbx]; congr 1; ring
    rw [hexp]
    have h1 : (1 + b * x) ^ q ≤ (max 1 b) ^ q * (1 + x) ^ q := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      refine Real.rpow_le_rpow (by positivity) ?_ hq0
      have : b ≤ max 1 b := le_max_right _ _
      have h1 : (1 : ℝ) ≤ max 1 b := le_max_left _ _
      nlinarith
    have h2 : (1 + x) ^ n * (1 + x) ^ q ≤ 2 ^ m * x ^ m := by
      have : (1 + x) ^ n * (1 + x) ^ q = (1 + x) ^ m := by
        rw [hm, Real.rpow_add (by linarith), Real.rpow_natCast]
      rw [this, ← Real.mul_rpow (by norm_num) hx0.le]
      exact Real.rpow_le_rpow (by linarith) (by linarith) hm0
    have hE := (Real.exp_pos (-(p * b ^ (2 / p)) * x ^ (2 / p))).le
    calc (1 + x) ^ n * ((1 + b * x) ^ q * Real.exp (-(p * b ^ (2 / p)) * x ^ (2 / p)))
        ≤ (1 + x) ^ n * (((max 1 b) ^ q * (1 + x) ^ q) * Real.exp (-(p * b ^ (2 / p)) * x ^ (2 / p))) := by
          gcongr
      _ = (max 1 b) ^ q * ((1 + x) ^ n * (1 + x) ^ q) * Real.exp (-(p * b ^ (2 / p)) * x ^ (2 / p)) := by
          ring
      _ ≤ (max 1 b) ^ q * (2 ^ m * x ^ m) * Real.exp (-(p * b ^ (2 / p)) * x ^ (2 / p)) := by
          gcongr
      _ = _ := by ring

/-- Part (4): fixed real polynomials are `o(F)` at real infinity. -/
lemma polynomial_isLittleO_factorialSymbol {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    (P : Polynomial ℝ) :
    (fun r : ℝ => P.eval r) =o[cocompact ℝ] (fun r : ℝ => factorialSymbol p b r) := by
  obtain ⟨c, C, hc, hC, hFF⟩ := factorialSymbol_two_sided hp hb
  obtain ⟨K, hK, n, hPK⟩ := polynomial_abs_le P
  have hFpos : ∀ r, 0 < factorialSymbol p b r := fun r =>
    lt_of_lt_of_le (by have := (Real.exp_pos (p * (b * |r|) ^ (2 / p))); positivity) (hFF r).1
  rw [isLittleO_iff_tendsto' (Eventually.of_forall fun r h => absurd h (hFpos r).ne')]
  have hg := ((tendsto_inv_G hp hb n).const_mul (K / c)).comp (tendsto_norm_cocompact_atTop (E := ℝ))
  rw [mul_zero] at hg
  refine squeeze_zero_norm (fun r => ?_) hg
  simp only [Function.comp, Real.norm_eq_abs]
  have hG : 0 < (1 + b * |r|) ^ (-((p - 1) / p)) * Real.exp (p * (b * |r|) ^ (2 / p)) := by
    have := Real.exp_pos (p * (b * |r|) ^ (2 / p)); positivity
  rw [abs_div, abs_of_pos (hFpos r)]
  rw [div_le_iff₀ (hFpos r)]
  have hlow := (hFF r).1
  have hinv : (1 + b * |r|) ^ ((p - 1) / p) * Real.exp (-(p * (b * |r|) ^ (2 / p))) =
      ((1 + b * |r|) ^ (-((p - 1) / p)) * Real.exp (p * (b * |r|) ^ (2 / p)))⁻¹ := by
    rw [mul_inv, Real.rpow_neg (by positivity), inv_inv, Real.exp_neg]
  rw [hinv]
  have hpe := hPK r
  calc |P.eval r| ≤ K * (1 + |r|) ^ n := hpe
    _ = (K / c) * ((1 + |r|) ^ n * ((1 + b * |r|) ^ (-((p - 1) / p)) * Real.exp (p * (b * |r|) ^ (2 / p)))⁻¹) *
          (c * ((1 + b * |r|) ^ (-((p - 1) / p)) * Real.exp (p * (b * |r|) ^ (2 / p)))) := by
        field_simp
    _ ≤ _ := by
        gcongr



/-! ### Part (3): displacement and single-term derivative bounds -/

open scoped ContDiff

lemma sum_deriv_le {p b B : ℝ} (hp : 0 < p) {a : ℕ → ℝ}
    (ha : ∀ j, 0 ≤ a j ∧ a j ≤ B * factorialWeight p b j) (k : ℕ) {r h : ℝ}
    (hr : 0 ≤ r) (hh : 0 < h) :
    evenSeriesDeriv a k r * h ^ k ≤ (k.factorial : ℝ) * (B * factorialSymbol p b (r + h)) := by
  have hsumρ : ∀ ρ : ℝ, Summable (fun j => |a j| * |ρ| ^ (2 * j)) := by
    intro ρ
    refine ((factorialSymbol_summable hp b |ρ|).mul_left B).of_nonneg_of_le
      (fun j => by have := (ha j).1; positivity) fun j => ?_
    rw [abs_of_nonneg (ha j).1, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (ha j).2 (by positivity)
  have hr' : 0 ≤ r + h := by linarith
  have hS1 : Summable (fun j : ℕ => a j * (r + h) ^ (2 * j)) := by
    have := hsumρ (r + h)
    simpa only [abs_of_nonneg (ha _).1, abs_of_nonneg hr'] using this
  have hterm : ∀ j : ℕ, a j * (((2 * j).descFactorial k : ℕ) : ℝ) * r ^ (2 * j - k) * h ^ k ≤
      (k.factorial : ℝ) * (a j * (r + h) ^ (2 * j)) := by
    intro j
    have := descFactorial_mul_pow_le (2 * j) k hr hh.le
    calc a j * (((2 * j).descFactorial k : ℕ) : ℝ) * r ^ (2 * j - k) * h ^ k
        = a j * ((((2 * j).descFactorial k : ℕ) : ℝ) * r ^ (2 * j - k) * h ^ k) := by ring
      _ ≤ a j * ((k.factorial : ℝ) * (r + h) ^ (2 * j)) :=
          mul_le_mul_of_nonneg_left this (ha j).1
      _ = _ := by ring
  have hlhs := (summable_term a hsumρ k r).mul_right (h ^ k)
  have hrhs := hS1.mul_left (k.factorial : ℝ)
  have h1 := hlhs.tsum_le_tsum hterm hrhs
  rw [tsum_mul_right, tsum_mul_left] at h1
  refine h1.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hF := factorialSymbol_summable hp b (r + h)
  have h2 := hS1.tsum_le_tsum (g := fun j => B * (factorialWeight p b j * (r + h) ^ (2 * j)))
    (fun j => by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (ha j).2 (by positivity))
    (hF.mul_left B)
  rw [tsum_mul_left] at h2
  exact h2

/-- the key displacement inequality `(r+h)^ρ ≤ r^ρ + k`, `h = k M^{1-ρ}`. -/
lemma key_displacement {p : ℝ} (hp : 2 < p) (k : ℕ) (hk : 1 ≤ k) {r : ℝ} (hr : 0 ≤ r) :
    (r + k * (max (max 1 r) ((k : ℝ) ^ (p / 2))) ^ (1 - 2 / p)) ^ (2 / p) ≤ r ^ (2 / p) + k := by
  have hp0 : 0 < p := by linarith
  have hρ0 : 0 < 2 / p := by positivity
  have hρ1 : 2 / p < 1 := by rw [div_lt_one hp0]; linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkp : (1 : ℝ) ≤ (k : ℝ) ^ (p / 2) := Real.one_le_rpow hk1 (by positivity)
  set M := max (max 1 r) ((k : ℝ) ^ (p / 2)) with hM
  rcases le_total ((k : ℝ) ^ (p / 2)) r with hcase | hcase
  · -- M = r
    have hr1 : 1 ≤ r := hkp.trans hcase
    have hr0 : 0 < r := by linarith
    have hMr : M = r := by
      rw [hM]; apply le_antisymm
      · exact max_le (max_le hr1 le_rfl) hcase
      · exact (le_max_right 1 r).trans (le_max_left _ _)
    rw [hMr]
    -- (r + k r^{1-ρ})^ρ = r^ρ (1 + k r^{-ρ})^ρ ≤ r^ρ + ρ k
    have hrρ : 0 < r ^ (2 / p) := Real.rpow_pos_of_pos hr0 _
    set s := (k : ℝ) * r ^ (1 - 2 / p) / r with hs
    have hs0 : 0 ≤ s := by positivity
    have hrepr : r + k * r ^ (1 - 2 / p) = r * (1 + s) := by
      rw [hs]; field_simp
    rw [hrepr, Real.mul_rpow hr0.le (by linarith)]
    have hbern := rpow_one_add_le_one_add_mul_self (by linarith : (-1 : ℝ) ≤ s) hρ0.le hρ1.le
    have hcalc : r ^ (2 / p) * (2 / p * s) = 2 / p * k := by
      rw [hs]
      have : r ^ (2 / p) * (k * r ^ (1 - 2 / p) / r) = k := by
        have h1 : r ^ (2 / p) * r ^ (1 - 2 / p) = r := by
          rw [← Real.rpow_add hr0]; simp
        calc r ^ (2 / p) * (k * r ^ (1 - 2 / p) / r) = k * (r ^ (2 / p) * r ^ (1 - 2 / p)) / r := by ring
          _ = k := by rw [h1]; field_simp
      calc r ^ (2 / p) * (2 / p * (k * r ^ (1 - 2 / p) / r)) = 2 / p * (r ^ (2 / p) * (k * r ^ (1 - 2 / p) / r)) := by ring
        _ = 2 / p * k := by rw [this]
    calc r ^ (2 / p) * (1 + s) ^ (2 / p) ≤ r ^ (2 / p) * (1 + 2 / p * s) :=
          mul_le_mul_of_nonneg_left hbern hrρ.le
      _ = r ^ (2 / p) + 2 / p * k := by rw [mul_add, mul_one, hcalc]
      _ ≤ r ^ (2 / p) + k := by
          have : 2 / p * (k : ℝ) ≤ k := by nlinarith
          linarith
  · -- M = k^{p/2}
    have hMk : M = (k : ℝ) ^ (p / 2) := by
      rw [hM]; apply le_antisymm
      · exact max_le (max_le hkp hcase) le_rfl
      · exact le_max_right _ _
    rw [hMk]
    have hh : (k : ℝ) * ((k : ℝ) ^ (p / 2)) ^ (1 - 2 / p) = (k : ℝ) ^ (p / 2) := by
      rw [← Real.rpow_mul hk0.le]
      have : p / 2 * (1 - 2 / p) = p / 2 - 1 := by field_simp
      rw [this]
      calc (k : ℝ) * (k : ℝ) ^ (p / 2 - 1) = (k : ℝ) ^ (1 : ℝ) * (k : ℝ) ^ (p / 2 - 1) := by
            rw [Real.rpow_one]
        _ = (k : ℝ) ^ (p / 2) := by rw [← Real.rpow_add hk0]; congr 1; ring
    rw [hh]
    have hsub := Real.rpow_add_le_add_rpow hr (by positivity : 0 ≤ (k : ℝ) ^ (p / 2)) hρ0.le hρ1.le
    have h2 : ((k : ℝ) ^ (p / 2)) ^ (2 / p) = k := by
      rw [← Real.rpow_mul hk0.le]
      have : p / 2 * (2 / p) = 1 := by field_simp
      rw [this, Real.rpow_one]
    rw [h2] at hsub
    exact hsub



/-! ### Part (3): derivative estimate for one sequence -/

open scoped ContDiff

lemma abs_summable_of_bound {p b B : ℝ} (hp : 0 < p) {a : ℕ → ℝ}
    (ha : ∀ j, 0 ≤ a j ∧ a j ≤ B * factorialWeight p b j) :
    ∀ ρ : ℝ, Summable (fun j => |a j| * |ρ| ^ (2 * j)) := by
  intro ρ
  refine ((factorialSymbol_summable hp b |ρ|).mul_left B).of_nonneg_of_le
    (fun j => by have := (ha j).1; positivity) fun j => ?_
  rw [abs_of_nonneg (ha j).1, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (ha j).2 (by positivity)

/-- Part (3) for a single sequence (constant chosen before `a`, `S`). -/
lemma derivative_estimate_core {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {B η : ℝ}
    (hB : 0 < B) (hη : 0 < η) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (a : ℕ → ℝ) (S : ℝ → ℝ),
      (∀ j : ℕ, 0 ≤ a j ∧ a j ≤ B * factorialWeight p b j) →
      (∀ r : ℝ, η * factorialSymbol p b r ≤ S r) →
      ContDiff ℝ ∞ (evenSeries a) ∧
      ∀ k : ℕ, 1 ≤ k → ∀ r : ℝ, 0 ≤ r →
        0 ≤ iteratedDeriv k (evenSeries a) r ∧
        iteratedDeriv k (evenSeries a) r ≤
          C ^ (k + 1) * S r *
            (max (max 1 r) ((k : ℝ) ^ (p / 2))) ^ (-((k : ℝ) * (1 - 2 / p))) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨c1, C1, hc1, hC1, hFF⟩ := factorialSymbol_two_sided hp hb
  set C : ℝ := max 1 (max (B * C1 / (c1 * η)) (Real.exp (p * b ^ (2 / p)))) with hCdef
  refine ⟨C, le_max_left _ _, fun a S ha hS => ?_⟩
  have hsum := abs_summable_of_bound (b := b) hp0 ha
  refine ⟨contDiff_evenSeries a hsum, fun k hk r hr => ?_⟩
  rw [iteratedDeriv_evenSeries a hsum k]
  have hnn : 0 ≤ evenSeriesDeriv a k r :=
    tsum_nonneg fun j => by have := (ha j).1; positivity
  refine ⟨hnn, ?_⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set M := max (max 1 r) ((k : ℝ) ^ (p / 2)) with hM
  have hM1 : 1 ≤ M := (le_max_left 1 r).trans (le_max_left _ _)
  have hM0 : 0 < M := by linarith
  set ρ : ℝ := 2 / p with hρ
  set e : ℝ := (k : ℝ) * (1 - ρ) with he
  set h : ℝ := k * M ^ (1 - ρ) with hh
  have hhpos : 0 < h := by positivity
  have hhk : h ^ k = (k : ℝ) ^ k * M ^ e := by
    rw [hh, mul_pow, ← Real.rpow_natCast (M ^ (1 - ρ)) k, ← Real.rpow_mul hM0.le, he]
    congr 2; ring
  -- single-term bound
  have hbd := sum_deriv_le (b := b) (B := B) hp0 ha k hr hhpos
  -- divide by h^k
  have hfac : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
  have hMe : M ^ e * M ^ (-e) = 1 := by rw [← Real.rpow_add hM0]; simp
  have hFnn : 0 ≤ factorialSymbol p b (r + h) := by
    have h1 := (hFF (r + h)).1
    have hpos : 0 ≤ c1 * ((1 + b * |r + h|) ^ (-((p - 1) / p)) *
        Real.exp (p * (b * |r + h|) ^ (2 / p))) := by
      have := Real.exp_pos (p * (b * |r + h|) ^ (2 / p)); positivity
    exact hpos.trans h1
  have hD : evenSeriesDeriv a k r ≤ B * factorialSymbol p b (r + h) * M ^ (-e) := by
    have h1 : evenSeriesDeriv a k r * h ^ k ≤ (B * factorialSymbol p b (r + h) * M ^ (-e)) * h ^ k := by
      calc evenSeriesDeriv a k r * h ^ k ≤ (k.factorial : ℝ) * (B * factorialSymbol p b (r + h)) := hbd
        _ ≤ (k : ℝ) ^ k * (B * factorialSymbol p b (r + h)) :=
            mul_le_mul_of_nonneg_right hfac (by positivity)
        _ = (B * factorialSymbol p b (r + h) * M ^ (-e)) * h ^ k := by
            rw [hhk]
            calc (k : ℝ) ^ k * (B * factorialSymbol p b (r + h))
                = (k : ℝ) ^ k * (B * factorialSymbol p b (r + h)) * (M ^ e * M ^ (-e)) := by
                  rw [hMe, mul_one]
              _ = _ := by ring
    exact le_of_mul_le_mul_right h1 (pow_pos hhpos k)
  -- F(r+h) ≤ e^{p b^ρ k} C1 G(r)
  have hdisp := key_displacement hp k hk hr
  rw [← hM, ← hρ, ← hh] at hdisp
  have hr0 : |r| = r := abs_of_nonneg hr
  have hrh : |r + h| = r + h := abs_of_nonneg (by linarith)
  have hG : (1 + b * (r + h)) ^ (-((p - 1) / p)) * Real.exp (p * (b * (r + h)) ^ ρ) ≤
      Real.exp (p * b ^ ρ * k) *
        ((1 + b * r) ^ (-((p - 1) / p)) * Real.exp (p * (b * r) ^ ρ)) := by
    have h1 : (1 + b * (r + h)) ^ (-((p - 1) / p)) ≤ (1 + b * r) ^ (-((p - 1) / p)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (by
        have : 0 ≤ (p - 1) / p := by apply div_nonneg <;> linarith
        linarith)
    have h2 : p * (b * (r + h)) ^ ρ ≤ p * b ^ ρ * k + p * (b * r) ^ ρ := by
      rw [Real.mul_rpow hb.le (by linarith), Real.mul_rpow hb.le hr]
      have : b ^ ρ * (r + h) ^ ρ ≤ b ^ ρ * (r ^ ρ + k) :=
        mul_le_mul_of_nonneg_left hdisp (by positivity)
      nlinarith
    have h3 : Real.exp (p * (b * (r + h)) ^ ρ) ≤
        Real.exp (p * b ^ ρ * k) * Real.exp (p * (b * r) ^ ρ) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 h2
    calc (1 + b * (r + h)) ^ (-((p - 1) / p)) * Real.exp (p * (b * (r + h)) ^ ρ)
        ≤ (1 + b * r) ^ (-((p - 1) / p)) * (Real.exp (p * b ^ ρ * k) * Real.exp (p * (b * r) ^ ρ)) :=
          mul_le_mul h1 h3 (Real.exp_pos _).le (by positivity)
      _ = _ := by ring
  have hFr : factorialSymbol p b (r + h) ≤
      C1 * (Real.exp (p * b ^ ρ * k) * ((1 + b * r) ^ (-((p - 1) / p)) * Real.exp (p * (b * r) ^ ρ))) := by
    have := (hFF (r + h)).2
    rw [hrh] at this
    exact this.trans (mul_le_mul_of_nonneg_left hG hC1.le)
  have hFpos : 0 ≤ factorialSymbol p b r := by
    have h1 := (hFF r).1
    have hpos : 0 ≤ c1 * ((1 + b * |r|) ^ (-((p - 1) / p)) *
        Real.exp (p * (b * |r|) ^ (2 / p))) := by
      have := Real.exp_pos (p * (b * |r|) ^ (2 / p)); positivity
    exact hpos.trans h1
  have hGr : ((1 + b * r) ^ (-((p - 1) / p)) * Real.exp (p * (b * r) ^ ρ)) ≤ S r / (c1 * η) := by
    have h1 := (hFF r).1
    rw [hr0] at h1
    rw [le_div_iff₀ (by positivity)]
    calc ((1 + b * r) ^ (-((p - 1) / p)) * Real.exp (p * (b * r) ^ ρ)) * (c1 * η)
        = η * (c1 * ((1 + b * r) ^ (-((p - 1) / p)) * Real.exp (p * (b * r) ^ ρ))) := by ring
      _ ≤ η * factorialSymbol p b r := mul_le_mul_of_nonneg_left h1 hη.le
      _ ≤ S r := hS r
  have hSnn : 0 ≤ S r := (mul_nonneg hη.le hFpos).trans (hS r)
  -- assemble
  have hexp : Real.exp (p * b ^ ρ * k) = Real.exp (p * b ^ ρ) ^ k := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hC2 : Real.exp (p * b ^ ρ) ≤ C := (le_max_right _ _).trans (le_max_right 1 _)
  have hC3 : B * C1 / (c1 * η) ≤ C := (le_max_left _ _).trans (le_max_right 1 _)
  have hC1' : 1 ≤ C := le_max_left _ _
  have hEk : Real.exp (p * b ^ ρ * k) ≤ C ^ k := by
    rw [hexp]; exact pow_le_pow_left₀ (Real.exp_pos _).le hC2 k
  have hMneg : 0 ≤ M ^ (-e) := by positivity
  calc evenSeriesDeriv a k r ≤ B * factorialSymbol p b (r + h) * M ^ (-e) := hD
    _ ≤ B * (C1 * (Real.exp (p * b ^ ρ * k) * (S r / (c1 * η)))) * M ^ (-e) := by
        gcongr
        calc factorialSymbol p b (r + h)
            ≤ C1 * (Real.exp (p * b ^ ρ * k) * ((1 + b * r) ^ (-((p - 1) / p)) *
                Real.exp (p * (b * r) ^ ρ))) := hFr
          _ ≤ _ := by gcongr
    _ = (B * C1 / (c1 * η)) * Real.exp (p * b ^ ρ * k) * S r * M ^ (-e) := by
        field_simp
    _ ≤ C * C ^ k * S r * M ^ (-e) := by
        gcongr
    _ = C ^ (k + 1) * S r * M ^ (-e) := by ring



/-! ### Part (2): Chernoff tail, polynomial-exponential bound, weighted window lower bound -/


/-- Poisson lower tail: `∑_{j<t/2} P_t(j) ≤ exp(-(1/2 - e⁻¹) t)` (Chernoff, `λ = 1`). -/
lemma poisson_lower_tail {t : ℝ} (ht : 0 ≤ t) :
    ∑' j : ℕ, (if (j : ℝ) < t / 2 then poissonTerm t j else 0) ≤
      Real.exp (-((1 / 2 - Real.exp (-1)) * t)) := by
  have hf : HasSum (fun j : ℕ => Real.exp (-(t / 2)) * ((t * Real.exp (-1)) ^ j / (j.factorial : ℝ)))
      (Real.exp (-((1 / 2 - Real.exp (-1)) * t))) := by
    have h := (expSeries_hasSum (t * Real.exp (-1))).mul_left (Real.exp (-(t / 2)))
    convert h using 1
    rw [← Real.exp_add]; congr 1; ring
  have hpt : ∀ j : ℕ, poissonTerm t j * Real.exp (t / 2 - j) =
      Real.exp (-(t / 2)) * ((t * Real.exp (-1)) ^ j / (j.factorial : ℝ)) := by
    intro j
    have h1 : Real.exp (t / 2 - j) = Real.exp (t / 2) * Real.exp (-1) ^ j := by
      rw [sub_eq_add_neg, Real.exp_add, ← Real.exp_nat_mul]; congr 2; ring
    unfold poissonTerm
    rw [h1, mul_pow]
    have : Real.exp (-t) = Real.exp (-(t / 2)) * Real.exp (-(t / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-(t / 2)) * Real.exp (t / 2) = 1 := by rw [← Real.exp_add]; simp
    calc Real.exp (-t) * t ^ j / (j.factorial : ℝ) * (Real.exp (t / 2) * Real.exp (-1) ^ j)
        = (Real.exp (-(t / 2)) * Real.exp (t / 2)) * Real.exp (-(t / 2)) *
            (t ^ j * Real.exp (-1) ^ j / (j.factorial : ℝ)) := by rw [this]; ring
      _ = _ := by rw [h2, one_mul]
  have hle : ∀ j : ℕ, (if (j : ℝ) < t / 2 then poissonTerm t j else 0) ≤
      Real.exp (-(t / 2)) * ((t * Real.exp (-1)) ^ j / (j.factorial : ℝ)) := by
    intro j
    rw [← hpt j]
    split_ifs with h
    · have : (1 : ℝ) ≤ Real.exp (t / 2 - j) := Real.one_le_exp (by linarith)
      have h0 := poissonTerm_nonneg t ht j
      nlinarith
    · exact mul_nonneg (poissonTerm_nonneg t ht j) (Real.exp_pos _).le
  have hsm : Summable (fun j : ℕ => if (j : ℝ) < t / 2 then poissonTerm t j else 0) :=
    hf.summable.of_nonneg_of_le (fun j => by split_ifs; exact poissonTerm_nonneg t ht j; exact le_rfl) hle
  have := hsm.tsum_le_tsum hle hf.summable
  rwa [hf.tsum_eq] at this

lemma exp_one_inv_lt_half : Real.exp (-1) < 1 / 2 := by
  have h := Real.exp_one_gt_d9
  rw [Real.exp_neg]
  rw [inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
  norm_num; linarith

lemma poly_mul_exp_neg_bound {a κ : ℝ} (ha : 0 ≤ a) (hκ : 0 < κ) :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, 0 ≤ t → (1 + t) ^ a * Real.exp (-(κ * t)) ≤ K := by
  set n : ℕ := ⌈a⌉₊ with hn
  have han : a ≤ n := Nat.le_ceil a
  refine ⟨2 ^ n * (n.factorial : ℝ) / κ ^ n + 2 ^ n, by positivity, fun t ht => ?_⟩
  rcases lt_or_ge t 1 with h1 | h1
  · have h2 : (1 + t) ^ a ≤ 2 ^ n := by
      calc (1 + t) ^ a ≤ (1 + t) ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) han
        _ = (1 + t) ^ n := Real.rpow_natCast _ _
        _ ≤ 2 ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
    have h3 : Real.exp (-(κ * t)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    calc (1 + t) ^ a * Real.exp (-(κ * t)) ≤ 2 ^ n * 1 :=
          mul_le_mul h2 h3 (Real.exp_pos _).le (by positivity)
      _ ≤ _ := by
        have : 0 ≤ 2 ^ n * (n.factorial : ℝ) / κ ^ n := by positivity
        linarith
  · have h2 : (1 + t) ^ a ≤ (2 * t) ^ n := by
      calc (1 + t) ^ a ≤ (1 + t) ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) han
        _ = (1 + t) ^ n := Real.rpow_natCast _ _
        _ ≤ (2 * t) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
    have h3 : (κ * t) ^ n / (n.factorial : ℝ) ≤ Real.exp (κ * t) := Real.pow_div_factorial_le_exp _ (by positivity) n
    have hpos : 0 < (κ * t) ^ n / (n.factorial : ℝ) := by
      have : 0 < t := by linarith
      positivity
    have h4 : Real.exp (-(κ * t)) ≤ (n.factorial : ℝ) / (κ * t) ^ n := by
      rw [Real.exp_neg]
      have := inv_anti₀ hpos h3
      rw [inv_div] at this
      exact this
    calc (1 + t) ^ a * Real.exp (-(κ * t)) ≤ (2 * t) ^ n * ((n.factorial : ℝ) / (κ * t) ^ n) :=
          mul_le_mul h2 h4 (Real.exp_pos _).le (by positivity)
      _ = 2 ^ n * (n.factorial : ℝ) / κ ^ n := by
          have : 0 < t := by linarith
          field_simp
          rw [mul_pow, mul_pow]; ring
      _ ≤ _ := by linarith [show (0:ℝ) < 2 ^ n by positivity]

/-- weighted central-window lower bound. -/
lemma poissonPow_weighted_lower {p : ℝ} (hp : 1 ≤ p) : ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 4 ≤ t →
    ∀ (g : ℕ → ℝ) (γ : ℝ), 0 ≤ γ → (∀ j, 0 ≤ g j) → (∀ j, g j ≤ 1) →
      (∀ j : ℕ, |(j : ℝ) - t| ≤ Real.sqrt t → γ ≤ g j) →
      c * (γ * t ^ (-((p - 1) / 2))) ≤ ∑' j : ℕ, poissonTerm t j ^ p * g j := by
  obtain ⟨δ, hδ, hlow⟩ := poisson_uniform_central_lower
  refine ⟨δ ^ p, Real.rpow_pos_of_pos hδ _, fun t ht g γ hγ hg0 hg1 hgγ => ?_⟩
  have ht0 : 0 < t := by linarith
  set W := Finset.Icc (Nat.ceil (t - Real.sqrt t)) (Nat.floor (t + Real.sqrt t)) with hW
  have hmem : ∀ j ∈ W, (δ * t ^ (-1 / 2 : ℝ)) ^ p * γ ≤ poissonTerm t j ^ p * g j := by
    intro j hj
    rw [hW, Finset.mem_Icc] at hj
    have h1 : (t - Real.sqrt t) ≤ (j : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hj.1)
    have h2 : (j : ℝ) ≤ t + Real.sqrt t := by
      have : (j : ℝ) ≤ (Nat.floor (t + Real.sqrt t) : ℝ) := by exact_mod_cast hj.2
      exact this.trans (Nat.floor_le (by positivity))
    have habs : |(j : ℝ) - t| ≤ Real.sqrt t := abs_le.2 ⟨by linarith, by linarith⟩
    have hP : (δ * t ^ (-1 / 2 : ℝ)) ^ p ≤ poissonTerm t j ^ p :=
      Real.rpow_le_rpow (by positivity) (hlow t ht j habs) (by linarith)
    exact mul_le_mul hP (hgγ j habs) hγ (Real.rpow_nonneg (poissonTerm_nonneg t ht0.le j) p)
  have hcount := poisson_central_window_count t ht
  have hsm : Summable (fun j : ℕ => poissonTerm t j ^ p * g j) :=
    (poissonPow_summable hp ht0.le).of_nonneg_of_le
      (fun j => mul_nonneg (Real.rpow_nonneg (poissonTerm_nonneg t ht0.le j) p) (hg0 j))
      (fun j => by
        calc poissonTerm t j ^ p * g j ≤ poissonTerm t j ^ p * 1 :=
              mul_le_mul_of_nonneg_left (hg1 j) (Real.rpow_nonneg (poissonTerm_nonneg t ht0.le j) p)
          _ = _ := mul_one _)
  have hsum : ∑ j ∈ W, poissonTerm t j ^ p * g j ≤ ∑' j : ℕ, poissonTerm t j ^ p * g j :=
    hsm.sum_le_tsum W (fun j _ => mul_nonneg (Real.rpow_nonneg (poissonTerm_nonneg t ht0.le j) p) (hg0 j))
  have hbelow : (W.card : ℝ) * ((δ * t ^ (-1 / 2 : ℝ)) ^ p * γ) ≤
      ∑ j ∈ W, poissonTerm t j ^ p * g j := by
    calc (W.card : ℝ) * ((δ * t ^ (-1 / 2 : ℝ)) ^ p * γ)
        = ∑ _j ∈ W, ((δ * t ^ (-1 / 2 : ℝ)) ^ p * γ) := by simp
      _ ≤ _ := Finset.sum_le_sum hmem
  have hq : 0 ≤ (δ * t ^ (-1 / 2 : ℝ)) ^ p * γ :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) hγ
  have hval : Real.sqrt t * ((δ * t ^ (-1 / 2 : ℝ)) ^ p * γ) = δ ^ p * (γ * t ^ (-((p - 1) / 2))) := by
    rw [Real.mul_rpow hδ.le (Real.rpow_nonneg ht0.le _), ← Real.rpow_mul ht0.le,
      Real.sqrt_eq_rpow]
    have h : t ^ (1 / 2 : ℝ) * t ^ (-1 / 2 * p) = t ^ (-((p - 1) / 2)) := by
      rw [← Real.rpow_add ht0]; congr 1; ring
    rw [← h]; ring
  calc δ ^ p * (γ * t ^ (-((p - 1) / 2))) = Real.sqrt t * ((δ * t ^ (-1 / 2 : ℝ)) ^ p * γ) := hval.symm
    _ ≤ (W.card : ℝ) * ((δ * t ^ (-1 / 2 : ℝ)) ^ p * γ) := mul_le_mul_of_nonneg_right hcount hq
    _ ≤ _ := hbelow.trans hsum



/-! ### Part (2): damped Poisson power sum -/


/-- damped Poisson power sum `∑_j P_t(j)^p / (j+1)^a`. -/
def dampedPoissonSum (p a t : ℝ) : ℝ :=
  ∑' j : ℕ, poissonTerm t j ^ p / ((j : ℝ) + 1) ^ a

lemma poissonTerm_rpow_le_sup {p : ℝ} (hp : 1 ≤ p) : ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, 1 ≤ t → ∀ j : ℕ,
    poissonTerm t j ^ p ≤ K * t ^ (-((p - 1) / 2)) * poissonTerm t j := by
  obtain ⟨C0, hC0, hsup⟩ := poisson_uniform_upper
  refine ⟨C0 ^ (p - 1), Real.rpow_pos_of_pos hC0 _, fun t ht j => ?_⟩
  have ht0 : 0 < t := by linarith
  have hP := poissonTerm_pos' ht0 j
  have h1 : poissonTerm t j ^ (p - 1) ≤ (C0 * t ^ (-1 / 2 : ℝ)) ^ (p - 1) :=
    Real.rpow_le_rpow hP.le (hsup t ht j) (by linarith)
  have h2 : (C0 * t ^ (-1 / 2 : ℝ)) ^ (p - 1) = C0 ^ (p - 1) * t ^ (-((p - 1) / 2)) := by
    rw [Real.mul_rpow hC0.le (Real.rpow_nonneg ht0.le _), ← Real.rpow_mul ht0.le]
    congr 2; ring
  calc poissonTerm t j ^ p = poissonTerm t j ^ (p - 1) * poissonTerm t j := by
        have : poissonTerm t j ^ p = poissonTerm t j ^ ((p - 1) + 1) := by congr 1; ring
        rw [this, Real.rpow_add hP, Real.rpow_one]
    _ ≤ (C0 ^ (p - 1) * t ^ (-((p - 1) / 2))) * poissonTerm t j :=
        mul_le_mul_of_nonneg_right (h2 ▸ h1) hP.le

lemma dampedTerm_summable {p a t : ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a) (ht : 0 ≤ t) :
    Summable (fun j : ℕ => poissonTerm t j ^ p / ((j : ℝ) + 1) ^ a) := by
  refine (poissonPow_summable hp ht).of_nonneg_of_le
    (fun j => by have := poissonTerm_nonneg t ht j; positivity) (fun j => ?_)
  have h1 : (1 : ℝ) ≤ ((j : ℝ) + 1) ^ a := Real.one_le_rpow (by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]) ha
  have h0 : 0 ≤ poissonTerm t j ^ p := Real.rpow_nonneg (poissonTerm_nonneg t ht j) p
  exact div_le_self h0 h1

lemma inv_succ_rpow_le {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) {j : ℕ} (hj : t / 2 ≤ (j : ℝ)) :
    1 / ((j : ℝ) + 1) ^ a ≤ 2 ^ a * (1 + t) ^ (-a) := by
  have h1 : ((1 + t) / 2) ^ a ≤ ((j : ℝ) + 1) ^ a :=
    Real.rpow_le_rpow (by positivity) (by linarith) ha
  have hpos : 0 < ((1 + t) / 2) ^ a := by positivity
  calc 1 / ((j : ℝ) + 1) ^ a ≤ 1 / ((1 + t) / 2) ^ a := one_div_le_one_div_of_le hpos h1
    _ = 2 ^ a * (1 + t) ^ (-a) := by
        rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by positivity)]
        field_simp

lemma dampedPoissonSum_upper {p a : ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      dampedPoissonSum p a t ≤ C * (1 + t) ^ (-((p - 1) / 2 + a)) := by
  obtain ⟨c, CZ, hc, hCZ, hZ⟩ := poissonPowSum_two_sided hp
  obtain ⟨K, hK, hKsup⟩ := poissonTerm_rpow_le_sup hp
  have hκ : 0 < 1 / 2 - Real.exp (-1) := by linarith [exp_one_inv_lt_half]
  obtain ⟨K', hK', hpe⟩ := poly_mul_exp_neg_bound (a := a) ha hκ
  set s : ℝ := (p - 1) / 2 with hs
  have hs0 : 0 ≤ s := by rw [hs]; linarith
  refine ⟨2 ^ a * CZ + max (K * 2 ^ s * K') (2 ^ (s + a)), by positivity, fun t ht => ?_⟩
  have h1t : (0 : ℝ) < 1 + t := by linarith
  -- pointwise split
  set T : ℝ := ∑' j : ℕ, (if (j : ℝ) < t / 2 then poissonTerm t j ^ p else 0) with hT
  have hTsm : Summable (fun j : ℕ => if (j : ℝ) < t / 2 then poissonTerm t j ^ p else 0) :=
    (poissonPow_summable hp ht).of_nonneg_of_le
      (fun j => by split_ifs; exact Real.rpow_nonneg (poissonTerm_nonneg t ht j) p; exact le_rfl)
      (fun j => by split_ifs; exact le_rfl; exact Real.rpow_nonneg (poissonTerm_nonneg t ht j) p)
  have hpw : ∀ j : ℕ, poissonTerm t j ^ p / ((j : ℝ) + 1) ^ a ≤
      (2 ^ a * (1 + t) ^ (-a)) * poissonTerm t j ^ p +
        (if (j : ℝ) < t / 2 then poissonTerm t j ^ p else 0) := by
    intro j
    have h0 : 0 ≤ poissonTerm t j ^ p := Real.rpow_nonneg (poissonTerm_nonneg t ht j) p
    have hd : 0 < ((j : ℝ) + 1) ^ a := by positivity
    by_cases hj : (j : ℝ) < t / 2
    · rw [if_pos hj]
      have : poissonTerm t j ^ p / ((j : ℝ) + 1) ^ a ≤ poissonTerm t j ^ p :=
        div_le_self h0 (Real.one_le_rpow (by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]) ha)
      have h2 : 0 ≤ (2 ^ a * (1 + t) ^ (-a)) * poissonTerm t j ^ p := by positivity
      linarith
    · rw [if_neg hj, add_zero]
      have := inv_succ_rpow_le ha ht (not_lt.1 hj)
      calc poissonTerm t j ^ p / ((j : ℝ) + 1) ^ a
          = poissonTerm t j ^ p * (1 / ((j : ℝ) + 1) ^ a) := by ring
        _ ≤ poissonTerm t j ^ p * (2 ^ a * (1 + t) ^ (-a)) := mul_le_mul_of_nonneg_left this h0
        _ = _ := by ring
  have hsumR : Summable (fun j : ℕ => (2 ^ a * (1 + t) ^ (-a)) * poissonTerm t j ^ p +
      (if (j : ℝ) < t / 2 then poissonTerm t j ^ p else 0)) :=
    ((poissonPow_summable hp ht).mul_left _).add hTsm
  have hmain : dampedPoissonSum p a t ≤ (2 ^ a * (1 + t) ^ (-a)) * poissonPowSum p t + T := by
    have := (dampedTerm_summable hp ha ht).tsum_le_tsum hpw hsumR
    rw [(poissonPow_summable hp ht).mul_left _ |>.tsum_add hTsm, tsum_mul_left] at this
    exact this
  -- bound T
  have hTle : T ≤ max (K * 2 ^ s * K') (2 ^ (s + a)) * (1 + t) ^ (-(s + a)) := by
    rcases lt_or_ge t 1 with h1 | h1
    · have hTZ : T ≤ poissonPowSum p t :=
        hTsm.tsum_le_tsum (fun j => by split_ifs; exact le_rfl; exact Real.rpow_nonneg (poissonTerm_nonneg t ht j) p)
          (poissonPow_summable hp ht)
      have hZ1 := poissonPowSum_le_one hp ht
      have : (1 : ℝ) ≤ 2 ^ (s + a) * (1 + t) ^ (-(s + a)) := by
        have h3 : (2 : ℝ) ^ (-(s + a)) ≤ (1 + t) ^ (-(s + a)) :=
          Real.rpow_le_rpow_of_nonpos h1t (by linarith) (by linarith)
        have h4 : (2 : ℝ) ^ (s + a) * 2 ^ (-(s + a)) = 1 := by
          rw [← Real.rpow_add (by norm_num)]; simp
        calc (1 : ℝ) = 2 ^ (s + a) * 2 ^ (-(s + a)) := h4.symm
          _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
      calc T ≤ 1 := hTZ.trans hZ1
        _ ≤ 2 ^ (s + a) * (1 + t) ^ (-(s + a)) := this
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    · have ht0 : 0 < t := by linarith
      have hTK : T ≤ K * t ^ (-s) * ∑' j : ℕ, (if (j : ℝ) < t / 2 then poissonTerm t j else 0) := by
        have hsmP : Summable (fun j : ℕ => if (j : ℝ) < t / 2 then poissonTerm t j else 0) :=
          (poissonTerm_hasSum t ht).summable.of_nonneg_of_le
            (fun j => by split_ifs; exact poissonTerm_nonneg t ht j; exact le_rfl)
            (fun j => by split_ifs; exact le_rfl; exact poissonTerm_nonneg t ht j)
        rw [← tsum_mul_left]
        refine hTsm.tsum_le_tsum (fun j => ?_) (hsmP.mul_left _)
        split_ifs
        · exact hKsup t h1 j
        · simp
      have hch := poisson_lower_tail ht
      have hKt : 0 ≤ K * t ^ (-s) := by positivity
      have hT2 : T ≤ K * t ^ (-s) * Real.exp (-((1 / 2 - Real.exp (-1)) * t)) :=
        hTK.trans (mul_le_mul_of_nonneg_left hch hKt)
      have hts : t ^ (-s) ≤ 2 ^ s * (1 + t) ^ (-s) := by
        have : (1 + t) ≤ 2 * t := by linarith
        have h3 : (2 * t) ^ (-s) ≤ (1 + t) ^ (-s) :=
          Real.rpow_le_rpow_of_nonpos h1t this (by linarith)
        rw [Real.mul_rpow (by norm_num) ht0.le] at h3
        have h4 : (2 : ℝ) ^ (-s) * 2 ^ s = 1 := by
          rw [← Real.rpow_add (by norm_num)]; simp
        calc t ^ (-s) = (2 ^ (-s) * 2 ^ s) * t ^ (-s) := by rw [h4, one_mul]
          _ = 2 ^ s * (2 ^ (-s) * t ^ (-s)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
      have hpe' := hpe t ht
      have hexp : Real.exp (-((1 / 2 - Real.exp (-1)) * t)) ≤ K' * (1 + t) ^ (-a) := by
        have : Real.exp (-((1 / 2 - Real.exp (-1)) * t)) = ((1 + t) ^ a * Real.exp (-((1 / 2 - Real.exp (-1)) * t))) * (1 + t) ^ (-a) := by
          have h5 : (1 + t) ^ a * (1 + t) ^ (-a) = 1 := by rw [← Real.rpow_add h1t]; simp
          calc Real.exp (-((1 / 2 - Real.exp (-1)) * t))
              = Real.exp (-((1 / 2 - Real.exp (-1)) * t)) * ((1 + t) ^ a * (1 + t) ^ (-a)) := by
                rw [h5, mul_one]
            _ = _ := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right hpe' (by positivity)
      have hcomb : (1 + t) ^ (-s) * (1 + t) ^ (-a) = (1 + t) ^ (-(s + a)) := by
        rw [← Real.rpow_add h1t]; congr 1; ring
      calc T ≤ K * t ^ (-s) * Real.exp (-((1 / 2 - Real.exp (-1)) * t)) := hT2
        _ ≤ K * (2 ^ s * (1 + t) ^ (-s)) * (K' * (1 + t) ^ (-a)) := by
            gcongr
        _ = (K * 2 ^ s * K') * ((1 + t) ^ (-s) * (1 + t) ^ (-a)) := by ring
        _ = (K * 2 ^ s * K') * (1 + t) ^ (-(s + a)) := by rw [hcomb]
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hZt := (hZ t ht).2
  have hcomb2 : (1 + t) ^ (-a) * (1 + t) ^ (-s) = (1 + t) ^ (-(s + a)) := by
    rw [← Real.rpow_add h1t]; congr 1; ring
  calc dampedPoissonSum p a t ≤ (2 ^ a * (1 + t) ^ (-a)) * poissonPowSum p t + T := hmain
    _ ≤ (2 ^ a * (1 + t) ^ (-a)) * (CZ * (1 + t) ^ (-s)) +
        max (K * 2 ^ s * K') (2 ^ (s + a)) * (1 + t) ^ (-(s + a)) := by
        gcongr
    _ = (2 ^ a * CZ + max (K * 2 ^ s * K') (2 ^ (s + a))) * (1 + t) ^ (-(s + a)) := by
        rw [← hcomb2]; ring

lemma dampedPoissonSum_lower {p a : ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 ≤ t →
      c * (1 + t) ^ (-((p - 1) / 2 + a)) ≤ dampedPoissonSum p a t := by
  obtain ⟨cw, hcw, hwin⟩ := poissonPow_weighted_lower hp
  set s : ℝ := (p - 1) / 2 with hs
  have hs0 : 0 ≤ s := by rw [hs]; linarith
  refine ⟨min (cw * 3 ^ (-a)) (Real.exp (-(p * 4))), lt_min (by positivity) (Real.exp_pos _),
    fun t ht => ?_⟩
  have h1t : (0 : ℝ) < 1 + t := by linarith
  have hE : (1 + t) ^ (-(s + a)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have hEpos : 0 < (1 + t) ^ (-(s + a)) := by positivity
  rcases le_or_gt 4 t with h4 | h4
  · have ht0 : 0 < t := by linarith
    set g : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1) ^ a with hg
    have hg0 : ∀ j, 0 ≤ g j := fun j => by simp only [hg]; positivity
    have hg1 : ∀ j, g j ≤ 1 := fun j => by
      simp only [hg]
      have := Real.one_le_rpow (by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)] : (1 : ℝ) ≤ (j : ℝ) + 1) ha
      exact div_le_one_of_le₀ this (by linarith)
    have hsq : Real.sqrt t ≤ t / 2 := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    have hgγ : ∀ j : ℕ, |(j : ℝ) - t| ≤ Real.sqrt t → (3 * t) ^ (-a) ≤ g j := by
      intro j hj
      have hj2 : (j : ℝ) ≤ t + Real.sqrt t := by
        have := (abs_le.1 hj).2; linarith
      have hjle : (j : ℝ) + 1 ≤ 3 * t := by linarith
      simp only [hg]
      rw [Real.rpow_neg (by positivity), ← one_div]
      exact one_div_le_one_div_of_le (by positivity)
        (Real.rpow_le_rpow (by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]) hjle ha)
    have hw := hwin t h4 g _ (by positivity) hg0 hg1 hgγ
    have hrel : dampedPoissonSum p a t = ∑' j : ℕ, poissonTerm t j ^ p * g j := by
      unfold dampedPoissonSum; refine tsum_congr fun j => ?_
      simp only [hg]; ring
    rw [hrel]
    have h3t : (3 * t) ^ (-a) = 3 ^ (-a) * t ^ (-a) := Real.mul_rpow (by norm_num) ht0.le
    have hcomb : t ^ (-a) * t ^ (-s) = t ^ (-(s + a)) := by
      rw [← Real.rpow_add ht0]; congr 1; ring
    have hmono : (1 + t) ^ (-(s + a)) ≤ t ^ (-(s + a)) :=
      Real.rpow_le_rpow_of_nonpos ht0 (by linarith) (by linarith)
    calc min (cw * 3 ^ (-a)) (Real.exp (-(p * 4))) * (1 + t) ^ (-(s + a))
        ≤ (cw * 3 ^ (-a)) * t ^ (-(s + a)) :=
          mul_le_mul (min_le_left _ _) hmono hEpos.le (by positivity)
      _ = cw * ((3 * t) ^ (-a) * t ^ (-s)) := by rw [h3t, ← hcomb]; ring
      _ ≤ _ := hw
  · -- t < 4: use the j = 0 term
    have hsm := dampedTerm_summable (p := p) (a := a) hp ha ht
    have h0 : poissonTerm t 0 ^ p / (((0 : ℕ) : ℝ) + 1) ^ a = Real.exp (-(p * t)) := by
      simp only [poissonTerm, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one,
        Nat.cast_zero, zero_add, Real.one_rpow]
      rw [← Real.exp_mul]; congr 1; ring
    have hle : poissonTerm t 0 ^ p / (((0 : ℕ) : ℝ) + 1) ^ a ≤ dampedPoissonSum p a t :=
      hsm.le_tsum 0 (fun j _ => by have := poissonTerm_nonneg t ht j; positivity)
    rw [h0] at hle
    have hex : Real.exp (-(p * 4)) ≤ Real.exp (-(p * t)) := Real.exp_le_exp.2 (by nlinarith)
    calc min (cw * 3 ^ (-a)) (Real.exp (-(p * 4))) * (1 + t) ^ (-(s + a))
        ≤ Real.exp (-(p * 4)) * 1 :=
          mul_le_mul (min_le_right _ _) hE hEpos.le (Real.exp_pos _).le
      _ ≤ Real.exp (-(p * t)) := by rw [mul_one]; exact hex
      _ ≤ _ := hle



/-! ### Part (2): damping estimate -/

open scoped ContDiff

/-- `(1+t)^p` is comparable to `1 + r^2`, with `t = (b|r|)^{2/p}`. -/
lemma one_add_t_pow_p_bounds {p b : ℝ} (hp : 2 < p) (hb : 0 < b) (r : ℝ) :
    min 1 (b ^ 2) / 2 * (1 + r ^ 2) ≤ (1 + (b * |r|) ^ (2 / p)) ^ p ∧
      (1 + (b * |r|) ^ (2 / p)) ^ p ≤ 2 ^ p * max 1 (b ^ 2) * (1 + r ^ 2) := by
  have hp0 : 0 < p := by linarith
  have hu : 0 ≤ b * |r| := by positivity
  set t := (b * |r|) ^ (2 / p) with ht
  have ht0 : 0 ≤ t := Real.rpow_nonneg hu _
  have htp : t ^ p = (b * |r|) ^ 2 := by
    rw [ht, ← Real.rpow_mul hu]
    have : 2 / p * p = 2 := by field_simp
    rw [this]; exact_mod_cast Real.rpow_two _
  have hbr : (b * |r|) ^ 2 = b ^ 2 * r ^ 2 := by rw [mul_pow, sq_abs]
  have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
  have hm1 : min 1 (b ^ 2) ≤ 1 := min_le_left _ _
  have hm2 : min 1 (b ^ 2) ≤ b ^ 2 := min_le_right _ _
  have hM1 : (1 : ℝ) ≤ max 1 (b ^ 2) := le_max_left _ _
  have hM2 : b ^ 2 ≤ max 1 (b ^ 2) := le_max_right _ _
  have hmpos : 0 < min 1 (b ^ 2) := lt_min one_pos (by positivity)
  constructor
  · have h1 : 1 ≤ (1 + t) ^ p := Real.one_le_rpow (by linarith) hp0.le
    have h2 : t ^ p ≤ (1 + t) ^ p := Real.rpow_le_rpow ht0 (by linarith) hp0.le
    rw [htp, hbr] at h2
    nlinarith [mul_nonneg hmpos.le hr2, mul_le_mul_of_nonneg_right hm2 hr2,
      mul_le_mul_of_nonneg_right hm1 hr2]
  · have h2p : (1 : ℝ) ≤ 2 ^ p := Real.one_le_rpow (by norm_num) hp0.le
    rcases le_or_gt t 1 with h | h
    · have : (1 + t) ^ p ≤ 2 ^ p := Real.rpow_le_rpow (by linarith) (by linarith) hp0.le
      have h3 : (1 : ℝ) ≤ max 1 (b ^ 2) * (1 + r ^ 2) := by nlinarith
      calc (1 + t) ^ p ≤ 2 ^ p * 1 := by linarith
        _ ≤ 2 ^ p * (max 1 (b ^ 2) * (1 + r ^ 2)) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = _ := by ring
    · have h3 : (1 + t) ^ p ≤ (2 * t) ^ p := Real.rpow_le_rpow (by linarith) (by linarith) hp0.le
      rw [Real.mul_rpow (by norm_num) ht0, htp, hbr] at h3
      have h4 : b ^ 2 * r ^ 2 ≤ max 1 (b ^ 2) * (1 + r ^ 2) := by nlinarith [mul_nonneg hr2 (sub_nonneg.2 hM2)]
      calc (1 + t) ^ p ≤ 2 ^ p * (b ^ 2 * r ^ 2) := h3
        _ ≤ 2 ^ p * (max 1 (b ^ 2) * (1 + r ^ 2)) :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = _ := by ring

lemma damping_conversion {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {a : ℝ} (ha : 0 ≤ a) :
    ∃ κ1 κ2 : ℝ, 0 < κ1 ∧ 0 < κ2 ∧ ∀ r : ℝ,
      κ1 * Real.sqrt (1 + r ^ 2) ^ (-(2 * a / p)) ≤ (1 + (b * |r|) ^ (2 / p)) ^ (-a) ∧
      (1 + (b * |r|) ^ (2 / p)) ^ (-a) ≤ κ2 * Real.sqrt (1 + r ^ 2) ^ (-(2 * a / p)) := by
  have hp0 : 0 < p := by linarith
  set m1 : ℝ := min 1 (b ^ 2) / 2 with hm1
  set m2 : ℝ := 2 ^ p * max 1 (b ^ 2) with hm2
  have hm1pos : 0 < m1 := by rw [hm1]; have : 0 < min 1 (b ^ 2) := lt_min one_pos (by positivity); positivity
  have hm2pos : 0 < m2 := by rw [hm2]; positivity
  refine ⟨m2 ^ (-(a / p)), m1 ^ (-(a / p)), by positivity, by positivity, fun r => ?_⟩
  obtain ⟨hl, hu⟩ := one_add_t_pow_p_bounds hp hb r
  set t := (b * |r|) ^ (2 / p)
  have ht0 : 0 ≤ t := Real.rpow_nonneg (by positivity) _
  have hL : 0 < 1 + r ^ 2 := by positivity
  have hsq : Real.sqrt (1 + r ^ 2) ^ (-(2 * a / p)) = (1 + r ^ 2) ^ (-(a / p)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL.le]; congr 1; ring
  have hid : (1 + t) ^ (-a) = ((1 + t) ^ p) ^ (-(a / p)) := by
    rw [← Real.rpow_mul (by linarith)]; congr 1; field_simp
  rw [hsq, hid]
  have hneg : -(a / p) ≤ 0 := by
    have : 0 ≤ a / p := by positivity
    linarith
  constructor
  · have := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (1 + t) ^ p) hu hneg
    rw [Real.mul_rpow hm2pos.le hL.le] at this
    exact this
  · have hpos : 0 < m1 * (1 + r ^ 2) := by positivity
    have := Real.rpow_le_rpow_of_nonpos hpos hl hneg
    rw [Real.mul_rpow hm1pos.le hL.le] at this
    exact this

lemma damping_two_sided {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {a : ℝ} (ha : 0 ≤ a) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ r : ℝ,
      c * (factorialSymbol p b r * Real.sqrt (1 + r ^ 2) ^ (-(2 * a / p)))
          ≤ ∑' j : ℕ, factorialWeight p b j * r ^ (2 * j) / ((j : ℝ) + 1) ^ a ∧
      (∑' j : ℕ, factorialWeight p b j * r ^ (2 * j) / ((j : ℝ) + 1) ^ a) ≤
        C * (factorialSymbol p b r * Real.sqrt (1 + r ^ 2) ^ (-(2 * a / p))) := by
  have hp1 : 1 ≤ p := by linarith
  obtain ⟨cz, CZ, hcz, hCZ, hZ⟩ := poissonPowSum_two_sided hp1
  obtain ⟨CA, hCA, hup⟩ := dampedPoissonSum_upper hp1 ha
  obtain ⟨cA, hcA, hlo⟩ := dampedPoissonSum_lower hp1 ha
  obtain ⟨κ1, κ2, hκ1, hκ2, hconv⟩ := damping_conversion hp hb ha
  refine ⟨cA * κ1 / CZ, CA * κ2 / cz, by positivity, by positivity, fun r => ?_⟩
  set t := (b * |r|) ^ (2 / p) with ht
  have ht0 : 0 ≤ t := Real.rpow_nonneg (by positivity) _
  set Λ := Real.sqrt (1 + r ^ 2) ^ (-(2 * a / p)) with hΛ
  have hΛ0 : 0 < Λ := by positivity
  have hE := Real.exp_pos (p * t)
  have hF : factorialSymbol p b r = Real.exp (p * t) * poissonPowSum p t :=
    factorialSymbol_eq_exp_mul_tsum (by linarith) hb r
  have hD : (∑' j : ℕ, factorialWeight p b j * r ^ (2 * j) / ((j : ℝ) + 1) ^ a) =
      Real.exp (p * t) * dampedPoissonSum p a t := by
    unfold dampedPoissonSum
    rw [← tsum_mul_left]
    refine tsum_congr fun j => ?_
    rw [factorialWeight_mul_pow_eq (by linarith) hb r j, mul_div_assoc]
  rw [hD, hF]
  obtain ⟨hz1, hz2⟩ := hZ t ht0
  have hup' := hup t ht0
  have hlo' := hlo t ht0
  obtain ⟨hv1, hv2⟩ := hconv r
  have h1t : (0 : ℝ) < 1 + t := by linarith
  have hcomb : (1 + t) ^ (-((p - 1) / 2 + a)) = (1 + t) ^ (-((p - 1) / 2)) * (1 + t) ^ (-a) := by
    rw [← Real.rpow_add h1t]; congr 1; ring
  have hs0 : 0 < (1 + t) ^ (-((p - 1) / 2)) := by positivity
  have ha0 : 0 < (1 + t) ^ (-a) := by positivity
  have hZpos : 0 ≤ poissonPowSum p t := by
    have := poissonPowSum_ge_exp hp1 ht0
    exact (Real.exp_pos _).le.trans this
  constructor
  · -- lower
    have h1 : poissonPowSum p t / CZ ≤ (1 + t) ^ (-((p - 1) / 2)) := by
      rw [div_le_iff₀ hCZ]; linarith
    calc cA * κ1 / CZ * (Real.exp (p * t) * poissonPowSum p t * Λ)
        = Real.exp (p * t) * (cA * ((poissonPowSum p t / CZ) * (κ1 * Λ))) := by
          field_simp
      _ ≤ Real.exp (p * t) * (cA * ((1 + t) ^ (-((p - 1) / 2)) * (1 + t) ^ (-a))) := by
          gcongr
      _ = Real.exp (p * t) * (cA * (1 + t) ^ (-((p - 1) / 2 + a))) := by rw [hcomb]
      _ ≤ _ := by gcongr
  · -- upper
    have h1 : (1 + t) ^ (-((p - 1) / 2)) ≤ poissonPowSum p t / cz := by
      rw [le_div_iff₀ hcz]; linarith
    calc Real.exp (p * t) * dampedPoissonSum p a t
        ≤ Real.exp (p * t) * (CA * (1 + t) ^ (-((p - 1) / 2 + a))) := by gcongr
      _ = Real.exp (p * t) * (CA * ((1 + t) ^ (-((p - 1) / 2)) * (1 + t) ^ (-a))) := by
          rw [hcomb]
      _ ≤ Real.exp (p * t) * (CA * ((poissonPowSum p t / cz) * (κ2 * Λ))) := by
          gcongr
      _ = _ := by field_simp



/-! ### Target theorem thm:IN-SYMBOL-ESTIMATES -/

open scoped ContDiff

/-- `thm:IN-SYMBOL-ESTIMATES`. -/
theorem factorial_symbol_estimates {p b : ℝ} (hp : 2 < p) (hb : 0 < b) :
    -- (1)  F ≍ (1+b|r|)^{-(p-1)/p} exp(p (b|r|)^{2/p})
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ r : ℝ,
      c * ((1 + b * |r|) ^ (-((p - 1) / p)) * Real.exp (p * (b * |r|) ^ (2 / p)))
          ≤ factorialSymbol p b r ∧
      factorialSymbol p b r ≤
        C * ((1 + b * |r|) ^ (-((p - 1) / p)) * Real.exp (p * (b * |r|) ^ (2 / p)))) ∧
    -- (2)  ∑ ω_j r^{2j}/(j+1)^a ≍ F(r) ⟨r⟩^{-2a/p}, constants depend on (p,b,a)
    (∀ a : ℝ, 0 ≤ a → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ r : ℝ,
      c * (factorialSymbol p b r * Real.sqrt (1 + r ^ 2) ^ (-(2 * a / p)))
          ≤ ∑' j : ℕ, factorialWeight p b j * r ^ (2 * j) / ((j : ℝ) + 1) ^ a ∧
      (∑' j : ℕ, factorialWeight p b j * r ^ (2 * j) / ((j : ℝ) + 1) ^ a) ≤
        C * (factorialSymbol p b r * Real.sqrt (1 + r ^ 2) ^ (-(2 * a / p)))) ∧
    -- (3)  derivative estimate; C depends only on (p,b,B,η)
    (∀ B η : ℝ, 0 < B → 0 < η → ∃ C : ℝ, 1 ≤ C ∧
      ∀ (a : ℕ → ℝ) (S : ℝ → ℝ),
        (∀ j : ℕ, 0 ≤ a j ∧ a j ≤ B * factorialWeight p b j) →
        (∀ r : ℝ, η * factorialSymbol p b r ≤ S r) →
        -- smoothness of A, so that A^{(k)} is the genuine derivative
        ContDiff ℝ ∞ (evenSeries a) ∧
        -- the bound for A itself (m = 0 below) and for every coefficient tail (m ≥ 0)
        ∀ m : ℕ, ∀ k : ℕ, 1 ≤ k → ∀ r : ℝ, 0 ≤ r →
          0 ≤ iteratedDeriv k (evenSeries (fun j => if m ≤ j then a j else 0)) r ∧
          iteratedDeriv k (evenSeries (fun j => if m ≤ j then a j else 0)) r ≤
            C ^ (k + 1) * S r *
              (max (max 1 r) ((k : ℝ) ^ (p / 2))) ^ (-((k : ℝ) * (1 - 2 / p)))) ∧
    -- (4)  fixed polynomials are o(F) at real infinity
    (∀ P : Polynomial ℝ,
      (fun r : ℝ => P.eval r) =o[cocompact ℝ] (fun r : ℝ => factorialSymbol p b r)) := by
  refine ⟨factorialSymbol_two_sided hp hb, fun a ha => damping_two_sided hp hb ha,
    fun B η hB hη => ?_, fun P => polynomial_isLittleO_factorialSymbol hp hb P⟩
  obtain ⟨C, hC1, hC⟩ := derivative_estimate_core hp hb hB hη
  refine ⟨C, hC1, fun a S ha hS => ⟨(hC a S ha hS).1, fun m k hk r hr => ?_⟩⟩
  have ha' : ∀ j : ℕ, 0 ≤ (fun j => if m ≤ j then a j else 0) j ∧
      (fun j => if m ≤ j then a j else 0) j ≤ B * factorialWeight p b j := by
    intro j
    by_cases hj : m ≤ j
    · simpa [hj] using ha j
    · have := factorialWeight_nonneg p b j
      simp only [hj, if_false]
      exact ⟨le_rfl, by positivity⟩
  exact (hC _ S ha' hS).2 k hk r hr


end NlsGge.Signed
