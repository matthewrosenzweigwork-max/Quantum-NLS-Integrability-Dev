import LiebLiniger.FixedPeriod.Conditional.Nls004Defs
import LiebLiniger.FixedPeriod.Conditional.Nls004G01

/-!
# NLS-004 G07 (repaired): reservation coefficients, scalar margins and product (SUPPORT-ONLY)

REPAIR of the reviewed module `Nls004G07` (commit b103915b4; Sol review NEEDS_MORE): same statements and proofs,
except that the duplicate `V_pos` is removed (the accepted `Nls004G01.V_pos lo up b hlo hlu d r` is reused), and the
`d`-uniform product bound `product_bound_uniform` is added at the end.

Scalar part of `nls004-gap/TASKS.md` G07 for fixed `b > 0` and `d : BoundedCoefficients lo up`.
Not in scope here (needs G05): the finite-energy split `E_V u = E_Vstar u + eta * E_B u`.

* `eta b lo up = lo/(4*up*b^2)`;
* `dstar b d j = d_j - eta*b^2*d_(j+1)/(j+1)^4` (over `d.val`);
* `reservedB b d r = Σ_j alpha_(j+1) r^(2j)`, a `tsum` taken after `alphaShift_summable`,
  with `alpha = Nls004.alpha b d.val`.

Only `d.property` (`0 < lo`, `lo ≤ d_j ≤ up`) is used; no bound on the geometric coefficients is
asserted. `V`, `rate`, `alpha` are the frozen aliases of `Nls004Defs`. The modes are `|n| ≤ N`.
Key identities: `V b c r = alpha b c 0 + r^2 * reservedB b d r`, and the termwise comparison
`4 * eta * alpha_(j+1) ≤ alpha_j`, which uses `4 * eta * b^2 = lo/up`.
-/

set_option autoImplicit false
noncomputable section

namespace LiebLiniger.FixedPeriod.Conditional.Nls004

open NlsGge NlsGge.Weights NlsGge.Pilot

/-- `eta = lo/(4*up*b^2)`. -/
def eta (b lo up : ℝ) : ℝ := lo / (4 * up * b ^ 2)

/-- Reserved numerators `dstar_j = d_j - eta*b^2*d_(j+1)/(j+1)^4`. -/
def dstar {lo up : ℝ} (b : ℝ) (d : BoundedCoefficients lo up) (j : ℕ) : ℝ :=
  d.val j - eta b lo up * b ^ 2 * d.val (j + 1) / ((j + 1 : ℕ) : ℝ) ^ 4

/-- Finite mode set `|n| ≤ N`. -/
def modes (N : ℕ) : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)

lemma alpha_nonneg' {lo up : ℝ} (d : BoundedCoefficients lo up) (b : ℝ) (j : ℕ) :
    0 ≤ alpha b d.val j := by
  unfold alpha
  have hb : 0 ≤ b ^ (2 * j) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg b) j
  exact div_nonneg (mul_nonneg ((d.property.1).le.trans (d.property.2.2 j).1) hb) (by positivity)

lemma pow_two_mul_nonneg (r : ℝ) (j : ℕ) : 0 ≤ r ^ (2 * j) := by
  rw [pow_mul]; exact pow_nonneg (sq_nonneg r) j

lemma eta_pos {lo up : ℝ} (b : ℝ) (hb : 0 < b) (hlo : 0 < lo) (hup : 0 < up) :
    0 < eta b lo up :=
  div_pos hlo (mul_pos (mul_pos (by norm_num) hup) (pow_pos hb 2))

/-- Termwise comparison: `4*eta*alpha_(j+1) ≤ alpha_j`, because `4*eta*b^2 = lo/up`,
`d_(j+1) ≤ up`, `lo ≤ d_j` and `(j+1)^4 ≥ 1`. -/
lemma four_eta_alpha_succ_le {lo up : ℝ} (d : BoundedCoefficients lo up) {b : ℝ} (hb : 0 < b)
    (j : ℕ) : 4 * eta b lo up * alpha b d.val (j + 1) ≤ alpha b d.val j := by
  have hlo : 0 < lo := d.property.1
  have hup : 0 < up := lt_of_lt_of_le hlo d.property.2.1
  have hF : ((Nat.factorial (j + 1) : ℕ) : ℝ) = ((j : ℝ) + 1) * ((Nat.factorial j : ℕ) : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hb2 : b ^ (2 * (j + 1)) = b ^ 2 * b ^ (2 * j) := by ring
  have hX : 0 < b ^ (2 * j) := pow_pos hb _
  have hF0 : 0 < ((Nat.factorial j : ℕ) : ℝ) ^ 4 :=
    pow_pos (by exact_mod_cast Nat.factorial_pos j) 4
  have hK : (1 : ℝ) ≤ ((j : ℝ) + 1) ^ 4 := one_le_pow₀ (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
  have hdj : lo ≤ d.val j := (d.property.2.2 j).1
  have hdj1 : d.val (j + 1) ≤ up := (d.property.2.2 (j + 1)).2
  have hkey : lo * d.val (j + 1) ≤ d.val j * up * ((j : ℝ) + 1) ^ 4 := by
    have h1 : lo * d.val (j + 1) ≤ lo * up := mul_le_mul_of_nonneg_left hdj1 hlo.le
    have h2 : lo * up ≤ d.val j * up := mul_le_mul_of_nonneg_right hdj hup.le
    have h3 : d.val j * up ≤ d.val j * up * ((j : ℝ) + 1) ^ 4 :=
      le_mul_of_one_le_right (mul_nonneg (hlo.le.trans hdj) hup.le) hK
    linarith
  have e1 : 4 * eta b lo up * alpha b d.val (j + 1) =
      lo * d.val (j + 1) * b ^ (2 * j) / (up * (((j : ℝ) + 1) ^ 4 *
        ((Nat.factorial j : ℕ) : ℝ) ^ 4)) := by
    unfold eta alpha
    rw [hF, hb2, mul_pow]
    have hbne : b ^ 2 ≠ 0 := (pow_pos hb 2).ne'
    have hupne : up ≠ 0 := hup.ne'
    have hF0ne : ((Nat.factorial j : ℕ) : ℝ) ^ 4 ≠ 0 := hF0.ne'
    field_simp
  have e2 : alpha b d.val j = d.val j * b ^ (2 * j) / ((Nat.factorial j : ℕ) : ℝ) ^ 4 := rfl
  rw [e1, e2, div_le_div_iff₀ (mul_pos hup (mul_pos (by positivity) hF0)) hF0]
  have h := mul_le_mul_of_nonneg_right hkey (le_of_lt (mul_pos hX hF0))
  nlinarith [h]

/-- `alpha_j r^(2j)` is summable: it is the `weightTerm` of `d` at `b*r`. -/
lemma alpha_summable' {lo up : ℝ} (d : BoundedCoefficients lo up) (b r : ℝ) :
    Summable (fun j : ℕ => alpha b d.val j * r ^ (2 * j)) := by
  have hs := weightTerm_summable lo up d.val d.property.1 (fun j => (d.property.2.2 j).1)
    (fun j => (d.property.2.2 j).2) (b * r)
  refine hs.congr (fun j => ?_)
  unfold weightTerm coefficient alpha
  rw [mul_pow]
  ring

/-- The shifted series is summable: its terms are dominated by `(4*eta)⁻¹` times those of `alpha`. -/
lemma alphaShift_summable {lo up : ℝ} (d : BoundedCoefficients lo up) {b : ℝ} (hb : 0 < b)
    (r : ℝ) : Summable (fun j : ℕ => alpha b d.val (j + 1) * r ^ (2 * j)) := by
  have hη : 0 < 4 * eta b lo up :=
    mul_pos (by norm_num) (eta_pos b hb d.property.1 (lt_of_lt_of_le d.property.1 d.property.2.1))
  refine Summable.of_nonneg_of_le
    (fun j => mul_nonneg (alpha_nonneg' d b (j + 1)) (pow_two_mul_nonneg r j))
    (fun j => ?_) ((alpha_summable' d b r).mul_left (4 * eta b lo up)⁻¹)
  have h := mul_le_mul_of_nonneg_right (four_eta_alpha_succ_le d hb j) (pow_two_mul_nonneg r j)
  rw [inv_mul_eq_div, le_div_iff₀ hη]
  linarith [h]

/-- The shifted symbol `B r = Σ_j alpha_(j+1) r^(2j)`; defined only after `alphaShift_summable`. -/
def reservedB {lo up : ℝ} (b : ℝ) (d : BoundedCoefficients lo up) (r : ℝ) : ℝ :=
  ∑' j : ℕ, alpha b d.val (j + 1) * r ^ (2 * j)

/-- The symbol as a series over the original coefficients. -/
lemma V_eq_tsum_alpha {lo up : ℝ} (d : BoundedCoefficients lo up) (b r : ℝ) :
    V b d.val r = ∑' j : ℕ, alpha b d.val j * r ^ (2 * j) := by
  show ∑' j : ℕ, weightTerm d.val (b * r) j = _
  refine tsum_congr (fun j => ?_)
  unfold weightTerm coefficient alpha
  rw [mul_pow]
  ring

/-- Splitting off the zero mode: `V(r) = alpha_0 + r^2 * B(r)`. -/
lemma V_eq_alpha_zero_add {lo up : ℝ} (d : BoundedCoefficients lo up) (b r : ℝ) :
    V b d.val r = alpha b d.val 0 + r ^ 2 * reservedB b d r := by
  have hfun : ∀ j : ℕ, alpha b d.val (j + 1) * r ^ (2 * (j + 1)) =
      r ^ 2 * (alpha b d.val (j + 1) * r ^ (2 * j)) := fun j => by ring
  rw [V_eq_tsum_alpha, (alpha_summable' d b r).tsum_eq_zero_add, reservedB, ← tsum_mul_left]
  simp only [hfun, mul_zero, pow_zero, mul_one]

lemma reservedB_nonneg {lo up : ℝ} (d : BoundedCoefficients lo up) (b : ℝ) (r : ℝ) :
    0 ≤ reservedB b d r :=
  tsum_nonneg (fun j => mul_nonneg (alpha_nonneg' d b (j + 1)) (pow_two_mul_nonneg r j))

/-- `4 * eta * B(r) ≤ V(r)`, termwise in the same powers `r^(2j)`. -/
lemma four_eta_reservedB_le {lo up : ℝ} (d : BoundedCoefficients lo up) {b : ℝ} (hb : 0 < b)
    (r : ℝ) : 4 * eta b lo up * reservedB b d r ≤ V b d.val r := by
  rw [V_eq_tsum_alpha, reservedB, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun j => ?_) ((alphaShift_summable d hb r).mul_left _)
    (alpha_summable' d b r)
  calc 4 * eta b lo up * (alpha b d.val (j + 1) * r ^ (2 * j))
      = (4 * eta b lo up * alpha b d.val (j + 1)) * r ^ (2 * j) := by ring
    _ ≤ alpha b d.val j * r ^ (2 * j) :=
      mul_le_mul_of_nonneg_right (four_eta_alpha_succ_le d hb j) (pow_two_mul_nonneg r j)

/-- Pointwise margin at any real frequency `r`: `0 ≤ eta*B(r)/V(r) ≤ 1/4`. -/
lemma margin_scalar {lo up : ℝ} (d : BoundedCoefficients lo up) {b : ℝ} (hb : 0 < b) (r : ℝ) :
    0 ≤ eta b lo up * reservedB b d r / V b d.val r ∧
      eta b lo up * reservedB b d r / V b d.val r ≤ 1 / 4 := by
  have ha := V_pos lo up b d.property.1 d.property.2.1 d r
  have hη := eta_pos b hb d.property.1 (lt_of_lt_of_le d.property.1 d.property.2.1)
  have hB := reservedB_nonneg d b r
  have h4 := four_eta_reservedB_le d hb r
  refine ⟨div_nonneg (mul_nonneg hη.le hB) ha.le, ?_⟩
  rw [div_le_iff₀ ha]
  linarith

/-- The same margin at the modes `r = 2*pi*n`, written with the frozen `rate`. -/
lemma margin_mode {lo up : ℝ} (d : BoundedCoefficients lo up) {b : ℝ} (hb : 0 < b) (n : ℤ) :
    0 ≤ eta b lo up * reservedB b d (2 * Real.pi * (n : ℝ)) / rate b d.val n ∧
      eta b lo up * reservedB b d (2 * Real.pi * (n : ℝ)) / rate b d.val n ≤ 1 / 4 :=
  margin_scalar d hb (2 * Real.pi * (n : ℝ))

/-- Summability of the margins over `n : ℤ`. The zero mode is a single term; for `n ≠ 0` the
margin is at most `eta / (2*pi*n)^2`, because `(2*pi*n)^2 * B ≤ V` by `V_eq_alpha_zero_add`. -/
theorem summable_margin {lo up : ℝ} (d : BoundedCoefficients lo up) {b : ℝ} (hb : 0 < b) :
    Summable (fun n : ℤ => eta b lo up * reservedB b d (2 * Real.pi * (n : ℝ)) / rate b d.val n) := by
  have hη := eta_pos b hb d.property.1 (lt_of_lt_of_le d.property.1 d.property.2.1)
  have hg : Summable (fun n : ℤ => eta b lo up / (2 * Real.pi) ^ 2 * (1 / (n : ℝ) ^ 2)) :=
    (Real.summable_one_div_int_pow (p := 2)).mpr one_lt_two |>.mul_left _
  refine Summable.of_norm_bounded_eventually hg ?_
  filter_upwards [Filter.eventually_cofinite_ne 0] with n hn
  have hm := margin_mode d hb n
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hr0 : 2 * Real.pi * (n : ℝ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hn'
  have hr2 : 0 < (2 * Real.pi * (n : ℝ)) ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hr0))
  have ha : 0 < rate b d.val n := V_pos lo up b d.property.1 d.property.2.1 d _
  have hle : (2 * Real.pi * (n : ℝ)) ^ 2 * reservedB b d (2 * Real.pi * (n : ℝ)) ≤
      rate b d.val n := by
    have h0 := alpha_nonneg' d b 0
    have hs := V_eq_alpha_zero_add d b (2 * Real.pi * (n : ℝ))
    change V b d.val (2 * Real.pi * (n : ℝ)) = _ at hs
    change V b d.val (2 * Real.pi * (n : ℝ)) ≥ _
    linarith
  rw [Real.norm_of_nonneg hm.1]
  calc eta b lo up * reservedB b d (2 * Real.pi * (n : ℝ)) / rate b d.val n
      ≤ eta b lo up / (2 * Real.pi * (n : ℝ)) ^ 2 := by
        rw [div_le_div_iff₀ ha hr2]
        nlinarith [mul_le_mul_of_nonneg_left hle hη.le]
    _ = eta b lo up / (2 * Real.pi) ^ 2 * (1 / (n : ℝ) ^ 2) := by ring

/-- For real `a > 0` and `0 ≤ x/a ≤ 1/4`: `a/(a-x)` is nonnegative and at most `exp(2*(x/a))`. -/
lemma ratio_le_exp {a x : ℝ} (ha : 0 < a) (h0 : 0 ≤ x / a) (h1 : x / a ≤ 1 / 4) :
    0 ≤ a / (a - x) ∧ a / (a - x) ≤ Real.exp (2 * (x / a)) := by
  have hx : x = x / a * a := (div_mul_cancel₀ x ha.ne').symm
  set t := x / a with ht
  have hpos : 0 < a - x := by
    rw [hx]
    nlinarith [mul_pos ha (by linarith : (0 : ℝ) < 1 - t)]
  refine ⟨div_nonneg ha.le hpos.le, ?_⟩
  have hfac : a / (a - x) ≤ 1 + 2 * t := by
    rw [div_le_iff₀ hpos, hx]
    nlinarith [mul_nonneg (mul_nonneg ha.le h0) (by linarith : (0 : ℝ) ≤ 1 - 2 * t)]
  exact hfac.trans (by linarith [Real.add_one_le_exp (2 * t)])

/-- Uniform product bound over the modes `|n| ≤ N`, via `a/(a-eta*B) ≤ exp(2*margin_n)` and
summability of the margins. -/
theorem product_bound {lo up : ℝ} (d : BoundedCoefficients lo up) {b : ℝ} (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
      ∏ n ∈ modes N, rate b d.val n /
        (rate b d.val n - eta b lo up * reservedB b d (2 * Real.pi * (n : ℝ))) ≤ C := by
  refine ⟨Real.exp (2 * ∑' n : ℤ, eta b lo up * reservedB b d (2 * Real.pi * (n : ℝ)) /
    rate b d.val n), Real.exp_pos _, fun N => ?_⟩
  have hf : ∀ n : ℤ, 0 ≤ rate b d.val n /
        (rate b d.val n - eta b lo up * reservedB b d (2 * Real.pi * (n : ℝ))) ∧
      rate b d.val n /
        (rate b d.val n - eta b lo up * reservedB b d (2 * Real.pi * (n : ℝ))) ≤
        Real.exp (2 * (eta b lo up * reservedB b d (2 * Real.pi * (n : ℝ)) / rate b d.val n)) :=
    fun n => ratio_le_exp (V_pos lo up b d.property.1 d.property.2.1 d _) (margin_mode d hb n).1
      (margin_mode d hb n).2
  calc ∏ n ∈ modes N, rate b d.val n /
        (rate b d.val n - eta b lo up * reservedB b d (2 * Real.pi * (n : ℝ)))
      ≤ ∏ n ∈ modes N, Real.exp (2 * (eta b lo up * reservedB b d (2 * Real.pi * (n : ℝ)) /
          rate b d.val n)) := Finset.prod_le_prod₀ (fun n _ => (hf n).1) (fun n _ => (hf n).2)
    _ = Real.exp (∑ n ∈ modes N, 2 * (eta b lo up * reservedB b d (2 * Real.pi * (n : ℝ)) /
          rate b d.val n)) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (2 * ∑' n : ℤ, eta b lo up * reservedB b d (2 * Real.pi * (n : ℝ)) /
          rate b d.val n) := by
        apply Real.exp_le_exp.mpr
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left
          ((summable_margin d hb).sum_le_tsum _ (fun n _ => (margin_mode d hb n).1)) (by norm_num)

/-- Reserved numerators stay in `[3*lo/4, up]`. -/
theorem dstar_bounds {lo up : ℝ} (d : BoundedCoefficients lo up) {b : ℝ} (hb : 0 < b) (j : ℕ) :
    3 * lo / 4 ≤ dstar b d j ∧ dstar b d j ≤ up := by
  have hlo : 0 < lo := d.property.1
  have hlu : lo ≤ up := d.property.2.1
  have hup : 0 < up := lt_of_lt_of_le hlo hlu
  have hupne : up ≠ 0 := hup.ne'
  have hbne : b ^ 2 ≠ 0 := (pow_pos hb 2).ne'
  have hηb : eta b lo up * b ^ 2 = lo / (4 * up) := by
    unfold eta
    field_simp
  have hK : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) ^ 4 := one_le_pow₀ (by norm_cast; omega)
  have hK0 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) ^ 4 := by linarith
  have hd1 := d.property.2.2 (j + 1)
  have hT0 : 0 ≤ eta b lo up * b ^ 2 * d.val (j + 1) / ((j + 1 : ℕ) : ℝ) ^ 4 := by
    rw [hηb]
    exact div_nonneg (mul_nonneg (div_nonneg hlo.le (by linarith)) (by linarith [hd1.1])) hK0.le
  have hT : eta b lo up * b ^ 2 * d.val (j + 1) / ((j + 1 : ℕ) : ℝ) ^ 4 ≤ lo / 4 := by
    rw [hηb, div_le_iff₀ hK0]
    have h1 : lo / (4 * up) * d.val (j + 1) ≤ lo / (4 * up) * up :=
      mul_le_mul_of_nonneg_left hd1.2 (div_nonneg hlo.le (by linarith))
    have h2 : lo / (4 * up) * up = lo / 4 := by
      field_simp
    have h3 : lo / 4 ≤ lo / 4 * ((j + 1 : ℕ) : ℝ) ^ 4 :=
      le_mul_of_one_le_right (by linarith) hK
    linarith
  have hdj := d.property.2.2 j
  unfold dstar
  constructor <;> linarith [hdj.1, hdj.2]

/-- `d`-independent majorant of the margins: `1/4` at the zero mode, `eta/(2*pi)^2 * (1/n^2)` for `n ≠ 0`
(the second summand is `0` at `n = 0` because `1/(0:ℝ)^2 = 0`). It depends only on `b, lo, up`. -/
def marginMajorant (b lo up : ℝ) (n : ℤ) : ℝ :=
  (if n = 0 then 1 / 4 else 0) + eta b lo up / (2 * Real.pi) ^ 2 * (1 / (n : ℝ) ^ 2)

lemma marginMajorant_nonneg {b lo up : ℝ} (hb : 0 < b) (hlo : 0 < lo) (hlu : lo ≤ up) (n : ℤ) :
    0 ≤ marginMajorant b lo up n := by
  have hη := eta_pos b hb hlo (lt_of_lt_of_le hlo hlu)
  unfold marginMajorant
  have h1 : (0 : ℝ) ≤ if n = 0 then 1 / 4 else 0 := by split_ifs <;> norm_num
  have h2 : 0 ≤ eta b lo up / (2 * Real.pi) ^ 2 * (1 / (n : ℝ) ^ 2) :=
    mul_nonneg (div_nonneg hη.le (sq_nonneg _)) (by positivity)
  linarith

/-- The majorant is summable over `ℤ`: a single term plus `eta/(2*pi)^2` times `Σ 1/n^2`
(`Real.summable_one_div_int_pow`, `p = 2`). -/
lemma summable_marginMajorant (b lo up : ℝ) : Summable (marginMajorant b lo up) :=
  (hasSum_ite_eq (0 : ℤ) (1 / 4 : ℝ)).summable.add
    ((Real.summable_one_div_int_pow (p := 2)).mpr one_lt_two |>.mul_left _)

/-- `d`-independent bound of each margin, for every `d` and every mode `n`:
`eta*B(2*pi*n)/a_n ≤ marginMajorant b lo up n`. At `n = 0` use the quarter bound; for `n ≠ 0` use
`(2*pi*n)^2 * B ≤ V` (the `j = 0` term of the series dropped). -/
lemma margin_mode_le_majorant {lo up : ℝ} (d : BoundedCoefficients lo up) {b : ℝ} (hb : 0 < b)
    (n : ℤ) :
    eta b lo up * reservedB b d (2 * Real.pi * (n : ℝ)) / rate b d.val n ≤
      marginMajorant b lo up n := by
  have hη := eta_pos b hb d.property.1 (lt_of_lt_of_le d.property.1 d.property.2.1)
  have hm := margin_mode d hb n
  by_cases hn : n = 0
  · subst hn
    have h := hm.2
    simpa [marginMajorant] using h
  · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have hr0 : 2 * Real.pi * (n : ℝ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hn'
    have hr2 : 0 < (2 * Real.pi * (n : ℝ)) ^ 2 :=
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hr0))
    have ha : 0 < rate b d.val n := V_pos lo up b d.property.1 d.property.2.1 d _
    have hle : (2 * Real.pi * (n : ℝ)) ^ 2 * reservedB b d (2 * Real.pi * (n : ℝ)) ≤
        rate b d.val n := by
      have h0 := alpha_nonneg' d b 0
      have hs := V_eq_alpha_zero_add d b (2 * Real.pi * (n : ℝ))
      change V b d.val (2 * Real.pi * (n : ℝ)) = _ at hs
      change V b d.val (2 * Real.pi * (n : ℝ)) ≥ _
      linarith
    calc eta b lo up * reservedB b d (2 * Real.pi * (n : ℝ)) / rate b d.val n
        ≤ eta b lo up / (2 * Real.pi * (n : ℝ)) ^ 2 := by
          rw [div_le_div_iff₀ ha hr2]
          nlinarith [mul_le_mul_of_nonneg_left hle hη.le]
      _ = marginMajorant b lo up n := by
          simp only [marginMajorant, hn, ite_false, zero_add]
          field_simp

/-- **`d`-uniform product bound** (needed by G10): for fixed `b, lo, up` the constant `C` is chosen
BEFORE `d` and `N`, and the finite product over `|n| ≤ N` of `a_n/(a_n - eta*B(2*pi*n))` is at most `C`.
`C = exp (2 * Σ' n, marginMajorant b lo up n)` is independent of `d`. -/
theorem product_bound_uniform (b lo up : ℝ) (hb : 0 < b) (hlo : 0 < lo) (hlu : lo ≤ up) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : BoundedCoefficients lo up) (N : ℕ),
      ∏ n ∈ modes N, rate b d.val n /
        (rate b d.val n - eta b lo up * reservedB b d (2 * Real.pi * (n : ℝ))) ≤ C := by
  refine ⟨Real.exp (2 * ∑' n : ℤ, marginMajorant b lo up n), Real.exp_pos _, fun d N => ?_⟩
  have hf : ∀ n : ℤ, 0 ≤ rate b d.val n /
        (rate b d.val n - eta b lo up * reservedB b d (2 * Real.pi * (n : ℝ))) ∧
      rate b d.val n /
        (rate b d.val n - eta b lo up * reservedB b d (2 * Real.pi * (n : ℝ))) ≤
        Real.exp (2 * (eta b lo up * reservedB b d (2 * Real.pi * (n : ℝ)) / rate b d.val n)) :=
    fun n => ratio_le_exp (V_pos lo up b hlo hlu d _) (margin_mode d hb n).1 (margin_mode d hb n).2
  calc ∏ n ∈ modes N, rate b d.val n /
        (rate b d.val n - eta b lo up * reservedB b d (2 * Real.pi * (n : ℝ)))
      ≤ ∏ n ∈ modes N, Real.exp (2 * (eta b lo up * reservedB b d (2 * Real.pi * (n : ℝ)) /
          rate b d.val n)) := Finset.prod_le_prod₀ (fun n _ => (hf n).1) (fun n _ => (hf n).2)
    _ = Real.exp (∑ n ∈ modes N, 2 * (eta b lo up * reservedB b d (2 * Real.pi * (n : ℝ)) /
          rate b d.val n)) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (2 * ∑' n : ℤ, marginMajorant b lo up n) := by
        apply Real.exp_le_exp.mpr
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        calc ∑ n ∈ modes N, eta b lo up * reservedB b d (2 * Real.pi * (n : ℝ)) / rate b d.val n
            ≤ ∑ n ∈ modes N, marginMajorant b lo up n :=
              Finset.sum_le_sum (fun n _ => margin_mode_le_majorant d hb n)
          _ ≤ ∑' n : ℤ, marginMajorant b lo up n :=
              (summable_marginMajorant b lo up).sum_le_tsum _
                (fun n _ => marginMajorant_nonneg hb hlo hlu n)

end LiebLiniger.FixedPeriod.Conditional.Nls004
