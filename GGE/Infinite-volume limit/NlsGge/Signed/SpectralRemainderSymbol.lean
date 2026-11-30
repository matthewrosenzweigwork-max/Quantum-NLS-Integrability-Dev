import NlsGge.InfiniteVolume.Fields.Weighted
import NlsGge.Signed.SymbolEstimates

/-!
# FP-03 ingredients free of gap objects: logarithmic derivative of a convex reference

For a convex reference `S = evenSeries sc` at `p > 2`, `b > 0` (with `ρ = 2/p`):
* `convex_symbol_deriv_bound`: `|S'(r)| ≤ C S(r) max(1,|r|)^{-(1-ρ)}`;
* `convex_symbol_logderiv_bound`: the same with `⟨r⟩ = √(1+r²)`:
  `|S'(r)|/S(r) ≤ C ⟨r⟩^{ρ-1}` (stated as `|S'| ≤ C S ⟨r⟩^{ρ-1}`).
Route: certified `NlsGge.Signed.derivative_estimate_core` (IN-SYMBOL-ESTIMATES, part 3) applied to the
coefficients `|s_j|`, then termwise comparison of `S'` with the derivative of the `|s_j|` series.
-/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Signed

open Filter Topology
open scoped ContDiff

theorem evenSeries_neg' (sc : ℕ → ℝ) (r : ℝ) : evenSeries sc (-r) = evenSeries sc r := by
  unfold evenSeries
  congr 1
  funext j
  rw [pow_mul, pow_mul, neg_sq]

/-- Derivative bound at `r ≥ 0`. -/
theorem convex_symbol_deriv_bound_nonneg {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {sc : ℕ → ℝ}
    {B_S η : ℝ} (h : IsConvexReferenceWith p b sc B_S η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 ≤ r →
      |deriv (evenSeries sc) r| ≤
        C * evenSeries sc r * (max 1 r) ^ (-(1 - 2 / p)) := by
  have hp0 : 0 < p := by linarith
  have hBS : 0 < B_S := h.1
  have hη : 0 < η := h.2.1
  have hbd := h.2.2.1
  obtain ⟨C, hC1, hC⟩ := derivative_estimate_core (p := p) (b := b) hp hb hBS hη
  refine ⟨C ^ 2, by positivity, fun r hr => ?_⟩
  set a : ℕ → ℝ := fun j => |sc j| with ha
  have haB : ∀ j : ℕ, 0 ≤ a j ∧ a j ≤ B_S * factorialWeight p b j :=
    fun j => ⟨abs_nonneg _, hbd j⟩
  have hsumA := abs_summable_of_bound (b := b) hp0 haB
  have hsumS := summable_abs_mul_pow_of_bound (B := B_S) hp0 sc hbd
  have hSge : ∀ x : ℝ, η * factorialSymbol p b x ≤ evenSeries sc x := fun x => h.le_evenSeries hp0 x
  obtain ⟨-, hmain⟩ := hC a (evenSeries sc) haB hSge
  obtain ⟨-, hcore⟩ := hmain 1 le_rfl r hr
  rw [iteratedDeriv_evenSeries a hsumA 1] at hcore
  have hdS : deriv (evenSeries sc) r = evenSeriesDeriv sc 1 r := by
    have := iteratedDeriv_evenSeries sc hsumS 1
    rw [iteratedDeriv_one] at this
    exact congrFun this r
  have hterm : ∀ j : ℕ, ‖sc j * (((2 * j).descFactorial 1 : ℕ) : ℝ) * r ^ (2 * j - 1)‖ ≤
      a j * (((2 * j).descFactorial 1 : ℕ) : ℝ) * r ^ (2 * j - 1) := by
    intro j
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast, abs_of_nonneg hr]
  have hG : HasSum (fun j : ℕ => a j * (((2 * j).descFactorial 1 : ℕ) : ℝ) * r ^ (2 * j - 1))
      (evenSeriesDeriv a 1 r) := (summable_term a hsumA 1 r).hasSum
  have hle : ‖evenSeriesDeriv sc 1 r‖ ≤ evenSeriesDeriv a 1 r := by
    unfold evenSeriesDeriv
    exact tsum_of_norm_bounded hG hterm
  rw [hdS, ← Real.norm_eq_abs]
  refine hle.trans ?_
  have hM : max (max 1 r) (((1 : ℕ) : ℝ) ^ (p / 2)) = max 1 r := by
    rw [Nat.cast_one, Real.one_rpow]; exact max_eq_left (le_max_left _ _)
  have he : -(((1 : ℕ) : ℝ) * (1 - 2 / p)) = -(1 - 2 / p) := by simp
  rw [hM, he] at hcore
  calc evenSeriesDeriv a 1 r ≤ C ^ (1 + 1) * evenSeries sc r * (max 1 r) ^ (-(1 - 2 / p)) := hcore
    _ = C ^ 2 * evenSeries sc r * (max 1 r) ^ (-(1 - 2 / p)) := by norm_num

/-- Derivative bound for all real `r` (`S` is even). -/
theorem convex_symbol_deriv_bound {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {sc : ℕ → ℝ}
    {B_S η : ℝ} (h : IsConvexReferenceWith p b sc B_S η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ,
      |deriv (evenSeries sc) r| ≤ C * evenSeries sc r * (max 1 |r|) ^ (-(1 - 2 / p)) := by
  obtain ⟨C, hC0, hC⟩ := convex_symbol_deriv_bound_nonneg hp hb h
  refine ⟨C, hC0, fun r => ?_⟩
  rcases le_or_gt 0 r with hr | hr
  · rw [abs_of_nonneg hr]; exact hC r hr
  · have heven : (fun x => evenSeries sc (-x)) = evenSeries sc := funext (evenSeries_neg' sc)
    have h1 : deriv (evenSeries sc) r = -deriv (evenSeries sc) (-r) := by
      have := deriv_comp_neg (f := evenSeries sc) (x := r)
      rw [heven] at this
      exact this
    rw [h1, abs_neg, abs_of_neg hr]
    have := hC (-r) (by linarith)
    rwa [evenSeries_neg' sc r] at this

/-- The same with `⟨r⟩ = √(1+r²)`: `|S'(r)| ≤ C S(r) ⟨r⟩^{ρ-1}`, `ρ = 2/p`. -/
theorem convex_symbol_logderiv_bound {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {sc : ℕ → ℝ}
    {B_S η : ℝ} (h : IsConvexReferenceWith p b sc B_S η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ,
      |deriv (evenSeries sc) r| ≤
        C * evenSeries sc r * (Real.sqrt (1 + r ^ 2)) ^ (-(1 - 2 / p)) := by
  obtain ⟨C, hC0, hC⟩ := convex_symbol_deriv_bound hp hb h
  have hpos : ∀ r : ℝ, 0 < evenSeries sc r :=
    fun r => IsConvexReference.evenSeries_pos (by linarith) ⟨B_S, η, h⟩ r
  have he : 0 ≤ 1 - 2 / p := by
    have : 2 / p ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  refine ⟨C * 2 ^ ((1 - 2 / p) / 2), by positivity, fun r => ?_⟩
  refine (hC r).trans ?_
  have hM1 : 1 ≤ max 1 |r| := le_max_left _ _
  have hMpos : 0 < max 1 |r| := by linarith
  have hsq : Real.sqrt (1 + r ^ 2) ≤ Real.sqrt 2 * max 1 |r| := by
    rw [← Real.sqrt_sq hMpos.le, ← Real.sqrt_mul (by norm_num)]
    apply Real.sqrt_le_sqrt
    have h1 : r ^ 2 ≤ (max 1 |r|) ^ 2 := by
      rw [← sq_abs r]; exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
    nlinarith [sq_nonneg (max 1 |r|), mul_self_nonneg (max 1 |r| - 1)]
  have hx : 0 < Real.sqrt (1 + r ^ 2) / Real.sqrt 2 := by positivity
  have hxy : Real.sqrt (1 + r ^ 2) / Real.sqrt 2 ≤ max 1 |r| := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have h1 := Real.rpow_le_rpow_of_nonpos hx hxy (by linarith : -(1 - 2 / p) ≤ 0)
  rw [Real.div_rpow (by positivity) (by positivity)] at h1
  have h2 : (Real.sqrt 2) ^ (-(1 - 2 / p)) = (2 : ℝ) ^ (-((1 - 2 / p) / 2)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]; congr 1; ring
  have h3 : ((Real.sqrt (1 + r ^ 2)) ^ (-(1 - 2 / p))) / (2 : ℝ) ^ (-((1 - 2 / p) / 2)) =
      (2 : ℝ) ^ ((1 - 2 / p) / 2) * (Real.sqrt (1 + r ^ 2)) ^ (-(1 - 2 / p)) := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]; ring
  rw [h2, h3] at h1
  have hS := hpos r
  calc C * evenSeries sc r * (max 1 |r|) ^ (-(1 - 2 / p))
      ≤ C * evenSeries sc r * ((2 : ℝ) ^ ((1 - 2 / p) / 2) * (Real.sqrt (1 + r ^ 2)) ^ (-(1 - 2 / p))) := by
        gcongr
    _ = C * 2 ^ ((1 - 2 / p) / 2) * evenSeries sc r * (Real.sqrt (1 + r ^ 2)) ^ (-(1 - 2 / p)) := by ring

/-- Interval integration of the logarithmic derivative (no gap objects): if `|t - r₀| ≤ K/⟨r₀⟩`,
then `|S(t) - S(r₀)| ≤ C S(r₀) ⟨r₀⟩^{ρ-2}` and `S(t) ≥ c S(r₀)`, with `ρ = 2/p`; `C, c` depend only on
`(p, b, S, K)`. -/
theorem convex_symbol_localization {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {sc : ℕ → ℝ}
    {B_S η : ℝ} (h : IsConvexReferenceWith p b sc B_S η) (K : ℝ) (hK : 0 ≤ K) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ r₀ t : ℝ, |t - r₀| ≤ K / Real.sqrt (1 + r₀ ^ 2) →
      |evenSeries sc t - evenSeries sc r₀| ≤
        C * evenSeries sc r₀ * (Real.sqrt (1 + r₀ ^ 2)) ^ (2 / p - 2) ∧
      c * evenSeries sc r₀ ≤ evenSeries sc t := by
  obtain ⟨C0, hC0, hC⟩ := convex_symbol_logderiv_bound hp hb h
  have hp0 : 0 < p := by linarith
  have hpos : ∀ r : ℝ, 0 < evenSeries sc r :=
    fun r => IsConvexReference.evenSeries_pos hp0 ⟨B_S, η, h⟩ r
  have hsumS := summable_abs_mul_pow_of_bound (B := B_S) hp0 sc h.2.2.1
  have hcd : ContDiff ℝ ∞ (evenSeries sc) := contDiff_evenSeries sc hsumS
  have hdiff : ∀ x, HasDerivAt (evenSeries sc) (deriv (evenSeries sc) x) x := fun x =>
    ((hcd.differentiable (by simp)) x).hasDerivAt
  set e : ℝ := 1 - 2 / p with he_def
  have he0 : 0 ≤ e := by
    have : 2 / p ≤ 1 := by rw [div_le_one hp0]; linarith
    rw [he_def]; linarith
  set A : ℝ := C0 * K * (1 + K) ^ e with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨A * Real.exp A + 1, Real.exp (-A), by positivity, Real.exp_pos _, fun r₀ t ht => ?_⟩
  set m : ℝ := Real.sqrt (1 + r₀ ^ 2) with hm
  have hm1 : 1 ≤ m := by
    rw [hm]; exact Real.one_le_sqrt.2 (by nlinarith [sq_nonneg r₀])
  have hm0 : 0 < m := by linarith
  -- g = log ∘ S
  set g : ℝ → ℝ := fun x => Real.log (evenSeries sc x) with hg
  have hgd : ∀ x, HasDerivAt g (deriv (evenSeries sc) x / evenSeries sc x) x := fun x =>
    (hdiff x).log (hpos x).ne'
  -- bound of g' on the segment
  have hseg : ∀ ξ ∈ Set.uIcc r₀ t, |deriv g ξ| ≤ C0 * (1 + K) ^ e * m ^ (-e) := by
    intro ξ hξ
    have hξr : |ξ - r₀| ≤ K / m := (Set.abs_sub_left_of_mem_uIcc hξ).trans ht
    have hKm : K / m ≤ K := div_le_self hK hm1
    -- ⟨ξ⟩ ≥ ⟨r₀⟩ / (1+K)
    have hξm : m / (1 + K) ≤ Real.sqrt (1 + ξ ^ 2) := by
      have htri : m ≤ Real.sqrt (1 + ξ ^ 2) + |ξ - r₀| := by
        rw [hm]
        have h2 : Real.sqrt (1 + r₀ ^ 2) ≤ Real.sqrt (1 + ξ ^ 2) + |ξ - r₀| := by
          apply Real.sqrt_le_iff.2
          refine ⟨by positivity, ?_⟩
          have hs := Real.sq_sqrt (show (0:ℝ) ≤ 1 + ξ ^ 2 by positivity)
          have hs0 := Real.sqrt_nonneg (1 + ξ ^ 2)
          have hab := abs_nonneg (ξ - r₀)
          have hsq : |ξ - r₀| ^ 2 = (ξ - r₀) ^ 2 := sq_abs _
          have hcs : r₀ ^ 2 ≤ (|ξ| + |ξ - r₀|) ^ 2 := by
            have : |r₀| ≤ |ξ| + |ξ - r₀| := by
              calc |r₀| = |ξ - (ξ - r₀)| := by ring_nf
                _ ≤ |ξ| + |ξ - r₀| := by
                  have := abs_sub ξ (ξ - r₀); simpa using this
            rw [← sq_abs r₀]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
          have hξs : |ξ| ≤ Real.sqrt (1 + ξ ^ 2) := by
            rw [← Real.sqrt_sq (abs_nonneg ξ), sq_abs]
            exact Real.sqrt_le_sqrt (by linarith)
          nlinarith [mul_nonneg hs0 hab, mul_nonneg hab hab, mul_nonneg (abs_nonneg ξ) hab,
            mul_le_mul_of_nonneg_right hξs hab]
        exact h2
      have hξ1 : 1 ≤ Real.sqrt (1 + ξ ^ 2) := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg ξ])
      rw [div_le_iff₀ (by linarith)]
      rcases le_or_gt m (1 + K) with hle | hgt
      · nlinarith
      · have : m - K ≤ Real.sqrt (1 + ξ ^ 2) := by linarith
        nlinarith [mul_le_mul_of_nonneg_left this hK]
    have hξ1 : 0 < Real.sqrt (1 + ξ ^ 2) := by positivity
    have hder : deriv g ξ = deriv (evenSeries sc) ξ / evenSeries sc ξ := (hgd ξ).deriv
    rw [hder, abs_div, abs_of_pos (hpos ξ), div_le_iff₀ (hpos ξ)]
    refine (hC ξ).trans ?_
    have hK1 : (0 : ℝ) < 1 + K := by linarith
    have hmono : (Real.sqrt (1 + ξ ^ 2)) ^ (-e) ≤ (m / (1 + K)) ^ (-e) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hξm (by linarith)
    have hq : (m / (1 + K)) ^ (-e) = m ^ (-e) * (1 + K) ^ e := by
      rw [Real.div_rpow hm0.le hK1.le, Real.rpow_neg hK1.le, div_inv_eq_mul]
    rw [hq] at hmono
    have hSξ := hpos ξ
    calc C0 * evenSeries sc ξ * (Real.sqrt (1 + ξ ^ 2)) ^ (-e)
        ≤ C0 * evenSeries sc ξ * (m ^ (-e) * (1 + K) ^ e) := by gcongr
      _ = C0 * (1 + K) ^ e * m ^ (-e) * evenSeries sc ξ := by ring
  have hgdiff : |g t - g r₀| ≤ A * m ^ (2 / p - 2) := by
    have hm2 : m ^ (2 / p - 2) = m ^ (-e) / m := by
      rw [show 2 / p - 2 = -e - 1 by rw [he_def]; ring, Real.rpow_sub hm0, Real.rpow_one]
    have hmain := Convex.norm_image_sub_le_of_norm_deriv_le (f := g) (s := Set.uIcc r₀ t)
      (C := C0 * (1 + K) ^ e * m ^ (-e))
      (fun x _ => (hgd x).differentiableAt) (fun x hx => by
        rw [Real.norm_eq_abs]; exact hseg x hx) (convex_uIcc _ _) Set.left_mem_uIcc
      Set.right_mem_uIcc
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmain
    refine hmain.trans ?_
    rw [hm2, hA]
    have hB0 : 0 ≤ C0 * (1 + K) ^ e * m ^ (-e) := by positivity
    calc C0 * (1 + K) ^ e * m ^ (-e) * |t - r₀| ≤ C0 * (1 + K) ^ e * m ^ (-e) * (K / m) :=
          mul_le_mul_of_nonneg_left ht hB0
      _ = C0 * K * (1 + K) ^ e * (m ^ (-e) / m) := by ring
  -- exponentiate
  set d : ℝ := g t - g r₀ with hd
  have hdA : |d| ≤ A := by
    refine hgdiff.trans ?_
    have : m ^ (2 / p - 2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hm1 (by
      have : 2 / p ≤ 1 := by rw [div_le_one hp0]; linarith
      linarith)
    nlinarith
  have hSt : evenSeries sc t = evenSeries sc r₀ * Real.exp d := by
    rw [hd, hg]
    simp only
    rw [Real.exp_sub, Real.exp_log (hpos t), Real.exp_log (hpos r₀)]
    field_simp [(hpos r₀).ne']
  have hS0 := hpos r₀
  have hexpd : |Real.exp d - 1| ≤ |d| * Real.exp |d| := by
    rcases le_or_gt 0 d with hd0 | hd0
    · rw [abs_of_nonneg hd0, abs_of_nonneg (by linarith [Real.add_one_le_exp d] : (0:ℝ) ≤ Real.exp d - 1)]
      have h1 := Real.add_one_le_exp (-d)
      have h2 : Real.exp (-d) * Real.exp d = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos d, Real.exp_pos (-d)]
    · rw [abs_of_neg hd0, abs_of_nonpos (by have := Real.exp_lt_exp.2 hd0; rw [Real.exp_zero] at this; linarith : Real.exp d - 1 ≤ 0)]
      have h1 := Real.add_one_le_exp d
      nlinarith [Real.one_le_exp (by linarith : (0:ℝ) ≤ -d)]
  constructor
  · rw [hSt]
    have : |evenSeries sc r₀ * Real.exp d - evenSeries sc r₀| =
        evenSeries sc r₀ * |Real.exp d - 1| := by
      rw [← abs_of_pos hS0, ← abs_mul, abs_of_pos hS0]; congr 1; ring
    rw [this]
    have hE : |d| * Real.exp |d| ≤ A * m ^ (2 / p - 2) * Real.exp A :=
      mul_le_mul hgdiff (Real.exp_le_exp.2 hdA) (Real.exp_pos _).le (by positivity)
    have h3 : evenSeries sc r₀ * |Real.exp d - 1| ≤ evenSeries sc r₀ * (A * m ^ (2 / p - 2) * Real.exp A) :=
      mul_le_mul_of_nonneg_left (hexpd.trans hE) hS0.le
    have hmpow : 0 ≤ m ^ (2 / p - 2) := by positivity
    nlinarith [mul_nonneg hS0.le hmpow, mul_nonneg (mul_nonneg hS0.le hmpow) (by positivity : (0:ℝ) ≤ A * Real.exp A)]
  · rw [hSt, mul_comm]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [neg_abs_le d])) hS0.le

/-- Lattice form used by FP-03: for `r₀ = 2πn` and `|t - 2πn| ≤ K/⟨n⟩` (`⟨n⟩ = √(1+n²)`),
`|S(t) - S(2πn)| ≤ C S(2πn) ⟨n⟩^{ρ-2}` and `S(t) ≥ c S(2πn)`. -/
theorem convex_symbol_localization_lattice {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {sc : ℕ → ℝ}
    {B_S η : ℝ} (h : IsConvexReferenceWith p b sc B_S η) (K : ℝ) (hK : 0 ≤ K) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (n : ℤ) (t : ℝ),
      |t - 2 * Real.pi * n| ≤ K / Real.sqrt (1 + (n : ℝ) ^ 2) →
      |evenSeries sc t - evenSeries sc (2 * Real.pi * n)| ≤
        C * evenSeries sc (2 * Real.pi * n) * (Real.sqrt (1 + (n : ℝ) ^ 2)) ^ (2 / p - 2) ∧
      c * evenSeries sc (2 * Real.pi * n) ≤ evenSeries sc t := by
  obtain ⟨C, c, hC, hc, hmain⟩ :=
    convex_symbol_localization hp hb h (2 * Real.pi * K) (by positivity)
  refine ⟨C, c, hC, hc, fun n t ht => ?_⟩
  have hpi : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hN1 : 1 ≤ Real.sqrt (1 + (n : ℝ) ^ 2) := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg (n : ℝ)])
  have hN0 : 0 < Real.sqrt (1 + (n : ℝ) ^ 2) := by linarith
  have hupper : Real.sqrt (1 + (2 * Real.pi * n) ^ 2) ≤ 2 * Real.pi * Real.sqrt (1 + (n : ℝ) ^ 2) := by
    have h1 : 1 + (2 * Real.pi * n) ^ 2 ≤ (2 * Real.pi) ^ 2 * (1 + (n : ℝ) ^ 2) := by
      rw [mul_pow]; nlinarith [sq_nonneg (n : ℝ), sq_nonneg (2 * Real.pi - 1)]
    calc Real.sqrt (1 + (2 * Real.pi * n) ^ 2) ≤ Real.sqrt ((2 * Real.pi) ^ 2 * (1 + (n : ℝ) ^ 2)) :=
          Real.sqrt_le_sqrt h1
      _ = 2 * Real.pi * Real.sqrt (1 + (n : ℝ) ^ 2) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hlower : Real.sqrt (1 + (n : ℝ) ^ 2) ≤ Real.sqrt (1 + (2 * Real.pi * n) ^ 2) := by
    apply Real.sqrt_le_sqrt
    have : (n : ℝ) ^ 2 ≤ (2 * Real.pi * n) ^ 2 := by
      rw [mul_pow]; nlinarith [sq_nonneg (n : ℝ), sq_nonneg (2 * Real.pi - 1)]
    linarith
  have hdisp : |t - 2 * Real.pi * n| ≤ 2 * Real.pi * K / Real.sqrt (1 + (2 * Real.pi * n) ^ 2) := by
    refine ht.trans ?_
    rw [div_le_div_iff₀ hN0 (by linarith)]
    have := mul_le_mul_of_nonneg_left hupper hK
    nlinarith
  obtain ⟨h1, h2⟩ := hmain (2 * Real.pi * n) t hdisp
  refine ⟨h1.trans ?_, h2⟩
  have hSpos : 0 < evenSeries sc (2 * Real.pi * n) :=
    IsConvexReference.evenSeries_pos (by linarith) ⟨B_S, η, h⟩ _
  have hexp : 2 / p - 2 ≤ 0 := by
    have : 2 / p ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have := Real.rpow_le_rpow_of_nonpos hN0 hlower hexp
  gcongr

end NlsGge.Signed
