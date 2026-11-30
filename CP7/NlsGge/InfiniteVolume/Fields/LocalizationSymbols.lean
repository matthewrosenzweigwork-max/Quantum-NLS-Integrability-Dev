import NlsGge.InfiniteVolume.Fields.Weighted

/-! Concrete convex-reference symbol bounds for `proof:ST-07`.
Absolute coefficient majorants handle signed coefficients. No spectral or localization
estimate is added to the hypotheses of the concrete reference. -/

set_option autoImplicit false
open scoped ContDiff
noncomputable section
namespace NlsGge.Thermodynamic.GaussianLocalization
open NlsGge.Signed

/-- The coefficient majorant controls the actual symbol, on the whole real line. -/
theorem evenSeries_abs_le_factorialSymbol {p b B : ℝ} (hp : 0 < p) {sc : ℕ → ℝ}
    (hsc : ∀ j, |sc j| ≤ B * factorialWeight p b j) (r : ℝ) :
    |evenSeries sc r| ≤ B * factorialSymbol p b r := by
  have hterm (j : ℕ) : ‖sc j * r ^ (2 * j)‖ ≤ B * (factorialWeight p b j * r ^ (2 * j)) := by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow,
      show |r| ^ (2 * j) = r ^ (2 * j) by rw [pow_mul, pow_mul, sq_abs]]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hsc j)
      (show 0 ≤ r ^ (2 * j) by rw [pow_mul]; positivity)
  have hh := tsum_of_norm_bounded ((factorialSymbol_summable hp b r).mul_left B).hasSum hterm
  simpa only [Real.norm_eq_abs, tsum_mul_left, evenSeries, factorialSymbol] using hh

/-- Absolute derivatives are dominated by the genuine derivative series of the absolute coefficients. -/
theorem abs_iteratedDeriv_evenSeries_le {p b B : ℝ} (hp : 0 < p) {sc : ℕ → ℝ}
    (hsc : ∀ j, |sc j| ≤ B * factorialWeight p b j) (k : ℕ) (r : ℝ) :
    |iteratedDeriv k (evenSeries sc) r| ≤
      iteratedDeriv k (evenSeries (fun j => |sc j|)) |r| := by
  have hsum := summable_abs_mul_pow_of_bound hp sc hsc
  have hsumAbs : ∀ ρ : ℝ, Summable (fun j : ℕ => |(|sc j|)| * |ρ| ^ (2 * j)) := by
    simpa only [abs_abs] using hsum
  rw [iteratedDeriv_evenSeries sc hsum, iteratedDeriv_evenSeries _ hsumAbs]
  have hnorm : Summable (fun j : ℕ => ‖sc j * ((2 * j).descFactorial k : ℝ) *
      r ^ (2 * j - k)‖) := by
    simpa only [Real.norm_eq_abs, abs_mul, Nat.abs_cast, abs_pow] using
      summable_term (fun j => |sc j|) hsumAbs k |r|
  simpa only [evenSeriesDeriv, Real.norm_eq_abs, abs_mul, Nat.abs_cast, abs_pow] using
    norm_tsum_le_tsum_norm hnorm

/-- The concrete convex reference is comparable to the original-radius factorial symbol. -/
theorem convex_reference_comparable {p b : ℝ} (hp : 0 < p) {sc : ℕ → ℝ}
    (hsc : IsConvexReference p b sc) :
    ∃ η B : ℝ, 0 < η ∧ 0 < B ∧ ContDiff ℝ ∞ (evenSeries sc) ∧
      ∀ r : ℝ, η * factorialSymbol p b r ≤ evenSeries sc r ∧
        evenSeries sc r ≤ B * factorialSymbol p b r := by
  obtain ⟨B, η, h⟩ := hsc
  refine ⟨η, B, h.2.1, h.1, contDiff_evenSeries sc
    (summable_abs_mul_pow_of_bound hp sc h.2.2.1), fun r => ?_⟩
  exact ⟨h.le_evenSeries hp r,
    (le_abs_self _).trans (evenSeries_abs_le_factorialSymbol hp h.2.2.1 r)⟩

/-- The signed reference inherits the all-order derivative majorant from the certified
factorial-symbol estimate, via its absolute coefficients. -/
theorem convex_reference_derivative_bound {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (k : ℕ), 1 ≤ k → ∀ r : ℝ,
      |iteratedDeriv k (evenSeries sc) r| ≤
        C ^ (k + 1) * evenSeries sc r *
          (max (max 1 |r|) ((k : ℝ) ^ (p / 2))) ^ (-((k : ℝ) * (1 - 2 / p))) := by
  obtain ⟨B, η, h⟩ := hsc
  have hp0 : 0 < p := by linarith
  obtain ⟨C, hC, hbound⟩ := derivative_estimate_core hp hb h.1 h.2.1
  have habs : ∀ j : ℕ, 0 ≤ |sc j| ∧ |sc j| ≤ B * factorialWeight p b j :=
    fun j => ⟨abs_nonneg _, h.2.2.1 j⟩
  refine ⟨C, hC, fun k hk r => ?_⟩
  have hderiv := (hbound (fun j => |sc j|) (evenSeries sc) habs
    (h.le_evenSeries hp0)).2 k hk |r| (abs_nonneg _)
  have heven : evenSeries sc |r| = evenSeries sc r := by
    rcases abs_cases r with ⟨hr, _⟩ | ⟨hr, _⟩
    · rw [hr]
    · rw [hr, evenSeries_even]
  rw [heven] at hderiv
  exact (abs_iteratedDeriv_evenSeries_le hp0 h.2.2.1 k r).trans hderiv.2

/-- Sublinear powers have the difference estimate used in the symbol-ratio bound. -/
theorem abs_rpow_sub_le {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (x y : ℝ) :
    |x| ^ ρ - |y| ^ ρ ≤ |x - y| ^ ρ := by
  have htri : |x| ≤ |y| + |x - y| := by
    simpa only [show y + (x - y) = x by ring] using abs_add_le y (x - y)
  have h := (Real.rpow_le_rpow (abs_nonneg _) htri hρ).trans
    (Real.rpow_add_le_add_rpow (abs_nonneg y) (abs_nonneg (x - y)) hρ hρ1)
  linarith

/-- The polynomial factor in the factorial asymptotic has a ratio depending only on
the frequency displacement, with the original physical radius `b`. -/
theorem one_add_abs_ratio_le {b : ℝ} (hb : 0 ≤ b) (x y : ℝ) :
    (1 + b * |y|) / (1 + b * |x|) ≤ 1 + b * |x - y| := by
  apply (div_le_iff₀ (by positivity : 0 < 1 + b * |x|)).2
  have htri : |y| ≤ |x| + |x - y| := by
    have := abs_add_le x (y - x)
    rw [show x + (y - x) = y by ring, abs_sub_comm y x] at this
    exact this
  nlinarith [mul_le_mul_of_nonneg_left htri hb, mul_nonneg hb (abs_nonneg x),
    mul_nonneg hb (abs_nonneg (x - y)),
    mul_nonneg (mul_nonneg hb (abs_nonneg x)) (mul_nonneg hb (abs_nonneg (x - y)))]

/-- Ratio of the precise polynomial-exponential profile in the factorial asymptotic. -/
theorem factorial_profile_ratio_le {a ρ b q : ℝ}
    (ha : 0 ≤ a) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hb : 0 ≤ b) (hq : 0 ≤ q)
    (x y : ℝ) :
    ((1 + b * |x|) ^ (-a) * Real.exp (q * (b * |x|) ^ ρ)) /
        ((1 + b * |y|) ^ (-a) * Real.exp (q * (b * |y|) ^ ρ)) ≤
      (1 + b * |x - y|) ^ a * Real.exp (q * (b * |x - y|) ^ ρ) := by
  have hx : 0 < 1 + b * |x| := by positivity
  have hy : 0 < 1 + b * |y| := by positivity
  have hpoly := Real.rpow_le_rpow (div_nonneg hy.le hx.le) (one_add_abs_ratio_le hb x y) ha
  have hdiff : (b * |x|) ^ ρ - (b * |y|) ^ ρ ≤ (b * |x - y|) ^ ρ := by
    have h := abs_rpow_sub_le hρ hρ1 (b * x) (b * y)
    simpa only [← mul_sub, abs_mul, abs_of_nonneg hb] using h
  have hexp := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hdiff hq)
  have heq :
      ((1 + b * |x|) ^ (-a) * Real.exp (q * (b * |x|) ^ ρ)) /
        ((1 + b * |y|) ^ (-a) * Real.exp (q * (b * |y|) ^ ρ)) =
      ((1 + b * |y|) / (1 + b * |x|)) ^ a *
        Real.exp (q * ((b * |x|) ^ ρ - (b * |y|) ^ ρ)) := by
    rw [mul_div_mul_comm, Real.rpow_neg hx.le, Real.rpow_neg hy.le,
      inv_div_inv, ← Real.div_rpow hy.le hx.le, ← Real.exp_sub]
    congr 2
    ring
  rw [heq]
  exact mul_le_mul hpoly hexp (Real.exp_pos _).le (by positivity)

/-- The actual signed convex symbol has an original-radius displacement envelope.
This is the concrete symbol-ratio estimate used to conjugate localized Fourier matrices. -/
theorem convex_reference_ratio_bound {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ,
      evenSeries sc x / evenSeries sc y ≤
        C * (1 + b * |x - y|) ^ ((p - 1) / p) *
          Real.exp (p * (b * |x - y|) ^ (2 / p)) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨η, B, hη, hB, _hsmooth, href⟩ := convex_reference_comparable hp0 hsc
  obtain ⟨c, C, hc, hC, hF⟩ := factorialSymbol_two_sided hp hb
  let P : ℝ → ℝ := fun r =>
    (1 + b * |r|) ^ (-((p - 1) / p)) * Real.exp (p * (b * |r|) ^ (2 / p))
  have hP (r : ℝ) : 0 < P r := by dsimp only [P]; positivity
  refine ⟨(B * C) / (η * c), by positivity, fun x y => ?_⟩
  have hupper : evenSeries sc x ≤ (B * C) * P x :=
    (href x).2.trans (by simpa only [P, mul_assoc] using
      mul_le_mul_of_nonneg_left (hF x).2 hB.le)
  have hlower : (η * c) * P y ≤ evenSeries sc y :=
    le_trans (by simpa only [P, mul_assoc] using
      mul_le_mul_of_nonneg_left (hF y).1 hη.le) (href y).1
  calc
    _ ≤ ((B * C) * P x) / ((η * c) * P y) :=
      div_le_div₀ (mul_nonneg (mul_pos hB hC).le (hP x).le) hupper
        (mul_pos (mul_pos hη hc) (hP y)) hlower
    _ = ((B * C) / (η * c)) * (P x / P y) := mul_div_mul_comm _ _ _ _
    _ ≤ ((B * C) / (η * c)) *
        ((1 + b * |x - y|) ^ ((p - 1) / p) * Real.exp (p * (b * |x - y|) ^ (2 / p))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact factorial_profile_ratio_le (div_nonneg (by linarith) hp0.le) (by positivity)
        ((div_le_one hp0).2 (by linarith)) hb.le hp0.le x y
    _ = _ := by ring

/-- The logarithmic derivative has the precise subelliptic decay `d = 1 - 2/p`. -/
theorem convex_reference_log_derivative_bound {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ,
      |deriv (evenSeries sc) r| / evenSeries sc r ≤
        C * (Real.sqrt (1 + r ^ 2)) ^ (-(1 - 2 / p)) := by
  have hp0 : 0 < p := by linarith
  have hd : 0 < 1 - 2 / p := sub_pos.mpr ((div_lt_one hp0).2 hp)
  obtain ⟨C, hC, hbound⟩ := convex_reference_derivative_bound hp hb hsc
  refine ⟨C ^ 2 * 2 ^ (1 - 2 / p), by positivity, fun r => ?_⟩
  let M : ℝ := max 1 |r|
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hrM : |r| ≤ M := le_max_right _ _
  have hsq : r ^ 2 ≤ M ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg r) hM.le).2 hrM
  have hbr : Real.sqrt (1 + r ^ 2) ≤ 2 * M := by
    apply Real.sqrt_le_iff.2
    refine ⟨by positivity, ?_⟩
    nlinarith [sq_nonneg (M - 1)]
  have hbrpos : 0 < Real.sqrt (1 + r ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hneg := Real.rpow_le_rpow_of_nonpos hbrpos hbr (neg_nonpos.mpr hd.le)
  have hweight : M ^ (-(1 - 2 / p)) ≤
      2 ^ (1 - 2 / p) * (Real.sqrt (1 + r ^ 2)) ^ (-(1 - 2 / p)) := by
    calc
      _ = 2 ^ (1 - 2 / p) * (2 * M) ^ (-(1 - 2 / p)) := by
        rw [Real.mul_rpow (by norm_num) hM.le, ← mul_assoc,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel,
          Real.rpow_zero, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hneg (by positivity)
  have hder : |deriv (evenSeries sc) r| ≤
      C ^ 2 * evenSeries sc r * M ^ (-(1 - 2 / p)) := by
    simpa only [iteratedDeriv_one, Nat.cast_one, Real.one_rpow, one_mul,
      max_eq_left (le_max_left (1 : ℝ) |r|), M, show (1 : ℕ) + 1 = 2 from rfl]
      using hbound 1 (by norm_num) r
  have hdiv : |deriv (evenSeries sc) r| / evenSeries sc r ≤
      C ^ 2 * M ^ (-(1 - 2 / p)) := by
    apply (div_le_iff₀ (hsc.evenSeries_pos hp0 r)).2
    simpa only [mul_right_comm] using hder
  calc
    _ ≤ C ^ 2 * M ^ (-(1 - 2 / p)) := hdiv
    _ ≤ C ^ 2 * (2 ^ (1 - 2 / p) *
        (Real.sqrt (1 + r ^ 2)) ^ (-(1 - 2 / p))) :=
      mul_le_mul_of_nonneg_left hweight (sq_nonneg C)
    _ = _ := by ring

end NlsGge.Thermodynamic.GaussianLocalization
