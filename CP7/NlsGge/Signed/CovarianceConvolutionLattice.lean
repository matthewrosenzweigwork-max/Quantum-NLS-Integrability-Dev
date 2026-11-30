import NlsGge.Signed.CovarianceConvolutionDecay

/-!
# FP-16 helper, step (D): lattice-sum comparison by cells

Helper file for `covariance_convolution_bound`. Generic real analysis.

For `f ≥ 0` on `[0,∞)`, continuous there, differentiable on `(0,∞)` with derivative `f'`,
`f` and `|f'|` integrable on `(0,∞)`, and step `h > 0`:

* `cell_bound`: `h f(a) ≤ ∫_a^{a+h} f + h ∫_a^{a+h} |f'|` for `0 ≤ a`.
* `sum_le_integral`: `h ∑_{m<N} f(mh) ≤ ∫_{(0,∞)} f + h ∫_{(0,∞)} |f'|`.
* `tsum_le_integral`: `∑' m, f(mh) ≤ (∫_{(0,∞)} f)/h + ∫_{(0,∞)} |f'|`.

Applied to `g_*` (step C) this gives the source's `L⁻¹ ∑ g(mh) ≤ I/(2πb) + V` once the step is
`h = 2πb/L`, `I = ∫ g_*`, `V = ∫ |g_*'|`.
-/

open Set MeasureTheory

noncomputable section

namespace NlsGge.Signed.CovarianceAux

/-- Interval integrability on `[u,v]` with `0 ≤ u ≤ v` from integrability on `(0,∞)`. -/
theorem intervalIntegrable_of_Ioi {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0)) {u v : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v) : IntervalIntegrable g volume u v :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).2
    (hg.mono_set (fun t ht => lt_of_le_of_lt hu ht.1))

/-- One cell: `h f(a) ≤ ∫_a^{a+h} f + h ∫_a^{a+h} |f'|`. -/
theorem cell_bound {f f' : ℝ → ℝ} (hcont : ContinuousOn f (Ici 0))
    (hderiv : ∀ t ∈ Ioi 0, HasDerivAt f (f' t) t)
    (hf : IntegrableOn f (Ioi 0)) (hf' : IntegrableOn f' (Ioi 0))
    (habs : IntegrableOn (fun t => |f' t|) (Ioi 0)) {a h : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h) :
    h * f a ≤ (∫ x in a..a + h, f x) + h * ∫ x in a..a + h, |f' x| := by
  have hab : a ≤ a + h := by linarith
  have hiF : IntervalIntegrable f volume a (a + h) := intervalIntegrable_of_Ioi hf ha hab
  have hC0 : 0 ≤ ∫ x in a..a + h, |f' x| :=
    intervalIntegral.integral_nonneg hab (fun x _ => abs_nonneg _)
  set C := ∫ x in a..a + h, |f' x| with hC
  have key : ∀ x ∈ Icc a (a + h), f a ≤ f x + C := by
    intro x hx
    have hax : a ≤ x := hx.1
    have hxb : x ≤ a + h := hx.2
    have hFTC : ∫ t in a..x, f' t = f x - f a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hax
        (hcont.mono (fun t ht => le_trans ha ht.1))
        (fun t ht => hderiv t (lt_of_le_of_lt ha ht.1))
        (intervalIntegrable_of_Ioi hf' ha hax)
    have h1 : |∫ t in a..x, f' t| ≤ ∫ t in a..x, |f' t| :=
      intervalIntegral.abs_integral_le_integral_abs hax
    have h2 : ∫ t in a..x, |f' t| ≤ C :=
      intervalIntegral.integral_mono_interval (le_refl a) hax hxb
        (Filter.Eventually.of_forall fun t => abs_nonneg (f' t))
        (intervalIntegrable_of_Ioi habs ha hab)
    linarith [neg_le_abs (∫ t in a..x, f' t)]
  have hint : ∫ _x in a..a + h, f a ≤ ∫ x in a..a + h, (f x + C) :=
    intervalIntegral.integral_mono_on hab intervalIntegrable_const (hiF.add intervalIntegrable_const)
      (fun x hx => key x hx)
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add hiF intervalIntegrable_const,
    intervalIntegral.integral_const] at hint
  have e1 : a + h - a = h := by ring
  rw [e1, smul_eq_mul, smul_eq_mul] at hint
  linarith

/-- Sum over cells: `h ∑_{m<N} f(mh) ≤ ∫_{(0,∞)} f + h ∫_{(0,∞)} |f'|`. -/
theorem sum_le_integral {f f' : ℝ → ℝ} (hcont : ContinuousOn f (Ici 0))
    (hderiv : ∀ t ∈ Ioi 0, HasDerivAt f (f' t) t)
    (hf : IntegrableOn f (Ioi 0)) (hf' : IntegrableOn f' (Ioi 0))
    (habs : IntegrableOn (fun t => |f' t|) (Ioi 0))
    (hfnn : ∀ t, 0 ≤ t → 0 ≤ f t) {h : ℝ} (hh : 0 < h) (N : ℕ) :
    h * ∑ m ∈ Finset.range N, f (m * h) ≤
      (∫ x in Ioi 0, f x) + h * ∫ x in Ioi 0, |f' x| := by
  set a : ℕ → ℝ := fun k => (k : ℝ) * h with ha_def
  have ha0 : a 0 = 0 := by simp [ha_def]
  have hanon : ∀ k : ℕ, 0 ≤ a k := fun k => mul_nonneg (Nat.cast_nonneg k) hh.le
  have hmono : ∀ k : ℕ, a k ≤ a (k + 1) := by
    intro k
    simp only [ha_def]
    push_cast
    nlinarith [hh]
  have hcell : ∀ k ∈ Finset.range N, h * f (a k) ≤
      (∫ x in a k..a (k + 1), f x) + h * ∫ x in a k..a (k + 1), |f' x| := by
    intro k _
    have hak : a (k + 1) = a k + h := by simp only [ha_def]; push_cast; ring
    rw [hak]
    exact cell_bound hcont hderiv hf hf' habs (hanon k) hh.le
  have hS := Finset.sum_le_sum hcell
  have E1 := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := f)
    (a := a) (n := N) (fun k _ => intervalIntegrable_of_Ioi hf (hanon k) (hmono k))
  have E2 := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (f := fun t => |f' t|) (a := a) (n := N)
    (fun k _ => intervalIntegrable_of_Ioi habs (hanon k) (hmono k))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, E1, E2, ha0] at hS
  have hI : ∫ x in (0 : ℝ)..a N, f x ≤ ∫ x in Ioi 0, f x := by
    rw [intervalIntegral.integral_of_le (hanon N)]
    exact setIntegral_mono_set hf
      ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => hfnn t ht.le))
      (Filter.Eventually.of_forall fun t ht => ht.1)
  have hJ : ∫ x in (0 : ℝ)..a N, |f' x| ≤ ∫ x in Ioi 0, |f' x| := by
    rw [intervalIntegral.integral_of_le (hanon N)]
    exact setIntegral_mono_set habs
      ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t _ => abs_nonneg _))
      (Filter.Eventually.of_forall fun t ht => ht.1)
  have hJ' := mul_le_mul_of_nonneg_left hJ hh.le
  linarith

/-- The lattice series: `∑' m, f(mh) ≤ (∫_{(0,∞)} f)/h + ∫_{(0,∞)} |f'|`. -/
theorem tsum_le_integral {f f' : ℝ → ℝ} (hcont : ContinuousOn f (Ici 0))
    (hderiv : ∀ t ∈ Ioi 0, HasDerivAt f (f' t) t)
    (hf : IntegrableOn f (Ioi 0)) (hf' : IntegrableOn f' (Ioi 0))
    (habs : IntegrableOn (fun t => |f' t|) (Ioi 0))
    (hfnn : ∀ t, 0 ≤ t → 0 ≤ f t) {h : ℝ} (hh : 0 < h) :
    ∑' m : ℕ, f (m * h) ≤ (∫ x in Ioi 0, f x) / h + ∫ x in Ioi 0, |f' x| := by
  have hnn : ∀ m : ℕ, 0 ≤ f (m * h) := fun m => hfnn _ (mul_nonneg (Nat.cast_nonneg m) hh.le)
  refine Real.tsum_le_of_sum_range_le hnn (fun N => ?_)
  have hsum := sum_le_integral hcont hderiv hf hf' habs hfnn hh N
  rw [show (∫ x in Ioi 0, f x) / h + ∫ x in Ioi 0, |f' x| =
      ((∫ x in Ioi 0, f x) + h * ∫ x in Ioi 0, |f' x|) / h by field_simp]
  rw [le_div_iff₀ hh]
  linarith

end NlsGge.Signed.CovarianceAux

end
