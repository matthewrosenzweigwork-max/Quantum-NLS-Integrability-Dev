import Mathlib
import NlsGge.InfiniteVolume.PositiveEnergy.Comparison.Spatial
import NlsGge.InfiniteVolume.PositiveEnergy.Comparison.FiniteDomain
import NlsGge.InfiniteVolume.PositiveEnergy.Comparison.MOHelpers
import NlsGge.InfiniteVolume.PositiveEnergy.Comparison.IndividualNorms

/-!
# MO-11: the global recurrence with one global weight (`thm:MO-11`)

Export `NlsGge.InfiniteVolume.PositiveEnergy.weighted_grade_recurrence`

`χ_y² η_R` (`η_R(x) = η(x/R)`), the truncated identity of `MOHelpers.multiplier_recurrence_interval`,
`|(χ_y²)'| ≤ 2λ χ_y²`, `|η_R'| ≤ c/R`, Cauchy-Schwarz on intervals, and `R → ∞` through the intervals
`[-R,R]` on which `η_R = 1`; then the two exact weight ratios.  No `sorry`.
-/
set_option autoImplicit false

noncomputable section
open scoped ContDiff ENNReal NNReal
open MeasureTheory NlsGge.Hierarchy.Positive

namespace NlsGge.InfiniteVolume.PositiveEnergy

/-! ### The spatial weight squared and its derivative -/

lemma chiWeight_sq_eq (lam y x : ℝ) :
    chiWeight lam y x ^ 2 = Real.exp (-(2 * lam) * Real.sqrt (1 + (x - y) ^ 2)) := by
  unfold chiWeight
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma chiWeight_sq_contDiff (lam y : ℝ) : ContDiff ℝ ∞ (fun x => chiWeight lam y x ^ 2) := by
  have h1 : ContDiff ℝ ∞ (fun x : ℝ => 1 + (x - y) ^ 2) :=
    contDiff_const.add ((contDiff_id.sub contDiff_const).pow 2)
  have h2 : ContDiff ℝ ∞ (fun x : ℝ => Real.sqrt (1 + (x - y) ^ 2)) :=
    h1.sqrt (fun x => by positivity)
  have : (fun x => chiWeight lam y x ^ 2) =
      fun x => Real.exp (-(2 * lam) * Real.sqrt (1 + (x - y) ^ 2)) := funext (chiWeight_sq_eq lam y)
  rw [this]
  exact Real.contDiff_exp.comp (contDiff_const.mul h2)

/-- `|(χ_y²)'| ≤ 2 λ χ_y²` -/
lemma chiWeight_sq_deriv_bound {lam : ℝ} (hlam : 0 < lam) (y x : ℝ) :
    |deriv (fun x => chiWeight lam y x ^ 2) x| ≤ 2 * lam * chiWeight lam y x ^ 2 := by
  have hpos : 0 < 1 + (x - y) ^ 2 := by positivity
  have hs : 0 < Real.sqrt (1 + (x - y) ^ 2) := Real.sqrt_pos.2 hpos
  have h1 : HasDerivAt (fun z : ℝ => 1 + (z - y) ^ 2) (2 * (x - y)) x := by
    have := (((hasDerivAt_id x).sub_const y).pow 2).const_add 1
    refine this.congr_deriv ?_
    simp only [id, Nat.cast_ofNat]
    ring
  have h2 := h1.sqrt hpos.ne'
  have h3 := ((h2.const_mul (-(2 * lam))).exp)
  have hfun : (fun z => chiWeight lam y z ^ 2) =
      fun z => Real.exp (-(2 * lam) * Real.sqrt (1 + (z - y) ^ 2)) := funext (chiWeight_sq_eq lam y)
  rw [hfun, h3.deriv, chiWeight_sq_eq lam y x]
  set s : ℝ := Real.sqrt (1 + (x - y) ^ 2) with hs_def
  have habs : |x - y| ≤ s := Real.abs_le_sqrt (by nlinarith)
  have e : Real.exp (-(2 * lam) * s) * (-(2 * lam) * (2 * (x - y) / (2 * s))) =
      -(2 * lam * ((x - y) / s)) * Real.exp (-(2 * lam) * s) := by
    field_simp
  rw [e, abs_mul, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * lam),
    abs_of_pos (Real.exp_pos _), abs_div, abs_of_pos hs]
  have hd : |x - y| / s ≤ 1 := by rw [div_le_one hs]; exact habs
  have hE := (Real.exp_pos (-(2 * lam) * s)).le
  have h2l : 0 ≤ 2 * lam := by positivity
  calc 2 * lam * (|x - y| / s) * Real.exp (-(2 * lam) * s) ≤ 2 * lam * 1 * Real.exp (-(2 * lam) * s) := by
        gcongr
    _ = _ := by ring

/-! ### The truncation profile `η` and `η_R(x) = η(x/R)` -/

/-- `η(t) = smoothTransition(2 - t²)`: smooth, `η = 1` on `[-1,1]`, `η = 0` for `|t| ≥ 2`, `0 ≤ η ≤ 1`. -/
def etaProfile (t : ℝ) : ℝ := Real.smoothTransition (2 - t ^ 2)

lemma etaProfile_contDiff : ContDiff ℝ ∞ etaProfile := by
  unfold etaProfile
  exact (Real.smoothTransition.contDiff (n := ⊤)).comp (contDiff_const.sub (contDiff_id.pow 2))

lemma etaProfile_nonneg (t : ℝ) : 0 ≤ etaProfile t := Real.smoothTransition.nonneg _

lemma etaProfile_le_one (t : ℝ) : etaProfile t ≤ 1 := Real.smoothTransition.le_one _

lemma etaProfile_eq_one {t : ℝ} (h : |t| ≤ 1) : etaProfile t = 1 := by
  unfold etaProfile
  apply Real.smoothTransition.one_of_one_le
  have : t ^ 2 ≤ 1 := by
    have := abs_le.1 h
    nlinarith [this.1, this.2]
  linarith

lemma etaProfile_eq_zero {t : ℝ} (h : 2 ≤ |t|) : etaProfile t = 0 := by
  unfold etaProfile
  apply Real.smoothTransition.zero_of_nonpos
  have : 4 ≤ t ^ 2 := by
    have h2 : (2 : ℝ) ^ 2 ≤ |t| ^ 2 := pow_le_pow_left₀ (by norm_num) h 2
    rw [sq_abs] at h2
    linarith
  linarith

lemma etaProfile_deriv_bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ t, |deriv etaProfile t| ≤ c := by
  have hc : Continuous (deriv etaProfile) := etaProfile_contDiff.continuous_deriv (by exact_mod_cast le_top)
  obtain ⟨M0, hM0⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max M0 0, le_max_right _ _, fun t => ?_⟩
  by_cases ht : t ∈ Set.Icc (-2 : ℝ) 2
  · have := hM0 t ht
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  · have hz : deriv etaProfile t = 0 := by
      have h2 : 2 < |t| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
        rcases ht with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; exact h
      have hopen : IsOpen {s : ℝ | 2 < |s|} := isOpen_lt continuous_const continuous_abs
      have hev : etaProfile =ᶠ[nhds t] fun _ => (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds h2] with s hs
        exact etaProfile_eq_zero (le_of_lt hs)
      rw [hev.deriv_eq]; simp
    rw [hz]; simp

/-- `η_R(x) = η(x / R)`. -/
def etaR (R x : ℝ) : ℝ := etaProfile (x / R)

lemma etaR_contDiff (R : ℝ) : ContDiff ℝ ∞ (etaR R) := by
  unfold etaR
  exact etaProfile_contDiff.comp (contDiff_id.div_const R)

lemma etaR_deriv_bound {c : ℝ} (hc : ∀ t, |deriv etaProfile t| ≤ c) {R : ℝ} (hR : 0 < R) (x : ℝ) :
    |deriv (etaR R) x| ≤ c / R := by
  have hd : HasDerivAt etaProfile (deriv etaProfile (x / R)) (x / R) :=
    ((etaProfile_contDiff.differentiable (by simp)) (x / R)).hasDerivAt
  have h2 := hd.comp x ((hasDerivAt_id x).div_const R)
  have hfun : etaR R = etaProfile ∘ fun y => id y / R := by funext y; rfl
  rw [hfun, h2.deriv]
  simp only [id, one_div]
  rw [abs_mul, abs_of_pos (inv_pos.2 hR)]
  calc |deriv etaProfile (x / R)| * R⁻¹ ≤ c * R⁻¹ :=
        mul_le_mul_of_nonneg_right (hc _) (inv_pos.2 hR).le
    _ = c / R := by rw [div_eq_mul_inv]

/-! ### The truncated inequality -/

lemma truncated_step {lam : ℝ} (hlam : 0 < lam) (y : ℝ) {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (k : ℕ)
    {c : ℝ} (hc : ∀ t, |deriv etaProfile t| ≤ c) {R : ℝ} (hR : 1 ≤ R) :
    (∫ x in (-R)..R, chiWeight lam y x ^ 2 * density (k + 1) u x) ≤
      (∫ x in (-(2 * R))..(2 * R), chiWeight lam y x ^ 2 *
          (Real.sqrt (density (k + 2) u x) * Real.sqrt (density k u x))) +
        (2 * lam + c / R) * ∫ x in (-(2 * R))..(2 * R), chiWeight lam y x ^ 2 *
          (Real.sqrt (density (k + 1) u x) * Real.sqrt (density k u x)) := by
  have hR0 : 0 < R := by linarith
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc 0)
  set f : ℝ → ℝ := fun x => chiWeight lam y x ^ 2 * etaR R x with hf
  have hχ := chiWeight_sq_contDiff lam y
  have hη := etaR_contDiff R
  have hfsm : ContDiff ℝ ∞ f := hχ.mul hη
  have hf0 : ∀ x, 0 ≤ f x := fun x => mul_nonneg (by positivity) (etaProfile_nonneg _)
  have hαβ : -(2 * R) ≤ 2 * R := by linarith
  have hfl : f (-(2 * R)) = 0 := by
    simp only [hf, etaR]
    rw [etaProfile_eq_zero (by rw [show -(2 * R) / R = -2 by field_simp, abs_neg]; norm_num), mul_zero]
  have hfr : f (2 * R) = 0 := by
    simp only [hf, etaR]
    rw [etaProfile_eq_zero (by rw [show 2 * R / R = 2 by field_simp]; norm_num), mul_zero]
  have hrec := Comparison.multiplier_recurrence_interval hu hfsm hf0 hαβ hfl hfr k
  have cχ : Continuous fun x => chiWeight lam y x ^ 2 := hχ.continuous
  have cd : ∀ i, Continuous fun x => density i u x := fun i => Comparison.density_continuous hu i
  have cs : ∀ i, Continuous fun x => Real.sqrt (density i u x) := fun i =>
    Real.continuous_sqrt.comp (cd i)
  have cf : Continuous f := hfsm.continuous
  have cdf : Continuous (deriv f) := hfsm.continuous_deriv (by exact_mod_cast le_top)
  have hρ0 : ∀ i x, 0 ≤ density i u x := fun i x => density_nonneg' u i x
  -- (a) the left side
  have ha : (∫ x in (-R)..R, chiWeight lam y x ^ 2 * density (k + 1) u x) ≤
      ∫ x in (-(2 * R))..(2 * R), f x * density (k + 1) u x := by
    have h1 : (∫ x in (-R)..R, chiWeight lam y x ^ 2 * density (k + 1) u x) =
        ∫ x in (-R)..R, f x * density (k + 1) u x := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by linarith)] at hx
      have : etaR R x = 1 := by
        simp only [etaR]
        apply etaProfile_eq_one
        rw [abs_div, abs_of_pos hR0, div_le_one hR0, abs_le]
        constructor <;> linarith [hx.1, hx.2]
      simp only [hf, this, mul_one]
    rw [h1]
    exact intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (Filter.Eventually.of_forall fun x => mul_nonneg (hf0 x) (hρ0 _ x))
      ((cf.mul (cd (k + 1))).intervalIntegrable _ _)
  -- (b) the principal product
  have hb : (∫ x in (-(2 * R))..(2 * R), f x *
        (Real.sqrt (density (k + 2) u x) * Real.sqrt (density k u x))) ≤
      ∫ x in (-(2 * R))..(2 * R), chiWeight lam y x ^ 2 *
        (Real.sqrt (density (k + 2) u x) * Real.sqrt (density k u x)) := by
    refine intervalIntegral.integral_mono_on hαβ
      ((cf.mul ((cs _).mul (cs _))).intervalIntegrable _ _)
      ((cχ.mul ((cs _).mul (cs _))).intervalIntegrable _ _) fun x _ => ?_
    have hη1 : etaR R x ≤ 1 := etaProfile_le_one _
    have hp : 0 ≤ chiWeight lam y x ^ 2 * (Real.sqrt (density (k + 2) u x) * Real.sqrt (density k u x)) :=
      by positivity
    calc f x * (Real.sqrt (density (k + 2) u x) * Real.sqrt (density k u x))
        = (chiWeight lam y x ^ 2 * (Real.sqrt (density (k + 2) u x) * Real.sqrt (density k u x))) *
            etaR R x := by simp only [hf]; ring
      _ ≤ (chiWeight lam y x ^ 2 * (Real.sqrt (density (k + 2) u x) * Real.sqrt (density k u x))) * 1 :=
          mul_le_mul_of_nonneg_left hη1 hp
      _ = _ := mul_one _
  -- (c) the derivative term
  have hderiv : ∀ x, |deriv f x| ≤ (2 * lam + c / R) * chiWeight lam y x ^ 2 := by
    intro x
    have hd : deriv f x = deriv (fun x => chiWeight lam y x ^ 2) x * etaR R x +
        chiWeight lam y x ^ 2 * deriv (etaR R) x :=
      deriv_mul ((hχ.differentiable (by simp)) x) ((hη.differentiable (by simp)) x)
    rw [hd]
    have t1 : |deriv (fun x => chiWeight lam y x ^ 2) x * etaR R x| ≤ 2 * lam * chiWeight lam y x ^ 2 := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ etaR R x from etaProfile_nonneg _)]
      calc |deriv (fun x => chiWeight lam y x ^ 2) x| * etaR R x ≤
          |deriv (fun x => chiWeight lam y x ^ 2) x| * 1 :=
            mul_le_mul_of_nonneg_left (etaProfile_le_one _) (abs_nonneg _)
        _ ≤ _ := by rw [mul_one]; exact chiWeight_sq_deriv_bound hlam y x
    have t2 : |chiWeight lam y x ^ 2 * deriv (etaR R) x| ≤ c / R * chiWeight lam y x ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc chiWeight lam y x ^ 2 * |deriv (etaR R) x| ≤ chiWeight lam y x ^ 2 * (c / R) :=
            mul_le_mul_of_nonneg_left (etaR_deriv_bound hc hR0 x) (by positivity)
        _ = _ := by ring
    calc _ ≤ |deriv (fun x => chiWeight lam y x ^ 2) x * etaR R x| +
          |chiWeight lam y x ^ 2 * deriv (etaR R) x| := abs_add_le _ _
      _ ≤ 2 * lam * chiWeight lam y x ^ 2 + c / R * chiWeight lam y x ^ 2 := add_le_add t1 t2
      _ = _ := by ring
  have hcd : ∫ x in (-(2 * R))..(2 * R), |deriv f x| *
        (Real.sqrt (density (k + 1) u x) * Real.sqrt (density k u x)) ≤
      (2 * lam + c / R) * ∫ x in (-(2 * R))..(2 * R), chiWeight lam y x ^ 2 *
        (Real.sqrt (density (k + 1) u x) * Real.sqrt (density k u x)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hαβ
      ((cdf.abs.mul ((cs _).mul (cs _))).intervalIntegrable _ _)
      ((continuous_const.mul (cχ.mul ((cs _).mul (cs _)))).intervalIntegrable _ _) fun x _ => ?_
    have hp : 0 ≤ Real.sqrt (density (k + 1) u x) * Real.sqrt (density k u x) := by positivity
    calc |deriv f x| * (Real.sqrt (density (k + 1) u x) * Real.sqrt (density k u x))
        ≤ ((2 * lam + c / R) * chiWeight lam y x ^ 2) *
            (Real.sqrt (density (k + 1) u x) * Real.sqrt (density k u x)) :=
          mul_le_mul_of_nonneg_right (hderiv x) hp
      _ = _ := by ring
  exact ha.trans (hrec.trans (add_le_add hb hcd))

/-! ### Global finite quantities and the interval bounds -/

lemma wi_integrable {lam y : ℝ} {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) {i : ℕ}
    (h : weightedIntegral lam y u i < ⊤) :
    Integrable (fun x => chiWeight lam y x ^ 2 * density i u x) ∧
      (weightedIntegral lam y u i).toReal = ∫ x, chiWeight lam y x ^ 2 * density i u x := by
  have hc : Continuous fun x => chiWeight lam y x ^ 2 * density i u x :=
    ((chiWeight_continuous lam y).pow 2).mul (Comparison.density_continuous hu i)
  have hnn : ∀ x, 0 ≤ chiWeight lam y x ^ 2 * density i u x := fun x =>
    mul_nonneg (by positivity) (density_nonneg' u i x)
  have hint : Integrable (fun x => chiWeight lam y x ^ 2 * density i u x) := by
    refine ⟨hc.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have : (∫⁻ x, ‖chiWeight lam y x ^ 2 * density i u x‖ₑ) = weightedIntegral lam y u i := by
      unfold weightedIntegral
      refine lintegral_congr fun x => ?_
      rw [Real.enorm_eq_ofReal (hnn x)]
    rw [this]; exact h
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hnn) hc.aestronglyMeasurable]
  rfl

lemma interval_le_global {lam y : ℝ} {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) {i : ℕ}
    (h : weightedIntegral lam y u i < ⊤) {α β : ℝ} (hαβ : α ≤ β) :
    (∫ x in α..β, chiWeight lam y x ^ 2 * density i u x) ≤ (weightedIntegral lam y u i).toReal := by
  obtain ⟨hint, he⟩ := wi_integrable hu h
  rw [he, intervalIntegral.integral_of_le hαβ]
  exact setIntegral_le_integral hint (Filter.Eventually.of_forall fun x =>
    mul_nonneg (by positivity) (density_nonneg' u i x))

lemma interval_cs_global {lam y : ℝ} {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) {i j : ℕ}
    (hi : weightedIntegral lam y u i < ⊤) (hj : weightedIntegral lam y u j < ⊤) {α β : ℝ}
    (hαβ : α ≤ β) :
    (∫ x in α..β, chiWeight lam y x ^ 2 * (Real.sqrt (density i u x) * Real.sqrt (density j u x))) ≤
      Real.sqrt (weightedIntegral lam y u i).toReal * Real.sqrt (weightedIntegral lam y u j).toReal := by
  have cχ := chiWeight_continuous lam y
  have cs : ∀ m, Continuous fun x => Real.sqrt (density m u x) := fun m =>
    Real.continuous_sqrt.comp (Comparison.density_continuous hu m)
  have h := Comparison.integral_mul_le_sqrt (f := fun x => chiWeight lam y x * Real.sqrt (density i u x))
    (g := fun x => chiWeight lam y x * Real.sqrt (density j u x)) (cχ.mul (cs i)) (cχ.mul (cs j)) hαβ
  have e1 : ∀ m x, (chiWeight lam y x * Real.sqrt (density m u x)) ^ 2 =
      chiWeight lam y x ^ 2 * density m u x := fun m x => by
    rw [mul_pow, Real.sq_sqrt (density_nonneg' u m x)]
  have e2 : (fun x => chiWeight lam y x ^ 2 *
      (Real.sqrt (density i u x) * Real.sqrt (density j u x))) =
      fun x => (chiWeight lam y x * Real.sqrt (density i u x)) *
        (chiWeight lam y x * Real.sqrt (density j u x)) := by
    funext x; ring
  rw [e2]
  simp only [e1] at h
  refine h.trans ?_
  exact mul_le_mul (Real.sqrt_le_sqrt (interval_le_global hu hi hαβ))
    (Real.sqrt_le_sqrt (interval_le_global hu hj hαβ)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-! ### The limit `R → ∞` -/

lemma global_step {lam : ℝ} (hlam : 0 < lam) (y : ℝ) {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (k : ℕ)
    (h0 : weightedIntegral lam y u k < ⊤) (h1 : weightedIntegral lam y u (k + 1) < ⊤)
    (h2 : weightedIntegral lam y u (k + 2) < ⊤) :
    (weightedIntegral lam y u (k + 1)).toReal ≤
      Real.sqrt (weightedIntegral lam y u (k + 2)).toReal * Real.sqrt (weightedIntegral lam y u k).toReal +
        2 * lam * (Real.sqrt (weightedIntegral lam y u (k + 1)).toReal *
          Real.sqrt (weightedIntegral lam y u k).toReal) := by
  obtain ⟨c, hc0, hc⟩ := etaProfile_deriv_bound
  set n1 := (weightedIntegral lam y u (k + 1)).toReal with hn1
  set T := Real.sqrt (weightedIntegral lam y u (k + 2)).toReal * Real.sqrt (weightedIntegral lam y u k).toReal
    with hT
  set S := Real.sqrt (weightedIntegral lam y u (k + 1)).toReal * Real.sqrt (weightedIntegral lam y u k).toReal
    with hS
  have hS0 : 0 ≤ S := by positivity
  have hstep : ∀ R : ℝ, 1 ≤ R → (∫ x in (-R)..R, chiWeight lam y x ^ 2 * density (k + 1) u x) ≤
      T + (2 * lam + c / R) * S := by
    intro R hR
    have h := truncated_step hlam y hu k hc hR
    have hR0 : 0 < R := by linarith
    have b1 := interval_cs_global hu h2 h0 (α := -(2 * R)) (β := 2 * R) (by linarith)
    have b2 := interval_cs_global hu h1 h0 (α := -(2 * R)) (β := 2 * R) (by linarith)
    have hcoef : 0 ≤ 2 * lam + c / R := by positivity
    exact h.trans (add_le_add b1 (mul_le_mul_of_nonneg_left b2 hcoef))
  -- the left side tends to `n1`
  obtain ⟨hint, he⟩ := wi_integrable hu h1
  have hlim : Filter.Tendsto (fun R : ℝ => ∫ x in (-R)..R, chiWeight lam y x ^ 2 * density (k + 1) u x)
      Filter.atTop (nhds n1) := by
    rw [hn1, he]
    exact intervalIntegral_tendsto_integral hint Filter.tendsto_neg_atTop_atBot Filter.tendsto_id
  have hrhs : Filter.Tendsto (fun R : ℝ => T + (2 * lam + c / R) * S) Filter.atTop
      (nhds (T + (2 * lam + 0) * S)) := by
    have : Filter.Tendsto (fun R : ℝ => c / R) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Filter.tendsto_id
    exact tendsto_const_nhds.add ((tendsto_const_nhds.add this).mul tendsto_const_nhds)
  have := le_of_tendsto_of_tendsto hlim hrhs
    (Filter.eventually_atTop.2 ⟨1, fun R hR => hstep R hR⟩)
  calc n1 ≤ T + (2 * lam + 0) * S := this
    _ = _ := by ring

/-! ### The weighted form -/

lemma weightedQFin_eq {p a b : ℝ} (hb : 0 < b) (lam y : ℝ) (u : ℝ → ℂ) (j : ℕ)
    (h : weight p a b j * weightedIntegral lam y u j < ⊤) :
    weightedQFin p a b lam y u j h =
      Comparison.energyWeight p a b j * (weightedIntegral lam y u j).toReal := by
  unfold weightedQFin
  have hw : weight p a b j = ENNReal.ofReal (Comparison.energyWeight p a b j) := rfl
  rw [ENNReal.toReal_mul, hw, ENNReal.toReal_ofReal (Comparison.energyWeight_pos hb j).le]

lemma weightedVFin_eq {p a b : ℝ} (hb : 0 < b) (lam y : ℝ) (u : ℝ → ℂ) (j : ℕ)
    (h : weight p a b j * weightedIntegral lam y u j < ⊤) :
    weightedVFin p a b lam y u j h =
      Real.sqrt (Comparison.energyWeight p a b j) * Real.sqrt (weightedIntegral lam y u j).toReal := by
  unfold weightedVFin
  rw [weightedQFin_eq hb, Real.sqrt_mul (Comparison.energyWeight_pos hb j).le]

lemma wi_lt_top {p a b : ℝ} (hb : 0 < b) {lam y : ℝ} {u : ℝ → ℂ} {j : ℕ}
    (h : weight p a b j * weightedIntegral lam y u j < ⊤) : weightedIntegral lam y u j < ⊤ := by
  by_contra hcon
  rw [not_lt, top_le_iff] at hcon
  rw [hcon, ENNReal.mul_top (weight_ne_zero hb j)] at h
  exact lt_irrefl _ h

/-- **MO-11** (`thm:MO-11`): the global recurrence with one global weight. -/
theorem weighted_grade_recurrence {p b a lam : ℝ} (hp : 2 ≤ p) (hb : 0 < b) (ha : 0 ≤ a)
    (hlam : 0 < lam) (u : ℝ → ℂ) (hu : ContDiff ℝ ∞ u) (y : ℝ)
    (hfin : ∀ j : ℕ, weight p a b j * weightedIntegral lam y u j < ⊤) (k : ℕ) :
    weightedVFin p a b lam y u (k + 1) (hfin (k + 1)) ^ 2 ≤
      (Comparison.energyWeight p a b (k + 1) /
          Real.sqrt (Comparison.energyWeight p a b k * Comparison.energyWeight p a b (k + 2))) *
          weightedVFin p a b lam y u k (hfin k) * weightedVFin p a b lam y u (k + 2) (hfin (k + 2)) +
        2 * lam * Real.sqrt (Comparison.energyWeight p a b (k + 1) / Comparison.energyWeight p a b k) *
          weightedVFin p a b lam y u k (hfin k) * weightedVFin p a b lam y u (k + 1) (hfin (k + 1)) := by
  have _ := hp; have _ := ha
  have g := global_step hlam y hu k (wi_lt_top hb (hfin k)) (wi_lt_top hb (hfin (k + 1)))
    (wi_lt_top hb (hfin (k + 2)))
  rw [weightedVFin_eq hb, weightedVFin_eq hb, weightedVFin_eq hb]
  set w0 := Comparison.energyWeight p a b k with hw0
  set w1 := Comparison.energyWeight p a b (k + 1) with hw1
  set w2 := Comparison.energyWeight p a b (k + 2) with hw2
  set n0 := (weightedIntegral lam y u k).toReal with hn0
  set n1 := (weightedIntegral lam y u (k + 1)).toReal with hn1
  set n2 := (weightedIntegral lam y u (k + 2)).toReal with hn2
  have p0 : 0 < w0 := Comparison.energyWeight_pos hb k
  have p1 : 0 < w1 := Comparison.energyWeight_pos hb (k + 1)
  have p2 : 0 < w2 := Comparison.energyWeight_pos hb (k + 2)
  have s0 : 0 < Real.sqrt w0 := Real.sqrt_pos.2 p0
  have s1 : 0 < Real.sqrt w1 := Real.sqrt_pos.2 p1
  have s2 : 0 < Real.sqrt w2 := Real.sqrt_pos.2 p2
  have e1 : Real.sqrt w1 * Real.sqrt w1 = w1 := Real.mul_self_sqrt p1.le
  have eA : w1 / Real.sqrt (w0 * w2) * (Real.sqrt w0 * Real.sqrt n0) * (Real.sqrt w2 * Real.sqrt n2) =
      w1 * (Real.sqrt n2 * Real.sqrt n0) := by
    rw [Real.sqrt_mul p0.le]
    field_simp
  have eR : Real.sqrt (w1 / w0) * (Real.sqrt w0 * Real.sqrt n0) * (Real.sqrt w1 * Real.sqrt n1) =
      w1 * (Real.sqrt n1 * Real.sqrt n0) := by
    rw [Real.sqrt_div p1.le]
    calc Real.sqrt w1 / Real.sqrt w0 * (Real.sqrt w0 * Real.sqrt n0) * (Real.sqrt w1 * Real.sqrt n1)
        = (Real.sqrt w1 * Real.sqrt w1) * (Real.sqrt n1 * Real.sqrt n0) := by
          field_simp
      _ = _ := by rw [e1]
  have eV : (Real.sqrt w1 * Real.sqrt n1) ^ 2 = w1 * n1 := by
    rw [mul_pow, Real.sq_sqrt p1.le, Real.sq_sqrt (by
      rw [hn1]; exact ENNReal.toReal_nonneg)]
  have e3 : 2 * lam * Real.sqrt (w1 / w0) * (Real.sqrt w0 * Real.sqrt n0) * (Real.sqrt w1 * Real.sqrt n1) =
      2 * lam * (w1 * (Real.sqrt n1 * Real.sqrt n0)) := by
    rw [← eR]; ring
  rw [eV, e3, eA]
  have := mul_le_mul_of_nonneg_left g p1.le
  calc w1 * n1 ≤ w1 * (Real.sqrt n2 * Real.sqrt n0 + 2 * lam * (Real.sqrt n1 * Real.sqrt n0)) := this
    _ = _ := by ring

end NlsGge.InfiniteVolume.PositiveEnergy
