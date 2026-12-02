import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The regularized logarithm in the fixed-period Lieb--Liniger source, § comparison.
The defining integral retains its singular endpoint; integrability is proved separately.
-/
noncomputable section
namespace LiebLiniger.FixedPeriod
open Set MeasureTheory

/-- The literal integrand of the regularized logarithm. -/
def regularizedLogIntegrand (ε r t : ℝ) : ℝ :=
  Real.log (Real.sqrt (r * r + ε * ε * t * t))

/-- The regularized logarithm, defined by its source integral. -/
def ell (ε r : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, regularizedLogIntegrand ε r t

lemma regularizedLogIntegrand_zero {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    regularizedLogIntegrand ε 0 t = Real.log ε + Real.log t := by
  unfold regularizedLogIntegrand
  rw [show (0 : ℝ) * 0 + ε * ε * t * t = (ε * t) ^ 2 by ring,
    Real.sqrt_sq (mul_pos hε ht).le, Real.log_mul hε.ne' ht.ne']

/-- The singularity at zero is integrable, including the endpoint `r = 0`. -/
theorem ell_zero_integrable {ε : ℝ} (hε : 0 < ε) :
    IntervalIntegrable (regularizedLogIntegrand ε 0) volume 0 1 := by
  have hi : IntervalIntegrable (fun t : ℝ => Real.log ε + Real.log t) volume 0 1 :=
    intervalIntegrable_const.add intervalIntegral.intervalIntegrable_log'
  apply hi.congr_uIoo
  intro t ht
  rw [uIoo_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
  exact (regularizedLogIntegrand_zero hε ht.1).symm

/-- The source endpoint value, with its integrability obligation discharged above. -/
theorem ell_zero {ε : ℝ} (hε : 0 < ε) : ell ε 0 = Real.log ε - 1 := by
  have hi := ell_zero_integrable hε
  unfold ell
  calc
    (∫ t in (0 : ℝ)..1, regularizedLogIntegrand ε 0 t) =
        ∫ t in (0 : ℝ)..1, (Real.log ε + Real.log t) := by
      apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
      intro t ht
      exact regularizedLogIntegrand_zero hε ht.1
    _ = Real.log ε - 1 := by
      rw [intervalIntegral.integral_add intervalIntegrable_const intervalIntegral.intervalIntegrable_log',
        intervalIntegral.integral_const, _root_.integral_log]
      simp
      ring

lemma regularizedLog_radicand_pos {r ε t : ℝ} (hr : 0 < r) :
    0 < r * r + ε * ε * t * t := by
  have hs : 0 ≤ (ε * t) ^ 2 := sq_nonneg (ε * t)
  nlinarith [mul_self_pos.mpr hr.ne']

theorem regularizedLogIntegrand_continuous {ε r : ℝ} (hr : 0 < r) :
    Continuous (regularizedLogIntegrand ε r) := by
  apply Continuous.log
  · exact Real.continuous_sqrt.comp (by fun_prop)
  · intro t
    exact (Real.sqrt_pos.2 (regularizedLog_radicand_pos hr)).ne'

theorem ell_integrable {ε r : ℝ} (hr : 0 < r) :
    IntervalIntegrable (regularizedLogIntegrand ε r) volume 0 1 :=
  (regularizedLogIntegrand_continuous hr).intervalIntegrable 0 1

/-- The source antiderivative before endpoint evaluation. -/
def ellPrimitive (ε r t : ℝ) : ℝ :=
  t * Real.log (r * r + ε * ε * t * t) / 2 - t +
    r / ε * Real.arctan (ε * t / r)

lemma ellPrimitive_hasDerivAt {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) (t : ℝ) :
    HasDerivAt (ellPrimitive ε r) (regularizedLogIntegrand ε r t) t := by
  have hH := regularizedLog_radicand_pos (ε := ε) (t := t) hr
  have hpoly : HasDerivAt (fun s : ℝ => r * r + ε * ε * s * s)
      (2 * ε * ε * t) t := by
    convert (hasDerivAt_const t (r * r)).add
      (((hasDerivAt_const t (ε * ε)).mul (hasDerivAt_id t)).mul (hasDerivAt_id t)) using 1 <;> (try funext s) <;> dsimp <;> ring
  have hlin : HasDerivAt (fun s : ℝ => ε * s / r) (ε / r) t := by
    convert ((hasDerivAt_id t).const_mul ε).div_const r using 1 <;> (try funext s) <;> (try dsimp) <;> ring
  have h := ((((hasDerivAt_id t).mul (hpoly.log hH.ne')).div_const 2).sub
      (hasDerivAt_id t)).add (hlin.arctan.const_mul (r / ε))
  convert h using 1
  · funext s
    rfl
  · dsimp only [regularizedLogIntegrand, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, id_eq]
    rw [Real.log_sqrt hH.le]
    have hA : 1 + (ε * t / r) ^ 2 ≠ 0 := by positivity
    field_simp [hr.ne', hε.ne', hH.ne', hA]
    <;> ring

/-- Evaluation for positive separation; no integrability assumption is added. -/
theorem ell_formula {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    ell ε r = r / ε * Real.arctan (ε / r) + Real.log (r * r + ε * ε) / 2 - 1 := by
  have hi := ell_integrable (ε := ε) hr
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => ellPrimitive_hasDerivAt hε hr t) hi
  unfold ell
  rw [hf]
  simp only [ellPrimitive, one_mul, mul_one, zero_mul, mul_zero, zero_div,
    Real.arctan_zero, add_zero, sub_zero]
  ring

/-- The lower bound is stated only for positive separation, as in the source. -/
theorem log_le_ell {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    Real.log r ≤ ell ε r := by
  have h := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    (intervalIntegrable_const (c := Real.log r)) (ell_integrable (ε := ε) hr)
    (fun t _ => Real.log_le_log hr (Real.le_sqrt_of_sq_le (by
      nlinarith [sq_nonneg (ε * t)])))
  simpa [ell, regularizedLogIntegrand] using h

/-- The upper bound includes the singular endpoint. -/
theorem ell_le_log_add {ε r : ℝ} (hε : 0 < ε) (hr : 0 ≤ r) :
    ell ε r ≤ Real.log (r + ε) := by
  rcases hr.eq_or_lt with hr | hr
  · subst r
    rw [ell_zero hε, zero_add]
    linarith
  · have h := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
      (ell_integrable (ε := ε) hr) (intervalIntegrable_const (c := Real.log (r + ε)))
      (fun t ht => Real.log_le_log
        (Real.sqrt_pos.2 (regularizedLog_radicand_pos hr))
        ((Real.sqrt_le_left (by positivity : 0 ≤ r + ε)).2 (by
          have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
          have he := mul_le_mul_of_nonneg_left ht2 (sq_nonneg ε)
          nlinarith [mul_pos hr hε])))
    simpa [ell, regularizedLogIntegrand] using h

theorem ell_integrable_of_nonneg {ε r : ℝ} (hε : 0 < ε) (hr : 0 ≤ r) :
    IntervalIntegrable (regularizedLogIntegrand ε r) volume 0 1 := by
  rcases hr.eq_or_lt with hr | hr
  · subst r
    exact ell_zero_integrable hε
  · exact ell_integrable hr

/-- Monotonicity also includes a comparison with the singular endpoint. -/
theorem ell_monotoneOn {ε : ℝ} (hε : 0 < ε) : MonotoneOn (ell ε) (Ici 0) := by
  intro r hr s hs hrs
  change 0 ≤ r at hr
  change 0 ≤ s at hs
  apply intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num)
    (ell_integrable_of_nonneg hε hr) (ell_integrable_of_nonneg hε hs)
  intro t ht
  apply Real.log_le_log
  · apply Real.sqrt_pos.2
    have he : 0 < ε * t := mul_pos hε ht.1
    nlinarith [sq_pos_of_pos he, sq_nonneg r]
  · apply Real.sqrt_le_sqrt
    exact add_le_add (mul_self_le_mul_self hr hrs) le_rfl

/-- An algebraic expression smooth across zero, used only on nonnegative separations. -/
def ellSmooth (ε r : ℝ) : ℝ :=
  r / ε * (Real.pi / 2 - Real.arctan (r / ε)) +
    Real.log (r * r + ε * ε) / 2 - 1

lemma ell_eq_ellSmooth {ε r : ℝ} (hε : 0 < ε) (hr : 0 ≤ r) :
    ell ε r = ellSmooth ε r := by
  rcases hr.eq_or_lt with hr | hr
  · subst r
    rw [ell_zero hε]
    unfold ellSmooth
    simp only [zero_div, zero_mul, zero_add]
    rw [Real.log_mul hε.ne' hε.ne']
    ring
  · rw [ell_formula hε hr]
    have ha : Real.arctan (ε / r) = Real.pi / 2 - Real.arctan (r / ε) := by
      simpa only [inv_div] using Real.arctan_inv_of_pos (div_pos hr hε)
    rw [ha]
    rfl

lemma ellSmooth_continuous {ε : ℝ} (hε : 0 < ε) : Continuous (ellSmooth ε) := by
  have hp : ∀ r : ℝ, r * r + ε * ε ≠ 0 := by
    intro r
    have hh : 0 < ε * ε := mul_pos hε hε
    nlinarith [sq_nonneg r]
  have hc : Continuous (fun r : ℝ => Real.log (r * r + ε * ε)) :=
    (by fun_prop : Continuous (fun r : ℝ => r * r + ε * ε)).log hp
  exact (((continuous_id.div_const ε).mul
    (continuous_const.sub (Real.continuous_arctan.comp (continuous_id.div_const ε)))).add
      (hc.div_const 2)).sub continuous_const

/-- Continuity on the closed source carrier, including the collision endpoint. -/
theorem ell_continuousOn {ε : ℝ} (hε : 0 < ε) : ContinuousOn (ell ε) (Ici 0) :=
  (ellSmooth_continuous hε).continuousOn.congr (fun r hr => ell_eq_ellSmooth hε hr)

lemma ellSmooth_hasDerivAt {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    HasDerivAt (ellSmooth ε) ((Real.pi / 2 - Real.arctan (r / ε)) / ε) r := by
  have hH : 0 < r * r + ε * ε := by nlinarith [sq_nonneg r, mul_pos hε hε]
  have hp : HasDerivAt (fun s : ℝ => s * s + ε * ε) (2 * r) r := by
    convert ((hasDerivAt_id r).mul (hasDerivAt_id r)).add_const (ε * ε) using 1 <;> (try funext s) <;> dsimp <;> ring
  have hl := (hasDerivAt_id r).div_const ε
  have h := (((hl.mul ((hasDerivAt_const r (Real.pi / 2)).sub hl.arctan)).add
    ((hp.log hH.ne').div_const 2)).sub_const 1)
  convert h using 1
  · funext s
    rfl
  · dsimp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, id_eq]
    have hA : 1 + (r / ε) ^ 2 ≠ 0 := by positivity
    field_simp [hε.ne', hH.ne', hA]
    <;> ring

/-- The positive-separation derivative of the source integral. -/
theorem ell_hasDerivAt {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    HasDerivAt (ell ε) (Real.arctan (ε / r) / ε) r := by
  have ha : Real.arctan (ε / r) = Real.pi / 2 - Real.arctan (r / ε) := by
    simpa only [inv_div] using Real.arctan_inv_of_pos (div_pos hr hε)
  rw [ha]
  apply (ellSmooth_hasDerivAt hε r).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with s hs
  exact ell_eq_ellSmooth hε hs.le

/-- The right derivative at collision retains the source factor `π/(2ε)`. -/
theorem ell_right_derivative {ε : ℝ} (hε : 0 < ε) :
    HasDerivWithinAt (ell ε) (Real.pi / (2 * ε)) (Ici 0) 0 := by
  have h := (ellSmooth_hasDerivAt hε 0).hasDerivWithinAt (s := Ici (0 : ℝ))
  have hc := h.congr (fun r hr => ell_eq_ellSmooth hε hr)
    (ell_eq_ellSmooth hε (le_refl 0))
  convert hc using 1 <;> simp only [zero_div, Real.arctan_zero, sub_zero] <;> ring

/-- Concavity on the full nonnegative source carrier. -/
theorem ell_concaveOn {ε : ℝ} (hε : 0 < ε) : ConcaveOn ℝ (Ici 0) (ell ε) := by
  have hc : ConcaveOn ℝ (Ici 0) (ellSmooth ε) := by
    apply AntitoneOn.concaveOn_of_deriv (convex_Ici 0)
      (ellSmooth_continuous hε).continuousOn
      (fun r _ => (ellSmooth_hasDerivAt hε r).differentiableAt.differentiableWithinAt)
    intro r _ s _ hrs
    rw [(ellSmooth_hasDerivAt hε r).deriv, (ellSmooth_hasDerivAt hε s).deriv]
    exact div_le_div_of_nonneg_right
      (sub_le_sub_left (Real.arctan_mono (div_le_div_of_nonneg_right hrs hε.le)) _) hε.le
  exact hc.congr (fun r hr => (ell_eq_ellSmooth hε hr).symm)

/-- The second derivative on the open half-line, with its exact source denominator. -/
theorem ell_second_derivative {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    deriv (deriv (ell ε)) r = -(r * r + ε * ε)⁻¹ := by
  have hH : r * r + ε * ε ≠ 0 := (add_pos (mul_pos hr hr) (mul_pos hε hε)).ne'
  have hA : 1 + (ε / r) ^ 2 ≠ 0 := by positivity
  have h : HasDerivAt (fun s : ℝ => Real.arctan (ε / s) / ε)
      (-(r * r + ε * ε)⁻¹) r := by
    convert (((hasDerivAt_const r ε).div (hasDerivAt_id r) hr.ne').arctan.div_const ε) using 1
    · funext s
      dsimp
    · dsimp only [Pi.div_apply, id_eq]
      field_simp [hr.ne', hε.ne', hH, hA]
      <;> ring
  have ht : HasDerivAt (deriv (ell ε)) (-(r * r + ε * ε)⁻¹) r := by
    apply h.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hr] with s hs
    exact (ell_hasDerivAt hε hs).deriv
  exact ht.deriv

lemma ell_deriv_pos {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    0 < deriv (ell ε) r := by
  rw [(ell_hasDerivAt hε hr).deriv]
  exact div_pos (Real.arctan_pos.mpr (div_pos hε hr)) hε

lemma ell_second_derivative_neg {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    deriv (deriv (ell ε)) r < 0 := by
  rw [ell_second_derivative hε hr]
  exact neg_lt_zero.mpr (inv_pos.mpr (add_pos (mul_pos hr hr) (mul_pos hε hε)))

end LiebLiniger.FixedPeriod
