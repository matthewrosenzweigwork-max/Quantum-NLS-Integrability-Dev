import Mathlib
import NlsGge.Hierarchy.Positive.Definitions
import NlsGge.InfiniteVolume.PositiveEnergy.Comparison.Symmetry
import NlsGge.InfiniteVolume.PositiveEnergy.Comparison.Ratios
import NlsGge.InfiniteVolume.PositiveEnergy.Comparison.Recurrence

/-!
# MO-09: a fixed finite block on a padded unit cell (`thm:MO-09`)

Export `NlsGge.InfiniteVolume.PositiveEnergy.finite_block_on_padded_cell`

of one smooth bump, `φ(-1)=φ(2)=0`, `φ=1` on `[0,1]`, `0 ≤ φ ≤ 1`, `|φ'| ≤ M`), the quantities
`z_k = w_k ∫_{J_n} φ_n^{2k} ρ_{2k}`, the recurrence
`z_k ≤ A_* √(z_{k-1} z_{k+1}) + H z_{k-1}` from cut-off symmetry of the one-based operator and the
commutator `[A_u, f] = -i f' B_0` (`Comparison/Symmetry.lean`), the factorial ratios
(`Comparison/Ratios.lean`) and the interior-maximum lemma (`Comparison/Recurrence.lean`).  No `sorry`.
-/
set_option autoImplicit false

noncomputable section
open scoped ComplexConjugate ContDiff
open NlsGge.Hierarchy.Positive

namespace NlsGge.InfiniteVolume.PositiveEnergy.Comparison

/-! ### Stage G: smoothness, support and continuity of the graded components -/

lemma gradedComponent_contDiff {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (k m : ℕ) :
    ContDiff ℝ ∞ (fun x => gradedComponent k m u x) := by
  induction k generalizing m with
  | zero =>
    by_cases hm : m = 1
    · subst hm
      have : (fun x => gradedComponent 0 1 u x) = fun x => conj (u x) :=
        funext fun x => gradedComponent_zero_one u x
      rw [this]; exact contDiff_conj_comp hu
    · have : (fun x => gradedComponent 0 m u x) = fun _ => 0 :=
        funext fun x => gradedComponent_zero_of_ne u m hm x
      rw [this]; exact contDiff_const
  | succ k ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have : (fun x => gradedComponent (k + 1) 0 u x) = fun _ => 0 :=
        funext fun x => gradedComponent_grade_zero (k + 1) u x
      rw [this]; exact contDiff_const
    · have heq : (fun x => gradedComponent (k + 1) m u x) = fun x =>
          -(Complex.I / (m : ℂ)) * deriv (fun y => gradedComponent k m u y) x
            + Complex.I * conj (u x) * gradedComponent k (m - 1) u x
            - Complex.I * u x * gradedComponent k (m + 1) u x :=
        funext fun x => gradedComponent_succ k m hm u x
      rw [heq]
      exact (((contDiff_const.mul (contDiff_deriv_of_contDiff (ih m))).add
        ((contDiff_const.mul (contDiff_conj_comp hu)).mul (ih (m - 1)))).sub
        ((contDiff_const.mul hu).mul (ih (m + 1))))

lemma gradedComponent_eq_zero_of_gt (u : ℝ → ℂ) (k m : ℕ) (hm : k + 1 < m) :
    (fun x => gradedComponent k m u x) = fun _ => 0 := by
  induction k generalizing m with
  | zero => funext x; exact gradedComponent_zero_of_ne u m (by omega) x
  | succ k ih =>
    funext x
    have hm1 : 1 ≤ m := by omega
    have h2 : gradedComponent k (m - 1) u x = 0 := congrFun (ih (m - 1) (by omega)) x
    have h3 : gradedComponent k (m + 1) u x = 0 := congrFun (ih (m + 1) (by omega)) x
    rw [gradedComponent_succ k m hm1 u x, ih m (by omega), h2, h3]
    simp

lemma density_eq_sum_range (u : ℝ → ℂ) (k N : ℕ) (hN : k + 2 ≤ N) (x : ℝ) :
    density k u x = ∑ m ∈ Finset.range N, ‖gradedComponent k m u x‖ ^ 2 := by
  unfold density
  refine Finset.sum_subset ?_ ?_
  · intro m hm
    rw [Finset.mem_Icc] at hm
    rw [Finset.mem_range]; omega
  · intro m hm hnot
    rw [Finset.mem_Icc] at hnot
    by_cases h0 : m = 0
    · subst h0; simp [gradedComponent_grade_zero]
    · have : k + 1 < m := by omega
      have h := congrFun (gradedComponent_eq_zero_of_gt u k m this) x
      simp [h]

lemma density_continuous {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (k : ℕ) :
    Continuous (fun x => density k u x) := by
  unfold density
  exact continuous_finset_sum _ fun m _ =>
    ((gradedComponent_contDiff hu k m).continuous.norm).pow 2


/-! ### The cut-off bump and Cauchy-Schwarz -/
/-! the bump `φ` -/

/-- the cut-off profile: smooth, `φ(-1)=φ(2)=0`, `φ=1` on `[0,1]`, `0 ≤ φ ≤ 1`. -/
def cutoffφ (x : ℝ) : ℝ := Real.smoothTransition (x + 1) * Real.smoothTransition (2 - x)

lemma cutoffφ_contDiff : ContDiff ℝ ∞ cutoffφ := by
  unfold cutoffφ
  exact ((Real.smoothTransition.contDiff (n := ⊤)).comp (contDiff_id.add contDiff_const)).mul
    ((Real.smoothTransition.contDiff (n := ⊤)).comp (contDiff_const.sub contDiff_id))

lemma cutoffφ_nonneg (x : ℝ) : 0 ≤ cutoffφ x :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

lemma cutoffφ_le_one (x : ℝ) : cutoffφ x ≤ 1 := by
  unfold cutoffφ
  calc Real.smoothTransition (x + 1) * Real.smoothTransition (2 - x)
      ≤ 1 * 1 := mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
        (Real.smoothTransition.nonneg _) zero_le_one
    _ = 1 := one_mul 1

lemma cutoffφ_left : cutoffφ (-1) = 0 := by
  unfold cutoffφ
  rw [Real.smoothTransition.zero_of_nonpos (by norm_num : (-1 : ℝ) + 1 ≤ 0), zero_mul]

lemma cutoffφ_right : cutoffφ 2 = 0 := by
  unfold cutoffφ
  rw [Real.smoothTransition.zero_of_nonpos (by norm_num : (2 : ℝ) - 2 ≤ 0), mul_zero]

lemma cutoffφ_eq_one {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : cutoffφ x = 1 := by
  unfold cutoffφ
  rw [Real.smoothTransition.one_of_one_le (by linarith [hx.1]),
    Real.smoothTransition.one_of_one_le (by linarith [hx.2]), one_mul]

/-- a uniform bound on `φ'` -/
lemma cutoffφ_deriv_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |deriv cutoffφ x| ≤ M := by
  have hc : Continuous (deriv cutoffφ) := cutoffφ_contDiff.continuous_deriv (by exact_mod_cast le_top)
  obtain ⟨M0, hM0⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 2)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max M0 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ Set.Icc (-1 : ℝ) 2
  · have := hM0 x hx
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  · have hz : deriv cutoffφ x = 0 := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with h | h
      · have hev : cutoffφ =ᶠ[nhds x] fun _ => (0 : ℝ) := by
          filter_upwards [(isOpen_lt continuous_id continuous_const).mem_nhds h] with y hy
          unfold cutoffφ
          rw [Real.smoothTransition.zero_of_nonpos (show y + 1 ≤ 0 by simp at hy; linarith), zero_mul]
        rw [hev.deriv_eq]; simp
      · have hev : cutoffφ =ᶠ[nhds x] fun _ => (0 : ℝ) := by
          filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds h] with y hy
          unfold cutoffφ
          rw [Real.smoothTransition.zero_of_nonpos (show 2 - y ≤ 0 by simp at hy; linarith), mul_zero]
        rw [hev.deriv_eq]; simp
    rw [hz]; simp

/-- Cauchy-Schwarz for integrals of continuous functions on `[α, β]`. -/
lemma integral_mul_le_sqrt {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {α β : ℝ}
    (hαβ : α ≤ β) :
    (∫ x in α..β, f x * g x) ≤
      Real.sqrt (∫ x in α..β, f x ^ 2) * Real.sqrt (∫ x in α..β, g x ^ 2) := by
  set P := ∫ x in α..β, f x * g x with hP
  set X := ∫ x in α..β, f x ^ 2 with hX
  set Y := ∫ x in α..β, g x ^ 2 with hY
  have hX0 : 0 ≤ X := intervalIntegral.integral_nonneg hαβ fun x _ => sq_nonneg _
  have hY0 : 0 ≤ Y := intervalIntegral.integral_nonneg hαβ fun x _ => sq_nonneg _
  have hq : ∀ t : ℝ, 0 ≤ X * (t * t) + (-2 * P) * t + Y := by
    intro t
    have h : 0 ≤ ∫ x in α..β, (t * f x - g x) ^ 2 :=
      intervalIntegral.integral_nonneg hαβ fun x _ => sq_nonneg _
    have e : (∫ x in α..β, (t * f x - g x) ^ 2) = X * (t * t) + (-2 * P) * t + Y := by
      have i1 : IntervalIntegrable (fun x => t * t * f x ^ 2) MeasureTheory.volume α β :=
        (continuous_const.mul (hf.pow 2)).intervalIntegrable _ _
      have i2 : IntervalIntegrable (fun x => -(2 * t) * (f x * g x)) MeasureTheory.volume α β :=
        (continuous_const.mul (hf.mul hg)).intervalIntegrable _ _
      have i3 : IntervalIntegrable (fun x => g x ^ 2) MeasureTheory.volume α β :=
        (hg.pow 2).intervalIntegrable _ _
      calc (∫ x in α..β, (t * f x - g x) ^ 2)
          = ∫ x in α..β, (t * t * f x ^ 2 + -(2 * t) * (f x * g x) + g x ^ 2) := by
            refine intervalIntegral.integral_congr fun x _ => ?_
            ring
        _ = t * t * X + -(2 * t) * P + Y := by
            rw [intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        _ = _ := by ring
    rw [← e]; exact h
  have hdisc := discrim_le_zero hq
  unfold discrim at hdisc
  have hP2 : P ^ 2 ≤ X * Y := by nlinarith
  calc P ≤ |P| := le_abs_self P
    _ = Real.sqrt (P ^ 2) := (Real.sqrt_sq_eq_abs P).symm
    _ ≤ Real.sqrt (X * Y) := Real.sqrt_le_sqrt hP2
    _ = _ := Real.sqrt_mul hX0 Y


/-! ### Integrals N_k, bump profiles Φ_i and the pointwise pairing bound -/
/-- `N_k = ∫_α^β φ^{2k} ρ_{2k}` -/
def Nint (u : ℝ → ℂ) (φ : ℝ → ℝ) (α β : ℝ) (k : ℕ) : ℝ :=
  ∫ x in α..β, φ x ^ (2 * k) * density k u x

/-- `Φ_i = φ^i √ρ_{2i}` -/
def Phi (u : ℝ → ℂ) (φ : ℝ → ℝ) (i : ℕ) (x : ℝ) : ℝ := φ x ^ i * Real.sqrt (density i u x)

lemma Phi_continuous {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (i : ℕ) :
    Continuous (Phi u φ i) :=
  (hφ.continuous.pow i).mul (Real.continuous_sqrt.comp (density_continuous hu i))

lemma Phi_sq {u : ℝ → ℂ} {φ : ℝ → ℝ} (i : ℕ) (x : ℝ) :
    Phi u φ i x ^ 2 = φ x ^ (2 * i) * density i u x := by
  unfold Phi
  have h0 : 0 ≤ density i u x := by
    unfold density; exact Finset.sum_nonneg fun m _ => by positivity
  rw [mul_pow, Real.sq_sqrt h0, ← pow_mul, mul_comm i 2]

lemma Nint_eq {u : ℝ → ℂ} {φ : ℝ → ℝ} {α β : ℝ} (i : ℕ) :
    Nint u φ α β i = ∫ x in α..β, Phi u φ i x ^ 2 := by
  unfold Nint
  exact intervalIntegral.integral_congr fun x _ => (Phi_sq i x).symm

lemma Nint_nonneg {u : ℝ → ℂ} {φ : ℝ → ℝ} {α β : ℝ} (hαβ : α ≤ β) (i : ℕ) :
    0 ≤ Nint u φ α β i := by
  rw [Nint_eq]
  exact intervalIntegral.integral_nonneg hαβ fun x _ => sq_nonneg _

lemma deriv_cutoffPow {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (n : ℕ) (x : ℝ) :
    deriv (fun y => ((φ y ^ n : ℝ) : ℂ)) x = (((n : ℝ) * φ x ^ (n - 1) * deriv φ x : ℝ) : ℂ) := by
  have hd : HasDerivAt φ (deriv φ x) x :=
    ((hφ.differentiable (by simp)) x).hasDerivAt
  exact (hd.pow n).ofReal_comp.deriv

/-- the pointwise bound of the integrand of the right-hand pairing -/
lemma pairing_pointwise_bound {u : ℝ → ℂ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφ0 : ∀ x, 0 ≤ φ x) {M : ℝ} (hM : ∀ x, |deriv φ x| ≤ M) (j : ℕ) (m : ℕ) (x : ℝ) :
    ‖conj (((φ x ^ (2 * (j + 1)) : ℝ) : ℂ) * gradedComponent (j + 2) m u x
        - (Complex.I / (m : ℂ)) *
          ((((2 * (j + 1) : ℕ) : ℝ) * φ x ^ (2 * (j + 1) - 1) * deriv φ x : ℝ) : ℂ) *
          gradedComponent (j + 1) m u x) * gradedComponent j m u x‖ ≤
      φ x ^ (2 * (j + 1)) * (‖gradedComponent (j + 2) m u x‖ * ‖gradedComponent j m u x‖) +
        2 * ((j : ℝ) + 1) * M * φ x ^ (2 * j + 1) *
          (‖gradedComponent (j + 1) m u x‖ * ‖gradedComponent j m u x‖) := by
  set F2 := gradedComponent (j + 2) m u x
  set F1 := gradedComponent (j + 1) m u x
  set F0 := gradedComponent j m u x
  have hφx := hφ0 x
  have hn : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
  rw [hn]
  rw [Complex.norm_mul, Complex.norm_conj]
  have h1 : ‖((φ x ^ (2 * (j + 1)) : ℝ) : ℂ) * F2 -
      (Complex.I / (m : ℂ)) * ((((2 * (j + 1) : ℕ) : ℝ) * φ x ^ (2 * j + 1) * deriv φ x : ℝ) : ℂ) * F1‖ ≤
      φ x ^ (2 * (j + 1)) * ‖F2‖ +
        2 * ((j : ℝ) + 1) * M * φ x ^ (2 * j + 1) * ‖F1‖ := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    · rw [norm_mul, norm_mul]
      have hI : ‖Complex.I / (m : ℂ)‖ ≤ 1 := by
        rw [norm_div, Complex.norm_I, Complex.norm_natCast]
        by_cases hm : m = 0
        · subst hm; simp
        · have : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hm
          rw [div_le_one (by linarith)]; exact this
      have hD : ‖((((2 * (j + 1) : ℕ) : ℝ) * φ x ^ (2 * j + 1) * deriv φ x : ℝ) : ℂ)‖ ≤
          2 * ((j : ℝ) + 1) * M * φ x ^ (2 * j + 1) := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, Nat.abs_cast,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ φ x ^ (2 * j + 1))]
        have : ((2 * (j + 1) : ℕ) : ℝ) = 2 * ((j : ℝ) + 1) := by push_cast; ring
        rw [this]
        calc 2 * ((j : ℝ) + 1) * φ x ^ (2 * j + 1) * |deriv φ x|
            ≤ 2 * ((j : ℝ) + 1) * φ x ^ (2 * j + 1) * M :=
              mul_le_mul_of_nonneg_left (hM x) (by positivity)
          _ = _ := by ring
      calc ‖Complex.I / (m : ℂ)‖ * ‖((((2 * (j + 1) : ℕ) : ℝ) * φ x ^ (2 * j + 1) * deriv φ x : ℝ) : ℂ)‖ * ‖F1‖
          ≤ 1 * (2 * ((j : ℝ) + 1) * M * φ x ^ (2 * j + 1)) * ‖F1‖ := by
            gcongr
        _ = _ := by ring
  calc ‖_‖ * ‖F0‖ ≤ (φ x ^ (2 * (j + 1)) * ‖F2‖ +
        2 * ((j : ℝ) + 1) * M * φ x ^ (2 * j + 1) * ‖F1‖) * ‖F0‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = _ := by ring


/-! ### The recurrence for the cut-off integrals -/
/-- the finite-block recurrence for the cut-off integrals `N_k`, `k = j+1` (spec
`eq:C07-energy-compactrecurrence`, before the weights are inserted). -/
lemma recurrence_N {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφ0 : ∀ x, 0 ≤ φ x) {M : ℝ} (hM : ∀ x, |deriv φ x| ≤ M) {α β : ℝ} (hαβ : α ≤ β)
    (hα : φ α = 0) (hβ : φ β = 0) (j : ℕ) :
    Nint u φ α β (j + 1) ≤
      Real.sqrt (Nint u φ α β (j + 2) * Nint u φ α β j) +
        2 * ((j : ℝ) + 1) * M * Real.sqrt (Nint u φ α β (j + 1) * Nint u φ α β j) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  set f : ℝ → ℂ := fun y => ((φ y ^ (2 * (j + 1)) : ℝ) : ℂ) with hf
  have hfsm : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp (hφ.pow (2 * (j + 1)))
  set Y : GradedField := fun m y => f y * gradedVector u (j + 1) m y with hYdef
  set X : GradedField := gradedVector u j with hXdef
  have hF : ∀ i m, ContDiff ℝ ∞ (fun x => gradedComponent i m u x) := fun i m =>
    gradedComponent_contDiff hu i m
  have hY : ∀ m, ContDiff ℝ ∞ (Y m) := fun m => hfsm.mul (hF (j + 1) m)
  have hX : ∀ m, ContDiff ℝ ∞ (X m) := fun m => hF j m
  have hY0 : Y 0 = fun _ => 0 := by
    funext y
    have : gradedVector u (j + 1) 0 y = 0 := gradedComponent_grade_zero (j + 1) u y
    simp [hYdef, this]
  have hX0 : X 0 = fun _ => 0 := by
    funext y
    exact gradedComponent_grade_zero j u y
  have hYN : ∀ m, j + 2 < m → Y m = fun _ => 0 := by
    intro m hm
    funext y
    have h := congrFun (gradedComponent_eq_zero_of_gt u (j + 1) m (by omega)) y
    have : gradedVector u (j + 1) m y = 0 := h
    simp [hYdef, this]
  have hXN : ∀ m, j + 2 < m → X m = fun _ => 0 := by
    intro m hm
    funext y
    exact congrFun (gradedComponent_eq_zero_of_gt u j m (by omega)) y
  have hYα : ∀ m, Y m α = 0 := by
    intro m
    simp [hYdef, hf, hα, show 2 * (j + 1) ≠ 0 by omega]
  have hYβ : ∀ m, Y m β = 0 := by
    intro m
    simp [hYdef, hf, hβ, show 2 * (j + 1) ≠ 0 by omega]
  have hsym := oneBased_symmetric_interval hu (α := α) (β := β) (j + 2) hY hX hY0 hX0 hYN hXN
    hYα hYβ
  -- continuity of the pieces
  have cφ : Continuous φ := hφ.continuous
  have cdφ : Continuous (deriv φ) := hφ.continuous_deriv (by exact_mod_cast le_top)
  have cF : ∀ i m, Continuous (fun x => gradedComponent i m u x) := fun i m => (hF i m).continuous
  have cFn : ∀ i m, Continuous (fun x => ‖gradedComponent i m u x‖) := fun i m => (cF i m).norm
  -- left pairing
  have hAX : oneBasedOperator u X = gradedVector u (j + 1) := (gradedVector_succ u j).symm
  have hterm : ∀ m x, conj (Y m x) * gradedVector u (j + 1) m x =
      (((φ x ^ (2 * (j + 1)) * ‖gradedComponent (j + 1) m u x‖ ^ 2 : ℝ)) : ℂ) := by
    intro m x
    have h := Complex.conj_mul' (gradedComponent (j + 1) m u x)
    simp only [hYdef, hf, map_mul, Complex.conj_ofReal]
    have e : gradedVector u (j + 1) m x = gradedComponent (j + 1) m u x := rfl
    rw [e, mul_assoc, h]
    push_cast
    ring
  have hrcont : ∀ m, Continuous (fun x => φ x ^ (2 * (j + 1)) * ‖gradedComponent (j + 1) m u x‖ ^ 2) :=
    fun m => (cφ.pow _).mul ((cFn _ m).pow 2)
  have hL : ∑ m ∈ Finset.range (j + 2 + 2), ∫ x in α..β, conj (Y m x) * oneBasedOperator u X m x =
      ((Nint u φ α β (j + 1) : ℝ) : ℂ) := by
    rw [hAX]
    calc ∑ m ∈ Finset.range (j + 2 + 2), ∫ x in α..β, conj (Y m x) * gradedVector u (j + 1) m x
        = ∑ m ∈ Finset.range (j + 2 + 2), ∫ x in α..β,
            (((φ x ^ (2 * (j + 1)) * ‖gradedComponent (j + 1) m u x‖ ^ 2 : ℝ)) : ℂ) :=
          Finset.sum_congr rfl fun m _ =>
            intervalIntegral.integral_congr fun x _ => hterm m x
      _ = ∑ m ∈ Finset.range (j + 2 + 2),
            (((∫ x in α..β, φ x ^ (2 * (j + 1)) * ‖gradedComponent (j + 1) m u x‖ ^ 2 : ℝ)) : ℂ) :=
          Finset.sum_congr rfl fun m _ => intervalIntegral.integral_ofReal
      _ = (((∑ m ∈ Finset.range (j + 2 + 2),
            ∫ x in α..β, φ x ^ (2 * (j + 1)) * ‖gradedComponent (j + 1) m u x‖ ^ 2 : ℝ)) : ℂ) :=
          (Complex.ofReal_sum _ _).symm
      _ = (((∫ x in α..β, ∑ m ∈ Finset.range (j + 2 + 2),
            φ x ^ (2 * (j + 1)) * ‖gradedComponent (j + 1) m u x‖ ^ 2 : ℝ)) : ℂ) := by
          rw [intervalIntegral.integral_finset_sum (fun m _ => (hrcont m).intervalIntegrable _ _)]
      _ = _ := by
          congr 1
          unfold Nint
          refine intervalIntegral.integral_congr fun x _ => ?_
          rw [← Finset.mul_sum, ← density_eq_sum_range u (j + 1) (j + 2 + 2) (by omega) x]
  -- right pairing
  set G : ℕ → ℝ → ℂ := fun m x => conj (((φ x ^ (2 * (j + 1)) : ℝ) : ℂ) * gradedComponent (j + 2) m u x
        - (Complex.I / (m : ℂ)) *
          ((((2 * (j + 1) : ℕ) : ℝ) * φ x ^ (2 * (j + 1) - 1) * deriv φ x : ℝ) : ℂ) *
          gradedComponent (j + 1) m u x) * gradedComponent j m u x with hG
  have hGeq : ∀ m x, conj (oneBasedOperator u Y m x) * X m x = G m x := by
    intro m x
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [oneBasedOperator, hG, gradedComponent_grade_zero]
    · have hcomm := oneBased_commutator u f (gradedVector u (j + 1))
        (hfsm.differentiable (by simp))
        (fun m => ((hF (j + 1) m).differentiable (by simp))) hm x
      have h2 : oneBasedOperator u (gradedVector u (j + 1)) = gradedVector u (j + 2) :=
        (gradedVector_succ u (j + 1)).symm
      have hdf : deriv f x = ((((2 * (j + 1) : ℕ) : ℝ) * φ x ^ (2 * (j + 1) - 1) * deriv φ x : ℝ) : ℂ) :=
        deriv_cutoffPow hφ (2 * (j + 1)) x
      show conj (oneBasedOperator u (fun m y => f y * gradedVector u (j + 1) m y) m x) *
          gradedVector u j m x = _
      rw [hcomm, h2, hdf]
      rfl
  have hGcont : ∀ m, Continuous (G m) := by
    intro m
    have c1 : Continuous (fun x => ((φ x ^ (2 * (j + 1)) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (cφ.pow _)
    have c2 : Continuous (fun x => ((((2 * (j + 1) : ℕ) : ℝ) * φ x ^ (2 * (j + 1) - 1) *
        deriv φ x : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp ((continuous_const.mul (cφ.pow _)).mul cdφ)
    exact ((Complex.continuous_conj.comp ((c1.mul (cF (j + 2) m)).sub
      ((continuous_const.mul c2).mul (cF (j + 1) m)))).mul (cF j m))
  have hR : ∑ m ∈ Finset.range (j + 2 + 2), ∫ x in α..β, conj (oneBasedOperator u Y m x) * X m x =
      ∑ m ∈ Finset.range (j + 2 + 2), ∫ x in α..β, G m x :=
    Finset.sum_congr rfl fun m _ => intervalIntegral.integral_congr fun x _ => hGeq m x
  rw [hL, hR] at hsym
  -- the bound
  set T : ℕ → ℝ → ℝ := fun m x =>
    φ x ^ (2 * (j + 1)) * (‖gradedComponent (j + 2) m u x‖ * ‖gradedComponent j m u x‖) +
      2 * ((j : ℝ) + 1) * M * φ x ^ (2 * j + 1) *
        (‖gradedComponent (j + 1) m u x‖ * ‖gradedComponent j m u x‖) with hT
  have hTcont : ∀ m, Continuous (T m) := by
    intro m
    exact ((cφ.pow _).mul ((cFn _ m).mul (cFn _ m))).add
      ((continuous_const.mul (cφ.pow _)).mul ((cFn _ m).mul (cFn _ m)))
  have hGT : ∀ m x, ‖G m x‖ ≤ T m x := fun m x =>
    pairing_pointwise_bound hφ hφ0 hM j m x
  have hNnn : 0 ≤ Nint u φ α β (j + 1) := Nint_nonneg hαβ _
  have hnorm : Nint u φ α β (j + 1) =
      ‖∑ m ∈ Finset.range (j + 2 + 2), ∫ x in α..β, G m x‖ := by
    rw [← hsym, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hNnn]
  have hint1 : ∀ m, ‖∫ x in α..β, G m x‖ ≤ ∫ x in α..β, T m x := by
    intro m
    refine (intervalIntegral.norm_integral_le_integral_norm hαβ).trans ?_
    exact intervalIntegral.integral_mono_on hαβ ((hGcont m).norm.intervalIntegrable _ _)
      ((hTcont m).intervalIntegrable _ _) fun x _ => hGT m x
  have hsumT : ∑ m ∈ Finset.range (j + 2 + 2), ∫ x in α..β, T m x =
      ∫ x in α..β, ∑ m ∈ Finset.range (j + 2 + 2), T m x :=
    (intervalIntegral.integral_finset_sum (fun m _ => (hTcont m).intervalIntegrable _ _)).symm
  -- pointwise bound of the sum of `T`
  have hCS : ∀ (a b : ℕ) (x : ℝ), a + 2 ≤ j + 2 + 2 → b + 2 ≤ j + 2 + 2 →
      ∑ m ∈ Finset.range (j + 2 + 2), ‖gradedComponent a m u x‖ * ‖gradedComponent b m u x‖ ≤
        Real.sqrt (density a u x) * Real.sqrt (density b u x) := by
    intro a b x ha hb
    have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.range (j + 2 + 2))
      (fun m => ‖gradedComponent a m u x‖) (fun m => ‖gradedComponent b m u x‖)
    rw [← density_eq_sum_range u a (j + 2 + 2) ha x, ← density_eq_sum_range u b (j + 2 + 2) hb x] at h
    exact h
  have hBd : ∀ x, ∑ m ∈ Finset.range (j + 2 + 2), T m x ≤
      Phi u φ (j + 2) x * Phi u φ j x +
        2 * ((j : ℝ) + 1) * M * (Phi u φ (j + 1) x * Phi u φ j x) := by
    intro x
    have hφx := hφ0 x
    have e1 : Phi u φ (j + 2) x * Phi u φ j x =
        φ x ^ (2 * (j + 1)) * (Real.sqrt (density (j + 2) u x) * Real.sqrt (density j u x)) := by
      unfold Phi
      have : φ x ^ (j + 2) * φ x ^ j = φ x ^ (2 * (j + 1)) := by rw [← pow_add]; congr 1; ring
      calc φ x ^ (j + 2) * Real.sqrt (density (j + 2) u x) * (φ x ^ j * Real.sqrt (density j u x))
          = (φ x ^ (j + 2) * φ x ^ j) * (Real.sqrt (density (j + 2) u x) * Real.sqrt (density j u x)) := by ring
        _ = _ := by rw [this]
    have e2 : Phi u φ (j + 1) x * Phi u φ j x =
        φ x ^ (2 * j + 1) * (Real.sqrt (density (j + 1) u x) * Real.sqrt (density j u x)) := by
      unfold Phi
      have : φ x ^ (j + 1) * φ x ^ j = φ x ^ (2 * j + 1) := by rw [← pow_add]; congr 1; ring
      calc φ x ^ (j + 1) * Real.sqrt (density (j + 1) u x) * (φ x ^ j * Real.sqrt (density j u x))
          = (φ x ^ (j + 1) * φ x ^ j) * (Real.sqrt (density (j + 1) u x) * Real.sqrt (density j u x)) := by ring
        _ = _ := by rw [this]
    rw [e1, e2]
    simp only [hT]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have c1 := hCS (j + 2) j x (by omega) (by omega)
    have c2 := hCS (j + 1) j x (by omega) (by omega)
    have p1 : 0 ≤ φ x ^ (2 * (j + 1)) := by positivity
    have p2 : 0 ≤ 2 * ((j : ℝ) + 1) * M * φ x ^ (2 * j + 1) := by positivity
    calc φ x ^ (2 * (j + 1)) * ∑ m ∈ Finset.range (j + 2 + 2),
            ‖gradedComponent (j + 2) m u x‖ * ‖gradedComponent j m u x‖ +
          2 * ((j : ℝ) + 1) * M * φ x ^ (2 * j + 1) * ∑ m ∈ Finset.range (j + 2 + 2),
            ‖gradedComponent (j + 1) m u x‖ * ‖gradedComponent j m u x‖
        ≤ φ x ^ (2 * (j + 1)) * (Real.sqrt (density (j + 2) u x) * Real.sqrt (density j u x)) +
          2 * ((j : ℝ) + 1) * M * φ x ^ (2 * j + 1) *
            (Real.sqrt (density (j + 1) u x) * Real.sqrt (density j u x)) :=
          add_le_add (mul_le_mul_of_nonneg_left c1 p1) (mul_le_mul_of_nonneg_left c2 p2)
      _ = _ := by ring
  have hPhi_cont : ∀ i, Continuous (Phi u φ i) := fun i => Phi_continuous hu hφ i
  have hBcont : Continuous (fun x => Phi u φ (j + 2) x * Phi u φ j x +
        2 * ((j : ℝ) + 1) * M * (Phi u φ (j + 1) x * Phi u φ j x)) :=
    ((hPhi_cont _).mul (hPhi_cont _)).add (continuous_const.mul ((hPhi_cont _).mul (hPhi_cont _)))
  have hSumTcont : Continuous (fun x => ∑ m ∈ Finset.range (j + 2 + 2), T m x) :=
    continuous_finset_sum _ fun m _ => hTcont m
  calc Nint u φ α β (j + 1)
      = ‖∑ m ∈ Finset.range (j + 2 + 2), ∫ x in α..β, G m x‖ := hnorm
    _ ≤ ∑ m ∈ Finset.range (j + 2 + 2), ‖∫ x in α..β, G m x‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ Finset.range (j + 2 + 2), ∫ x in α..β, T m x := Finset.sum_le_sum fun m _ => hint1 m
    _ = ∫ x in α..β, ∑ m ∈ Finset.range (j + 2 + 2), T m x := hsumT
    _ ≤ ∫ x in α..β, (Phi u φ (j + 2) x * Phi u φ j x +
        2 * ((j : ℝ) + 1) * M * (Phi u φ (j + 1) x * Phi u φ j x)) :=
        intervalIntegral.integral_mono_on hαβ (hSumTcont.intervalIntegrable _ _)
          (hBcont.intervalIntegrable _ _) fun x _ => hBd x
    _ = (∫ x in α..β, Phi u φ (j + 2) x * Phi u φ j x) +
        2 * ((j : ℝ) + 1) * M * (∫ x in α..β, Phi u φ (j + 1) x * Phi u φ j x) := by
        have i1 : IntervalIntegrable (fun x => Phi u φ (j + 2) x * Phi u φ j x)
            MeasureTheory.volume α β := ((hPhi_cont _).mul (hPhi_cont _)).intervalIntegrable _ _
        have i2 : IntervalIntegrable (fun x => 2 * ((j : ℝ) + 1) * M *
            (Phi u φ (j + 1) x * Phi u φ j x)) MeasureTheory.volume α β :=
          (continuous_const.mul ((hPhi_cont _).mul (hPhi_cont _))).intervalIntegrable _ _
        rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul]
    _ ≤ Real.sqrt (Nint u φ α β (j + 2) * Nint u φ α β j) +
        2 * ((j : ℝ) + 1) * M * Real.sqrt (Nint u φ α β (j + 1) * Nint u φ α β j) := by
        have c1 := integral_mul_le_sqrt (hPhi_cont (j + 2)) (hPhi_cont j) hαβ
        have c2 := integral_mul_le_sqrt (hPhi_cont (j + 1)) (hPhi_cont j) hαβ
        simp only [← Nint_eq] at c1 c2
        rw [← Real.sqrt_mul (Nint_nonneg hαβ (j + 2))] at c1
        rw [← Real.sqrt_mul (Nint_nonneg hαβ (j + 1))] at c2
        have : 0 ≤ 2 * ((j : ℝ) + 1) * M := by positivity
        exact add_le_add c1 (mul_le_mul_of_nonneg_left c2 this)


/-! ### The weighted recurrence -/
/-- `R_{j+1} = sqrt (w_{j+1}/w_j) ≤ b` (spec `eq:C07-energy-ratios`; `p,a ≥ 0`). -/
lemma energyRatioR_le {p a b : ℝ} (hb : 0 < b) (hp : 0 ≤ p) (ha : 0 ≤ a) (j : ℕ) :
    Real.sqrt (energyWeight p a b (j + 1) / energyWeight p a b j) ≤ b := by
  rw [energyRatioR_eq hb j]
  have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have h1 : ((j : ℝ) + 1) ^ (-(p / 2)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hj1 (by linarith)
  have h2 : (((j : ℝ) + 1) / ((j : ℝ) + 2)) ^ (a / 2) ≤ 1 :=
    Real.rpow_le_one (by positivity) (by rw [div_le_one (by positivity)]; linarith) (by positivity)
  have h1' : 0 ≤ ((j : ℝ) + 1) ^ (-(p / 2)) := by positivity
  have h2' : 0 ≤ (((j : ℝ) + 1) / ((j : ℝ) + 2)) ^ (a / 2) := by positivity
  calc b * ((j : ℝ) + 1) ^ (-(p / 2)) * (((j : ℝ) + 1) / ((j : ℝ) + 2)) ^ (a / 2)
      ≤ b * 1 * 1 := by gcongr
    _ = b := by ring

/-- the weighted recurrence `z_{j+1} ≤ A_* √(z_j z_{j+2}) + H z_j`, with `A_* = 2^{1+p/2}`,
`H = 4 s² M² b²` (spec `eq:C07-energy-finitez`), for `j + 1 < s`. -/
lemma z_recurrence {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφ0 : ∀ x, 0 ≤ φ x) {M : ℝ} (hM : ∀ x, |deriv φ x| ≤ M) {α β : ℝ} (hαβ : α ≤ β)
    (hα : φ α = 0) (hβ : φ β = 0) {p a b : ℝ} (hp : 0 ≤ p) (hb : 0 < b) (ha : 0 ≤ a)
    {s : ℕ} (j : ℕ) (hjs : j + 1 < s) :
    energyWeight p a b (j + 1) * Nint u φ α β (j + 1) ≤
      (2 : ℝ) ^ (1 + p / 2) * Real.sqrt ((energyWeight p a b j * Nint u φ α β j) *
          (energyWeight p a b (j + 2) * Nint u φ α β (j + 2))) +
        4 * (s : ℝ) ^ 2 * M ^ 2 * b ^ 2 * (energyWeight p a b j * Nint u φ α β j) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hrec := recurrence_N hu hφ hφ0 hM hαβ hα hβ j
  set w0 := energyWeight p a b j with hw0
  set w1 := energyWeight p a b (j + 1) with hw1
  set w2 := energyWeight p a b (j + 2) with hw2
  set N0 := Nint u φ α β j with hN0
  set N1 := Nint u φ α β (j + 1) with hN1
  set N2 := Nint u φ α β (j + 2) with hN2
  have p0 : 0 < w0 := energyWeight_pos hb j
  have p1 : 0 < w1 := energyWeight_pos hb (j + 1)
  have p2 : 0 < w2 := energyWeight_pos hb (j + 2)
  have n0 : 0 ≤ N0 := Nint_nonneg hαβ j
  have n1 : 0 ≤ N1 := Nint_nonneg hαβ (j + 1)
  have n2 : 0 ≤ N2 := Nint_nonneg hαβ (j + 2)
  set z0 := w0 * N0 with hz0
  set z1 := w1 * N1 with hz1
  set z2 := w2 * N2 with hz2
  have z0n : 0 ≤ z0 := mul_nonneg p0.le n0
  have z1n : 0 ≤ z1 := mul_nonneg p1.le n1
  have z2n : 0 ≤ z2 := mul_nonneg p2.le n2
  have sq02 : 0 < Real.sqrt (w0 * w2) := Real.sqrt_pos.2 (mul_pos p0 p2)
  -- exact identities
  have hA : w1 * Real.sqrt (N2 * N0) = (w1 / Real.sqrt (w0 * w2)) * Real.sqrt (z0 * z2) := by
    have : z0 * z2 = (w0 * w2) * (N2 * N0) := by simp only [hz0, hz2]; ring
    rw [this, Real.sqrt_mul (mul_pos p0 p2).le]
    field_simp
  have hB : w1 * Real.sqrt (N1 * N0) = Real.sqrt (w1 / w0) * Real.sqrt (z1 * z0) := by
    have : z1 * z0 = (w1 * w0) * (N1 * N0) := by simp only [hz1, hz0]; ring
    rw [this, Real.sqrt_mul (mul_pos p1 p0).le, ← mul_assoc, ← Real.sqrt_mul (div_pos p1 p0).le]
    have : w1 / w0 * (w1 * w0) = w1 ^ 2 := by field_simp
    rw [this, Real.sqrt_sq p1.le]
  have hAle : w1 / Real.sqrt (w0 * w2) ≤ (2 : ℝ) ^ (p / 2) := energyRatio_le_two_pow hb ha hp j
  have hRle : Real.sqrt (w1 / w0) ≤ b := energyRatioR_le hb hp ha j
  -- multiply the recurrence by `w1`
  have h1 : z1 ≤ w1 * Real.sqrt (N2 * N0) + 2 * ((j : ℝ) + 1) * M * (w1 * Real.sqrt (N1 * N0)) := by
    calc z1 = w1 * N1 := rfl
      _ ≤ w1 * (Real.sqrt (N2 * N0) + 2 * ((j : ℝ) + 1) * M * Real.sqrt (N1 * N0)) :=
          mul_le_mul_of_nonneg_left hrec p1.le
      _ = _ := by ring
  rw [hA, hB] at h1
  set c : ℝ := ((j : ℝ) + 1) * M * b with hc
  have hc0 : 0 ≤ c := by positivity
  have hs1 : Real.sqrt (z1 * z0) = Real.sqrt z1 * Real.sqrt z0 := Real.sqrt_mul z1n z0
  have hsq1 : Real.sqrt z1 ^ 2 = z1 := Real.sq_sqrt z1n
  have hsq0 : Real.sqrt z0 ^ 2 = z0 := Real.sq_sqrt z0n
  have hmidA : (w1 / Real.sqrt (w0 * w2)) * Real.sqrt (z0 * z2) ≤
      (2 : ℝ) ^ (p / 2) * Real.sqrt (z0 * z2) :=
    mul_le_mul_of_nonneg_right hAle (Real.sqrt_nonneg _)
  have hmidB : 2 * ((j : ℝ) + 1) * M * (Real.sqrt (w1 / w0) * Real.sqrt (z1 * z0)) ≤
      2 * c * (Real.sqrt z1 * Real.sqrt z0) := by
    rw [hs1]
    have : 0 ≤ 2 * ((j : ℝ) + 1) * M * (Real.sqrt z1 * Real.sqrt z0) := by positivity
    calc 2 * ((j : ℝ) + 1) * M * (Real.sqrt (w1 / w0) * (Real.sqrt z1 * Real.sqrt z0))
        = (2 * ((j : ℝ) + 1) * M * (Real.sqrt z1 * Real.sqrt z0)) * Real.sqrt (w1 / w0) := by ring
      _ ≤ (2 * ((j : ℝ) + 1) * M * (Real.sqrt z1 * Real.sqrt z0)) * b :=
          mul_le_mul_of_nonneg_left hRle this
      _ = 2 * c * (Real.sqrt z1 * Real.sqrt z0) := by rw [hc]; ring
  have hyoung : 2 * c * (Real.sqrt z1 * Real.sqrt z0) ≤ z1 / 2 + 2 * c ^ 2 * z0 := by
    nlinarith [sq_nonneg (Real.sqrt z1 - 2 * c * Real.sqrt z0)]
  have hjs' : ((j : ℝ) + 1) ≤ (s : ℝ) := by exact_mod_cast hjs.le
  have hcs : c ^ 2 ≤ (s : ℝ) ^ 2 * M ^ 2 * b ^ 2 := by
    rw [hc, mul_pow, mul_pow]
    have : ((j : ℝ) + 1) ^ 2 ≤ (s : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hjs' 2
    gcongr
  have hpow : (2 : ℝ) ^ (1 + p / 2) = 2 * (2 : ℝ) ^ (p / 2) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one]
  have hfin : z1 ≤ 2 * (2 : ℝ) ^ (p / 2) * Real.sqrt (z0 * z2) + 4 * c ^ 2 * z0 := by
    linarith [h1, hmidA, hmidB, hyoung]
  rw [hpow]
  calc z1 ≤ 2 * (2 : ℝ) ^ (p / 2) * Real.sqrt (z0 * z2) + 4 * c ^ 2 * z0 := hfin
    _ ≤ 2 * (2 : ℝ) ^ (p / 2) * Real.sqrt (z0 * z2) +
        4 * (s : ℝ) ^ 2 * M ^ 2 * b ^ 2 * z0 := by
        have : 4 * c ^ 2 * z0 ≤ 4 * ((s : ℝ) ^ 2 * M ^ 2 * b ^ 2) * z0 := by gcongr
        linarith

end NlsGge.InfiniteVolume.PositiveEnergy.Comparison

/-! ### The target theorem -/

namespace NlsGge.InfiniteVolume.PositiveEnergy

open scoped ContDiff
open NlsGge.Hierarchy.Positive NlsGge.InfiniteVolume.PositiveEnergy.Comparison

/-- **MO-09** (`thm:MO-09`): a fixed finite block on a padded unit cell. -/
theorem finite_block_on_padded_cell {p b a : ℝ} (hp : 2 ≤ p) (hb : 0 < b) (ha : 0 ≤ a)
    (s : ℕ) (hs : 1 ≤ s) (j : ℕ) (hj : j < s) :
    ∃ C : ℝ, ∀ (n : ℤ) (u : ℝ → ℂ), ContDiff ℝ ∞ u →
      b ^ (2 * j) / ((j.factorial : ℝ) ^ p * ((j : ℝ) + 1) ^ a) *
          (∫ x in (n : ℝ)..((n : ℝ) + 1), density j u x) ≤
        C * ((∫ x in ((n : ℝ) - 1)..((n : ℝ) + 2), ‖u x‖ ^ 2) +
          b ^ (2 * s) / ((s.factorial : ℝ) ^ p * ((s : ℝ) + 1) ^ a) *
            (∫ x in ((n : ℝ) - 1)..((n : ℝ) + 2), density s u x)) := by
  obtain ⟨M, hM0, hM⟩ := cutoffφ_deriv_bound
  set A : ℝ := (2 : ℝ) ^ (1 + p / 2) with hAdef
  set H : ℝ := 4 * (s : ℝ) ^ 2 * M ^ 2 * b ^ 2 with hHdef
  have hA1 : 1 ≤ A := Real.one_le_rpow (by norm_num) (by positivity)
  have hH0 : 0 ≤ H := by positivity
  set T : ℝ := max 1 (4 * H * (4 * A) ^ s) with hTdef
  have hT0 : 0 < T := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hR0 : 0 < 4 * A := by linarith
  refine ⟨gSeq T (4 * A) s j, fun n u hu => ?_⟩
  -- the translated cut-off
  set φ : ℝ → ℝ := fun x => cutoffφ (x - (n : ℝ)) with hφdef
  have hφ : ContDiff ℝ ∞ φ := cutoffφ_contDiff.comp (contDiff_id.sub contDiff_const)
  have hφ0 : ∀ x, 0 ≤ φ x := fun x => cutoffφ_nonneg _
  have hφ1 : ∀ x, φ x ≤ 1 := fun x => cutoffφ_le_one _
  have hder : ∀ x, deriv φ x = deriv cutoffφ (x - (n : ℝ)) := fun x => by
    simp only [hφdef]
    exact deriv_comp_sub_const (f := cutoffφ) (a := (n : ℝ)) (x := x)
  have hMφ : ∀ x, |deriv φ x| ≤ M := fun x => by rw [hder]; exact hM _
  have hαβ : (n : ℝ) - 1 ≤ (n : ℝ) + 2 := by linarith
  have hα : φ ((n : ℝ) - 1) = 0 := by
    simp only [hφdef]; rw [show (n : ℝ) - 1 - (n : ℝ) = -1 by ring]; exact cutoffφ_left
  have hβ : φ ((n : ℝ) + 2) = 0 := by
    simp only [hφdef]; rw [show (n : ℝ) + 2 - (n : ℝ) = 2 by ring]; exact cutoffφ_right
  set z : ℕ → ℝ := fun i => energyWeight p a b i * Nint u φ ((n : ℝ) - 1) ((n : ℝ) + 2) i with hz
  have hz0 : ∀ i, i ≤ s → 0 ≤ z i := fun i _ =>
    mul_nonneg (energyWeight_pos hb i).le (Nint_nonneg hαβ i)
  have hrec : ∀ k, 1 ≤ k → k < s →
      z k ≤ A * Real.sqrt (z (k - 1) * z (k + 1)) + H * z (k - 1) := by
    intro k hk1 hk2
    obtain ⟨j', rfl⟩ : ∃ j', k = j' + 1 := ⟨k - 1, by omega⟩
    have h := z_recurrence hu hφ hφ0 hMφ hαβ hα hβ (p := p) (a := a) (b := b) (by linarith) hb ha
      (s := s) j' hk2
    simpa [hz] using h
  have hmax := interior_max_bound (A := A) (H := H) (s := s) hA1 hH0 z hz0 hrec j hj.le
  have hC0 : 0 ≤ gSeq T (4 * A) s j := (gSeq_pos hT0 hR0 s j).le
  -- identify the three quantities
  have hw : ∀ i : ℕ, b ^ (2 * i) / ((i.factorial : ℝ) ^ p * ((i : ℝ) + 1) ^ a) = energyWeight p a b i :=
    fun i => rfl
  rw [hw j, hw s]
  have hdens_nn : ∀ i x, 0 ≤ density i u x := fun i x => by
    unfold density; exact Finset.sum_nonneg fun m _ => by positivity
  have hcd : ∀ i, Continuous (fun x => density i u x) := fun i => density_continuous hu i
  -- (a) the cell integral is below `N_j`
  have hcell : (∫ x in (n : ℝ)..((n : ℝ) + 1), density j u x) ≤
      Nint u φ ((n : ℝ) - 1) ((n : ℝ) + 2) j := by
    have h1 : (∫ x in (n : ℝ)..((n : ℝ) + 1), density j u x) =
        ∫ x in (n : ℝ)..((n : ℝ) + 1), φ x ^ (2 * j) * density j u x := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by linarith)] at hx
      have : φ x = 1 := cutoffφ_eq_one ⟨by show (0 : ℝ) ≤ x - (n : ℝ); linarith [hx.1], by show x - (n : ℝ) ≤ 1; linarith [hx.2]⟩
      rw [this, one_pow, one_mul]
    rw [h1]
    unfold Nint
    refine intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (Filter.Eventually.of_forall fun x => mul_nonneg (pow_nonneg (hφ0 x) _) (hdens_nn j x))
      (((hφ.continuous.pow _).mul (hcd j)).intervalIntegrable _ _)
  have hN0 : Nint u φ ((n : ℝ) - 1) ((n : ℝ) + 2) 0 = ∫ x in ((n : ℝ) - 1)..((n : ℝ) + 2), ‖u x‖ ^ 2 := by
    unfold Nint
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp [density_zero]
  have hw0 : energyWeight p a b 0 = 1 := by simp [energyWeight]
  have hNs : Nint u φ ((n : ℝ) - 1) ((n : ℝ) + 2) s ≤
      ∫ x in ((n : ℝ) - 1)..((n : ℝ) + 2), density s u x := by
    unfold Nint
    refine intervalIntegral.integral_mono_on hαβ
      (((hφ.continuous.pow _).mul (hcd s)).intervalIntegrable _ _) ((hcd s).intervalIntegrable _ _)
      fun x _ => ?_
    have : φ x ^ (2 * s) ≤ 1 := pow_le_one₀ (hφ0 x) (hφ1 x)
    calc φ x ^ (2 * s) * density s u x ≤ 1 * density s u x :=
          mul_le_mul_of_nonneg_right this (hdens_nn s x)
      _ = _ := one_mul _
  have hws : 0 ≤ energyWeight p a b s := (energyWeight_pos hb s).le
  have hz0' : z 0 = ∫ x in ((n : ℝ) - 1)..((n : ℝ) + 2), ‖u x‖ ^ 2 := by
    simp only [hz, hw0, hN0, one_mul]
  have hzs : z s ≤ energyWeight p a b s * ∫ x in ((n : ℝ) - 1)..((n : ℝ) + 2), density s u x :=
    mul_le_mul_of_nonneg_left hNs hws
  have hzj : energyWeight p a b j * (∫ x in (n : ℝ)..((n : ℝ) + 1), density j u x) ≤ z j :=
    mul_le_mul_of_nonneg_left hcell (energyWeight_pos hb j).le
  calc energyWeight p a b j * (∫ x in (n : ℝ)..((n : ℝ) + 1), density j u x) ≤ z j := hzj
    _ ≤ gSeq T (4 * A) s j * (z 0 + z s) := hmax
    _ ≤ gSeq T (4 * A) s j * ((∫ x in ((n : ℝ) - 1)..((n : ℝ) + 2), ‖u x‖ ^ 2) +
          energyWeight p a b s * ∫ x in ((n : ℝ) - 1)..((n : ℝ) + 2), density s u x) := by
        rw [hz0']
        exact mul_le_mul_of_nonneg_left (by linarith) hC0

end NlsGge.InfiniteVolume.PositiveEnergy
