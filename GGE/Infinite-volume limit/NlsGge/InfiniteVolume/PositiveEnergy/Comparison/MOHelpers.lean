import Mathlib
import NlsGge.InfiniteVolume.PositiveEnergy.Comparison
import NlsGge.InfiniteVolume.PositiveEnergy.Comparison.Symmetry
import NlsGge.InfiniteVolume.PositiveEnergy.Comparison.Spatial

/-!
# Generic helpers for MO-10 / MO-11 (groundwork; independent of the exact statement shapes)

* `multiplier_recurrence_interval`: for a smooth real multiplier `f ≥ 0` vanishing at the two endpoints
  `α ≤ β`, the cut-off symmetry of the one-based operator gives
  `∫_α^β f ρ_{2(j+1)} ≤ ∫_α^β f √ρ_{2(j+2)} √ρ_{2j} + ∫_α^β |f'| √ρ_{2(j+1)} √ρ_{2j}`
  (the exact-real-part identity `eq:C07-energy-truncatedidentity` followed by `‖B_0‖ ≤ 1`).
No `sorry`.
-/
set_option autoImplicit false

noncomputable section
open scoped ComplexConjugate ContDiff
open NlsGge.Hierarchy.Positive

namespace NlsGge.InfiniteVolume.PositiveEnergy.Comparison

lemma deriv_ofReal_comp {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    deriv (fun y => ((f y : ℝ) : ℂ)) x = ((deriv f x : ℝ) : ℂ) :=
  (((hf.differentiable (by simp)) x).hasDerivAt.ofReal_comp).deriv

/-- pointwise bound for the integrand of the right-hand pairing, general multiplier -/
lemma pairing_pointwise_bound_gen {u : ℝ → ℂ} {f : ℝ → ℝ} (hf0 : ∀ x, 0 ≤ f x) (j m : ℕ) (x : ℝ) :
    ‖conj (((f x : ℝ) : ℂ) * gradedComponent (j + 2) m u x
        - (Complex.I / (m : ℂ)) * ((deriv f x : ℝ) : ℂ) * gradedComponent (j + 1) m u x) *
        gradedComponent j m u x‖ ≤
      f x * (‖gradedComponent (j + 2) m u x‖ * ‖gradedComponent j m u x‖) +
        |deriv f x| * (‖gradedComponent (j + 1) m u x‖ * ‖gradedComponent j m u x‖) := by
  set F2 := gradedComponent (j + 2) m u x
  set F1 := gradedComponent (j + 1) m u x
  set F0 := gradedComponent j m u x
  rw [Complex.norm_mul, Complex.norm_conj]
  have hI : ‖Complex.I / (m : ℂ)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_I, Complex.norm_natCast]
    by_cases hm : m = 0
    · subst hm; simp
    · have : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hm
      rw [div_le_one (by linarith)]; exact this
  have h1 : ‖((f x : ℝ) : ℂ) * F2 - (Complex.I / (m : ℂ)) * ((deriv f x : ℝ) : ℂ) * F1‖ ≤
      f x * ‖F2‖ + |deriv f x| * ‖F1‖ := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hf0 x)]
    · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc ‖Complex.I / (m : ℂ)‖ * |deriv f x| * ‖F1‖ ≤ 1 * |deriv f x| * ‖F1‖ := by gcongr
        _ = _ := by ring
  calc ‖_‖ * ‖F0‖ ≤ (f x * ‖F2‖ + |deriv f x| * ‖F1‖) * ‖F0‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = _ := by ring

/-- **Multiplier recurrence on an interval**: the truncated identity of the global recurrence. -/
lemma multiplier_recurrence_interval {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hf0 : ∀ x, 0 ≤ f x) {α β : ℝ} (hαβ : α ≤ β) (hα : f α = 0)
    (hβ : f β = 0) (j : ℕ) :
    (∫ x in α..β, f x * density (j + 1) u x) ≤
      (∫ x in α..β, f x * (Real.sqrt (density (j + 2) u x) * Real.sqrt (density j u x))) +
        ∫ x in α..β, |deriv f x| * (Real.sqrt (density (j + 1) u x) * Real.sqrt (density j u x)) := by
  set F : ℝ → ℂ := fun y => ((f y : ℝ) : ℂ) with hFdef
  have hfsm : ContDiff ℝ ∞ F := Complex.ofRealCLM.contDiff.comp hf
  set Y : GradedField := fun m y => F y * gradedVector u (j + 1) m y with hYdef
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
  have hYα : ∀ m, Y m α = 0 := by intro m; simp [hYdef, hFdef, hα]
  have hYβ : ∀ m, Y m β = 0 := by intro m; simp [hYdef, hFdef, hβ]
  have hsym := oneBased_symmetric_interval hu (α := α) (β := β) (j + 2) hY hX hY0 hX0 hYN hXN
    hYα hYβ
  have cf : Continuous f := hf.continuous
  have cdf : Continuous (deriv f) := hf.continuous_deriv (by exact_mod_cast le_top)
  have cF : ∀ i m, Continuous (fun x => gradedComponent i m u x) := fun i m => (hF i m).continuous
  have cFn : ∀ i m, Continuous (fun x => ‖gradedComponent i m u x‖) := fun i m => (cF i m).norm
  have hAX : oneBasedOperator u X = gradedVector u (j + 1) := (gradedVector_succ u j).symm
  have hterm : ∀ m x, conj (Y m x) * gradedVector u (j + 1) m x =
      (((f x * ‖gradedComponent (j + 1) m u x‖ ^ 2 : ℝ)) : ℂ) := by
    intro m x
    have h := Complex.conj_mul' (gradedComponent (j + 1) m u x)
    simp only [hYdef, hFdef, map_mul, Complex.conj_ofReal]
    have e : gradedVector u (j + 1) m x = gradedComponent (j + 1) m u x := rfl
    rw [e, mul_assoc, h]
    push_cast
    ring
  have hrcont : ∀ m, Continuous (fun x => f x * ‖gradedComponent (j + 1) m u x‖ ^ 2) :=
    fun m => cf.mul ((cFn _ m).pow 2)
  have hL : ∑ m ∈ Finset.range (j + 2 + 2), ∫ x in α..β, conj (Y m x) * oneBasedOperator u X m x =
      (((∫ x in α..β, f x * density (j + 1) u x : ℝ)) : ℂ) := by
    rw [hAX]
    calc ∑ m ∈ Finset.range (j + 2 + 2), ∫ x in α..β, conj (Y m x) * gradedVector u (j + 1) m x
        = ∑ m ∈ Finset.range (j + 2 + 2), ∫ x in α..β,
            (((f x * ‖gradedComponent (j + 1) m u x‖ ^ 2 : ℝ)) : ℂ) :=
          Finset.sum_congr rfl fun m _ =>
            intervalIntegral.integral_congr fun x _ => hterm m x
      _ = ∑ m ∈ Finset.range (j + 2 + 2),
            (((∫ x in α..β, f x * ‖gradedComponent (j + 1) m u x‖ ^ 2 : ℝ)) : ℂ) :=
          Finset.sum_congr rfl fun m _ => intervalIntegral.integral_ofReal
      _ = (((∑ m ∈ Finset.range (j + 2 + 2),
            ∫ x in α..β, f x * ‖gradedComponent (j + 1) m u x‖ ^ 2 : ℝ)) : ℂ) :=
          (Complex.ofReal_sum _ _).symm
      _ = (((∫ x in α..β, ∑ m ∈ Finset.range (j + 2 + 2),
            f x * ‖gradedComponent (j + 1) m u x‖ ^ 2 : ℝ)) : ℂ) := by
          rw [intervalIntegral.integral_finset_sum (fun m _ => (hrcont m).intervalIntegrable _ _)]
      _ = _ := by
          congr 1
          refine intervalIntegral.integral_congr fun x _ => ?_
          rw [← Finset.mul_sum, ← density_eq_sum_range u (j + 1) (j + 2 + 2) (by omega) x]
  set G : ℕ → ℝ → ℂ := fun m x => conj (((f x : ℝ) : ℂ) * gradedComponent (j + 2) m u x
        - (Complex.I / (m : ℂ)) * ((deriv f x : ℝ) : ℂ) * gradedComponent (j + 1) m u x) *
        gradedComponent j m u x with hG
  have hGeq : ∀ m x, conj (oneBasedOperator u Y m x) * X m x = G m x := by
    intro m x
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [oneBasedOperator, hG, gradedComponent_grade_zero]
    · have hcomm := oneBased_commutator u F (gradedVector u (j + 1))
        (hfsm.differentiable (by simp))
        (fun m => ((hF (j + 1) m).differentiable (by simp))) hm x
      have h2 : oneBasedOperator u (gradedVector u (j + 1)) = gradedVector u (j + 2) :=
        (gradedVector_succ u (j + 1)).symm
      have hdf : deriv F x = ((deriv f x : ℝ) : ℂ) := deriv_ofReal_comp hf x
      show conj (oneBasedOperator u (fun m y => F y * gradedVector u (j + 1) m y) m x) *
          gradedVector u j m x = _
      rw [hcomm, h2, hdf]
      rfl
  have hGcont : ∀ m, Continuous (G m) := by
    intro m
    have c1 : Continuous (fun x => ((f x : ℝ) : ℂ)) := Complex.continuous_ofReal.comp cf
    have c2 : Continuous (fun x => ((deriv f x : ℝ) : ℂ)) := Complex.continuous_ofReal.comp cdf
    exact ((Complex.continuous_conj.comp ((c1.mul (cF (j + 2) m)).sub
      ((continuous_const.mul c2).mul (cF (j + 1) m)))).mul (cF j m))
  have hR : ∑ m ∈ Finset.range (j + 2 + 2), ∫ x in α..β, conj (oneBasedOperator u Y m x) * X m x =
      ∑ m ∈ Finset.range (j + 2 + 2), ∫ x in α..β, G m x :=
    Finset.sum_congr rfl fun m _ => intervalIntegral.integral_congr fun x _ => hGeq m x
  rw [hL, hR] at hsym
  set T : ℕ → ℝ → ℝ := fun m x =>
    f x * (‖gradedComponent (j + 2) m u x‖ * ‖gradedComponent j m u x‖) +
      |deriv f x| * (‖gradedComponent (j + 1) m u x‖ * ‖gradedComponent j m u x‖) with hT
  have hTcont : ∀ m, Continuous (T m) := by
    intro m
    exact (cf.mul ((cFn _ m).mul (cFn _ m))).add (cdf.abs.mul ((cFn _ m).mul (cFn _ m)))
  have hGT : ∀ m x, ‖G m x‖ ≤ T m x := fun m x => pairing_pointwise_bound_gen hf0 j m x
  have hNnn : 0 ≤ ∫ x in α..β, f x * density (j + 1) u x :=
    intervalIntegral.integral_nonneg hαβ fun x _ =>
      mul_nonneg (hf0 x) (by unfold density; exact Finset.sum_nonneg fun m _ => by positivity)
  have hnorm : (∫ x in α..β, f x * density (j + 1) u x) =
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
  have hCS : ∀ (a b : ℕ) (x : ℝ), a + 2 ≤ j + 2 + 2 → b + 2 ≤ j + 2 + 2 →
      ∑ m ∈ Finset.range (j + 2 + 2), ‖gradedComponent a m u x‖ * ‖gradedComponent b m u x‖ ≤
        Real.sqrt (density a u x) * Real.sqrt (density b u x) := by
    intro a b x ha hb
    have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.range (j + 2 + 2))
      (fun m => ‖gradedComponent a m u x‖) (fun m => ‖gradedComponent b m u x‖)
    rw [← density_eq_sum_range u a (j + 2 + 2) ha x, ← density_eq_sum_range u b (j + 2 + 2) hb x] at h
    exact h
  have hBd : ∀ x, ∑ m ∈ Finset.range (j + 2 + 2), T m x ≤
      f x * (Real.sqrt (density (j + 2) u x) * Real.sqrt (density j u x)) +
        |deriv f x| * (Real.sqrt (density (j + 1) u x) * Real.sqrt (density j u x)) := by
    intro x
    simp only [hT]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have c1 := hCS (j + 2) j x (by omega) (by omega)
    have c2 := hCS (j + 1) j x (by omega) (by omega)
    exact add_le_add (mul_le_mul_of_nonneg_left c1 (hf0 x)) (mul_le_mul_of_nonneg_left c2 (abs_nonneg _))
  have hdc : ∀ i, Continuous (fun x => density i u x) := fun i => density_continuous hu i
  have hBcont1 : Continuous (fun x => f x * (Real.sqrt (density (j + 2) u x) *
      Real.sqrt (density j u x))) :=
    cf.mul ((Real.continuous_sqrt.comp (hdc _)).mul (Real.continuous_sqrt.comp (hdc _)))
  have hBcont2 : Continuous (fun x => |deriv f x| * (Real.sqrt (density (j + 1) u x) *
      Real.sqrt (density j u x))) :=
    cdf.abs.mul ((Real.continuous_sqrt.comp (hdc _)).mul (Real.continuous_sqrt.comp (hdc _)))
  have hSumTcont : Continuous (fun x => ∑ m ∈ Finset.range (j + 2 + 2), T m x) :=
    continuous_finset_sum _ fun m _ => hTcont m
  calc (∫ x in α..β, f x * density (j + 1) u x)
      = ‖∑ m ∈ Finset.range (j + 2 + 2), ∫ x in α..β, G m x‖ := hnorm
    _ ≤ ∑ m ∈ Finset.range (j + 2 + 2), ‖∫ x in α..β, G m x‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ Finset.range (j + 2 + 2), ∫ x in α..β, T m x := Finset.sum_le_sum fun m _ => hint1 m
    _ = ∫ x in α..β, ∑ m ∈ Finset.range (j + 2 + 2), T m x := hsumT
    _ ≤ ∫ x in α..β, (f x * (Real.sqrt (density (j + 2) u x) * Real.sqrt (density j u x)) +
          |deriv f x| * (Real.sqrt (density (j + 1) u x) * Real.sqrt (density j u x))) :=
        intervalIntegral.integral_mono_on hαβ (hSumTcont.intervalIntegrable _ _)
          ((hBcont1.add hBcont2).intervalIntegrable _ _) fun x _ => hBd x
    _ = _ := by
        have i1 : IntervalIntegrable (fun x => f x * (Real.sqrt (density (j + 2) u x) *
            Real.sqrt (density j u x))) MeasureTheory.volume α β := hBcont1.intervalIntegrable _ _
        have i2 : IntervalIntegrable (fun x => |deriv f x| * (Real.sqrt (density (j + 1) u x) *
            Real.sqrt (density j u x))) MeasureTheory.volume α β := hBcont2.intervalIntegrable _ _
        exact intervalIntegral.integral_add i1 i2


/-! ### Cell summation (padded unit cells `I_n = [n,n+1]`, `J_n = (n-1,n+2)`) -/

open MeasureTheory in
open scoped ENNReal in
/-- Bounded overlap of the padded cells: `∑_n 1_{J_n}(x) ≤ 3`. -/
lemma tsum_indicator_padded_le (x : ℝ) :
    ∑' n : ℤ, (Set.Ioo ((n : ℝ) - 1) ((n : ℝ) + 2)).indicator (fun _ => (1 : ℝ≥0∞)) x ≤ 3 := by
  set S : Finset ℤ := {⌊x⌋ - 1, ⌊x⌋, ⌊x⌋ + 1} with hS
  have hsub : ∀ n : ℤ, n ∉ S → (Set.Ioo ((n : ℝ) - 1) ((n : ℝ) + 2)).indicator
      (fun _ => (1 : ℝ≥0∞)) x = 0 := by
    intro n hn
    apply Set.indicator_of_notMem
    intro hx
    apply hn
    rw [Set.mem_Ioo] at hx
    have h1 : (n : ℝ) - 1 < x := hx.1
    have h2 : x < (n : ℝ) + 2 := hx.2
    have a1 : ⌊x⌋ - 1 ≤ n := by
      have : x - 2 < (n : ℝ) := by linarith
      have h3 : ((⌊x⌋ : ℤ) : ℝ) ≤ x := Int.floor_le x
      have h4 : (⌊x⌋ : ℝ) - 2 < n := by linarith
      have h5 : ⌊x⌋ - 2 < n := by exact_mod_cast h4
      omega
    have a2 : n ≤ ⌊x⌋ + 1 := by
      have h3 : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
      have h4 : (n : ℝ) < (⌊x⌋ : ℝ) + 2 := by linarith
      have h5 : n < ⌊x⌋ + 2 := by exact_mod_cast h4
      omega
    rw [hS]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [tsum_eq_sum (s := S) (fun n hn => hsub n hn)]
  calc ∑ n ∈ S, (Set.Ioo ((n : ℝ) - 1) ((n : ℝ) + 2)).indicator (fun _ => (1 : ℝ≥0∞)) x
      ≤ ∑ _n ∈ S, (1 : ℝ≥0∞) := Finset.sum_le_sum fun n _ => Set.indicator_le_self' (fun _ _ => zero_le_one) x
    _ = (S.card : ℝ≥0∞) := by simp
    _ ≤ 3 := by
        have : S.card ≤ 3 := Finset.card_le_three
        exact_mod_cast this

open MeasureTheory in
open scoped ENNReal in
/-- If on every cell `∫_{I_n} f ≤ K ∫_{J_n} g`, then `∫_ℝ f ≤ 3 K ∫_ℝ g`. -/
lemma lintegral_le_of_cells {f g : ℝ → ℝ≥0∞} (hg : Measurable g) (K : ℝ≥0∞)
    (h : ∀ n : ℤ, ∫⁻ x in Set.Icc (n : ℝ) ((n : ℝ) + 1), f x ≤
      K * ∫⁻ x in Set.Ioo ((n : ℝ) - 1) ((n : ℝ) + 2), g x) :
    ∫⁻ x, f x ≤ 3 * K * ∫⁻ x, g x := by
  have hcover : (Set.univ : Set ℝ) ⊆ ⋃ n : ℤ, Set.Icc (n : ℝ) ((n : ℝ) + 1) := by
    intro x _
    rw [Set.mem_iUnion]
    exact ⟨⌊x⌋, Int.floor_le x, (Int.lt_floor_add_one x).le⟩
  have h1 : ∫⁻ x, f x ≤ ∑' n : ℤ, ∫⁻ x in Set.Icc (n : ℝ) ((n : ℝ) + 1), f x := by
    calc ∫⁻ x, f x = ∫⁻ x in Set.univ, f x := (Measure.restrict_univ).symm ▸ rfl
      _ ≤ ∫⁻ x in ⋃ n : ℤ, Set.Icc (n : ℝ) ((n : ℝ) + 1), f x :=
          lintegral_mono_set hcover
      _ ≤ _ := lintegral_iUnion_le _ _
  have h2 : ∑' n : ℤ, ∫⁻ x in Set.Ioo ((n : ℝ) - 1) ((n : ℝ) + 2), g x ≤ 3 * ∫⁻ x, g x := by
    have : ∀ n : ℤ, ∫⁻ x in Set.Ioo ((n : ℝ) - 1) ((n : ℝ) + 2), g x =
        ∫⁻ x, (Set.Ioo ((n : ℝ) - 1) ((n : ℝ) + 2)).indicator g x := fun n =>
      (lintegral_indicator measurableSet_Ioo g).symm
    simp_rw [this]
    rw [← lintegral_tsum (fun n => (hg.indicator measurableSet_Ioo).aemeasurable)]
    calc ∫⁻ x, ∑' n : ℤ, (Set.Ioo ((n : ℝ) - 1) ((n : ℝ) + 2)).indicator g x
        ≤ ∫⁻ x, 3 * g x := by
          refine lintegral_mono fun x => ?_
          have hx : ∀ n : ℤ, (Set.Ioo ((n : ℝ) - 1) ((n : ℝ) + 2)).indicator g x =
              (Set.Ioo ((n : ℝ) - 1) ((n : ℝ) + 2)).indicator (fun _ => (1 : ℝ≥0∞)) x * g x := by
            intro n
            by_cases hn : x ∈ Set.Ioo ((n : ℝ) - 1) ((n : ℝ) + 2)
            · simp [Set.indicator_of_mem hn]
            · simp [Set.indicator_of_notMem hn]
          simp_rw [hx]
          rw [ENNReal.tsum_mul_right]
          gcongr
          exact tsum_indicator_padded_le x
      _ = 3 * ∫⁻ x, g x := lintegral_const_mul' 3 g (by norm_num)
  calc ∫⁻ x, f x ≤ ∑' n : ℤ, ∫⁻ x in Set.Icc (n : ℝ) ((n : ℝ) + 1), f x := h1
    _ ≤ ∑' n : ℤ, K * ∫⁻ x in Set.Ioo ((n : ℝ) - 1) ((n : ℝ) + 2), g x := ENNReal.tsum_le_tsum h
    _ = K * ∑' n : ℤ, ∫⁻ x in Set.Ioo ((n : ℝ) - 1) ((n : ℝ) + 2), g x := ENNReal.tsum_mul_left
    _ ≤ K * (3 * ∫⁻ x, g x) := by gcongr
    _ = 3 * K * ∫⁻ x, g x := by ring

/-- The spatial weight varies by at most `e^{6λ}` over distance `3`. -/
lemma chiWeight_sq_le {lam : ℝ} (hlam : 0 < lam) (y : ℝ) {x x' : ℝ} (h : |x - x'| ≤ 3) :
    chiWeight lam y x ^ 2 ≤ Real.exp (6 * lam) * chiWeight lam y x' ^ 2 := by
  unfold chiWeight
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have key : ∀ a b : ℝ, Real.sqrt (1 + a ^ 2) ≤ Real.sqrt (1 + b ^ 2) + |a - b| := by
    intro a b
    have h0 : 0 ≤ Real.sqrt (1 + b ^ 2) + |a - b| := by positivity
    rw [Real.sqrt_le_left h0]
    have hb : |b| ≤ Real.sqrt (1 + b ^ 2) := Real.abs_le_sqrt (by nlinarith)
    have hb2 : Real.sqrt (1 + b ^ 2) ^ 2 = 1 + b ^ 2 := Real.sq_sqrt (by positivity)
    have hab : b * (a - b) ≤ |b| * |a - b| := by
      calc b * (a - b) ≤ |b * (a - b)| := le_abs_self _
        _ = |b| * |a - b| := abs_mul _ _
    have hs : |a - b| ^ 2 = (a - b) ^ 2 := sq_abs _
    nlinarith [mul_le_mul_of_nonneg_right hb (abs_nonneg (a - b)), hb2, hs, hab]
  have hlip := key (x' - y) (x - y)
  have e : |(x' - y) - (x - y)| = |x - x'| := by rw [show (x' - y) - (x - y) = -(x - x') by ring, abs_neg]
  rw [e] at hlip
  push_cast
  nlinarith [hlip, h, hlam]

end NlsGge.InfiniteVolume.PositiveEnergy.Comparison
