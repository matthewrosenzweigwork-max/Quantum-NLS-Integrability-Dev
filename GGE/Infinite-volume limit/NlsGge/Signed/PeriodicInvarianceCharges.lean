import NlsGge.Hierarchy.Positive.Coercivity

/-! The literal positive charge recursion is equivariant under translations and
constant unit complex phases, at every charge order. These lemmas use no law,
Birkhoff chart, or flow hypothesis. -/
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate ContDiff
open MeasureTheory
namespace NlsGge.Signed.Periodic.Invariance
open NlsGge.Hierarchy.Positive

/-- Translation commutes with every component of the specified recursion. -/
theorem gradedComponent_translate (j m : ℕ) (u : ℝ → ℂ) (y x : ℝ) :
    gradedComponent j m (fun z => u (z + y)) x = gradedComponent j m u (x + y) := by
  induction j generalizing m x with
  | zero => simp only [gradedComponent, gradedVector_zero, oneBasedSeed]
  | succ j ih =>
      by_cases hm : m = 0
      · subst m; simp only [gradedComponent_grade_zero]
      · rw [gradedComponent_succ j m (by omega), gradedComponent_succ j m (by omega)]
        have he : (fun z => gradedComponent j m (fun w => u (w + y)) z) =
            fun z => gradedComponent j m u (z + y) := funext (ih m)
        rw [he, deriv_comp_add_const, ih (m - 1), ih (m + 1)]

theorem density_translate (j : ℕ) (u : ℝ → ℂ) (y x : ℝ) :
    density j (fun z => u (z + y)) x = density j u (x + y) := by
  simp only [density, gradedComponent_translate]

theorem density_periodic (j : ℕ) {u : ℝ → ℂ} {L : ℝ}
    (hu : Function.Periodic u L) : Function.Periodic (density j u) L := by
  intro x
  have he : (fun z => u (z + L)) = u := funext hu
  rw [← density_translate j u L x, he]

/-- Compact integrability is established before translating the period integral. -/
theorem periodCharge_translate (j : ℕ) (L : ℝ) (u : ℝ → ℂ)
    (hu : ContDiff ℝ ∞ u) (hp : Function.Periodic u L) (y : ℝ) :
    periodCharge j L (fun z => u (z + y)) = periodCharge j L u := by
  have hi : ∀ a b : ℝ, IntervalIntegrable (density j u) volume a b :=
    fun a b => (continuous_density hu j).intervalIntegrable a b
  have _hiShift := (hi y (L + y)).comp_add_right y
  unfold periodCharge
  simp_rw [density_translate]
  rw [intervalIntegral.integral_comp_add_right]
  simpa only [zero_add, add_comm L y] using (density_periodic j hp).intervalIntegral_add_eq y 0

/-- The exact grade-m phase factor is the m-th power of the conjugate phase. -/
theorem gradedComponent_phase (j m : ℕ) (u : ℝ → ℂ) (c : ℂ)
    (hc : c * conj c = 1) (x : ℝ) :
    gradedComponent j m (fun z => c * u z) x =
      conj c ^ m * gradedComponent j m u x := by
  induction j generalizing m x with
  | zero =>
      by_cases hm : m = 1
      · subst m; simp only [gradedComponent_zero_one, map_mul, pow_one]
      · simp only [gradedComponent_zero_of_ne _ _ hm, mul_zero]
  | succ j ih =>
      by_cases hm : m = 0
      · subst m; simp only [gradedComponent_grade_zero, mul_zero]
      · rw [gradedComponent_succ j m (by omega), gradedComponent_succ j m (by omega)]
        have he : (fun z => gradedComponent j m (fun w => c * u w) z) =
            fun z => conj c ^ m * gradedComponent j m u z := funext (ih m)
        rw [he, deriv_const_mul_field, ih (m - 1), ih (m + 1), map_mul]
        have hlo : conj c * conj c ^ (m - 1) = conj c ^ m := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ m)]
        have hhi : c * conj c ^ (m + 1) = conj c ^ m := by
          rw [pow_succ', ← mul_assoc, hc, one_mul]
        calc
          _ = -(Complex.I / (m : ℂ)) * (conj c ^ m * deriv (fun z => gradedComponent j m u z) x) +
              Complex.I * conj (u x) * (conj c * conj c ^ (m - 1)) * gradedComponent j (m - 1) u x -
              Complex.I * u x * (c * conj c ^ (m + 1)) * gradedComponent j (m + 1) u x := by ring
          _ = _ := by rw [hlo, hhi]; ring

theorem density_phase (j : ℕ) (u : ℝ → ℂ) (c : ℂ)
    (hc : c * conj c = 1) (hn : ‖c‖ = 1) (x : ℝ) :
    density j (fun z => c * u z) x = density j u x := by
  simp only [density, gradedComponent_phase j _ u c hc, norm_mul, norm_pow,
    Complex.norm_conj, hn, one_pow, one_mul]

/-- Every complete charge, with its original normalization, is phase invariant. -/
theorem periodCharge_phase (j : ℕ) (L : ℝ) (u : ℝ → ℂ) (c : ℂ)
    (hc : c * conj c = 1) (hn : ‖c‖ = 1) :
    periodCharge j L (fun z => c * u z) = periodCharge j L u := by
  simp only [periodCharge, density_phase j u c hc hn]
end NlsGge.Signed.Periodic.Invariance
