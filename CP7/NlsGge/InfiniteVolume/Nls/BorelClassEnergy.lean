import NlsGge.InfiniteVolume.Nls.BorelClasses

/-!
# NS-07 helper: translation and phase covariance of the positive densities and energy

`F_{j,m}[c u(·+y)] (x) = (c⁻¹)^m F_{j,m}[u](x+y)` for `‖c‖ = 1` (proof:NS-07, phase paragraph,
induction in the graded recurrence), hence `ρ_{2j}` and `e_{p,a,b}` are invariant up to the
spatial translation.  All statements hold for arbitrary functions `ℝ → ℂ` (derivatives totalized).
-/

noncomputable section
open scoped ENNReal ComplexConjugate
open NlsGge.Hierarchy.Positive NlsGge.InfiniteVolume

namespace NlsGge.InfiniteVolume.Nls

theorem gradedComponent_comp_add (u : ℝ → ℂ) (y : ℝ) :
    ∀ (j m : ℕ) (x : ℝ),
      gradedComponent j m (fun z => u (z + y)) x = gradedComponent j m u (x + y) := by
  intro j
  induction j with
  | zero =>
    intro m x
    simp only [gradedComponent, gradedVector, Function.iterate_zero, id, oneBasedSeed]
  | succ j ih =>
    intro m x
    by_cases hm : m = 0
    · subst hm; simp [gradedComponent_grade_zero]
    · rw [gradedComponent_succ j m (Nat.one_le_iff_ne_zero.mpr hm),
        gradedComponent_succ j m (Nat.one_le_iff_ne_zero.mpr hm)]
      have hd : deriv (fun z => gradedComponent j m (fun w => u (w + y)) z) x =
          deriv (fun z => gradedComponent j m u z) (x + y) := by
        have : (fun z => gradedComponent j m (fun w => u (w + y)) z) =
            fun z => gradedComponent j m u (z + y) := funext fun z => ih m z
        rw [this]
        exact deriv_comp_add_const (f := fun z => gradedComponent j m u z) y x
      rw [hd, ih (m - 1) x, ih (m + 1) x]

theorem gradedComponent_phase (u : ℝ → ℂ) (c : ℂ) (hc : ‖c‖ = 1) :
    ∀ (j m : ℕ) (x : ℝ),
      gradedComponent j m (fun z => c * u z) x = c⁻¹ ^ m * gradedComponent j m u x := by
  have hc0 : c ≠ 0 := by intro h; simp [h] at hc
  have hconj : conj c = c⁻¹ := by
    have : c * conj c = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]; simp
    exact (eq_inv_of_mul_eq_one_right this)
  intro j
  induction j with
  | zero =>
    intro m x
    by_cases hm : m = 1
    · subst hm; simp [gradedComponent_zero_one, hconj]
    · simp [gradedComponent_zero_of_ne _ m hm]
  | succ j ih =>
    intro m x
    by_cases hm : m = 0
    · subst hm; simp [gradedComponent_grade_zero]
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
      rw [gradedComponent_succ j m hm1, gradedComponent_succ j m hm1]
      have hd : deriv (fun z => gradedComponent j m (fun w => c * u w) z) x =
          c⁻¹ ^ m * deriv (fun z => gradedComponent j m u z) x := by
        have : (fun z => gradedComponent j m (fun w => c * u w) z) =
            fun z => c⁻¹ ^ m * gradedComponent j m u z := funext fun z => ih m z
        rw [this]
        exact congrFun (deriv_const_mul_field' (𝕜 := ℝ) (c⁻¹ ^ m)) x
      rw [hd, ih (m - 1) x, ih (m + 1) x, map_mul, hconj]
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      simp only [inv_pow]
      field_simp
      ring

theorem density_phase_comp_add (u : ℝ → ℂ) (c : ℂ) (hc : ‖c‖ = 1) (y : ℝ) (j : ℕ) (x : ℝ) :
    density j (fun z => c * u (z + y)) x = density j u (x + y) := by
  unfold density
  apply Finset.sum_congr rfl
  intro m _
  rw [gradedComponent_phase (fun z => u (z + y)) c hc j m x, gradedComponent_comp_add,
    norm_mul, norm_pow, norm_inv, hc]
  simp

end NlsGge.InfiniteVolume.Nls

namespace NlsGge.InfiniteVolume.Nls
open NlsGge.InfiniteVolume

theorem energy_evaluate_pathShift (p a b s y θ : ℝ) (u : SmoothNlsPath) (t x : ℝ) :
    PositiveEnergy.energy p a b (evaluate t (pathShift s y θ u)) x =
      PositiveEnergy.energy p a b (evaluate (t + s) u) (x + y) := by
  unfold PositiveEnergy.energy
  refine tsum_congr fun j => ?_
  have hc : ‖Complex.exp (θ * Complex.I)‖ = 1 := by
    rw [Complex.norm_exp_ofReal_mul_I]
  have h := density_phase_comp_add (fun z => u.toFun (t + s, z)) _ hc y j x
  have e1 : (evaluate t (pathShift s y θ u)).toFun =
      fun z => Complex.exp (θ * Complex.I) * u.toFun (t + s, z + y) := rfl
  have e2 : (evaluate (t + s) u).toFun = fun z => u.toFun (t + s, z) := rfl
  rw [e1, e2, h]

theorem isSolution_pathShift (s y θ : ℝ) (u : SmoothNlsPath) (hu : IsSolution u) :
    IsSolution (pathShift s y θ u) := by
  intro t x
  have hc : ‖Complex.exp (θ * Complex.I)‖ = 1 := by rw [Complex.norm_exp_ofReal_mul_I]
  set c := Complex.exp (θ * Complex.I) with hcdef
  have hconj : star c = c⁻¹ := by
    have : c * (starRingEnd ℂ) c = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]; simp
    exact eq_inv_of_mul_eq_one_right this
  have hc0 : c ≠ 0 := by intro h; simp [h] at hc
  have h1 : deriv (fun s' => (pathShift s y θ u).toFun (s', x)) t =
      c * deriv (fun s' => u.toFun (s', x + y)) (t + s) := by
    have : (fun s' => (pathShift s y θ u).toFun (s', x)) =
        fun s' => c * (fun r => u.toFun (r, x + y)) (s' + s) := rfl
    rw [this]
    exact (congrFun (deriv_const_mul_field' (𝕜 := ℝ) c) t).trans
      (congrArg _ (deriv_comp_add_const (f := fun r => u.toFun (r, x + y)) s t))
  have h2 : iteratedDeriv 2 (fun y' => (pathShift s y θ u).toFun (t, y')) x =
      c * iteratedDeriv 2 (fun y' => u.toFun (t + s, y')) (x + y) := by
    have : (fun y' => (pathShift s y θ u).toFun (t, y')) =
        fun y' => c * (fun r => u.toFun (t + s, r)) (y' + y) := rfl
    rw [this]
    exact (iteratedDeriv_const_mul_field c _).trans
      (congrArg _ (congrFun (iteratedDeriv_comp_add_const 2 (fun r => u.toFun (t + s, r)) y) x))
  have h3 := hu (t + s) (x + y)
  show Complex.I * deriv (fun s' => (pathShift s y θ u).toFun (s', x)) t +
    iteratedDeriv 2 (fun y' => (pathShift s y θ u).toFun (t, y')) x -
      2 * (pathShift s y θ u).toFun (t, x) ^ 2 * star ((pathShift s y θ u).toFun (t, x)) = 0
  rw [h1, h2]
  have h4 : (pathShift s y θ u).toFun (t, x) = c * u.toFun (t + s, x + y) := rfl
  rw [h4, star_mul', hconj]
  have : c * (Complex.I * deriv (fun s' => u.toFun (s', x + y)) (t + s) +
      iteratedDeriv 2 (fun y' => u.toFun (t + s, y')) (x + y) -
      2 * u.toFun (t + s, x + y) ^ 2 * star (u.toFun (t + s, x + y))) = 0 := by rw [h3, mul_zero]
  rw [← this]
  field_simp

end NlsGge.InfiniteVolume.Nls
