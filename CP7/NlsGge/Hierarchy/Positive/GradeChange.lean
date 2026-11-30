import Mathlib
import NlsGge.Hierarchy.Positive.Definitions

set_option autoImplicit false

/-!
# IN-GRADE-CHANGE: the one-based and zero-based grade conventions agree




The conjugate-linear map `(U h)_m = i^{m-1} \overline{h_{m-1}}` (`gradeChange`) preserves pointwise
squared norms, intertwines `𝒜_u` and `A_u`, maps `v_u` to `ū e₁`, and hence
`F_{j,m} = i^{m-1} \overline{(𝒜_u^j v_u)_{m-1}}`.  Everything is purely algebraic: `deriv` commutes
with conjugation (`deriv.star`) and with constant factors (`deriv_const_mul_field'`) without any
differentiability hypothesis.
-/

namespace NlsGge.Hierarchy.Positive

open scoped ComplexConjugate

noncomputable section

/-- A `finsum` over `ℕ` whose zeroth term vanishes is the `finsum` of the shifted family
(finite or infinite support alike). -/
theorem finsum_nat_eq_finsum_succ_of_zero {M : Type*} [AddCommMonoid M] (f : ℕ → M)
    (h0 : f 0 = 0) : ∑ᶠ m, f m = ∑ᶠ k, f (k + 1) := by
  by_cases hfin : (Function.support fun k => f (k + 1)).Finite
  · obtain ⟨N, hN⟩ := hfin.bddAbove
    have hsub : Function.support (fun k => f (k + 1)) ⊆ ↑(Finset.range (N + 1)) := by
      intro k hk
      simpa [Finset.mem_range, Nat.lt_succ_iff] using hN hk
    have hsub' : Function.support f ⊆ ↑(Finset.range (N + 2)) := by
      intro m hm
      cases m with
      | zero => simp
      | succ k =>
          have hk : k ∈ Function.support (fun k => f (k + 1)) := hm
          have := hN hk
          simp only [Finset.coe_range, Set.mem_Iio]
          omega
    rw [finsum_eq_sum_of_support_subset f hsub', finsum_eq_sum_of_support_subset _ hsub,
      Finset.sum_range_succ' f (N + 1), h0, add_zero]
  · have hinf : (Function.support f).Infinite := by
      intro hf
      apply hfin
      have hpre : Function.support (fun k => f (k + 1)) = (fun k => k + 1) ⁻¹' Function.support f :=
        rfl
      rw [hpre]
      exact hf.preimage (fun a _ b _ h => Nat.succ_injective h)
    rw [finsum_of_infinite_support hinf, finsum_of_infinite_support hfin]

theorem gradeChange_zero (h : GradedField) : gradeChange h 0 = fun _ => 0 := by
  funext x
  simp [gradeChange]

theorem gradeChange_succ (h : GradedField) (k : ℕ) :
    gradeChange h (k + 1) = fun x => Complex.I ^ k * conj (h k x) := by
  funext x
  simp [gradeChange]

theorem gradeChange_conjLinear (c : ℂ) (h g : GradedField) :
    gradeChange (fun k x => c * h k x + g k x) =
      fun m x => conj c * gradeChange h m x + gradeChange g m x := by
  funext m x
  cases m with
  | zero => simp [gradeChange]
  | succ k =>
      simp only [gradeChange_succ, map_add, map_mul]
      ring

theorem gradeChange_norm_sq (h : GradedField) (m : ℕ) (x : ℝ) :
    ‖gradeChange h (m + 1) x‖ ^ 2 = ‖h m x‖ ^ 2 := by
  simp [gradeChange_succ, norm_pow]

theorem pointwiseSqNorm_gradeChange (h : GradedField) (x : ℝ) :
    pointwiseSqNorm (gradeChange h) x = pointwiseSqNorm h x := by
  unfold pointwiseSqNorm
  rw [finsum_nat_eq_finsum_succ_of_zero (fun m => ‖gradeChange h m x‖ ^ 2)
    (by simp [gradeChange_zero])]
  simp only [gradeChange_norm_sq]

theorem deriv_gradeChange_succ (h : GradedField) (k : ℕ) (x : ℝ) :
    deriv (gradeChange h (k + 1)) x = Complex.I ^ k * conj (deriv (h k) x) := by
  rw [gradeChange_succ]
  have hstar : deriv (fun y => conj (h k y)) x = conj (deriv (h k) x) :=
    deriv.star (f := h k) (x := x)
  rw [deriv_const_mul_field']
  exact congrArg (fun z => Complex.I ^ k * z) hstar

/-- `U 𝒜_u = A_u U`. -/
theorem gradeChange_zeroBasedOperator (u : ℝ → ℂ) (h : GradedField) :
    gradeChange (zeroBasedOperator u h) = oneBasedOperator u (gradeChange h) := by
  funext m x
  cases m with
  | zero => simp [gradeChange, oneBasedOperator]
  | succ k =>
      have hk : k + 1 ≠ 0 := Nat.succ_ne_zero k
      simp only [oneBasedOperator, hk, ite_false, Nat.add_sub_cancel, deriv_gradeChange_succ]
      rw [gradeChange_succ, gradeChange_succ]
      simp only [zeroBasedOperator]
      cases k with
      | zero =>
          simp only [lowerGrade, gradeChange_zero, map_add, map_mul, map_div₀, Complex.conj_I,
            Complex.conj_conj, map_one, Nat.cast_zero, zero_add, Nat.cast_one, pow_zero, pow_one,
            map_zero]
          linear_combination (u x * conj (h 1 x)) * Complex.I_sq
      | succ j =>
          rw [gradeChange_succ]
          simp only [lowerGrade, map_add, map_mul, map_div₀, Complex.conj_I, Complex.conj_conj,
            map_one, map_natCast]
          push_cast
          linear_combination (Complex.I ^ (j + 1) * u x * conj (h (j + 1 + 1) x)) * Complex.I_sq

/-- `U v_u = ū e₁`. -/
theorem gradeChange_zeroBasedSeed (u : ℝ → ℂ) :
    gradeChange (zeroBasedSeed u) = oneBasedSeed u := by
  funext m x
  cases m with
  | zero => simp [gradeChange, oneBasedSeed]
  | succ k =>
      rw [gradeChange_succ]
      by_cases hk : k = 0
      · subst hk
        simp [zeroBasedSeed, oneBasedSeed]
      · simp [zeroBasedSeed, oneBasedSeed, hk]

/-- `F_j = U (𝒜_u^j v_u)` as graded vectors. -/
theorem gradedVector_eq_gradeChange (u : ℝ → ℂ) (j : ℕ) :
    gradedVector u j = gradeChange ((zeroBasedOperator u)^[j] (zeroBasedSeed u)) := by
  induction j with
  | zero => simp [gradedVector_zero, gradeChange_zeroBasedSeed]
  | succ j ih =>
      rw [gradedVector_succ, ih, Function.iterate_succ_apply', gradeChange_zeroBasedOperator]

/-- Formal statement. -/
theorem grade_conventions_agree :
    -- U is conjugate-linear
    (∀ (c : ℂ) (h g : GradedField),
      gradeChange (fun k x => c * h k x + g k x) =
        fun m x => conj c * gradeChange h m x + gradeChange g m x) ∧
    -- U preserves pointwise squared norms (componentwise, and as the pointwise ℓ² norm)
    (∀ (h : GradedField) (m : ℕ) (x : ℝ), ‖gradeChange h (m + 1) x‖ ^ 2 = ‖h m x‖ ^ 2) ∧
    (∀ (h : GradedField) (x : ℝ), pointwiseSqNorm (gradeChange h) x = pointwiseSqNorm h x) ∧
    -- U 𝒜_u = A_u U
    (∀ (u : ℝ → ℂ) (h : GradedField),
      gradeChange (zeroBasedOperator u h) = oneBasedOperator u (gradeChange h)) ∧
    -- U v_u = ū e₁
    (∀ u : ℝ → ℂ, gradeChange (zeroBasedSeed u) = oneBasedSeed u) ∧
    -- F_{j,m} = i^{m-1} \overline{(𝒜_u^j v_u)_{m-1}} for j ≥ 0, m ≥ 1
    (∀ (u : ℝ → ℂ) (j m : ℕ) (x : ℝ), 1 ≤ m →
      gradedComponent j m u x =
        Complex.I ^ (m - 1) * conj ((zeroBasedOperator u)^[j] (zeroBasedSeed u) (m - 1) x)) := by
  refine ⟨gradeChange_conjLinear, gradeChange_norm_sq, pointwiseSqNorm_gradeChange,
    gradeChange_zeroBasedOperator, gradeChange_zeroBasedSeed, ?_⟩
  intro u j m x hm
  have hm0 : m ≠ 0 := by omega
  rw [gradedComponent, gradedVector_eq_gradeChange]
  simp [gradeChange, hm0]

end

end NlsGge.Hierarchy.Positive
