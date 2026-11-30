import NlsGge.InfiniteVolume.Hierarchy.LocalizationTruncation
import NlsGge.InfiniteVolume.Hierarchy.LocalizationEvalBound
import NlsGge.InfiniteVolume.Hierarchy.GeneratorsJetPrincipal

/-! CP7 HI-14 (static): derivatives of the generator `P_j(u)`, the time derivative of the background.  By `principal_part`,
`P_j(u) = c u^{(2j)} + eval(jets u)(N)`, hence `∂^m P_j(u) = c u^{(2j+m)} + eval(jets u)(jetDer^m N)`, whose variables have order
`≤ 2j−2+m`: the jets of `ϑ_L P_j(u)` of order `≤ m` need jets of `u` of order `≤ 2j+m` (`≤ 5j−3` for `m ≤ 3j−3`). -/
set_option autoImplicit false
noncomputable section
open MvPolynomial
open scoped ContDiff ComplexConjugate
namespace NlsGge.InfiniteVolume.Hierarchy

theorem iteratedDeriv_iteratedDeriv_apply (u : ℝ → ℂ) (m n : ℕ) :
    iteratedDeriv m (iteratedDeriv n u) = iteratedDeriv (n + m) u := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ', ← iteratedDeriv_succ, ih (n + 1)]
    congr 1; ring

theorem hiGenerator_deriv_formula (j : ℕ) (N : MvPolynomial (ℕ × Bool) ℂ) (hP : PjFormula j N) :
    ∀ u : ℝ → ℂ, ContDiff ℝ ∞ u → ∀ m : ℕ, ∀ x : ℝ,
      iteratedDeriv m (hiGenerator j u) x =
        (-1 : ℂ) ^ (j + 1) * Complex.I * iteratedDeriv (2 * j + m) u x +
          eval (jets u (cf u) x) (jetDer^[m] N) := by
  intro u hu m x
  have hfun : hiGenerator j u = fun y => (-1 : ℂ) ^ (j + 1) * Complex.I * iteratedDeriv (2 * j) u y +
      eval (jets u (cf u) y) N := by
    funext y
    rw [hP u hu y, jetVal_eq_jets hu y]
  rw [hfun]
  have h1 : ContDiff ℝ ∞ (fun y => (-1 : ℂ) ^ (j + 1) * Complex.I * iteratedDeriv (2 * j) u y) :=
    contDiff_const.mul (iteratedDeriv_smooth hu _)
  have h2 : ContDiff ℝ ∞ (fun y => eval (jets u (cf u) y) N) := contDiff_eval_jets hu N
  rw [show (fun y => (-1 : ℂ) ^ (j + 1) * Complex.I * iteratedDeriv (2 * j) u y + eval (jets u (cf u) y) N) =
      (fun y => (-1 : ℂ) ^ (j + 1) * Complex.I * iteratedDeriv (2 * j) u y) +
      (fun y => eval (jets u (cf u) y) N) from rfl]
  rw [iteratedDeriv_add (h1.contDiffAt.of_le (by exact_mod_cast le_top))
      (h2.contDiffAt.of_le (by exact_mod_cast le_top)),
    iteratedDeriv_const_mul _ ((iteratedDeriv_smooth hu _).contDiffAt.of_le (by exact_mod_cast le_top)),
    iteratedDeriv_iteratedDeriv_apply, iteratedDeriv_eval_jets hu]

/-- **Growth of `∂^m P_j(u)`**: `‖∂^m P_j(u)(x)‖ ≤ C R^d` for `m ≤ M0` when all jets of `u` of order `≤ 2j+M0` at `x` are `≤ R`. -/
theorem hiGenerator_deriv_bound (j M0 : ℕ) (N : MvPolynomial (ℕ × Bool) ℂ) (hN : NonlinSupport j N)
    (hP : PjFormula j N) :
    ∃ C : ℝ, ∃ d : ℕ, 0 ≤ C ∧
      ∀ u : ℝ → ℂ, ContDiff ℝ ∞ u → ∀ R : ℝ, 1 ≤ R → ∀ x : ℝ,
        (∀ v : ℕ × Bool, v.1 ≤ 2 * j + M0 → ‖jets u (cf u) x v‖ ≤ R) →
        ∀ m, m ≤ M0 → ‖iteratedDeriv m (hiGenerator j u) x‖ ≤ C * R ^ d := by
  classical
  have hform := hiGenerator_deriv_formula j N hP
  have hex : ∀ m : ℕ, ∃ C : ℝ, ∃ d : ℕ, 0 ≤ C ∧ (m ≤ M0 → ∀ (val : ℕ × Bool → ℂ) (R : ℝ), 1 ≤ R →
      (∀ v : ℕ × Bool, v.1 ≤ 2 * j + M0 → ‖val v‖ ≤ R) → ‖eval val (jetDer^[m] N)‖ ≤ C * R ^ d) := by
    intro m
    by_cases hm : m ≤ M0
    · have hv0 : ∀ w ∈ N.vars, w.1 ≤ 2 * j - 2 := fun w hw => by
        have := nonlin_vars_order hN hw
        omega
      have hv := jetDer_iter_vars_order hv0 m
      obtain ⟨C, d, hC, hb⟩ := eval_bound_order (jetDer^[m] N) (2 * j + M0)
        (fun w hw => (hv w hw).trans (by omega))
      exact ⟨C, d, hC, fun _ val R hR hv' => hb val R hR hv'⟩
    · exact ⟨0, 0, le_rfl, fun h => absurd h hm⟩
  choose C d hC hbd using hex
  set T : Finset ℕ := Finset.range (M0 + 1) with hT
  set Ct : ℝ := ∑ m ∈ T, C m with hCt
  set dt : ℕ := T.sup d + 1 with hdt
  have hCt0 : 0 ≤ Ct := Finset.sum_nonneg fun m _ => hC m
  refine ⟨1 + Ct, dt, by positivity, fun u hu R hR x hjets m hm => ?_⟩
  rw [hform u hu m x]
  have hmT : m ∈ T := Finset.mem_range.mpr (Nat.lt_succ_of_le hm)
  have h1 : ‖(-1 : ℂ) ^ (j + 1) * Complex.I * iteratedDeriv (2 * j + m) u x‖ ≤ R := by
    have := hjets (2 * j + m, false) (by simp; omega)
    simp only [jets, Bool.false_eq_true, ↓reduceIte] at this
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_I, one_mul, one_mul]
    exact this
  have h2 : ‖eval (jets u (cf u) x) (jetDer^[m] N)‖ ≤ C m * R ^ d m := hbd m hm _ R hR hjets
  have h3 : C m ≤ Ct := Finset.single_le_sum (f := C) (fun i _ => hC i) hmT
  have h4 : R ^ d m ≤ R ^ dt := pow_le_pow_right₀ hR (by
    have := Finset.le_sup (f := d) hmT
    omega)
  have h5 : R ≤ R ^ dt := by
    calc R = R ^ 1 := (pow_one R).symm
      _ ≤ R ^ dt := pow_le_pow_right₀ hR (by omega)
  calc _ ≤ ‖(-1 : ℂ) ^ (j + 1) * Complex.I * iteratedDeriv (2 * j + m) u x‖ +
        ‖eval (jets u (cf u) x) (jetDer^[m] N)‖ := norm_add_le _ _
    _ ≤ R ^ dt + Ct * R ^ dt := by
        refine add_le_add (h1.trans h5) (h2.trans ?_)
        exact (mul_le_mul_of_nonneg_right h3 (by positivity)).trans' (mul_le_mul_of_nonneg_left h4 (hC m)) |>.trans_eq rfl |> fun h => h
    _ = (1 + Ct) * R ^ dt := by ring

#print axioms hiGenerator_deriv_bound

end NlsGge.InfiniteVolume.Hierarchy
