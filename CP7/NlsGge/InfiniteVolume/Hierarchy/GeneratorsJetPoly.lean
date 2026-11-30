import NlsGge.InfiniteVolume.Hierarchy.Generators
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# IN-HIERARCHY-GENERATOR clause (2), part 1: the generator coefficients as jet polynomials (hard-chain, round 46)

Jet variables `(k, false) ↦ q^{(k)}`, `(k, true) ↦ r^{(k)}`; `jetDer` is the formal total derivative
(`X(k,b) ↦ X(k+1,b)`).  `pABC` runs the DEF-HI-GENERATOR recurrence in the polynomial ring; `eval_pABC` identifies its
evaluation at the jets of smooth `q, r` with `generatorABC q r`.
-/

set_option autoImplicit false
noncomputable section
open MvPolynomial
open scoped ContDiff

namespace NlsGge.InfiniteVolume.Hierarchy

/-- the formal total derivative on jet polynomials -/
def jetDer : Derivation ℂ (MvPolynomial (ℕ × Bool) ℂ) (MvPolynomial (ℕ × Bool) ℂ) :=
  MvPolynomial.mkDerivation ℂ (fun v => X (v.1 + 1, v.2))

theorem jetDer_X (v : ℕ × Bool) : jetDer (X v) = X (v.1 + 1, v.2) := mkDerivation_X _ _ _

/-- the DEF-HI-GENERATOR recurrence in the jet polynomial ring -/
def pABC : ℕ → MvPolynomial (ℕ × Bool) ℂ × MvPolynomial (ℕ × Bool) ℂ × MvPolynomial (ℕ × Bool) ℂ
  | 0 => (1, 0, 0)
  | n + 1 =>
    (C (-(1 / 2 : ℂ)) * ∑ k ∈ (Finset.Ioo 0 (n + 1)).attach,
        ((pABC k.1).1 * (pABC (n + 1 - k.1)).1 + (pABC k.1).2.1 * (pABC (n + 1 - k.1)).2.2),
      C (Complex.I / 2) * (jetDer (pABC n).2.1 + 2 * X (0, false) * (pABC n).1),
      C (-(Complex.I / 2)) * (jetDer (pABC n).2.2 - 2 * X (0, true) * (pABC n).1))
termination_by n => n
decreasing_by
  all_goals first
    | (have := k.2; simp only [Finset.mem_Ioo] at this; omega)
    | omega

/-- the jets of the pair `(q, r)` at `x` -/
def jets (q r : ℝ → ℂ) (x : ℝ) : ℕ × Bool → ℂ := fun v =>
  if v.2 then iteratedDeriv v.1 r x else iteratedDeriv v.1 q x

theorem hasDerivAt_jets (q r : ℝ → ℂ) (hq : ContDiff ℝ ∞ q) (hr : ContDiff ℝ ∞ r) (v : ℕ × Bool) (x : ℝ) :
    HasDerivAt (fun y => jets q r y v) (jets q r x (v.1 + 1, v.2)) x := by
  rcases v with ⟨k, b⟩
  cases b
  · simp only [jets, Bool.false_eq_true, if_false]
    rw [iteratedDeriv_succ]
    exact ((hq.differentiable_iteratedDeriv k (by exact_mod_cast WithTop.coe_lt_top _)) x).hasDerivAt
  · simp only [jets, if_true]
    rw [iteratedDeriv_succ]
    exact ((hr.differentiable_iteratedDeriv k (by exact_mod_cast WithTop.coe_lt_top _)) x).hasDerivAt

/-- the formal derivative is the derivative of the evaluated jet polynomial -/
theorem hasDerivAt_eval_jets (q r : ℝ → ℂ) (hq : ContDiff ℝ ∞ q) (hr : ContDiff ℝ ∞ r)
    (P : MvPolynomial (ℕ × Bool) ℂ) (x : ℝ) :
    HasDerivAt (fun y => eval (jets q r y) P) (eval (jets q r x) (jetDer P)) x := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_C]
    have : jetDer (C a) = 0 := by
      rw [← MvPolynomial.algebraMap_eq]; exact jetDer.map_algebraMap a
    rw [this, map_zero]
    exact hasDerivAt_const x a
  | add P Q hP hQ =>
    simp only [map_add]
    exact hP.add hQ
  | mul_X P v hP =>
    simp only [map_mul, eval_X, Derivation.leibniz, smul_eq_mul, map_add, jetDer_X]
    have h := hP.mul (hasDerivAt_jets q r hq hr v x)
    convert h using 1
    ring

theorem eval_pABC (q r : ℝ → ℂ) (hq : ContDiff ℝ ∞ q) (hr : ContDiff ℝ ∞ r) (n : ℕ) :
    (generatorABC q r n).1 = (fun x => eval (jets q r x) (pABC n).1) ∧
    (generatorABC q r n).2.1 = (fun x => eval (jets q r x) (pABC n).2.1) ∧
    (generatorABC q r n).2.2 = (fun x => eval (jets q r x) (pABC n).2.2) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | m
    · rw [generatorABC, pABC]; simp
    · have hm := ih m (Nat.lt_succ_self m)
      rw [generatorABC, pABC]
      refine ⟨funext fun x => ?_, funext fun x => ?_, funext fun x => ?_⟩
      · simp only [map_mul, eval_C, map_sum, map_add]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        have hk := k.2
        simp only [Finset.mem_Ioo] at hk
        have h1 := ih k.1 (by omega)
        have h2 := ih (m + 1 - k.1) (by omega)
        rw [h1.1, h2.1, h1.2.1, h2.2.2]
      · simp only [map_mul, eval_C, map_add, eval_X, map_ofNat]
        rw [hm.2.1, hm.1, (hasDerivAt_eval_jets q r hq hr _ x).deriv]
        simp only [jets, Bool.false_eq_true, if_false, iteratedDeriv_zero]
      · simp only [map_mul, eval_C, map_sub, eval_X, map_ofNat]
        rw [hm.2.2, hm.1, (hasDerivAt_eval_jets q r hq hr _ x).deriv]
        simp only [jets, if_true, iteratedDeriv_zero]

end NlsGge.InfiniteVolume.Hierarchy
