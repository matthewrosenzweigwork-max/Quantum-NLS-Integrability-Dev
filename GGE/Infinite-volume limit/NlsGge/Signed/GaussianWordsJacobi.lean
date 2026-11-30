import NlsGge.Hierarchy.Positive.JacobiIdentity
import NlsGge.Hierarchy.Positive.Densities

/-!
# Literal finite Jacobi-word expansion

Each letter is one of the three summands of the actual zero-based differential
operator: diagonal derivative, upward multiplication by `u`, downward
multiplication by `conj u`. No positive-grade divisor is dropped. All derivatives
are taken on proved smooth functions before distributing over finite sums.
This generic expansion imports no draft Gaussian-sector definitions.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory
open scoped ComplexConjugate ContDiff

namespace NlsGge.Signed.Periodic
namespace GaussianWordExpansion

open NlsGge.Hierarchy.Positive

/-- The three literal summands of the zero-based Jacobi operator. -/
def letter (u : ℝ → ℂ) (a : Fin 3) (h : GradedField) : GradedField :=
  if a = 0 then fun k x => Complex.I / ((k : ℂ) + 1) * deriv (h k) x
  else if a = 1 then fun k x => u x * lowerGrade h k x
  else fun k x => conj (u x) * h (k + 1) x

/-- Ordered operator words; the first letter acts last (outermost). -/
def action (u : ℝ → ℂ) : (m : ℕ) → (Fin m → Fin 3) → GradedField → GradedField
  | 0, _, h => h
  | m + 1, w, h => letter u (w 0) (action u m (fun i => w i.succ) h)

theorem contDiff_letter {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u)
    {h : GradedField} (hh : ∀ k, ContDiff ℝ ∞ (h k)) (a : Fin 3) (k : ℕ) :
    ContDiff ℝ ∞ (letter u a h k) := by
  fin_cases a
  · exact contDiff_const.mul (contDiff_deriv_of_contDiff (hh k))
  · exact hu.mul (contDiff_lowerGrade hh k)
  · exact (contDiff_conj_comp hu).mul (hh (k + 1))

theorem contDiff_action {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u)
    {h : GradedField} (hh : ∀ k, ContDiff ℝ ∞ (h k))
    (m : ℕ) (w : Fin m → Fin 3) (k : ℕ) :
    ContDiff ℝ ∞ (action u m w h k) := by
  induction m generalizing k with
  | zero => exact hh k
  | succ m ih => exact contDiff_letter hu (fun k => ih (fun i => w i.succ) k) (w 0) k

/-- Distribution over a finite sum requires smooth summands. -/
theorem operator_finset_sum {ι : Type*} (s : Finset ι) (u : ℝ → ℂ)
    (h : ι → GradedField) (hh : ∀ i ∈ s, ∀ k, ContDiff ℝ ∞ (h i k)) :
    zeroBasedOperator u (fun k x => ∑ i ∈ s, h i k x) =
      fun k x => ∑ i ∈ s, zeroBasedOperator u (h i) k x := by
  funext k x
  have hlow : lowerGrade (fun k x => ∑ i ∈ s, h i k x) k x =
      ∑ i ∈ s, lowerGrade (h i) k x := by
    cases k <;> simp [lowerGrade]
  simp only [zeroBasedOperator]
  rw [deriv_fun_sum (fun i hi => (hh i hi k).differentiable (by simp) x), hlow]
  simp only [Finset.mul_sum, Finset.sum_add_distrib]

theorem sum_letter (u : ℝ → ℂ) (h : GradedField) (k : ℕ) (x : ℝ) :
    (∑ a : Fin 3, letter u a h k x) = zeroBasedOperator u h k x := by
  simp [Fin.sum_univ_succ, letter, zeroBasedOperator, add_assoc]

/-- Every one of the `3^m` operator words occurs once, before any sector
selection, Gaussian expectation, Fourier expansion, or cancellation. -/
theorem iterate_eq_sum_action {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u)
    {h : GradedField} (hh : ∀ k, ContDiff ℝ ∞ (h k)) (m : ℕ) :
    (zeroBasedOperator u)^[m] h =
      fun k x => ∑ w : Fin m → Fin 3, action u m w h k x := by
  induction m with
  | zero => simp [action]
  | succ m ih =>
      rw [Function.iterate_succ_apply', ih, operator_finset_sum _ _ _
        (fun w _ k => contDiff_action hu hh m w k)]
      funext k x
      calc
        _ = ∑ w : Fin m → Fin 3, ∑ a : Fin 3, letter u a (action u m w h) k x := by
          simp_rw [sum_letter]
        _ = ∑ a : Fin 3, ∑ w : Fin m → Fin 3, letter u a (action u m w h) k x :=
          Finset.sum_comm
        _ = _ := by
          calc
            _ = ∑ aw : Fin 3 × (Fin m → Fin 3),
                letter u aw.1 (action u m aw.2 h) k x :=
              (Fintype.sum_prod_type (fun aw : Fin 3 × (Fin m → Fin 3) =>
                letter u aw.1 (action u m aw.2 h) k x)).symm
            _ = _ := Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m + 1) => Fin 3))
              (fun w => action u (m + 1) w h k x)

/-- The actual charge is the integrated grade-zero Jacobi pairing. -/
theorem periodCharge_eq_grade_zero {u : ℝ → ℂ} {L : ℝ} (hL : 0 < L)
    (hu : ContDiff ℝ ∞ u) (hp : Function.Periodic u L) (n : ℕ) :
    (periodCharge n L u : ℂ) =
      ∫ x in (0 : ℝ)..L, conj (u x) * seedIterate u (2 * n) 0 x := by
  have hsq := (jacobi_charge_identity.1 n L u hL hu hp).2.1
  have hcharge : (periodCharge n L u : ℂ) =
      periodPairing L (zeroBasedSeed u) (seedIterate u (2 * n)) := by
    rw [hsq, periodCharge]
    congr 2
    funext x
    exact density_eq_pointwiseSqNorm u n x
  rw [hcharge, periodPairing]
  exact finsum_seed_pairing (fun f => ∫ x in (0 : ℝ)..L, f x) (by simp) u _

/-- Pointwise finite expansion of the integrand of the physical charge.
The outer conjugate is retained explicitly. -/
theorem charge_integrand_eq_sum {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (n : ℕ) (x : ℝ) :
    conj (u x) * seedIterate u (2 * n) 0 x =
      ∑ w : Fin (2 * n) → Fin 3,
        conj (u x) * action u (2 * n) w (zeroBasedSeed u) 0 x := by
  have hh : ∀ k, ContDiff ℝ ∞ (zeroBasedSeed u k) := contDiff_seedIterate hu 0
  have he := congrFun (congrFun (iterate_eq_sum_action hu hh (2 * n)) 0) x
  rw [show seedIterate u (2 * n) 0 x = _ from he, Finset.mul_sum]

end GaussianWordExpansion
end NlsGge.Signed.Periodic
