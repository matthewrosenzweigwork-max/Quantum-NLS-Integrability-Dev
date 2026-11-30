import NlsGge.InfiniteVolume.Hierarchy.LocalizationTime2
import Mathlib.Algebra.Polynomial.Degree.Operations

/-!
# Finite spatial-jet and grade-polynomial bounds for HI-09

Source: proof:HI-09, the finite differential-polynomial coefficients and the
degree bound in the grade index. These bounds are uniform in the moving density
index. Producing the actual mixed temporal expansion remains separate.
-/
set_option autoImplicit false
noncomputable section
open MvPolynomial
open scoped BigOperators ContDiff

namespace NlsGge.InfiniteVolume.Hierarchy.TemporalSupport

/-- A fixed finite family of spatial differential polynomials has common
constants and a common finite jet order, chosen before the field and point. -/
theorem finite_family_jet_bound {ι : Type*} (s : Finset ι) (P : ι → JetPoly) :
    ∃ A M : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u : ℝ → ℂ), ContDiff ℝ ∞ u → ∀ (x : ℝ) (i : ι), i ∈ s →
        ‖eval (jets u (cf u) x) (P i)‖ ≤
          C * (1 + ∑ a ∈ Finset.range (A + 1), ‖iteratedDeriv a u x‖) ^ M := by
  classical
  let k : ι → ℕ := fun i => (P i).vars.sup Prod.fst
  choose C d hC hb using fun i =>
    eval_bound_order (P i) (k i) (fun v hv => Finset.le_sup hv)
  let A := s.sup k
  let M := s.sup d
  let K := ∑ i ∈ s, C i
  have hK : 0 ≤ K := Finset.sum_nonneg (fun i _ => hC i)
  refine ⟨A, M, K, hK, fun u hu x i hi => ?_⟩
  let R := 1 + ∑ a ∈ Finset.range (A + 1), ‖iteratedDeriv a u x‖
  have hR : 1 ≤ R := le_add_of_nonneg_right (Finset.sum_nonneg (fun a _ => norm_nonneg _))
  have hjets : ∀ v : ℕ × Bool, v.1 ≤ k i → ‖jets u (cf u) x v‖ ≤ R := by
    intro v hv
    rw [jets_norm_le hu]
    have hA : v.1 ≤ A := hv.trans (Finset.le_sup hi)
    have hterm := Finset.single_le_sum (fun a (_ : a ∈ Finset.range (A + 1)) =>
      norm_nonneg (iteratedDeriv a u x)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hA))
    exact hterm.trans (le_add_of_nonneg_left zero_le_one)
  calc
    _ ≤ C i * R ^ d i := hb i _ R hR hjets
    _ ≤ K * R ^ M := mul_le_mul
      (Finset.single_le_sum (fun j _ => hC j) hi)
      (pow_le_pow_right₀ hR (Finset.le_sup hi)) (by positivity) hK

/-- The grade-polynomial loss has the exact exponent d, uniformly in n and
every grade 0≤m≤n+1; no density cutoff enters the coefficient constant. -/
theorem grade_polynomial_bound (p : Polynomial ℂ) (d : ℕ) (hd : p.natDegree ≤ d)
    (n m : ℕ) (hm : m ≤ n + 1) :
    ‖p.eval (m : ℂ)‖ ≤ (∑ a ∈ p.support, ‖p.coeff a‖) * ((n : ℝ) + 1) ^ d := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum]
  apply (norm_sum_le _ _).trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro a ha
  rw [norm_mul, norm_pow, norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hmn : (m : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hm
  calc
    (m : ℝ) ^ a ≤ ((n : ℝ) + 1) ^ a := pow_le_pow_left₀ (Nat.cast_nonneg _) hmn a
    _ ≤ ((n : ℝ) + 1) ^ d := pow_le_pow_right₀
      (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
      ((Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp ha)).trans hd)

/-- A temporal differentiation hitting the final coefficient multiplies its
grade polynomial by m+s. Its degree increases by at most one. -/
theorem grade_polynomial_step_degree (p : Polynomial ℂ) (s : ℤ) (r : ℕ)
    (hp : p.natDegree ≤ r) :
    (p * (Polynomial.X + Polynomial.C (s : ℂ))).natDegree ≤ r + 1 := by
  exact Polynomial.natDegree_mul_le.trans
    (Nat.add_le_add hp (le_of_eq (Polynomial.natDegree_X_add_C (s : ℂ))))

/-- The actual coefficient bound needed before finite Cauchy--Schwarz: any
fixed finite family of jet-polynomial times grade-polynomial coefficients has
the exact loss (n+1)^r. Constants precede u,n,m,x and the term index. -/
theorem finite_family_jet_grade_bound {ι : Type*} (s : Finset ι)
    (P : ι → JetPoly) (p : ι → Polynomial ℂ) (r : ℕ)
    (hp : ∀ i ∈ s, (p i).natDegree ≤ r) :
    ∃ A M : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u : ℝ → ℂ), ContDiff ℝ ∞ u → ∀ (n m : ℕ), m ≤ n + 1 →
      ∀ (x : ℝ) (i : ι), i ∈ s →
        ‖eval (jets u (cf u) x) (P i) * (p i).eval (m : ℂ)‖ ≤
          C * (1 + ∑ a ∈ Finset.range (A + 1), ‖iteratedDeriv a u x‖) ^ M *
            ((n : ℝ) + 1) ^ r := by
  classical
  obtain ⟨A, M, K, hK, hjet⟩ := finite_family_jet_bound s P
  let D : ℝ := ∑ i ∈ s, ∑ a ∈ (p i).support, ‖(p i).coeff a‖
  have hD : 0 ≤ D := Finset.sum_nonneg (fun _ _ =>
    Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  refine ⟨A, M, K * D, mul_nonneg hK hD, fun u hu n m hm x i hi => ?_⟩
  have hDi : (∑ a ∈ (p i).support, ‖(p i).coeff a‖) ≤ D :=
    Finset.single_le_sum (f := fun j => ∑ a ∈ (p j).support, ‖(p j).coeff a‖)
      (fun j _ => Finset.sum_nonneg (fun a _ => norm_nonneg ((p j).coeff a))) hi
  have hpoly : ‖(p i).eval (m : ℂ)‖ ≤ D * ((n : ℝ) + 1) ^ r :=
    (grade_polynomial_bound (p i) r (hp i hi) n m hm).trans
      (mul_le_mul_of_nonneg_right hDi (by positivity))
  rw [norm_mul]
  calc
    _ ≤ (K * (1 + ∑ a ∈ Finset.range (A + 1), ‖iteratedDeriv a u x‖) ^ M) *
        (D * ((n : ℝ) + 1) ^ r) :=
      mul_le_mul (hjet u hu x i hi) hpoly (norm_nonneg _) (by positivity)
    _ = _ := by ring

end NlsGge.InfiniteVolume.Hierarchy.TemporalSupport
