import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Tactic

/-! Literal multivariate Bernstein values on the finite unit cube. The proof
uses the actual pinned one-coordinate probability and variance identities,
finite product Fubini, uniform continuity and the d/(4*n*delta^2) tail bound.
No polynomial density, convergence or variance estimate is assumed.
UNCOMPILED author candidate for LLFP-Q4-010. -/
set_option autoImplicit false
noncomputable section
open Filter
open scoped BigOperators Topology unitInterval
namespace LiebLiniger.FixedPeriod.Quantum

abbrev BernsteinCube (d : ℕ) := Fin d → unitInterval

/-- The actual tensor-product grid point, including the n=0 totalized grid. -/
def bernsteinCubeGrid (d n : ℕ) (k : Fin d → Fin (n + 1)) : BernsteinCube d :=
  fun j => bernstein.z (k j)

/-- Literal independent-coordinate Bernstein weight. -/
def bernsteinCubeWeight (d n : ℕ) (x : BernsteinCube d)
    (k : Fin d → Fin (n + 1)) : ℝ := ∏ j, bernstein n (k j) (x j)

/-- The source multivariate Bernstein approximation in value. -/
def bernsteinCubeValue (d n : ℕ) (f : C(BernsteinCube d, ℝ)) (x : BernsteinCube d) : ℝ :=
  ∑ k : Fin d → Fin (n + 1), bernsteinCubeWeight d n x k * f (bernsteinCubeGrid d n k)

lemma bernsteinCubeWeight_nonneg (d n : ℕ) (x : BernsteinCube d)
    (k : Fin d → Fin (n + 1)) : 0 ≤ bernsteinCubeWeight d n x k :=
  Finset.prod_nonneg (fun _ _ => bernstein_nonneg)

lemma bernsteinCube_probability (d n : ℕ) (x : BernsteinCube d) :
    (∑ k : Fin d → Fin (n + 1), bernsteinCubeWeight d n x k) = 1 := by
  classical
  simpa only [bernsteinCubeWeight, Fintype.piFinset_univ, bernstein.probability,
    Finset.prod_const_one] using
    (Finset.sum_prod_piFinset (Finset.univ : Finset (Fin (n + 1)))
      (fun j : Fin d => fun k : Fin (n + 1) => bernstein n k (x j)))

/-- Actual tensor-grid second moment in each coordinate. This factors by
finite distributivity, including all zero Bernstein weights without division. -/
lemma bernsteinCube_coordinate_variance (d n : ℕ) (hn : n ≠ 0) (x : BernsteinCube d)
    (j : Fin d) :
    (∑ k : Fin d → Fin (n + 1),
      (((x j : ℝ) - (bernstein.z (k j) : ℝ)) ^ 2) * bernsteinCubeWeight d n x k) =
      (x j : ℝ) * (1 - (x j : ℝ)) / n := by
  classical
  let g : Fin d → Fin (n + 1) → ℝ := fun i k =>
    (if i = j then (((x i : ℝ) - (bernstein.z k : ℝ)) ^ 2) else 1) * bernstein n k (x i)
  have hpoint (k : Fin d → Fin (n + 1)) :
      ∏ i, g i (k i) =
        (((x j : ℝ) - (bernstein.z (k j) : ℝ)) ^ 2) * bernsteinCubeWeight d n x k := by
    simp only [g, Finset.prod_mul_distrib, Fintype.prod_ite_eq', bernsteinCubeWeight]
  have hsum (i : Fin d) : (∑ k : Fin (n + 1), g i k) =
      if i = j then (x j : ℝ) * (1 - (x j : ℝ)) / n else 1 := by
    by_cases hi : i = j
    · subst i
      simpa only [g, ite_true] using bernstein.variance hn (x j)
    · simp only [g, hi, ite_false, one_mul, bernstein.probability]
  calc
    _ = ∑ k : Fin d → Fin (n + 1), ∏ i, g i (k i) := by simp only [hpoint]
    _ = ∏ i, ∑ k : Fin (n + 1), g i k := by
      simpa only [Fintype.piFinset_univ] using
        (Finset.sum_prod_piFinset (Finset.univ : Finset (Fin (n + 1))) g)
    _ = _ := by simp only [hsum, Fintype.prod_ite_eq']

/-- The full squared coordinate displacement has exactly the sum of binomial
variances, before the uniform d/(4n) bound is applied. -/
lemma bernsteinCube_total_variance (d n : ℕ) (hn : n ≠ 0) (x : BernsteinCube d) :
    (∑ k : Fin d → Fin (n + 1), bernsteinCubeWeight d n x k *
      ∑ j : Fin d, ((x j : ℝ) - (bernstein.z (k j) : ℝ)) ^ 2) =
      ∑ j : Fin d, (x j : ℝ) * (1 - (x j : ℝ)) / n := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  simpa only [mul_comm] using bernsteinCube_coordinate_variance d n hn x j

lemma bernsteinCube_total_variance_le (d n : ℕ) (hn : n ≠ 0) (x : BernsteinCube d) :
    (∑ k : Fin d → Fin (n + 1), bernsteinCubeWeight d n x k *
      ∑ j : Fin d, ((x j : ℝ) - (bernstein.z (k j) : ℝ)) ^ 2) ≤
        (d : ℝ) / (4 * (n : ℝ)) := by
  rw [bernsteinCube_total_variance d n hn x]
  have hcoord (j : Fin d) : (x j : ℝ) * (1 - (x j : ℝ)) / n ≤
      (1 : ℝ) / (4 * (n : ℝ)) := by
    have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hquad : (x j : ℝ) * (1 - (x j : ℝ)) ≤ 1 / 4 := by
      nlinarith only [sq_nonneg ((x j : ℝ) - 1 / 2)]
    calc
      _ ≤ (1 / 4 : ℝ) / n := div_le_div_of_nonneg_right hquad hnpos.le
      _ = _ := by ring
  calc
    _ ≤ ∑ j : Fin d, (1 : ℝ) / (4 * (n : ℝ)) :=
      Finset.sum_le_sum (fun j _ => hcoord j)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Literal multivariate Bernstein values converge uniformly on the whole
finite unit cube. Dimension zero and every boundary face are included. -/
theorem bernsteinCube_uniform_values (d : ℕ) (f : C(BernsteinCube d, ℝ)) :
    TendstoUniformly (fun n => bernsteinCubeValue d n f) f atTop := by
  classical
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  let C : ℝ := 2 * ‖f‖
  have hC : 0 ≤ C := mul_nonneg (by norm_num) (norm_nonneg f)
  have hbound (x y : BernsteinCube d) : |f y - f x| ≤ C := by
    calc
      |f y - f x| = ‖f y - f x‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖f y‖ + ‖f x‖ := norm_sub_le _ _
      _ ≤ ‖f‖ + ‖f‖ := add_le_add (ContinuousMap.norm_coe_le_norm f y)
        (ContinuousMap.norm_coe_le_norm f x)
      _ = _ := by dsimp [C]; ring
  obtain ⟨δ, hδ, hδf⟩ := (Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous)) (ε / 2) (half_pos hε)
  have hsmall := (tendsto_const_div_atTop_nhds_zero_nat
    (C * (d : ℝ) / (4 * δ ^ 2))).eventually_lt_const (half_pos hε)
  filter_upwards [hsmall, eventually_ne_atTop 0] with n hnsmall hn x
  let Q : (Fin d → Fin (n + 1)) → ℝ := fun k =>
    ∑ j : Fin d, ((x j : ℝ) - (bernstein.z (k j) : ℝ)) ^ 2
  have hQ (k : Fin d → Fin (n + 1)) : 0 ≤ Q k :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hδsq : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have hpoint (k : Fin d → Fin (n + 1)) :
      |f (bernsteinCubeGrid d n k) - f x| ≤ ε / 2 + C / δ ^ 2 * Q k := by
    by_cases hnear : dist x (bernsteinCubeGrid d n k) < δ
    · have h := hδf hnear
      have habs : |f (bernsteinCubeGrid d n k) - f x| < ε / 2 := by
        simpa only [Real.dist_eq, abs_sub_comm] using h
      exact habs.le.trans (le_add_of_nonneg_right
        (mul_nonneg (div_nonneg hC hδsq.le) (hQ k)))
    · have hnot : ¬ ∀ j : Fin d, dist (x j) (bernstein.z (k j)) < δ := by
        simpa only [dist_pi_lt_iff hδ, bernsteinCubeGrid] using hnear
      obtain ⟨j, hj⟩ := not_forall.mp hnot
      have hjδ : δ ≤ |(x j : ℝ) - (bernstein.z (k j) : ℝ)| := by
        simpa only [Subtype.dist_eq, Real.dist_eq] using not_lt.mp hj
      have hδQ : δ ^ 2 ≤ Q k := by
        calc
          δ ^ 2 ≤ ((x j : ℝ) - (bernstein.z (k j) : ℝ)) ^ 2 := by
            simpa only [sq_abs] using pow_le_pow_left₀ hδ.le hjδ 2
          _ ≤ Q k := by
            change ((x j : ℝ) - (bernstein.z (k j) : ℝ)) ^ 2 ≤
              ∑ i : Fin d, ((x i : ℝ) - (bernstein.z (k i) : ℝ)) ^ 2
            exact Finset.single_le_sum
              (fun i _ => sq_nonneg ((x i : ℝ) - (bernstein.z (k i) : ℝ)))
              (Finset.mem_univ j)
      have hCQ : C ≤ C / δ ^ 2 * Q k := by
        calc
          C = C * 1 := (mul_one C).symm
          _ ≤ C * (Q k / δ ^ 2) := mul_le_mul_of_nonneg_left
            ((one_le_div₀ hδsq).mpr hδQ) hC
          _ = _ := by ring
      exact (hbound x _).trans (hCQ.trans (le_add_of_nonneg_left (half_pos hε).le))
  have herr : bernsteinCubeValue d n f x - f x =
      ∑ k : Fin d → Fin (n + 1), bernsteinCubeWeight d n x k *
        (f (bernsteinCubeGrid d n k) - f x) := by
    simp only [bernsteinCubeValue, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, bernsteinCube_probability, one_mul]
  have herror : |bernsteinCubeValue d n f x - f x| ≤
      ε / 2 + C / δ ^ 2 * ((d : ℝ) / (4 * (n : ℝ))) := by
    calc
      _ = |∑ k : Fin d → Fin (n + 1), bernsteinCubeWeight d n x k *
          (f (bernsteinCubeGrid d n k) - f x)| := congrArg abs herr
      _ ≤ ∑ k : Fin d → Fin (n + 1), bernsteinCubeWeight d n x k *
          |f (bernsteinCubeGrid d n k) - f x| := by
        simpa only [abs_mul, abs_of_nonneg (bernsteinCubeWeight_nonneg d n x _)] using
          (Finset.abs_sum_le_sum_abs (s := Finset.univ)
            (f := fun k => bernsteinCubeWeight d n x k * (f (bernsteinCubeGrid d n k) - f x)))
      _ ≤ ∑ k : Fin d → Fin (n + 1), bernsteinCubeWeight d n x k *
          (ε / 2 + C / δ ^ 2 * Q k) :=
        Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hpoint k)
          (bernsteinCubeWeight_nonneg d n x k))
      _ = ε / 2 + C / δ ^ 2 * ∑ k : Fin d → Fin (n + 1),
          bernsteinCubeWeight d n x k * Q k := by
        simp_rw [mul_add]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, bernsteinCube_probability, one_mul]
        congr 1
        calc
          (∑ k : Fin d → Fin (n + 1), bernsteinCubeWeight d n x k * (C / δ ^ 2 * Q k)) =
              ∑ k : Fin d → Fin (n + 1), (C / δ ^ 2) * (bernsteinCubeWeight d n x k * Q k) := by
            apply Finset.sum_congr rfl
            intro k hk
            ring
          _ = _ := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := add_le_add (le_refl (ε / 2)) (by
        simpa only [Q] using mul_le_mul_of_nonneg_left
          (bernsteinCube_total_variance_le d n hn x) (div_nonneg hC hδsq.le))
  have halgebra : C / δ ^ 2 * ((d : ℝ) / (4 * (n : ℝ))) =
      (C * (d : ℝ) / (4 * δ ^ 2)) / (n : ℝ) := by ring
  rw [halgebra] at herror
  have hlt : |bernsteinCubeValue d n f x - f x| < ε :=
    herror.trans_lt (by linarith only [hnsmall])
  simpa only [Real.dist_eq, abs_sub_comm] using hlt

/-- These are actual ordinary polynomials in all d real coordinates. -/
def bernsteinCubePolynomial (d n : ℕ) (f : C(BernsteinCube d, ℝ)) : MvPolynomial (Fin d) ℝ :=
  ∑ k : Fin d → Fin (n + 1), MvPolynomial.C (f (bernsteinCubeGrid d n k)) *
    ∏ j, MvPolynomial.C (n.choose (k j) : ℝ) * (MvPolynomial.X j) ^ (k j : ℕ) *
      (1 - MvPolynomial.X j) ^ (n - (k j : ℕ))

/-- The polynomial evaluation is exactly the tensor-grid formula, without a
change of approximation family or coefficient normalization. -/
theorem bernsteinCubePolynomial_eval (d n : ℕ) (f : C(BernsteinCube d, ℝ))
    (x : BernsteinCube d) :
    MvPolynomial.eval (fun j => (x j : ℝ)) (bernsteinCubePolynomial d n f) =
      bernsteinCubeValue d n f x := by
  simp only [bernsteinCubePolynomial, bernsteinCubeValue, bernsteinCubeWeight,
    map_sum, map_mul, map_prod, map_pow, map_sub, map_one,
    MvPolynomial.eval_C, MvPolynomial.eval_X, bernstein_apply, mul_comm]
end LiebLiniger.FixedPeriod.Quantum
