import LiebLiniger.FixedPeriod.Quantum.BernsteinMixedDefinitions

/-! Actual mixed-degree tensor Bernstein probability, variance and uniform
value convergence. The selected coordinate has degree n, all others n+1.
The SAME frozen mixed-index/grid/weight definitions are consumed directly.
No gradient convergence, mixed-grid approximation or variance hypothesis is
supplied. Source Q4-011 uses the Q4-010 probability/uniform-continuity argument. -/
set_option autoImplicit false
noncomputable section
open Filter
open scoped BigOperators Topology unitInterval
namespace LiebLiniger.FixedPeriod.Quantum

lemma bernsteinMixedWeight_nonneg (d : ℕ) (j0 : Fin d) (n : ℕ)
    (x : BernsteinCube d) (k : BernsteinMixedIndex d j0 n) :
    0 ≤ bernsteinMixedWeight d j0 n x k :=
  mul_nonneg bernstein_nonneg (Finset.prod_nonneg (fun _ _ => bernstein_nonneg))

private lemma bernsteinMixed_rest_probability (d : ℕ) (j0 : Fin d) (n : ℕ)
    (x : BernsteinCube d) :
    (∑ k : BernsteinOtherCoordinates d j0 → Fin (n+2),
      ∏ i : BernsteinOtherCoordinates d j0, bernstein (n+1) (k i) (x i.val)) = 1 := by
  classical
  simpa only [Fintype.piFinset_univ, bernstein.probability, Finset.prod_const_one] using
    (Finset.sum_prod_piFinset (Finset.univ : Finset (Fin (n+2)))
      (fun i : BernsteinOtherCoordinates d j0 => fun k : Fin (n+2) =>
        bernstein (n+1) k (x i.val)))

/-- The actual finite mixed-degree product is a probability at every point,
including faces, n=0 and empty untouched-coordinate products. -/
lemma bernsteinMixed_probability (d : ℕ) (j0 : Fin d) (n : ℕ)
    (x : BernsteinCube d) :
    (∑ k : BernsteinMixedIndex d j0 n, bernsteinMixedWeight d j0 n x k) = 1 := by
  classical
  simp only [BernsteinMixedIndex, Fintype.sum_prod_type, bernsteinMixedWeight]
  simp_rw [← Finset.mul_sum, bernsteinMixed_rest_probability, mul_one]
  exact bernstein.probability n (x j0)

private lemma bernsteinMixed_rest_variance (d : ℕ) (j0 : Fin d) (n : ℕ)
    (x : BernsteinCube d) (j : BernsteinOtherCoordinates d j0) :
    (∑ k : BernsteinOtherCoordinates d j0 → Fin (n+2),
      (((x j.val : ℝ) - (bernstein.z (k j) : ℝ))^2) *
        ∏ i : BernsteinOtherCoordinates d j0, bernstein (n+1) (k i) (x i.val)) =
      (x j.val : ℝ) * (1-(x j.val : ℝ)) / (n+1 : ℕ) := by
  classical
  let g : BernsteinOtherCoordinates d j0 → Fin (n+2) → ℝ := fun i k =>
    (if i = j then (((x i.val : ℝ) - (bernstein.z k : ℝ))^2) else 1) *
      bernstein (n+1) k (x i.val)
  have hpoint (k : BernsteinOtherCoordinates d j0 → Fin (n+2)) :
      (∏ i : BernsteinOtherCoordinates d j0, g i (k i)) =
        (((x j.val : ℝ) - (bernstein.z (k j) : ℝ))^2) *
          ∏ i : BernsteinOtherCoordinates d j0, bernstein (n+1) (k i) (x i.val) := by
    simp only [g, Finset.prod_mul_distrib, Fintype.prod_ite_eq']
  have hsum (i : BernsteinOtherCoordinates d j0) :
      (∑ k : Fin (n+2), g i k) =
        if i = j then (x j.val : ℝ) * (1-(x j.val : ℝ)) / (n+1 : ℕ) else 1 := by
    by_cases hi : i = j
    · subst i
      simpa only [g, ite_true] using bernstein.variance (Nat.succ_ne_zero n) (x j.val)
    · simp only [g, hi, ite_false, one_mul, bernstein.probability]
  calc
    _ = ∑ k : BernsteinOtherCoordinates d j0 → Fin (n+2),
        ∏ i : BernsteinOtherCoordinates d j0, g i (k i) := by simp only [hpoint]
    _ = ∏ i : BernsteinOtherCoordinates d j0, ∑ k : Fin (n+2), g i k := by
      simpa only [Fintype.piFinset_univ] using
        (Finset.sum_prod_piFinset (Finset.univ : Finset (Fin (n+2))) g)
    _ = _ := by simp only [hsum, Fintype.prod_ite_eq']

/-- Each genuine mixed-grid second moment is its own binomial variance.
No division by a Bernstein weight or omission of zero-probability indices. -/
lemma bernsteinMixed_coordinate_variance (d : ℕ) (j0 : Fin d) (n : ℕ) (hn : n ≠ 0)
    (x : BernsteinCube d) (j : Fin d) :
    (∑ k : BernsteinMixedIndex d j0 n,
      (((x j : ℝ) - (bernsteinMixedGrid d j0 n k j : ℝ))^2) *
        bernsteinMixedWeight d j0 n x k) =
      if j = j0 then (x j : ℝ) * (1-(x j : ℝ)) / n
      else (x j : ℝ) * (1-(x j : ℝ)) / (n+1 : ℕ) := by
  classical
  by_cases hj : j = j0
  · subst j
    rw [if_pos rfl]
    calc
      _ = ∑ a : Fin (n+1),
          (((x j0 : ℝ) - (bernstein.z a : ℝ))^2) * bernstein n a (x j0) *
            ∑ k : BernsteinOtherCoordinates d j0 → Fin (n+2),
              ∏ i : BernsteinOtherCoordinates d j0, bernstein (n+1) (k i) (x i.val) := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro a ha
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        simp only [bernsteinMixedGrid, dite_true, bernsteinMixedWeight]
        ring
      _ = ∑ a : Fin (n+1),
          (((x j0 : ℝ) - (bernstein.z a : ℝ))^2) * bernstein n a (x j0) := by
        simp only [bernsteinMixed_rest_probability, mul_one]
      _ = _ := bernstein.variance hn (x j0)
  · rw [if_neg hj]
    let j1 : BernsteinOtherCoordinates d j0 := ⟨j, hj⟩
    calc
      _ = (∑ a : Fin (n+1), bernstein n a (x j0)) *
          (∑ k : BernsteinOtherCoordinates d j0 → Fin (n+2),
            (((x j : ℝ) - (bernstein.z (k j1) : ℝ))^2) *
              ∏ i : BernsteinOtherCoordinates d j0, bernstein (n+1) (k i) (x i.val)) := by
        rw [Fintype.sum_prod_type, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro a ha
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        simp only [bernsteinMixedGrid, dite_eq_right hj, bernsteinMixedWeight, j1]
        ring
      _ = _ := by
        rw [bernstein.probability, one_mul]
        exact bernsteinMixed_rest_variance d j0 n x j1

lemma bernsteinMixed_total_variance (d : ℕ) (j0 : Fin d) (n : ℕ) (hn : n ≠ 0)
    (x : BernsteinCube d) :
    (∑ k : BernsteinMixedIndex d j0 n, bernsteinMixedWeight d j0 n x k *
      ∑ j : Fin d, ((x j : ℝ) - (bernsteinMixedGrid d j0 n k j : ℝ))^2) =
      ∑ j : Fin d, if j = j0 then (x j : ℝ)*(1-(x j : ℝ))/n
        else (x j : ℝ)*(1-(x j : ℝ))/(n+1 : ℕ) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  simpa only [mul_comm] using bernsteinMixed_coordinate_variance d j0 n hn x j

/-- The same d/(4n) concentration bound suffices for the actual mixed tensor;
the untouched degrees n+1 only decrease their variances. -/
lemma bernsteinMixed_total_variance_le (d : ℕ) (j0 : Fin d) (n : ℕ) (hn : n ≠ 0)
    (x : BernsteinCube d) :
    (∑ k : BernsteinMixedIndex d j0 n, bernsteinMixedWeight d j0 n x k *
      ∑ j : Fin d, ((x j : ℝ) - (bernsteinMixedGrid d j0 n k j : ℝ))^2) ≤
      (d : ℝ)/(4*(n : ℝ)) := by
  rw [bernsteinMixed_total_variance d j0 n hn x]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hcoord (j : Fin d) :
      (if j = j0 then (x j : ℝ)*(1-(x j : ℝ))/n
        else (x j : ℝ)*(1-(x j : ℝ))/(n+1 : ℕ)) ≤ 1/(4*(n : ℝ)) := by
    have hquad : (x j : ℝ)*(1-(x j : ℝ)) ≤ 1/4 := by
      nlinarith only [sq_nonneg ((x j : ℝ)-1/2)]
    have hnum : 0 ≤ (x j : ℝ)*(1-(x j : ℝ)) :=
      mul_nonneg (x j).property.1 (sub_nonneg.mpr (x j).property.2)
    have hnle : (n : ℝ) ≤ ((n+1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
    have hbase : (x j : ℝ)*(1-(x j : ℝ))/(n : ℝ) ≤ 1/(4*(n : ℝ)) := by
      calc
        _ ≤ (1/4 : ℝ)/(n : ℝ) := div_le_div_of_nonneg_right hquad hnpos.le
        _ = _ := by ring
    by_cases hj : j = j0
    · simpa only [if_pos hj] using hbase
    · simp only [if_neg hj]
      exact (div_le_div_of_nonneg_left hnum hnpos hnle).trans hbase
  calc
    _ ≤ ∑ j : Fin d, (1 : ℝ)/(4*(n : ℝ)) := Finset.sum_le_sum (fun j _ => hcoord j)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

/-- Actual mixed-degree tensor Bernstein values converge uniformly on the whole
finite unit cube. Every boundary face is included; a selected coordinate makes d=0 vacuous. -/
theorem bernsteinMixed_uniform_values (d : ℕ) (j0 : Fin d) (f : C(BernsteinCube d, ℝ)) :
    TendstoUniformly (fun n => bernsteinMixedValue d j0 n f) f atTop := by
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
  let Q : (BernsteinMixedIndex d j0 n) → ℝ := fun k =>
    ∑ j : Fin d, ((x j : ℝ) - (bernsteinMixedGrid d j0 n k j : ℝ)) ^ 2
  have hQ (k : BernsteinMixedIndex d j0 n) : 0 ≤ Q k :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hδsq : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have hpoint (k : BernsteinMixedIndex d j0 n) :
      |f (bernsteinMixedGrid d j0 n k) - f x| ≤ ε / 2 + C / δ ^ 2 * Q k := by
    by_cases hnear : dist x (bernsteinMixedGrid d j0 n k) < δ
    · have h := hδf hnear
      have habs : |f (bernsteinMixedGrid d j0 n k) - f x| < ε / 2 := by
        simpa only [Real.dist_eq, abs_sub_comm] using h
      exact habs.le.trans (le_add_of_nonneg_right
        (mul_nonneg (div_nonneg hC hδsq.le) (hQ k)))
    · have hnot : ¬ ∀ j : Fin d, dist (x j) (bernsteinMixedGrid d j0 n k j) < δ := by
        simpa only [dist_pi_lt_iff hδ] using hnear
      obtain ⟨j, hj⟩ := not_forall.mp hnot
      have hjδ : δ ≤ |(x j : ℝ) - (bernsteinMixedGrid d j0 n k j : ℝ)| := by
        simpa only [Subtype.dist_eq, Real.dist_eq] using not_lt.mp hj
      have hδQ : δ ^ 2 ≤ Q k := by
        calc
          δ ^ 2 ≤ ((x j : ℝ) - (bernsteinMixedGrid d j0 n k j : ℝ)) ^ 2 := by
            simpa only [sq_abs] using pow_le_pow_left₀ hδ.le hjδ 2
          _ ≤ Q k := by
            change ((x j : ℝ) - (bernsteinMixedGrid d j0 n k j : ℝ)) ^ 2 ≤
              ∑ i : Fin d, ((x i : ℝ) - (bernsteinMixedGrid d j0 n k i : ℝ)) ^ 2
            exact Finset.single_le_sum
              (fun i _ => sq_nonneg ((x i : ℝ) - (bernsteinMixedGrid d j0 n k i : ℝ)))
              (Finset.mem_univ j)
      have hCQ : C ≤ C / δ ^ 2 * Q k := by
        calc
          C = C * 1 := (mul_one C).symm
          _ ≤ C * (Q k / δ ^ 2) := mul_le_mul_of_nonneg_left
            ((one_le_div₀ hδsq).mpr hδQ) hC
          _ = _ := by ring
      exact (hbound x _).trans (hCQ.trans (le_add_of_nonneg_left (half_pos hε).le))
  have herr : bernsteinMixedValue d j0 n f x - f x =
      ∑ k : BernsteinMixedIndex d j0 n, bernsteinMixedWeight d j0 n x k *
        (f (bernsteinMixedGrid d j0 n k) - f x) := by
    simp only [bernsteinMixedValue, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, bernsteinMixed_probability d j0 n x, one_mul]
  have herror : |bernsteinMixedValue d j0 n f x - f x| ≤
      ε / 2 + C / δ ^ 2 * ((d : ℝ) / (4 * (n : ℝ))) := by
    calc
      _ = |∑ k : BernsteinMixedIndex d j0 n, bernsteinMixedWeight d j0 n x k *
          (f (bernsteinMixedGrid d j0 n k) - f x)| := congrArg abs herr
      _ ≤ ∑ k : BernsteinMixedIndex d j0 n, bernsteinMixedWeight d j0 n x k *
          |f (bernsteinMixedGrid d j0 n k) - f x| := by
        simpa only [abs_mul, abs_of_nonneg (bernsteinMixedWeight_nonneg d j0 n x _)] using
          (Finset.abs_sum_le_sum_abs (s := Finset.univ)
            (f := fun k => bernsteinMixedWeight d j0 n x k * (f (bernsteinMixedGrid d j0 n k) - f x)))
      _ ≤ ∑ k : BernsteinMixedIndex d j0 n, bernsteinMixedWeight d j0 n x k *
          (ε / 2 + C / δ ^ 2 * Q k) :=
        Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hpoint k)
          (bernsteinMixedWeight_nonneg d j0 n x k))
      _ = ε / 2 + C / δ ^ 2 * ∑ k : BernsteinMixedIndex d j0 n,
          bernsteinMixedWeight d j0 n x k * Q k := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
          bernsteinMixed_probability d j0 n x, one_mul]
        congr 1
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        ring
      _ ≤ _ := by
        have hvariance : (∑ k : BernsteinMixedIndex d j0 n,
            bernsteinMixedWeight d j0 n x k * Q k) ≤ (d : ℝ)/(4*(n : ℝ)) := by
          simpa only [Q] using bernsteinMixed_total_variance_le d j0 n hn x
        exact add_le_add (le_refl (ε / 2))
          (mul_le_mul_of_nonneg_left hvariance (div_nonneg hC hδsq.le))
  have halgebra : C / δ ^ 2 * ((d : ℝ) / (4 * (n : ℝ))) =
      (C * (d : ℝ) / (4 * δ ^ 2)) / (n : ℝ) := by ring
  rw [halgebra] at herror
  have hlt : |bernsteinMixedValue d j0 n f x - f x| < ε :=
    herror.trans_lt (by linarith only [hnsmall])
  simpa only [Real.dist_eq, abs_sub_comm] using hlt

end LiebLiniger.FixedPeriod.Quantum
