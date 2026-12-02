import LiebLiniger.FixedPeriod.Quantum.BernsteinMixedConvergence

/-! Actual adjacent degree-(n+1) lower grid versus the degree-n selected mixed
grid. The two weighted averages use the SAME nonnegative tensor probabilities.
Uniform continuity is earned on the compact cube, not supplied as a gradient
convergence premise. UNCOMPILED author candidate; root owns compiler gates. -/
set_option autoImplicit false
noncomputable section
open Filter
open scoped BigOperators Topology unitInterval
namespace LiebLiniger.FixedPeriod.Quantum

/-- The actual lower adjacent coordinate k/(n+1) differs from k/n by at most
1/(n+1). At n=0 both selected grid points are the actual zero grid point. -/
private theorem bernstein_grid_castSucc_dist_le (n : ℕ) (k : Fin (n + 1)) :
    dist (bernstein.z k.castSucc) (bernstein.z k) ≤ (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
  by_cases hn : n = 0
  · subst n
    have hk : k = 0 := by
      apply Fin.ext
      have hklt := k.isLt
      omega
    subst k
    simp [bernstein.z]
  · have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hnext : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hk0 : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg _
    have hkn : (k.val : ℝ) ≤ (n : ℝ) := by exact_mod_cast k.is_le
    have hratio0 : 0 ≤ (k.val : ℝ) / (n : ℝ) := div_nonneg hk0 hnpos.le
    have hratio1 : (k.val : ℝ) / (n : ℝ) ≤ 1 := (div_le_one₀ hnpos).mpr hkn
    have hid : (k.val : ℝ) / (n : ℝ) - (k.val : ℝ) / ((n : ℝ) + 1) =
        ((k.val : ℝ) / (n : ℝ)) / ((n : ℝ) + 1) := by
      field_simp [hnpos.ne', hnext.ne']
      ring
    have hreal : |(k.val : ℝ) / ((n : ℝ) + 1) - (k.val : ℝ) / (n : ℝ)| ≤
        1 / ((n : ℝ) + 1) := by
      rw [abs_sub_comm, hid, abs_of_nonneg (div_nonneg hratio0 hnext.le)]
      exact div_le_div_of_nonneg_right hratio1 hnext.le
    simpa only [Subtype.dist_eq, Real.dist_eq, bernstein.z, Fin.val_castSucc,
      Nat.cast_add, Nat.cast_one] using hreal

/-- Only the selected coordinate moves; all spectator coordinates agree.
This is the actual sup-metric bound for the source finite cube. -/
theorem bernsteinMixedLowerGrid_dist_le (d : ℕ) (j : Fin d) (n : ℕ)
    (k : BernsteinMixedIndex d j n) :
    dist (bernsteinMixedLowerGrid d j n k) (bernsteinMixedGrid d j n k) ≤
      (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
  apply (dist_pi_le_iff (by positivity : (0 : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ))).mpr
  intro i
  by_cases hi : i = j
  · subst i
    simpa only [bernsteinMixedLowerGrid, bernsteinMixedGrid, dite_eq_left rfl, dite_true] using
      bernstein_grid_castSucc_dist_le n k.1
  · simp only [bernsteinMixedLowerGrid, bernsteinMixedGrid, dite_eq_right hi, dist_self]
    positivity

/-- The actual weighted lower-grid average and standard mixed-grid average
become uniformly indistinguishable. This applies to the actual continuous
partial derivative produced from the source C1 neighborhood; no derivative
convergence, polynomial approximation, or positive-weight assumption is added. -/
theorem bernsteinMixedLower_sub_standard_uniform (d : ℕ) (j : Fin d)
    (g : C(BernsteinCube d, ℝ)) :
    TendstoUniformly
      (fun n x => bernsteinMixedLowerValue d j n g x - bernsteinMixedValue d j n g x)
      (fun _ => 0) atTop := by
  classical
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδg⟩ := (Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous g.continuous)) (ε / 2) (half_pos hε)
  have hmesh := ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp
    (tendsto_add_atTop_nat 1)).eventually_lt_const hδ
  filter_upwards [hmesh] with n hn x
  have hpoint (k : BernsteinMixedIndex d j n) :
      |g (bernsteinMixedLowerGrid d j n k) - g (bernsteinMixedGrid d j n k)| ≤ ε / 2 := by
    have hd : dist (bernsteinMixedLowerGrid d j n k) (bernsteinMixedGrid d j n k) < δ :=
      (bernsteinMixedLowerGrid_dist_le d j n k).trans_lt hn
    simpa only [Real.dist_eq] using (hδg hd).le
  have hdiff : bernsteinMixedLowerValue d j n g x - bernsteinMixedValue d j n g x =
      ∑ k : BernsteinMixedIndex d j n, bernsteinMixedWeight d j n x k *
        (g (bernsteinMixedLowerGrid d j n k) - g (bernsteinMixedGrid d j n k)) := by
    simp only [bernsteinMixedLowerValue, bernsteinMixedValue, mul_sub,
      Finset.sum_sub_distrib]
  have herr : |bernsteinMixedLowerValue d j n g x - bernsteinMixedValue d j n g x| ≤ ε / 2 := by
    calc
      _ = |∑ k : BernsteinMixedIndex d j n, bernsteinMixedWeight d j n x k *
          (g (bernsteinMixedLowerGrid d j n k) - g (bernsteinMixedGrid d j n k))| :=
        congrArg abs hdiff
      _ ≤ ∑ k : BernsteinMixedIndex d j n, bernsteinMixedWeight d j n x k *
          |g (bernsteinMixedLowerGrid d j n k) - g (bernsteinMixedGrid d j n k)| := by
        simpa only [abs_mul, abs_of_nonneg (bernsteinMixedWeight_nonneg d j n x _)] using
          (Finset.abs_sum_le_sum_abs (s := Finset.univ)
            (f := fun k => bernsteinMixedWeight d j n x k *
              (g (bernsteinMixedLowerGrid d j n k) - g (bernsteinMixedGrid d j n k))))
      _ ≤ ∑ k : BernsteinMixedIndex d j n, bernsteinMixedWeight d j n x k * (ε / 2) :=
        Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hpoint k)
          (bernsteinMixedWeight_nonneg d j n x k))
      _ = ε / 2 := by rw [← Finset.sum_mul, bernsteinMixed_probability, one_mul]
  have hlt : |bernsteinMixedLowerValue d j n g x - bernsteinMixedValue d j n g x| < ε :=
    herr.trans_lt (half_lt_self hε)
  simpa only [Real.dist_eq, sub_zero, zero_sub, abs_neg] using hlt

end LiebLiniger.FixedPeriod.Quantum
