import LiebLiniger.FixedPeriod.Quantum.BernsteinDerivativeTensorFormula
import LiebLiniger.FixedPeriod.Quantum.BernsteinMixedDefinitions

/-! Exact full-tensor reindexing of the SAME polynomial partial derivative
into the source adjacent-grid quotient average. No mixed-grid limit is assumed.
UNCOMPILED author candidate. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators unitInterval
namespace LiebLiniger.FixedPeriod.Quantum

private theorem bernstein_eval_aeval_affine (d : ℕ) (a b : ℝ) (hab : a ≠ b)
    (u : BernsteinCube d) (j : Fin d) (p : Polynomial ℝ) :
    MvPolynomial.eval (bernsteinAffinePoint d a b u)
        (Polynomial.aeval (bernsteinAffineCoordinateVariable d a b j) p) = p.eval (u j : ℝ) := by
  have hside : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hY : MvPolynomial.eval (bernsteinAffinePoint d a b u)
      (bernsteinAffineCoordinateVariable d a b j) = (u j : ℝ) := by
    simp only [bernsteinAffineCoordinateVariable, bernsteinAffinePoint,
      map_mul, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X]
    field_simp [hside]
    ring
  induction p using Polynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | monomial n r hp =>
      have hstep : (Polynomial.C r * Polynomial.X ^ (n + 1) : Polynomial ℝ) =
          (Polynomial.C r * Polynomial.X ^ n) * Polynomial.X := by
        rw [pow_succ, mul_assoc]
      simpa only [hstep, map_mul, Polynomial.aeval_X, Polynomial.eval_mul,
        Polynomial.eval_X, hY] using congrArg (fun r : ℝ => r * (u j : ℝ)) hp

private theorem eval_bernsteinPolynomial (n k : ℕ) (x : unitInterval) :
    (bernsteinPolynomial ℝ n k).eval (x : ℝ) = bernstein n k x := by
  simp only [bernstein, Polynomial.toContinuousMapOn, Polynomial.toContinuousMap]
  rfl

private theorem bernstein_weighted_derivative_value (n : ℕ) (c : Fin (n + 2) → ℝ) (x : ℝ) :
    (∑ k : Fin (n + 2), c k * (Polynomial.derivative (bernsteinPolynomial ℝ (n + 1) k)).eval x) =
      (n + 1 : ℝ) * ∑ k : Fin (n + 1), (c k.succ - c k.castSucc) *
        (bernsteinPolynomial ℝ n k).eval x := by
  have h := congrArg (fun p : Polynomial ℝ => p.eval x)
    (bernsteinWeightedPolynomial_derivative n c)
  simpa only [bernsteinWeightedPolynomial, Polynomial.derivative_sum,
    Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_finsetSum,
    Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_natCast, Polynomial.eval_one] using h

private theorem bernstein_mixed_coefficient_scalar (side degree upper lower basis spectator : ℝ) :
    side⁻¹ * ((degree * ((upper - lower) * basis)) * spectator) =
      (basis * spectator) * (degree / side * (upper - lower)) := by
  rw [div_eq_mul_inv]
  ring

/-- Exact source derivative formula for the SAME full tensor polynomial.
Original degree n+1 in every coordinate becomes degree n only in j, with actual
adjacent samples k_j/(n+1),(k_j+1)/(n+1), not a replacement coefficient family. -/
theorem bernsteinRealCubePolynomial_pderiv_eq_mixed_difference
    (d : ℕ) (j : Fin d) (n : ℕ) (a b : ℝ) (hab : a ≠ b)
    (f : (Fin d → ℝ) → ℝ) (u : BernsteinCube d) :
    MvPolynomial.eval (bernsteinAffinePoint d a b u)
      (MvPolynomial.pderiv j (bernsteinRealCubePolynomial d a b f (n + 1))) =
        bernsteinMixedDifferenceValue d j n a b f u := by
  classical
  let e := Equiv.piSplitAt j (fun _ : Fin d => Fin (n + 2))
  let c : (BernsteinOtherCoordinates d j → Fin (n + 2)) → Fin (n + 2) → ℝ :=
    fun t m => f (bernsteinAffinePoint d a b (bernsteinCubeGrid d (n + 1) (e.symm (m, t))))
  let w : (BernsteinOtherCoordinates d j → Fin (n + 2)) → ℝ :=
    fun t => ∏ i : BernsteinOtherCoordinates d j, bernstein (n + 1) (t i) (u i.1)
  let H : (Fin d → Fin (n + 2)) → ℝ := fun k =>
    f (bernsteinAffinePoint d a b (bernsteinCubeGrid d (n + 1) k)) *
      (Polynomial.derivative (bernsteinPolynomial ℝ (n + 1) (k j))).eval (u j : ℝ) *
      ∏ i ∈ Finset.univ.erase j, bernstein (n + 1) (k i) (u i)
  have he_j (m : Fin (n + 2)) (t : BernsteinOtherCoordinates d j → Fin (n + 2)) :
      e.symm (m, t) j = m := by simp only [e, Equiv.piSplitAt_symm_apply, dite_true]
  have he_other (m : Fin (n + 2)) (t : BernsteinOtherCoordinates d j → Fin (n + 2))
      (i : BernsteinOtherCoordinates d j) : e.symm (m, t) i.1 = t i := by
    simp only [e, Equiv.piSplitAt_symm_apply, dif_neg i.2]
  have hother (m : Fin (n + 2)) (t : BernsteinOtherCoordinates d j → Fin (n + 2)) :
      (∏ i ∈ Finset.univ.erase j, bernstein (n + 1) (e.symm (m, t) i) (u i)) = w t := by
    rw [Finset.prod_subtype (p := fun i : Fin d => i ≠ j)
      (Finset.univ.erase j) (by intro i; simp)]
    exact Finset.prod_congr rfl (fun i _ => by rw [he_other])
  have hsplit : (∑ k : Fin d → Fin (n + 2), H k) =
      ∑ t : BernsteinOtherCoordinates d j → Fin (n + 2),
        (∑ m : Fin (n + 2), c t m *
          (Polynomial.derivative (bernsteinPolynomial ℝ (n + 1) m)).eval (u j : ℝ)) * w t := by
    calc
      _ = ∑ z : Fin (n + 2) × (BernsteinOtherCoordinates d j → Fin (n + 2)), H (e.symm z) :=
        (Equiv.sum_comp e.symm H).symm
      _ = ∑ t : BernsteinOtherCoordinates d j → Fin (n + 2),
          ∑ m : Fin (n + 2), H (e.symm (m, t)) := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro t ht
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro m hm
        simp only [H, he_j, hother, c]
  have hlow (k : Fin (n + 1)) (t : BernsteinOtherCoordinates d j → Fin (n + 2)) :
      bernsteinCubeGrid d (n + 1) (e.symm (k.castSucc, t)) =
        bernsteinMixedLowerGrid d j n (k, t) := by
    funext i
    by_cases hi : i = j
    · subst i
      simp only [bernsteinCubeGrid, he_j, bernsteinMixedLowerGrid, dite_true]
    · simp only [bernsteinCubeGrid, bernsteinMixedLowerGrid, dif_neg hi]
      rw [he_other _ _ ⟨i, hi⟩]
  have hhigh (k : Fin (n + 1)) (t : BernsteinOtherCoordinates d j → Fin (n + 2)) :
      bernsteinCubeGrid d (n + 1) (e.symm (k.succ, t)) =
        bernsteinMixedUpperGrid d j n (k, t) := by
    funext i
    by_cases hi : i = j
    · subst i
      simp only [bernsteinCubeGrid, he_j, bernsteinMixedUpperGrid, dite_true]
    · simp only [bernsteinCubeGrid, bernsteinMixedUpperGrid, dif_neg hi]
      rw [he_other _ _ ⟨i, hi⟩]
  have hc_high (k : Fin (n + 1)) (t : BernsteinOtherCoordinates d j → Fin (n + 2)) :
      c t k.succ = f (fun i => a + (b - a) * (bernsteinMixedUpperGrid d j n (k, t) i : ℝ)) := by
    dsimp only [c]
    apply congrArg f
    calc
      bernsteinAffinePoint d a b (bernsteinCubeGrid d (n + 1) (e.symm (k.succ, t))) =
          bernsteinAffinePoint d a b (bernsteinMixedUpperGrid d j n (k, t)) :=
        congrArg (bernsteinAffinePoint d a b) (hhigh k t)
      _ = (fun i => a + (b - a) * (bernsteinMixedUpperGrid d j n (k, t) i : ℝ)) := by
        funext i
        rfl
  have hc_low (k : Fin (n + 1)) (t : BernsteinOtherCoordinates d j → Fin (n + 2)) :
      c t k.castSucc = f (fun i => a + (b - a) * (bernsteinMixedLowerGrid d j n (k, t) i : ℝ)) := by
    dsimp only [c]
    apply congrArg f
    calc
      bernsteinAffinePoint d a b (bernsteinCubeGrid d (n + 1) (e.symm (k.castSucc, t))) =
          bernsteinAffinePoint d a b (bernsteinMixedLowerGrid d j n (k, t)) :=
        congrArg (bernsteinAffinePoint d a b) (hlow k t)
      _ = (fun i => a + (b - a) * (bernsteinMixedLowerGrid d j n (k, t) i : ℝ)) := by
        funext i
        rfl
  rw [bernsteinRealCubePolynomial_pderiv]
  simp only [map_mul, map_sum, map_prod, MvPolynomial.eval_C,
    bernsteinAffineCoordinateBasis]
  simp_rw [bernstein_eval_aeval_affine d a b hab u,
    eval_bernsteinPolynomial]
  change (b - a)⁻¹ * (∑ k, H k) = _
  rw [hsplit]
  simp_rw [bernstein_weighted_derivative_value n _ (u j : ℝ), eval_bernsteinPolynomial]
  unfold bernsteinMixedDifferenceValue bernsteinMixedWeight
  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  simpa only [hc_high, hc_low, w, Nat.cast_add, Nat.cast_one] using
    bernstein_mixed_coefficient_scalar (b - a) (n + 1 : ℝ)
      (f (fun i => a + (b - a) * (bernsteinMixedUpperGrid d j n (k, t) i : ℝ)))
      (f (fun i => a + (b - a) * (bernsteinMixedLowerGrid d j n (k, t) i : ℝ)))
      (bernstein n k (u j))
      (∏ i : BernsteinOtherCoordinates d j, bernstein (n + 1) (t i) (u i.1))
end LiebLiniger.FixedPeriod.Quantum
