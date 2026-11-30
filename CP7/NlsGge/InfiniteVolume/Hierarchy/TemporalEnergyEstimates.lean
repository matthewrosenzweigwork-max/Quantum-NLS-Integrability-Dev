import NlsGge.InfiniteVolume.Hierarchy.TemporalEnergy
import NlsGge.InfiniteVolume.Hierarchy.GeneratorsBasic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.Pi

/-!
# Finite coefficient estimates for HI-09

Source: proof:HI-09, finite Cauchy--Schwarz and injectivity of the shifted grade.
These estimates apply to actual zero-extended graded components. They do not
assume or establish the missing temporal finite-shift expansion.
-/
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate ContDiff

namespace NlsGge.InfiniteVolume.Hierarchy.TemporalSupport
open CP7HI09Probe
open NlsGge.Hierarchy.Positive

theorem coefficient_of_outside (n : ℕ) (m : ℤ)
    (hm : ¬ (1 ≤ m ∧ m ≤ (n : ℤ) + 1)) (u : ℝ → ℂ) (x : ℝ) :
    coefficient n m u x = 0 := by
  simp only [coefficient, ite_eq_right hm]

/-- The zero-extended signed-index sum is the genuine positive density. -/
theorem sum_coefficient_sq_int (n : ℕ) (u : ℝ → ℂ) (x : ℝ) :
    (∑ m ∈ Finset.Icc (1 : ℤ) ((n : ℤ) + 1), ‖coefficient n m u x‖ ^ 2) =
      density n u x := by
  classical
  unfold density
  apply Finset.sum_bij (fun m _ => m.toNat)
  · intro m hm
    have hm' := Finset.mem_Icc.mp hm
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro m hm k hk hmk
    have hm' := Finset.mem_Icc.mp hm
    have hk' := Finset.mem_Icc.mp hk
    omega
  · intro m hm
    refine ⟨(m : ℤ), ?_, Int.toNat_natCast m⟩
    exact Finset.mem_Icc.mpr (by exact_mod_cast Finset.mem_Icc.mp hm)
  · intro m hm
    have hm' := Finset.mem_Icc.mp hm
    simp only [coefficient, ite_eq_left hm']

/-- Restriction to any finite set of integer grades can only decrease density. -/
theorem sum_coefficient_sq_le_density (s : Finset ℤ) (n : ℕ)
    (u : ℝ → ℂ) (x : ℝ) :
    (∑ m ∈ s, ‖coefficient n m u x‖ ^ 2) ≤ density n u x := by
  classical
  let r := Finset.Icc (1 : ℤ) ((n : ℤ) + 1)
  have hrestrict : (∑ m ∈ s ∩ r, ‖coefficient n m u x‖ ^ 2) =
      ∑ m ∈ s, ‖coefficient n m u x‖ ^ 2 := by
    apply Finset.sum_subset Finset.inter_subset_left
    intro m _ hm
    have hout : ¬ (1 ≤ m ∧ m ≤ (n : ℤ) + 1) := by
      intro hr
      exact hm (Finset.mem_inter.mpr ⟨‹m ∈ s›, Finset.mem_Icc.mpr hr⟩)
    rw [coefficient_of_outside n m hout, norm_zero, zero_pow (by decide : 2 ≠ 0)]
  rw [← hrestrict, ← sum_coefficient_sq_int]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
    (fun _ _ _ => sq_nonneg _)

/-- Every integer shift is injective, including shifts crossing grade zero. -/
theorem sum_shifted_coefficient_sq_le_density (s : Finset ℤ) (n : ℕ) (a : ℤ)
    (u : ℝ → ℂ) (x : ℝ) :
    (∑ m ∈ s, ‖coefficient n (m + a) u x‖ ^ 2) ≤ density n u x := by
  classical
  have he : (∑ k ∈ s.image (fun m => m + a), ‖coefficient n k u x‖ ^ 2) =
      ∑ m ∈ s, ‖coefficient n (m + a) u x‖ ^ 2 :=
    Finset.sum_image (fun _ _ _ _ h => add_right_cancel h)
  rw [← he]
  exact sum_coefficient_sq_le_density _ n u x

/-- Finite Cauchy--Schwarz for any complex family, with the exact term count. -/
theorem norm_sum_sq_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (v : ι → ℂ) :
    ‖∑ i ∈ s, v i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖v i‖ ^ 2 := by
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s v) 2).trans
    (sq_sum_le_card_mul_sum_sq (s := s) (f := fun i => ‖v i‖))

/-- The source's final finite-expression estimate. The generic coefficient bound
is used only in this algebraic lemma; producing the temporal expansion and its
finite spatial-jet bounds remains an independent mathematical obligation. -/
theorem finite_shift_estimate {ι : Type*} (s : Finset ι)
    (shift : ι → ℤ) (order : ι → ℕ) (a : ι → ℤ → ℂ)
    (n J d : ℕ) (K : ℝ)
    (horder : ∀ i ∈ s, order i ≤ J)
    (ha : ∀ i ∈ s, ∀ m ∈ Finset.Icc (1 : ℤ) ((n : ℤ) + 1),
      ‖a i m‖ ≤ K * ((n : ℝ) + 1) ^ d)
    (u : ℝ → ℂ) (x : ℝ) :
    (∑ m ∈ Finset.Icc (1 : ℤ) ((n : ℤ) + 1),
      ‖∑ i ∈ s, a i m * coefficient (n + order i) (m + shift i) u x‖ ^ 2) ≤
      ((s.card : ℝ) * K) ^ 2 * ((n : ℝ) + 1) ^ (2 * d) *
        ∑ ℓ ∈ Finset.range (J + 1), density (n + ℓ) u x := by
  classical
  let r := Finset.Icc (1 : ℤ) ((n : ℤ) + 1)
  let B := K * ((n : ℝ) + 1) ^ d
  let D := ∑ ℓ ∈ Finset.range (J + 1), density (n + ℓ) u x
  have hpoint (m : ℤ) (hm : m ∈ r) :
      ‖∑ i ∈ s, a i m * coefficient (n + order i) (m + shift i) u x‖ ^ 2 ≤
        (s.card : ℝ) * ∑ i ∈ s,
          B ^ 2 * ‖coefficient (n + order i) (m + shift i) u x‖ ^ 2 := by
    apply (norm_sum_sq_le_card_mul_sum_sq s _).trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply Finset.sum_le_sum
    intro i hi
    rw [norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (ha i hi m hm) 2) (sq_nonneg _)
  have hterm (i : ι) (hi : i ∈ s) :
      (∑ m ∈ r, ‖coefficient (n + order i) (m + shift i) u x‖ ^ 2) ≤ D := by
    apply (sum_shifted_coefficient_sq_le_density r _ _ u x).trans
    exact Finset.single_le_sum (fun ℓ _ => density_nonneg _ _ _)
      (Finset.mem_range.mpr (by have := horder i hi; omega))
  calc
    _ ≤ ∑ m ∈ r, (s.card : ℝ) * ∑ i ∈ s,
        B ^ 2 * ‖coefficient (n + order i) (m + shift i) u x‖ ^ 2 :=
      Finset.sum_le_sum hpoint
    _ = (s.card : ℝ) * B ^ 2 * ∑ i ∈ s,
        ∑ m ∈ r, ‖coefficient (n + order i) (m + shift i) u x‖ ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp only [← Finset.mul_sum]
      ring
    _ ≤ (s.card : ℝ) * B ^ 2 * ∑ _i ∈ s, D :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, B, D, mul_pow]
      rw [Nat.mul_comm 2 d, pow_mul]
      ring

/-- Actual positive-grade temporal identity at the initial density and generator.
The derivative is established from the equation before any `deriv` identity. -/
theorem hasDerivAt_coefficient_zero_one {u : ℝ → ℝ → ℂ}
    (hu : IsSolution 0 u) (t x : ℝ) :
    HasDerivAt (fun s => coefficient 0 1 (u s) x)
      (Complex.I * coefficient 0 1 (u t) x) t := by
  have h : HasDerivAt (fun s => conj (u s x))
      (conj (hiGenerator 0 (u t) x)) t := (hu.2 t x).star
  simpa [hiGenerator_zero, coefficient, gradedComponent_zero_one] using h

/-- Full integer-grade identity at j=n=0, including every positive boundary grade. -/
theorem temporal_identity_zero_zero {u : ℝ → ℝ → ℂ}
    (hu : IsSolution 0 u) (m : ℤ) (t x : ℝ) :
    deriv (fun s => coefficient 0 m (u s) x) t =
      (m : ℂ) * ∑ ℓ ∈ Finset.range (2 * 0 + 1), (-Complex.I) ^ ℓ *
        (matrixCoefficient 0 ℓ (u t) x 1 0 * coefficient (0 + ℓ) (m - 1) (u t) x -
          2 * matrixCoefficient 0 ℓ (u t) x 0 0 * coefficient (0 + ℓ) m (u t) x -
          matrixCoefficient 0 ℓ (u t) x 0 1 * coefficient (0 + ℓ) (m + 1) (u t) x) := by
  have hrhs :
      (m : ℂ) * ∑ ℓ ∈ Finset.range (2 * 0 + 1), (-Complex.I) ^ ℓ *
        (matrixCoefficient 0 ℓ (u t) x 1 0 * coefficient (0 + ℓ) (m - 1) (u t) x -
          2 * matrixCoefficient 0 ℓ (u t) x 0 0 * coefficient (0 + ℓ) m (u t) x -
          matrixCoefficient 0 ℓ (u t) x 0 1 * coefficient (0 + ℓ) (m + 1) (u t) x) =
        (m : ℂ) * Complex.I * coefficient 0 m (u t) x := by
    simp [matrixCoefficient, generatorMatrix, generatorABC_zero]
    ring
  rw [hrhs]
  by_cases hm : m = 1
  · subst m
    simpa only [Int.cast_one, one_mul] using (hasDerivAt_coefficient_zero_one hu t x).deriv
  · have hout : ¬ (1 ≤ m ∧ m ≤ (0 : ℤ) + 1) := by omega
    simp only [coefficient_of_outside 0 m hout, deriv_const, mul_zero]

/-- All nonzero temporal orders in the same initial positive grade, without
growth, energy, or integrability assumptions. -/
theorem iterated_time_coefficient_zero_one {u : ℝ → ℝ → ℂ}
    (hu : IsSolution 0 u) (r : ℕ) (t x : ℝ) :
    iteratedDeriv r (fun s => coefficient 0 1 (u s) x) t =
      Complex.I ^ r * coefficient 0 1 (u t) x := by
  induction r generalizing t with
  | zero => simp only [iteratedDeriv_zero, pow_zero, one_mul]
  | succ r ih =>
    rw [iteratedDeriv_succ]
    have he : iteratedDeriv r (fun s => coefficient 0 1 (u s) x) =
        fun s => Complex.I ^ r * coefficient 0 1 (u s) x := by
      funext s
      exact ih s
    rw [he, ((hasDerivAt_coefficient_zero_one hu t x).const_mul (Complex.I ^ r)).deriv,
      pow_succ, mul_assoc]

/-- Exact squared estimate for every temporal order at n=j=0. -/
theorem norm_iterated_time_coefficient_zero_one_sq {u : ℝ → ℝ → ℂ}
    (hu : IsSolution 0 u) (r : ℕ) (t x : ℝ) :
    ‖iteratedDeriv r (fun s => coefficient 0 1 (u s) x) t‖ ^ 2 =
      density 0 (u t) x := by
  rw [iterated_time_coefficient_zero_one hu, norm_mul, norm_pow, Complex.norm_I,
    one_pow, one_mul]
  simp [coefficient, gradedComponent_zero_one, density_zero]

/-- Coordinate differentiation agrees with the derivative of the actual update
curve once differentiability has been established. -/
theorem timeDerivative_eq_deriv_update {S : Finset ℕ} {f : (S → ℝ) → ℂ}
    (hf : Differentiable ℝ f) (j : S) (t : S → ℝ) :
    timeDerivative j f t = deriv (fun s => f (Function.update t j s)) (t j) := by
  have ht : t = Function.update t j (t j) := by simp
  exact ((hf t).hasFDerivAt.comp_hasDerivAt_of_eq
    (t j) (hasDerivAt_update t j (t j)) ht).deriv.symm

/-- A single-coordinate multi-index gives precisely the corresponding iterate,
independently of the sorted position of the chosen coordinate. -/
theorem mixedTimeDerivative_single {S : Finset ℕ} (j : S) (r : ℕ)
    (f : (S → ℝ) → ℂ) :
    mixedTimeDerivative (Pi.single j r) f = ((timeDerivative j)^[r]) f := by
  classical
  have hfold (l : List S) (hl : l.Nodup) :
      l.foldr (fun i h => ((timeDerivative i)^[(Pi.single j r : S → ℕ) i]) h) f =
        if j ∈ l then ((timeDerivative j)^[r]) f else f := by
    induction l with
    | nil => simp
    | cons a l ih =>
      have hnd := List.nodup_cons.mp hl
      rw [List.foldr_cons, ih hnd.2]
      by_cases ha : a = j
      · subst a
        simp [hnd.1]
      · simp [ha, Ne.symm ha]
  unfold mixedTimeDerivative
  rw [hfold _ (Finset.sort_nodup _ _)]
  simp

/-- All orders in the zero-generator coordinate of a genuine joint solution,
at the initial positive grade. Other generator coordinates remain arbitrary. -/
theorem mixed_time_coefficient_zero_one {S : Finset ℕ}
    {u : (S → ℝ) → ℝ → ℂ} (hu : IsJointSolution S u)
    (j : S) (hj : (j : ℕ) = 0) (r : ℕ) (x : ℝ) :
    mixedTimeDerivative (Pi.single j r) (fun s => coefficient 0 1 (u s) x) =
      fun t => Complex.I ^ r * coefficient 0 1 (u t) x := by
  have hf : Differentiable ℝ (fun s => coefficient 0 1 (u s) x) := by
    have hh : ContDiff ℝ ∞ (fun s => conj (u s x)) :=
      ((starL ℝ : ℂ ≃L⋆[ℝ] ℂ).toContinuousLinearMap.contDiff).comp
        (hu.1.comp (contDiff_id.prodMk contDiff_const))
    simpa [coefficient, gradedComponent_zero_one] using hh.differentiable (by simp)
  have heigen (t : S → ℝ) :
      timeDerivative j (fun s => coefficient 0 1 (u s) x) t =
        Complex.I * coefficient 0 1 (u t) x := by
    rw [timeDerivative_eq_deriv_update hf]
    have h : HasDerivAt (fun s => conj (u (Function.update t j s) x))
        (conj (hiGenerator (j : ℕ) (u t) x)) (t j) := (hu.2 j t x).star
    simpa [hj, hiGenerator_zero, coefficient, gradedComponent_zero_one] using h.deriv
  rw [mixedTimeDerivative_single]
  induction r with
  | zero => simp only [Function.iterate_zero, id_eq, pow_zero, one_mul]
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih]
    funext t
    change fderiv ℝ (fun s => Complex.I ^ r * coefficient 0 1 (u s) x) t
      (Pi.single j 1) = _
    rw [fderiv_const_mul (hf t), smul_apply, smul_eq_mul]
    change Complex.I ^ r * timeDerivative j (fun s => coefficient 0 1 (u s) x) t = _
    rw [heigen, pow_succ, mul_assoc]

/-- A genuine nonzero mixed-order base case of HI-09, for arbitrary order r
in the zero-generator coordinate and with no energy or growth hypotheses. -/
theorem norm_mixed_time_coefficient_zero_one_sq {S : Finset ℕ}
    {u : (S → ℝ) → ℝ → ℂ} (hu : IsJointSolution S u)
    (j : S) (hj : (j : ℕ) = 0) (r : ℕ) (t : S → ℝ) (x : ℝ) :
    ‖mixedTimeDerivative (Pi.single j r) (fun s => coefficient 0 1 (u s) x) t‖ ^ 2 =
      density 0 (u t) x := by
  rw [mixed_time_coefficient_zero_one hu j hj, norm_mul, norm_pow, Complex.norm_I,
    one_pow, one_mul]
  simp [coefficient, gradedComponent_zero_one, density_zero]

end NlsGge.InfiniteVolume.Hierarchy.TemporalSupport
