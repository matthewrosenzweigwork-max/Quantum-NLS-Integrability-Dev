import LiebLiniger.FixedPeriod.Quantum.WickDerivatives
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Module.Multilinear.Curry
import Mathlib.Tactic

/-! Actual real 2r-linear representation of the physical kernel polynomial.
The two copies of Fin r are the conjugate and linear tensor slots. -/
noncomputable section
open MeasureTheory
open scoped BigOperators InnerProductSpace ComplexConjugate ContDiff
namespace LiebLiniger.FixedPeriod.Quantum
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]

private theorem sum_update_inl {E : Type*} (r : ℕ)
    (v : (Fin r ⊕ Fin r) → E) (i : Fin r) (w : E) :
    (Function.update v (Sum.inl i) w) ∘ Sum.inl =
      Function.update (v ∘ Sum.inl) i w := by
  funext j
  by_cases h : j = i <;> simp [h]
private theorem sum_update_inr {E : Type*} (r : ℕ)
    (v : (Fin r ⊕ Fin r) → E) (i : Fin r) (w : E) :
    (Function.update v (Sum.inr i) w) ∘ Sum.inr =
      Function.update (v ∘ Sum.inr) i w := by
  funext j
  by_cases h : j = i <;> simp [h]
private theorem sum_update_inl_right {E : Type*} (r : ℕ)
    (v : (Fin r ⊕ Fin r) → E) (i : Fin r) (w : E) :
    (Function.update v (Sum.inl i) w) ∘ Sum.inr = v ∘ Sum.inr := by
  funext j
  simp
private theorem sum_update_inr_left {E : Type*} (r : ℕ)
    (v : (Fin r ⊕ Fin r) → E) (i : Fin r) (w : E) :
    (Function.update v (Sum.inr i) w) ∘ Sum.inl = v ∘ Sum.inl := by
  funext j
  simp

/-- Literal source form, multilinear over the reals in every tensor slot. -/
def kernelPolynomialRealMultilinear {r : ℕ}
    (A : SymmetricSector μ r →L[ℂ] SymmetricSector μ r) :
    MultilinearMap ℝ (fun _ : Fin r ⊕ Fin r => Lp ℂ 2 μ) ℂ := by
  let S := (symmetricTensorContinuousMultilinear μ r).restrictScalars ℝ
  refine MultilinearMap.mk'
    (fun v => inner ℂ (S (v ∘ Sum.inl)) (A (S (v ∘ Sum.inr)))) ?_ ?_
  · intro v i w z
    cases i with
    | inl i => simp only [sum_update_inl, sum_update_inl_right, S.map_update_add,
        inner_add_left]
    | inr i => simp only [sum_update_inr, sum_update_inr_left, S.map_update_add,
        map_add, inner_add_right]
  · intro v i c w
    cases i with
    | inl i =>
      simp only [sum_update_inl, sum_update_inl_right, S.map_update_smul]
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ) c
        (S (Function.update (v ∘ Sum.inl) i w))]
      exact inner_smul_real_left (S (Function.update (v ∘ Sum.inl) i w))
        (A (S (v ∘ Sum.inr))) c
    | inr i =>
      simp only [sum_update_inr, sum_update_inr_left, S.map_update_smul]
      rw [A.map_smul_of_tower]
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ) c
        (A (S (Function.update (v ∘ Sum.inr) i w)))]
      exact inner_smul_real_right (S (v ∘ Sum.inl))
        (A (S (Function.update (v ∘ Sum.inr) i w))) c

/-- The actual symmetric tensor map is contractive on independently chosen factors. -/
theorem norm_symmetricTensorContinuousMultilinear_apply_le (r : ℕ)
    (v : Fin r → Lp ℂ 2 μ) :
    ‖symmetricTensorContinuousMultilinear μ r v‖ ≤ ∏ i, ‖v i‖ := by
  exact (norm_symmetricSectorProjection_apply_le μ r (mixedTensorL2 μ v)).trans_eq
    (norm_mixedTensorL2 μ v)

/-- The real source form has norm at most the genuine kernel operator norm. -/
theorem kernelPolynomialRealMultilinear_bound {r : ℕ}
    (A : SymmetricSector μ r →L[ℂ] SymmetricSector μ r)
    (v : (Fin r ⊕ Fin r) → Lp ℂ 2 μ) :
    ‖kernelPolynomialRealMultilinear μ A v‖ ≤ ‖A‖ * ∏ i, ‖v i‖ := by
  change ‖inner ℂ (symmetricTensorContinuousMultilinear μ r (v ∘ Sum.inl))
    (A (symmetricTensorContinuousMultilinear μ r (v ∘ Sum.inr)))‖ ≤ _
  calc
    _ ≤ ‖symmetricTensorContinuousMultilinear μ r (v ∘ Sum.inl)‖ *
        ‖A (symmetricTensorContinuousMultilinear μ r (v ∘ Sum.inr))‖ := norm_inner_le_norm _ _
    _ ≤ (∏ i, ‖v (Sum.inl i)‖) * (‖A‖ * ∏ i, ‖v (Sum.inr i)‖) := by
      gcongr
      · exact norm_symmetricTensorContinuousMultilinear_apply_le μ r _
      · exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left
          (norm_symmetricTensorContinuousMultilinear_apply_le μ r _) A.opNorm_nonneg)
    _ = _ := by rw [Fintype.prod_sum_type]; ring

/-- Bounded real multilinear form representing the physical polynomial. -/
def kernelPolynomialRealContinuousMultilinear {r : ℕ}
    (A : SymmetricSector μ r →L[ℂ] SymmetricSector μ r) :
    ContinuousMultilinearMap ℝ (fun _ : Fin r ⊕ Fin r => Lp ℂ 2 μ) ℂ :=
  (kernelPolynomialRealMultilinear μ A).mkContinuous ‖A‖
    (kernelPolynomialRealMultilinear_bound μ A)

theorem norm_kernelPolynomialRealContinuousMultilinear_le {r : ℕ}
    (A : SymmetricSector μ r →L[ℂ] SymmetricSector μ r) :
    ‖kernelPolynomialRealContinuousMultilinear μ A‖ ≤ ‖A‖ :=
  MultilinearMap.mkContinuous_norm_le _ A.opNorm_nonneg _

@[simp] theorem kernelPolynomialRealContinuousMultilinear_diagonal {r : ℕ}
    (A : SymmetricSector μ r →L[ℂ] SymmetricSector μ r) (u : Lp ℂ 2 μ) :
    kernelPolynomialRealContinuousMultilinear μ A (fun _ => u) =
      wickKernelPolynomial μ A u := by
  change inner ℂ (symmetricTensorContinuousMultilinear μ r (fun _ => u))
    (A (symmetricTensorContinuousMultilinear μ r (fun _ => u))) = _
  simp only [symmetricTensorContinuousMultilinear_diagonal]
  rfl


section DiagonalBounds
variable {ι E F : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Diagonal insertion is contractive, including an empty family of slots. -/
def realMultilinearDiagonal : E →L[ℝ] (ι → E) :=
  ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.id ℝ E)

private theorem norm_realMultilinearDiagonal_apply_le (x : E) :
    ‖realMultilinearDiagonal (ι := ι) x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr (fun _ => le_rfl)

private theorem norm_realMultilinearDiagonal_le_one :
    ‖realMultilinearDiagonal (ι := ι) (E := E)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  simpa only [one_mul] using norm_realMultilinearDiagonal_apply_le (ι := ι) x

/-- Source ordered-slot derivative count for an actual multilinear diagonal. -/
theorem norm_iteratedFDeriv_realMultilinearDiagonal_le
    (f : ContinuousMultilinearMap ℝ (fun _ : ι => E) F) (d : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ d (fun y => f (fun _ => y)) x‖ ≤
      (Fintype.card ι).descFactorial d * ‖f‖ * ‖x‖ ^ (Fintype.card ι - d) := by
  let D : E →L[ℝ] (ι → E) := realMultilinearDiagonal
  have hD : ‖D‖ ≤ 1 := norm_realMultilinearDiagonal_le_one
  have hDx : ‖D x‖ ≤ ‖x‖ := norm_realMultilinearDiagonal_apply_le x
  change ‖iteratedFDeriv ℝ d (f ∘ D) x‖ ≤ _
  rw [D.iteratedFDeriv_comp_right (f.contDiff (n := ⊤)) x (show (d : ℕ∞ω) ≤ ⊤ from le_top)]
  calc
    _ ≤ ‖iteratedFDeriv ℝ d f (D x)‖ * ∏ _ : Fin d, ‖D‖ :=
      ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖iteratedFDeriv ℝ d f (D x)‖ * 1 := by
      gcongr
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg D) (fun _ _ => hD)
    _ ≤ (Fintype.card ι).descFactorial d * ‖f‖ * ‖D x‖ ^ (Fintype.card ι - d) := by
      rw [mul_one]
      exact f.norm_iteratedFDeriv_le d (D x)
    _ ≤ _ := by gcongr

/-- Higher real derivatives of a multilinear diagonal vanish above its degree. -/
theorem iteratedFDeriv_realMultilinearDiagonal_eq_zero
    (f : ContinuousMultilinearMap ℝ (fun _ : ι => E) F) {d : ℕ}
    (hd : Fintype.card ι < d) (x : E) :
    iteratedFDeriv ℝ d (fun y => f (fun _ => y)) x = 0 := by
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  simpa only [Nat.descFactorial_of_lt hd, Nat.cast_zero, zero_mul] using
    norm_iteratedFDeriv_realMultilinearDiagonal_le f d x
end DiagonalBounds

/-- A uniform derivative constant: its quantifier precedes all kernel and radius data. -/
def kernelPolynomialDerivativeConstant (d : ℕ) : ℝ := 2 ^ d

theorem wickKernelPolynomial_contDiff_real {r : ℕ}
    (A : SymmetricSector μ r →L[ℂ] SymmetricSector μ r) :
    ContDiff ℝ ⊤ (wickKernelPolynomial μ A) := by
  have h : ContDiff ℝ ⊤ ((kernelPolynomialRealContinuousMultilinear μ A) ∘
      realMultilinearDiagonal (ι := Fin r ⊕ Fin r) (E := Lp ℂ 2 μ)) :=
    (kernelPolynomialRealContinuousMultilinear μ A).contDiff.comp
    (realMultilinearDiagonal (ι := Fin r ⊕ Fin r) (E := Lp ℂ 2 μ)).contDiff
  have heq : ((kernelPolynomialRealContinuousMultilinear μ A) ∘
      realMultilinearDiagonal (ι := Fin r ⊕ Fin r) (E := Lp ℂ 2 μ)) =
      wickKernelPolynomial μ A := by
    funext u
    change kernelPolynomialRealContinuousMultilinear μ A (fun _ => u) = _
    exact kernelPolynomialRealContinuousMultilinear_diagonal μ A u
  rw [heq] at h
  exact h

/-- The exact source polynomial degree, including r=0. -/
theorem wickKernelPolynomial_iteratedFDeriv_real_eq_zero {r d : ℕ}
    (A : SymmetricSector μ r →L[ℂ] SymmetricSector μ r) (hd : 2 * r < d)
    (u : Lp ℂ 2 μ) : iteratedFDeriv ℝ d (wickKernelPolynomial μ A) u = 0 := by
  have hc : Fintype.card (Fin r ⊕ Fin r) < d := by
    simpa only [Fintype.card_sum, Fintype.card_fin, two_mul] using hd
  simpa only [kernelPolynomialRealContinuousMultilinear_diagonal] using
    iteratedFDeriv_realMultilinearDiagonal_eq_zero
      (kernelPolynomialRealContinuousMultilinear μ A) hc u

/-- Q1-005: genuine real derivatives of the actual symmetric-sector polynomial,
with a constant depending only on derivative order. -/
theorem kernelPolynomial_iteratedFDeriv_bound (d r : ℕ)
    (A : SymmetricSector μ r →L[ℂ] SymmetricSector μ r)
    {R : ℝ} (hR : 0 ≤ R) {u : Lp ℂ 2 μ} (hu : ‖u‖ ≤ R) :
    ‖iteratedFDeriv ℝ d (wickKernelPolynomial μ A) u‖ ≤
      kernelPolynomialDerivativeConstant d * (1 + (r : ℝ)) ^ d *
        (1 + R) ^ (2 * r) * ‖A‖ := by
  have hd := norm_iteratedFDeriv_realMultilinearDiagonal_le
    (kernelPolynomialRealContinuousMultilinear μ A) d u
  simp only [Fintype.card_sum, Fintype.card_fin,
    kernelPolynomialRealContinuousMultilinear_diagonal] at hd
  have hcount : ((r + r).descFactorial d : ℝ) ≤
      (2 : ℝ) ^ d * (1 + (r : ℝ)) ^ d := by
    calc
      _ ≤ ((r + r : ℕ) : ℝ) ^ d := by
        exact_mod_cast Nat.descFactorial_le_pow (r + r) d
      _ ≤ (2 * (1 + (r : ℝ))) ^ d := by gcongr <;> norm_num <;> linarith
      _ = _ := mul_pow _ _ _
  have hpow : ‖u‖ ^ (r + r - d) ≤ (1 + R) ^ (2 * r) := by
    calc
      _ ≤ (1 + R) ^ (r + r - d) := by gcongr; linarith only [hu]
      _ ≤ _ := by
        apply pow_le_pow_right₀ (by linarith only [hR])
        omega
  calc
    _ ≤ ((r + r).descFactorial d : ℝ) *
        ‖kernelPolynomialRealContinuousMultilinear μ A‖ * ‖u‖ ^ (r + r - d) := hd
    _ ≤ ((2 : ℝ) ^ d * (1 + (r : ℝ)) ^ d) * ‖A‖ * (1 + R) ^ (2 * r) := by
      gcongr
      exact norm_kernelPolynomialRealContinuousMultilinear_le μ A
    _ = _ := by unfold kernelPolynomialDerivativeConstant; ring

end LiebLiniger.FixedPeriod.Quantum
