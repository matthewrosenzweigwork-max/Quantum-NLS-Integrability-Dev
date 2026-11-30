import Mathlib

/-!
Generic matrix estimate for the cross-circle Schur argument in ST-07.
This module has no dependence on the proposed ST-07 statement or its probe definitions.
-/

set_option autoImplicit false
noncomputable section
namespace NlsGge.Thermodynamic.GaussianLocalization

/-- Finite Schur estimate. Row and column bounds can have opposite period ratios;
the product is the squared operator bound used for the cross-circle matrices. -/
theorem finite_schur_bound {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (A : ι → κ → ℂ) (K : ι → κ → ℝ) (z : κ → ℂ) (R C : ℝ)
    (hR : 0 ≤ R) (_hC : 0 ≤ C)
    (hK : ∀ i ∈ I, ∀ j ∈ J, 0 ≤ K i j)
    (hA : ∀ i ∈ I, ∀ j ∈ J, ‖A i j‖ ≤ K i j)
    (hrow : ∀ i ∈ I, ∑ j ∈ J, K i j ≤ R)
    (hcol : ∀ j ∈ J, ∑ i ∈ I, K i j ≤ C) :
    ∑ i ∈ I, ‖∑ j ∈ J, A i j * z j‖ ^ 2 ≤ R * C * ∑ j ∈ J, ‖z j‖ ^ 2 := by
  have hpoint : ∀ i ∈ I,
      ‖∑ j ∈ J, A i j * z j‖ ^ 2 ≤ R * ∑ j ∈ J, K i j * ‖z j‖ ^ 2 := by
    intro i hi
    have hn : ‖∑ j ∈ J, A i j * z j‖ ≤ ∑ j ∈ J, K i j * ‖z j‖ := by
      calc
        _ ≤ ∑ j ∈ J, ‖A i j * z j‖ := norm_sum_le _ _
        _ ≤ _ := Finset.sum_le_sum fun j hj => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hA i hi j hj) (norm_nonneg _)
    have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul J
      (f := fun j => K i j) (g := fun j => K i j * ‖z j‖ ^ 2)
      (r := fun j => K i j * ‖z j‖)
      (fun j hj => hK i hi j hj)
      (fun j hj => mul_nonneg (hK i hi j hj) (sq_nonneg _))
      (fun j _ => le_of_eq (by ring))
    calc
      _ ≤ (∑ j ∈ J, K i j * ‖z j‖) ^ 2 := sq_le_sq₀ (norm_nonneg _)
        (Finset.sum_nonneg fun j hj => mul_nonneg (hK i hi j hj) (norm_nonneg _)) |>.2 hn
      _ ≤ (∑ j ∈ J, K i j) * ∑ j ∈ J, K i j * ‖z j‖ ^ 2 := hcs
      _ ≤ _ := mul_le_mul_of_nonneg_right (hrow i hi)
        (Finset.sum_nonneg fun j hj => mul_nonneg (hK i hi j hj) (sq_nonneg _))
  calc
    _ ≤ ∑ i ∈ I, R * ∑ j ∈ J, K i j * ‖z j‖ ^ 2 := Finset.sum_le_sum hpoint
    _ = R * ∑ j ∈ J, (∑ i ∈ I, K i j) * ‖z j‖ ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp_rw [Finset.sum_mul]
    _ ≤ R * ∑ j ∈ J, C * ‖z j‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ hR
      exact Finset.sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_right (hcol j hj) (sq_nonneg _)
    _ = _ := by rw [← Finset.mul_sum, mul_assoc]

end NlsGge.Thermodynamic.GaussianLocalization
