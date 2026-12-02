import LiebLiniger.FixedPeriod.Quantum.MixedTensor

/-! Exact norm and telescoping estimate for the original unnormalized
physical symmetric tensor power. No factorial or finite-mode projection is
introduced. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace BigOperators
namespace LiebLiniger.FixedPeriod.RankOneTensor
open Quantum
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]

theorem pureSymmetricTensor_norm (k : ℕ) (u : Lp ℂ 2 μ) :
    ‖pureSymmetricTensor μ k u‖ = ‖u‖ ^ k := by
  change ‖pureTensorL2 (ι := Fin k) μ u‖ = _
  rw [← mixedTensorL2_diagonal, norm_mixedTensorL2]
  simp

/-- The original product-kernel multilinear estimate gives the sharp tensor
power difference bound, without replacing the physical symmetric carrier. -/
theorem pureSymmetricTensor_norm_sub_le (k : ℕ) (hk : 1 ≤ k) (u v : Lp ℂ 2 μ) :
    ‖pureSymmetricTensor μ k u - pureSymmetricTensor μ k v‖ ≤
      (k : ℝ) * max ‖u‖ ‖v‖ ^ (k-1) * ‖u-v‖ := by
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp (by omega)
  have hb (w : Fin k → Lp ℂ 2 μ) :
      ‖mixedTensorMultilinear μ w‖ ≤ 1 * ∏ i, ‖w i‖ := by
    change ‖mixedTensorL2 μ w‖ ≤ _
    rw [norm_mixedTensorL2, one_mul]
  have h := (mixedTensorMultilinear (ι := Fin k) μ).norm_image_sub_le_of_bound
    (C := 1) (by norm_num) hb (fun _ => u) (fun _ => v)
  change ‖mixedTensorL2 μ (fun _ : Fin k => u) - mixedTensorL2 μ (fun _ : Fin k => v)‖ ≤ _ at h
  change ‖pureTensorL2 (ι := Fin k) μ u - pureTensorL2 (ι := Fin k) μ v‖ ≤ _
  simpa only [mixedTensorL2_diagonal, Fintype.card_fin, one_mul, pi_norm_const,
    Pi.sub_def] using h

end LiebLiniger.FixedPeriod.RankOneTensor
end
