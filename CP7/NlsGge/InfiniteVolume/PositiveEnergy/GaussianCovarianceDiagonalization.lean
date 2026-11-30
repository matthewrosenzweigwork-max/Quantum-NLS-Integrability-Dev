import NlsGge.InfiniteVolume.PositiveEnergy.GaussianPlanarLaplace
import Mathlib.Analysis.InnerProductSpace.Positive

/-! Generic spectral and unitary-transport steps for MO-17, independent of the
pending physical Gaussian definitions. These do not assume a Gaussian law identification. -/

open MeasureTheory

noncomputable section
namespace NlsGge.InfiniteVolume.PositiveEnergy

/-- A finite positive complex covariance operator has an orthonormal diagonalization
with nonnegative real eigenvalues, including its entire zero eigenspace. -/
theorem positive_complex_covariance_diagonalization {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (C : H →ₗ[ℂ] H) (hC : C.IsPositive) :
    ∃ (v : Fin (Module.finrank ℂ H) → ℝ)
      (U : H ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ H))),
      (∀ i, 0 ≤ v i) ∧ ∀ x i, U (C x) i = (v i : ℂ) * U x i := by
  refine ⟨hC.isSymmetric.eigenvalues rfl, (hC.isSymmetric.eigenvectorBasis rfl).repr,
    hC.nonneg_eigenvalues rfl, ?_⟩
  exact hC.isSymmetric.eigenvectorBasis_apply_self_apply rfl

/-- A unitary synthesis preserves the diagonal finite-dimensional Laplace formula.
The image may have correlated physical coordinates; its law identification with a
given proper-complex Gaussian remains a separate obligation. -/
theorem integral_unitary_finiteComplexGaussian_laplace {ι H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [MeasurableSpace H] [BorelSpace H]
    (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] H)
    (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) (t : ℝ) (ht : 0 ≤ t) :
    (∫ x : H, Real.exp (-t * ‖x‖ ^ 2)
      ∂(NlsGge.Measure.finiteComplexGaussian (fun i => (v i)⁻¹)).map
        (fun z => U (WithLp.toLp 2 z))) = (∏ i, (1 + t * v i))⁻¹ := by
  have hm : Measurable (fun z : ι → ℂ => U (WithLp.toLp 2 z)) :=
    (U.continuous.comp (PiLp.continuous_toLp 2 _)).measurable
  have _hi : Integrable (fun x : H => Real.exp (-t * ‖x‖ ^ 2))
      ((NlsGge.Measure.finiteComplexGaussian (fun i => (v i)⁻¹)).map
        (fun z => U (WithLp.toLp 2 z))) := by
    apply (integrable_const (1 : ℝ)).mono' (by fun_prop)
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (sq_nonneg _))
  rw [integral_map hm.aemeasurable (by fun_prop)]
  have he : (fun z : ι → ℂ => Real.exp (-t * ‖U (WithLp.toLp 2 z)‖ ^ 2)) =
      (fun z : ι → ℂ => Real.exp (-t * ∑ i, ‖z i‖ ^ 2)) := by
    funext z
    rw [U.norm_map, EuclideanSpace.norm_sq_eq]
  rw [he]
  exact integral_finiteComplexGaussian_laplace_variance v hv t ht

end NlsGge.InfiniteVolume.PositiveEnergy
