import NlsGge.InfiniteVolume.PositiveEnergy.GaussianCovarianceOperator

/-! Spectral covariance comparison for the actual finite-dimensional Gaussian.
The eigenbasis is selected from its integrated covariance operator. -/
open MeasureTheory ProbabilityTheory
open scoped ComplexConjugate
noncomputable section
namespace NlsGge.InfiniteVolume.PositiveEnergy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [FiniteDimensional ℂ H] [SecondCountableTopology H]

omit [FiniteDimensional ℂ H] in
/-- The matrix of the constructed operator is literally the covariance matrix
in every orthonormal basis. -/
theorem complexCovarianceOperator_toMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure H) (hμ : Integrable (fun x : H => ‖x‖ ^ 2) μ)
    (e : OrthonormalBasis ι ℂ H) :
    LinearMap.toMatrix e.toBasis e.toBasis (complexCovarianceOperator μ).toLinearMap =
      fun i j => ∫ x : H, e.repr x i * star (e.repr x j) ∂μ := by
  ext i j
  rw [LinearMap.toMatrix_apply, e.coe_toBasis_repr_apply]
  change e.repr (complexCovarianceOperator μ (e j)) i = _
  rw [e.repr_apply_apply, inner_complexCovarianceOperator μ hμ]
  simp only [e.repr_apply_apply]

/-- The spectral basis diagonalizes the ACTUAL covariance integrals. -/
theorem proper_gaussian_covariance_eigenbasis (μ : Measure H) [IsGaussian μ] :
    ∃ (e : OrthonormalBasis (Fin (Module.finrank ℂ H)) ℂ H)
      (v : Fin (Module.finrank ℂ H) → ℝ),
      (∀ i, 0 ≤ v i) ∧
      (fun i j => ∫ x : H, e.repr x i * star (e.repr x j) ∂μ) =
        Matrix.diagonal (fun i => (v i : ℂ)) := by
  have hi : Integrable (fun x : H => ‖x‖ ^ 2) μ :=
    IsGaussian.memLp_two_id.integrable_norm_pow (by norm_num)
  have hC := (complexCovarianceOperator_isPositive μ hi).toLinearMap
  refine ⟨hC.isSymmetric.eigenvectorBasis rfl, hC.isSymmetric.eigenvalues rfl,
    hC.nonneg_eigenvalues rfl, ?_⟩
  rw [← complexCovarianceOperator_toMatrix μ hi]
  exact hC.isSymmetric.toMatrix_eigenvectorBasis rfl

omit [CompleteSpace H] [FiniteDimensional ℂ H] [SecondCountableTopology H] in
/-- Coordinates in an arbitrary finite orthonormal basis have the actual
joint real Gaussian law obtained by pushing forward μ. -/
theorem hasGaussianLaw_orthonormal_coordinates {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℂ H) (μ : Measure H) [IsGaussian μ] :
    HasGaussianLaw (fun x : H => fun i => e.repr x i) μ := by
  let A : H →L[ℂ] (ι → ℂ) :=
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => ℂ)).toContinuousLinearMap.comp
      e.repr.toContinuousLinearEquiv.toContinuousLinearMap
  exact IsGaussian.hasGaussianLaw_id.map (A.restrictScalars ℝ)

/-- The Laplace integral for a GIVEN finite Gaussian, after diagonalizing its
actual covariance. This includes the zero-dimensional and zero-variance cases. -/
theorem integral_proper_gaussian_spectral_laplace
    (μ : Measure H) [IsGaussian μ]
    (hcenter : ∀ ℓ : H →L[ℂ] ℂ, (∫ x, ℓ x ∂μ) = 0)
    (hproper : ∀ ℓ k : H →L[ℂ] ℂ, (∫ x, ℓ x * k x ∂μ) = 0)
    (t : ℝ) (ht : 0 ≤ t) :
    ∃ (e : OrthonormalBasis (Fin (Module.finrank ℂ H)) ℂ H)
      (v : Fin (Module.finrank ℂ H) → ℝ),
      (∀ i, 0 ≤ v i) ∧
      (fun i j => ∫ x : H, e.repr x i * star (e.repr x j) ∂μ) =
        Matrix.diagonal (fun i => (v i : ℂ)) ∧
      (∫ x : H, ‖x‖ ^ 2 ∂μ) = ∑ i, v i ∧
      (∫ x : H, Real.exp (-t * ‖x‖ ^ 2) ∂μ) = (∏ i, (1 + t * v i))⁻¹ := by
  obtain ⟨e, v, hv, hC⟩ := proper_gaussian_covariance_eigenbasis μ
  let X : H → Fin (Module.finrank ℂ H) → ℂ := fun x i => e.repr x i
  have hX := hasGaussianLaw_orthonormal_coordinates e μ
  let ν := μ.map X
  have : IsGaussian ν := hX.isGaussian_map
  let ℓ (i : Fin (Module.finrank ℂ H)) : H →L[ℂ] ℂ :=
    (EuclideanSpace.proj i).comp e.repr.toContinuousLinearEquiv.toContinuousLinearMap
  have hc (i) : (∫ z, z i ∂ν) = 0 := by
    rw [integral_map hX.aemeasurable (by fun_prop : Continuous _).aestronglyMeasurable]
    exact hcenter (ℓ i)
  have hp (i j) : (∫ z, z i * z j ∂ν) = 0 := by
    rw [integral_map hX.aemeasurable (by fun_prop : Continuous _).aestronglyMeasurable]
    exact hproper (ℓ i) (ℓ j)
  have hcov (i j) (hij : i ≠ j) : (∫ z, z i * star (z j) ∂ν) = 0 := by
    rw [integral_map hX.aemeasurable (by fun_prop : Continuous _).aestronglyMeasurable]
    have h := congrFun (congrFun hC i) j
    simpa only [Matrix.diagonal_apply_ne _ hij] using h
  have hvar (i) : (∫ z, ‖z i‖ ^ 2 ∂ν) = v i := by
    have h := congrFun (congrFun hC i) i
    simp only [Matrix.diagonal_apply_eq, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, integral_complex_ofReal] at h
    have h' : (∫ x : H, ‖e.repr x i‖ ^ 2 ∂μ) = v i := Complex.ofReal_injective h
    rw [integral_map hX.aemeasurable (by fun_prop : Continuous _).aestronglyMeasurable]
    exact h'
  have htrace : (∫ x : H, ‖x‖ ^ 2 ∂μ) = ∑ i, v i := by
    have he (x : H) : ‖x‖ ^ 2 = ∑ i, ‖e.repr x i‖ ^ 2 := by
      rw [← EuclideanSpace.norm_sq_eq, e.repr.norm_map]
    simp_rw [he]
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro i hi
      rw [← hvar i, integral_map hX.aemeasurable (by fun_prop : Continuous _).aestronglyMeasurable]
    · intro i hi
      exact (hX.eval i).memLp_two.integrable_norm_pow (by norm_num)
  refine ⟨e, v, hv, hC, htrace, ?_⟩
  have hlap := integral_proper_gaussian_diagonal_laplace ν hc hp hcov t ht
  simp_rw [hvar] at hlap
  rw [integral_map hX.aemeasurable (by fun_prop : Continuous _).aestronglyMeasurable] at hlap
  convert hlap using 1
  congr 1
  funext x
  congr 2
  rw [← EuclideanSpace.norm_sq_eq, e.repr.norm_map]

/-- The finite-dimensional trace bound for a correlated Gaussian. -/
theorem integral_proper_gaussian_finite_laplace_le_trace
    (μ : Measure H) [IsGaussian μ]
    (hcenter : ∀ ℓ : H →L[ℂ] ℂ, (∫ x, ℓ x ∂μ) = 0)
    (hproper : ∀ ℓ k : H →L[ℂ] ℂ, (∫ x, ℓ x * k x ∂μ) = 0)
    (t : ℝ) (ht : 0 ≤ t) :
    (∫ x : H, Real.exp (-t * ‖x‖ ^ 2) ∂μ) ≤
      (1 + t * ∫ x : H, ‖x‖ ^ 2 ∂μ)⁻¹ := by
  obtain ⟨e, v, hv, hC, htrace, hlap⟩ :=
    integral_proper_gaussian_spectral_laplace μ hcenter hproper t ht
  rw [hlap, htrace]
  have hb := one_add_sum_le_prod_one_add Finset.univ (fun i => t * v i)
    (fun i _ => mul_nonneg ht (hv i))
  simp only [← Finset.mul_sum] at hb
  have hs : 0 ≤ ∑ i, v i := Finset.sum_nonneg (fun i _ => hv i)
  exact inv_anti₀ (by positivity) hb

/-- Determinant comparison in an arbitrary original orthonormal basis. -/
theorem integral_proper_gaussian_finite_laplace_det {ι : Type*}
    [Fintype ι] [DecidableEq ι] (e : OrthonormalBasis ι ℂ H)
    (μ : Measure H) [IsGaussian μ]
    (hcenter : ∀ ℓ : H →L[ℂ] ℂ, (∫ x, ℓ x ∂μ) = 0)
    (hproper : ∀ ℓ k : H →L[ℂ] ℂ, (∫ x, ℓ x * k x ∂μ) = 0)
    (t : ℝ) (ht : 0 ≤ t) :
    ((∫ x : H, Real.exp (-t * ‖x‖ ^ 2) ∂μ) : ℂ) =
      (Matrix.det ((1 : Matrix ι ι ℂ) + (t : ℂ) •
        (show Matrix ι ι ℂ from fun i j =>
          ∫ x : H, e.repr x i * star (e.repr x j) ∂μ)))⁻¹ := by
  obtain ⟨f, v, hv, hC, htrace, hlap⟩ :=
    integral_proper_gaussian_spectral_laplace μ hcenter hproper t ht
  have hi : Integrable (fun x : H => ‖x‖ ^ 2) μ :=
    IsGaussian.memLp_two_id.integrable_norm_pow (by norm_num)
  have hd := LinearMap.det_toMatrix_eq_det_toMatrix e.toBasis f.toBasis
    ((1 : H →ₗ[ℂ] H) + (t : ℂ) • (complexCovarianceOperator μ).toLinearMap)
  simp only [map_add, map_smul, LinearMap.toMatrix_one,
    complexCovarianceOperator_toMatrix μ hi, hC] at hd
  have hdiag : (1 : Matrix _ _ ℂ) + (t : ℂ) • Matrix.diagonal (fun i => (v i : ℂ)) =
      Matrix.diagonal (fun i => ((1 + t * v i : ℝ) : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply,
        Matrix.diagonal_apply_eq, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_one,
        Complex.ofReal_mul]
    · simp [Matrix.add_apply, Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij]
  rw [integral_complex_ofReal, hd, hdiag, Matrix.det_diagonal, hlap]
  simp only [Complex.ofReal_inv, Complex.ofReal_prod]

end NlsGge.InfiniteVolume.PositiveEnergy
