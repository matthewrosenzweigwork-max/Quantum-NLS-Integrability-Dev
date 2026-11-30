import NlsGge.InfiniteVolume.PositiveEnergy.GaussianFiniteIdentification

/-! Integrable finite Fourier forms: moment computations before passage to limits. -/
open MeasureTheory
noncomputable section
namespace NlsGge.InfiniteVolume.PositiveEnergy

theorem integral_finite_linear_forms_mul {Ω ι κ : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (s : Finset ι) (r : Finset κ)
    (X : ι → Ω → ℂ) (Y : κ → Ω → ℂ)
    (hX : ∀ i ∈ s, MemLp (X i) 2 μ) (hY : ∀ j ∈ r, MemLp (Y j) 2 μ)
    (a : ι → ℂ) (b : κ → ℂ) :
    (∫ w, (∑ i ∈ s, a i * X i w) * (∑ j ∈ r, b j * Y j w) ∂μ) =
      ∑ i ∈ s, ∑ j ∈ r, (a i * b j) * (∫ w, X i w * Y j w ∂μ) := by
  have he (w : Ω) : (∑ i ∈ s, a i * X i w) * (∑ j ∈ r, b j * Y j w) =
      ∑ i ∈ s, ∑ j ∈ r, (a i * b j) * (X i w * Y j w) := by
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  simp_rw [he]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [integral_finsetSum]
    · simp_rw [integral_const_mul]
    · intro j hj
      exact ((hX i hi).integrable_mul (hY j hj)).const_mul _
  · intro i hi
    exact integrable_finsetSum r (fun j hj =>
      ((hX i hi).integrable_mul (hY j hj)).const_mul _)

theorem integral_finite_linear_form_pseudo_zero {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (s : Finset ι) (r : Finset ι) (X : ι → Ω → ℂ)
    (hX : ∀ i, MemLp (X i) 2 μ)
    (hprod : ∀ i j, (∫ w, X i w * X j w ∂μ) = 0) (a b : ι → ℂ) :
    (∫ w, (∑ i ∈ s, a i * X i w) * (∑ j ∈ r, b j * X j w) ∂μ) = 0 := by
  rw [integral_finite_linear_forms_mul μ s r X X (fun i hi => hX i) (fun i hi => hX i)]
  simp only [hprod, mul_zero, Finset.sum_const_zero]

theorem integral_finite_linear_form_covariance {Ω ι : Type*} [MeasurableSpace Ω]
    [DecidableEq ι] (μ : Measure Ω) (s : Finset ι) (X : ι → Ω → ℂ)
    (hX : ∀ i, MemLp (X i) 2 μ) (v : ι → ℝ)
    (hcov : ∀ i j, (∫ w, X i w * star (X j w) ∂μ) = if i = j then (v i : ℂ) else 0)
    (a b : ι → ℂ) :
    (∫ w, (∑ i ∈ s, a i * X i w) * star (∑ j ∈ s, b j * X j w) ∂μ) =
      ∑ i ∈ s, (a i * star (b i)) * (v i : ℂ) := by
  have he (w : Ω) : star (∑ j ∈ s, b j * X j w) =
      ∑ j ∈ s, star (b j) * star (X j w) := by simp only [star_sum, star_mul']
  simp_rw [he]
  rw [integral_finite_linear_forms_mul μ s s X (fun i w => star (X i w))
    (fun i hi => hX i) (fun i hi => (hX i).star)]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Complex.star_def] at hcov ⊢
  simp [hcov, mul_ite, Finset.sum_ite_eq, hi]

theorem integral_finite_linear_form_norm_sq {Ω ι : Type*} [MeasurableSpace Ω]
    [DecidableEq ι] (μ : Measure Ω) (s : Finset ι) (X : ι → Ω → ℂ)
    (hX : ∀ i, MemLp (X i) 2 μ) (v : ι → ℝ)
    (hcov : ∀ i j, (∫ w, X i w * star (X j w) ∂μ) = if i = j then (v i : ℂ) else 0)
    (a : ι → ℂ) :
    (∫ w, ‖∑ i ∈ s, a i * X i w‖ ^ 2 ∂μ) = ∑ i ∈ s, ‖a i‖ ^ 2 * v i := by
  have h := integral_finite_linear_form_covariance μ s X hX v hcov a a
  simp only [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_mul, integral_complex_ofReal, ← Complex.ofReal_sum] at h
  exact Complex.ofReal_injective h

/-- Vanishing coordinate pseudo-covariances imply properness of the actual
finite Euclidean vector for every pair of complex linear functionals. -/
theorem euclidean_proper_of_coordinate_pseudo_zero {Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] (μ : Measure Ω)
    (X : Ω → EuclideanSpace ℂ ι) (hX : ProbabilityTheory.HasGaussianLaw X μ)
    (hp : ∀ i j, (∫ w, X w i * X w j ∂μ) = 0)
    (ℓ k : EuclideanSpace ℂ ι →L[ℂ] ℂ) :
    (∫ w, ℓ (X w) * k (X w) ∂μ) = 0 := by
  classical
  let e := EuclideanSpace.basisFun ι ℂ
  have he (L : EuclideanSpace ℂ ι →L[ℂ] ℂ) (z : EuclideanSpace ℂ ι) :
      L z = ∑ i, L (e i) * z i := by
    have h := congrArg L (e.sum_repr z)
    simpa only [map_sum, map_smul, e, EuclideanSpace.basisFun_repr, smul_eq_mul, mul_comm] using h.symm
  have hcoord (i : ι) : MemLp (fun w => X w i) 2 μ :=
    (hX.map_fun ((EuclideanSpace.proj i).restrictScalars ℝ)).memLp_two
  have h := integral_finite_linear_form_pseudo_zero μ Finset.univ Finset.univ
    (fun i w => X w i) hcoord hp (fun i => ℓ (e i)) (fun i => k (e i))
  convert h using 1
  congr 1
  funext w
  rw [he ℓ (X w), he k (X w)]

end NlsGge.InfiniteVolume.PositiveEnergy
