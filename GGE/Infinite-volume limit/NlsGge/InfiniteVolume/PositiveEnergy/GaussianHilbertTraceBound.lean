import NlsGge.InfiniteVolume.PositiveEnergy.GaussianCovarianceSpectrum
import NlsGge.InfiniteVolume.PositiveEnergy.GaussianHilbertProjection

/-! The source Hilbert projection passage, with the finite Gaussian bounds now
discharged by the actual covariance spectral calculation. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section
namespace NlsGge.InfiniteVolume.PositiveEnergy

/-- A Hilbert basis in a separable Hilbert space has a countable index type. -/
theorem hilbertBasis_index_countable {ι H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [SecondCountableTopology H]
    (e : HilbertBasis ι ℂ H) : Countable ι := by
  apply Pairwise.countable_of_isOpen_disjoint
    (s := fun i => Metric.ball (e i) (1 / 2 : ℝ))
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro z hzi hzj
    have hd : dist (e i) (e j) < 1 := by
      have ht := dist_triangle (e i) z (e j)
      rw [Metric.mem_ball, dist_comm z (e i)] at hzi
      rw [Metric.mem_ball] at hzj
      linarith [dist_comm z (e j)]
    have hs : dist (e i) (e j) ^ 2 = 2 := by
      rw [dist_eq_norm, norm_sub_sq (𝕜 := ℂ), e.orthonormal.norm_eq_one i,
        e.orthonormal.norm_eq_one j, e.orthonormal.inner_eq_zero hij]
      norm_num
    have hn := dist_nonneg (x := e i) (y := e j)
    nlinarith
  · intro i
    exact Metric.isOpen_ball
  · intro i
    exact ⟨e i, Metric.mem_ball_self (by norm_num)⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

omit [InnerProductSpace ℂ H] [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] [CompleteSpace H] in
/-- The Laplace observable is bounded and integrable before taking its integral. -/
theorem integrable_exp_neg_norm_sq (μ : Measure H) [IsFiniteMeasure μ]
    (t : ℝ) (ht : 0 ≤ t) : Integrable (fun x : H => Real.exp (-t * ‖x‖ ^ 2)) μ := by
  apply (integrable_const (1 : ℝ)).mono' (by fun_prop)
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (sq_nonneg _))

omit [CompleteSpace H] [SecondCountableTopology H] in
/-- The finite projections of the given Hilbert Gaussian satisfy the source trace bound. -/
theorem hilbertBasis_proper_gaussian_partial_bound {ι : Type*}
    (e : HilbertBasis ι ℂ H) (s : Finset ι)
    (μ : Measure H) [IsGaussian μ]
    (hcenter : ∀ ℓ : H →L[ℂ] ℂ, (∫ x, ℓ x ∂μ) = 0)
    (hproper : ∀ ℓ k : H →L[ℂ] ℂ, (∫ x, ℓ x * k x ∂μ) = 0)
    (t : ℝ) (ht : 0 ≤ t) :
    (∫ x : H, Real.exp (-t * ∑ i ∈ s, ‖e.repr x i‖ ^ 2) ∂μ) ≤
      (1 + t * ∫ x : H, ∑ i ∈ s, ‖e.repr x i‖ ^ 2 ∂μ)⁻¹ := by
  classical
  let A : H →L[ℂ] EuclideanSpace ℂ s :=
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : s => ℂ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi (fun i : s => innerSL ℂ (e i)))
  have hA : HasGaussianLaw A μ :=
    IsGaussian.hasGaussianLaw_id.map (A.restrictScalars ℝ)
  let ν := μ.map A
  have : IsGaussian ν := hA.isGaussian_map
  have hc (ℓ : EuclideanSpace ℂ s →L[ℂ] ℂ) : (∫ z, ℓ z ∂ν) = 0 := by
    rw [integral_map hA.aemeasurable ℓ.continuous.aestronglyMeasurable]
    exact hcenter (ℓ.comp A)
  have hp (ℓ k : EuclideanSpace ℂ s →L[ℂ] ℂ) : (∫ z, ℓ z * k z ∂ν) = 0 := by
    rw [integral_map hA.aemeasurable
      (by fun_prop : Continuous (fun z => ℓ z * k z)).aestronglyMeasurable]
    exact hproper (ℓ.comp A) (k.comp A)
  have hnorm (x : H) : ‖A x‖ ^ 2 = ∑ i ∈ s, ‖e.repr x i‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    change (∑ i : s, ‖inner ℂ (e i) x‖ ^ 2) = _
    simp only [e.repr_apply_apply]
    exact Finset.sum_coe_sort s (fun i => ‖inner ℂ (e i) x‖ ^ 2)
  have hb := integral_proper_gaussian_finite_laplace_le_trace ν hc hp t ht
  rw [integral_map hA.aemeasurable (by fun_prop : Continuous _).aestronglyMeasurable,
    integral_map hA.aemeasurable (by fun_prop : Continuous _).aestronglyMeasurable] at hb
  simpa only [hnorm] using hb

/-- Actual finite spectral bounds and Parseval imply the full Hilbert estimate. -/
theorem integral_proper_gaussian_hilbert_laplace_le_trace
    (μ : Measure H) [IsGaussian μ]
    (hcenter : ∀ ℓ : H →L[ℂ] ℂ, (∫ x, ℓ x ∂μ) = 0)
    (hproper : ∀ ℓ k : H →L[ℂ] ℂ, (∫ x, ℓ x * k x ∂μ) = 0)
    (t : ℝ) (ht : 0 ≤ t) :
    (∫ x : H, Real.exp (-t * ‖x‖ ^ 2) ∂μ) ≤
      (1 + t * ∫ x : H, ‖x‖ ^ 2 ∂μ)⁻¹ := by
  obtain ⟨w, e, he⟩ := exists_hilbertBasis ℂ H
  let : Countable w := hilbertBasis_index_countable e
  apply hilbertBasis_laplace_le_of_partial_bounds μ e
    (IsGaussian.memLp_two_id.integrable_norm_pow (by norm_num)) t ht
  intro s
  exact hilbertBasis_proper_gaussian_partial_bound e s μ hcenter hproper t ht

end NlsGge.InfiniteVolume.PositiveEnergy
