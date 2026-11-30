import NlsGge.Probability.GaussianLogSobolevCovariance
import NlsGge.Vendor.DGPS.SharpSymmetricLSI.Paper.GaussForm19

open MeasureTheory ProbabilityTheory

noncomputable section
namespace NlsGge.Probability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] (Γ : Measure E) [IsGaussian Γ]

/-- The finite observations are centered, with no change to the ambient law. -/
def gaussianCenteredObservations (L : ℕ → E →L[ℝ] ℝ) (x : E) (n : ℕ) : ℝ :=
  L n x - ∫ y, L n y ∂Γ

/-- Covariance of arbitrary continuous real linear observations, realized as a Gram form. -/
def gaussianObservationCovariance (L : ℕ → E →L[ℝ] ℝ) (i j : ℕ) : ℝ :=
  inner ℝ (gaussianDualToL2 Γ (L i)) (gaussianDualToL2 Γ (L j))

theorem gaussianCenteredObservations_measurable (L : ℕ → E →L[ℝ] ℝ) :
    Measurable (gaussianCenteredObservations Γ L) :=
  measurable_pi_iff.mpr fun n => (L n).measurable.sub measurable_const

theorem gaussianObservationCovariance_block_posSemidef
    (L : ℕ → E →L[ℝ] ℝ) (N : ℕ) :
    (SharpLSI.blockMat (gaussianObservationCovariance Γ L) N).PosSemidef :=
  gaussianDual_covariance_posSemidef Γ (fun i : Fin N => L i)

theorem gaussianDualToL2_sum_norm_sq (L : ℕ → E →L[ℝ] ℝ)
    (s : Finset ℕ) (v : ℕ → ℝ) :
    ‖gaussianDualToL2 Γ (∑ i ∈ s, v i • L i)‖ ^ 2 =
      ∑ i ∈ s, ∑ j ∈ s, v i * gaussianObservationCovariance Γ L i j * v j := by
  have heq : gaussianDualToL2 Γ (∑ i ∈ s, v i • L i) =
      ∑ i ∈ s, v i • gaussianDualToL2 Γ (L i) := by
    change gaussianDualToL2Linear Γ (∑ i ∈ s, v i • L i) = _
    simp only [map_sum, map_smul]
    rfl
  rw [heq, ← real_inner_self_eq_norm_sq]
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    conj_trivial, gaussianObservationCovariance, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [real_inner_comm]
  ring

/-- Exact DGPS centered Gaussian/covariance interface for arbitrary-mean Γ. -/
theorem gaussianCenteredObservations_isCenteredGaussianCov
    (L : ℕ → E →L[ℝ] ℝ) :
    SharpLSI.IsCenteredGaussianCov (Γ.map (gaussianCenteredObservations Γ L))
      (gaussianObservationCovariance Γ L) := by
  classical
  refine ⟨inferInstance, fun s v => ?_⟩
  let M : E →L[ℝ] ℝ := ∑ i ∈ s, v i • L i
  have hM (x : E) : M x = ∑ i ∈ s, v i * L i x := by
    simp only [M, sum_apply, smul_apply, smul_eq_mul]
  have hmean : (∫ x, M x ∂Γ) = ∑ i ∈ s, v i * ∫ x, L i x ∂Γ := by
    simp_rw [hM]
    rw [integral_finsetSum s (fun i _ => (IsGaussian.integrable_dual Γ (L i)).const_mul _)]
    simp only [integral_const_mul]
  have hobs : (fun z : ℕ → ℝ => ∑ i ∈ s, v i * z i) ∘
      gaussianCenteredObservations Γ L = fun x => M x - ∫ y, M y ∂Γ := by
    funext x
    rw [hmean]
    simp only [Function.comp_apply, gaussianCenteredObservations, hM,
      mul_sub, Finset.sum_sub_distrib]
  rw [Measure.map_map (by fun_prop) (gaussianCenteredObservations_measurable Γ L), hobs]
  have hmap : Γ.map (fun x => M x - ∫ y, M y ∂Γ) =
      gaussianReal 0 (Var[M; Γ]).toNNReal := by
    change Γ.map ((fun z : ℝ => z - ∫ y, M y ∂Γ) ∘ M) = _
    rw [← Measure.map_map (by fun_prop) M.measurable, IsGaussian.map_eq_gaussianReal,
      gaussianReal_map_sub_const, sub_self]
  rw [hmap]
  congr 2
  rw [variance_eq_integral M.measurable.aemeasurable,
    ← gaussianCovarianceVector_normSq_noncentered Γ M]
  exact gaussianDualToL2_sum_norm_sq Γ L s v

end NlsGge.Probability
