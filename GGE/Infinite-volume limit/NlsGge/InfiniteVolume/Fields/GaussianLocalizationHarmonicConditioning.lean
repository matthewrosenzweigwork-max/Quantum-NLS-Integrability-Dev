import NlsGge.InfiniteVolume.Fields.GaussianLocalizationResidualAbstract

/-! Transport of orthogonal precision-test conditioning to a countable family
of actual observations on the original sample space. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
noncomputable section
namespace NlsGge.Thermodynamic.GaussianLocalization
open NlsGge.Probability

/-- Orthogonality expressed by the actual covariance vector forces the
conditional mean of a continuous linear functional to vanish, after transport
to the original sample space and its actual observed variables. -/
theorem condExp_dual_comp_eq_zero
    {E Ω D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {mΩ : MeasurableSpace Ω} [Countable D]
    (Γ : Measure E) (hG : IsGaussian Γ)
    (γ : Measure Ω) [IsProbabilityMeasure γ]
    (hcenter : ∀ ℓ : E →L[ℝ] ℝ, (∫ z, ℓ z ∂Γ) = 0)
    {K : Ω → E} (hK : Measurable K) (hmap : γ.map K = Γ)
    (ev : D → E →L[ℝ] ℝ) (X : D → Ω → ℝ)
    (hX : ∀ d, Measurable (X d))
    (hXK : ∀ d, X d =ᵐ[γ] fun u => ev d (K u))
    (ℓ : E →L[ℝ] ℝ)
    (horth : ∀ d, ev d (@gaussianCovarianceVector E _ _ _ _ _ _ Γ hG ℓ) = 0) :
    γ[fun u => ℓ (K u) | Residual.obsSigma X] =ᵐ[γ] fun _ => (0 : ℝ) := by
  haveI : IsGaussian Γ := hG
  let e : D → CameronMartinSpace Γ := fun d => gaussianDualInFirstChaos Γ (ev d)
  let A := Set.range e
  have horth' : ∀ a ∈ A, inner ℝ (gaussianDualInFirstChaos Γ ℓ) a = 0 := by
    rintro a ⟨d, rfl⟩
    rw [real_inner_comm]
    change inner ℝ (gaussianDualToL2 Γ (ev d))
      (gaussianDualInFirstChaos Γ ℓ : Lp ℝ 2 Γ) = 0
    rw [← cameronMartinInclusion_dual Γ hcenter]
    exact horth d
  have hzΓ : Γ[ℓ | observedScoreSigma Γ A] =ᵐ[Γ] fun _ => (0 : ℝ) :=
    (condExp_congr_ae (cameronMartinScore_dual_ae Γ hcenter ℓ).symm).trans
      (cameronMartinScore_condExp_eq_zero_of_orthogonal Γ hcenter A _ horth')
  have heq : ∀ d, X d =ᵐ[γ] fun u => cameronMartinScore Γ (e d) (K u) := by
    intro d
    have h := ae_of_ae_map hK.aemeasurable
      (show ∀ᵐ z ∂γ.map K, cameronMartinScore Γ (e d) z = ev d z by
        rw [hmap]; exact cameronMartinScore_dual_ae Γ hcenter (ev d))
    filter_upwards [hXK d, h] with u hu hu'
    exact hu.trans hu'.symm
  have hσ := Lift.condExp_iSup_comap_congr (m0 := mΩ) (μ := γ)
    X (fun d u => cameronMartinScore Γ (e d) (K u)) hX
    (fun d => (cameronMartinScore_measurable Γ (e d)).comp hK) heq
    (fun u => ℓ (K u))
  change γ[fun u => ℓ (K u) | Residual.obsSigma X] =ᵐ[γ]
    γ[fun u => ℓ (K u) | ⨆ d, MeasurableSpace.comap
      (fun u => cameronMartinScore Γ (e d) (K u)) (borel ℝ)] at hσ
  rw [← Residual.comap_observedScoreSigma_range Γ K e] at hσ
  have hI : Integrable ℓ (γ.map K) := by
    rw [hmap]
    exact (IsGaussian.memLp_dual Γ ℓ 1 (by norm_num)).integrable le_rfl
  have hT := Residual.condExp_comp_map γ hK (observedScoreSigma_le Γ A) ℓ hI
  rw [hmap] at hT
  have hzero : (fun u => (Γ[ℓ | observedScoreSigma Γ A]) (K u)) =ᵐ[γ]
      fun _ => (0 : ℝ) := by
    have ht : ∀ᵐ z ∂γ.map K, (Γ[ℓ | observedScoreSigma Γ A]) z = 0 := by
      rw [hmap]
      exact hzΓ
    exact ae_of_ae_map hK.aemeasurable ht
  exact hσ.trans (hT.trans hzero)

end NlsGge.Thermodynamic.GaussianLocalization
