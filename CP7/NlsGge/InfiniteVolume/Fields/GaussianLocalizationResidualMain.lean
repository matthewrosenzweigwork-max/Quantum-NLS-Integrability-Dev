import NlsGge.InfiniteVolume.Fields.GaussianLocalizationResidualAbstract

/-!
# ST-07 R2 (static worker), part 2: Gaussian residual process independent of the observations

`residual_gaussian_indep`: the abstract first-chaos conditioning theorem described in
`GaussianLocalizationResidualAbstract.lean`.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

noncomputable section

namespace NlsGge.Probability.Residual

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] (Γ : Measure E) [IsGaussian Γ]

theorem cmComplete : CompleteSpace (CameronMartinSpace Γ) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

theorem cmProj (S : Set (CameronMartinSpace Γ)) :
    (Submodule.span ℝ S).topologicalClosure.HasOrthogonalProjection := by
  have := cmComplete Γ
  have : CompleteSpace (Submodule.span ℝ S).topologicalClosure :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace _

/-- The residual element of the first chaos after projecting onto the observed representers. -/
def residualElem {D : Type*} (ℓd : D → E →L[ℝ] ℝ) (ℓ : E →L[ℝ] ℝ) : CameronMartinSpace Γ :=
  haveI := cmProj Γ (Set.range fun d => gaussianDualInFirstChaos Γ (ℓd d))
  gaussianDualInFirstChaos Γ ℓ -
    (Submodule.span ℝ (Set.range fun d => gaussianDualInFirstChaos Γ (ℓd d))).topologicalClosure.starProjection
      (gaussianDualInFirstChaos Γ ℓ)

theorem ae_comp_of_ae {Ω : Type*} {mΩ : MeasurableSpace Ω} {γ : Measure Ω} {Γ : Measure E}
    {Y : Ω → E} (hY : Measurable Y) (hmap : γ.map Y = Γ) {p : E → Prop}
    (h : ∀ᵐ x ∂Γ, p x) : ∀ᵐ ω ∂γ, p (Y ω) :=
  ae_of_ae_map hY.aemeasurable (by rw [hmap]; exact h)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} (γ : Measure Ω) [IsProbabilityMeasure γ]

/-- The exact residual is a.e. the score of the residual element. -/
theorem residual_ae_score (hcenter : ∀ L : E →L[ℝ] ℝ, (∫ x, L x ∂Γ) = 0)
    {Y : Ω → E} (hY : Measurable Y) (hmap : γ.map Y = Γ)
    {D : Type*} [Countable D] (ℓd : D → E →L[ℝ] ℝ) (X : D → Ω → ℝ)
    (hX : ∀ d, Measurable (X d)) (hXY : ∀ d, X d =ᵐ[γ] fun ω => ℓd d (Y ω))
    (ℓ : E →L[ℝ] ℝ) (V : Ω → ℝ) (hVY : V =ᵐ[γ] fun ω => ℓ (Y ω)) :
    (fun ω => V ω - (γ[V | obsSigma X]) ω) =ᵐ[γ]
      fun ω => cameronMartinScore Γ (residualElem Γ ℓd ℓ) (Y ω) := by
  have := cmComplete Γ
  have := cmProj Γ (Set.range fun d => gaussianDualInFirstChaos Γ (ℓd d))
  have hΓprob : IsProbabilityMeasure Γ := by rw [← hmap]; infer_instance
  set e : D → CameronMartinSpace Γ := fun d => gaussianDualInFirstChaos Γ (ℓd d) with he
  set e' := gaussianDualInFirstChaos Γ ℓ with he'
  set Kc := (Submodule.span ℝ (Set.range e)).topologicalClosure with hKc
  -- scores of the observed representers are a.e. the observations
  have hXe : ∀ d, X d =ᵐ[γ] fun ω => cameronMartinScore Γ (e d) (Y ω) := by
    intro d
    have h1 : ∀ᵐ ω ∂γ, cameronMartinScore Γ (e d) (Y ω) = ℓd d (Y ω) :=
      ae_comp_of_ae hY hmap (cameronMartinScore_dual_ae Γ hcenter (ℓd d))
    filter_upwards [hXY d, h1] with ω h2 h3
    rw [h2, h3]
  have hscoreY : ∀ k : CameronMartinSpace Γ, Measurable fun ω => cameronMartinScore Γ k (Y ω) :=
    fun k => (cameronMartinScore_measurable Γ k).comp hY
  -- conditional expectation depends only on the a.e. class of the observations
  have hG : ∀ f : Ω → ℝ, γ[f | obsSigma X] =ᵐ[γ]
      γ[f | MeasurableSpace.comap Y (observedScoreSigma Γ (Set.range e))] := by
    intro f
    rw [comap_observedScoreSigma_range Γ Y e]
    exact Lift.condExp_iSup_comap_congr (m0 := mΩ) (μ := γ) X (fun d ω => cameronMartinScore Γ (e d) (Y ω))
      hX (fun d => hscoreY (e d)) hXe f
  -- the conditional mean of the variable is the score of the projection
  have hint : Integrable (ℓ) (γ.map Y) := by
    rw [hmap]; exact (IsGaussian.memLp_dual Γ ℓ 1 (by norm_num)).integrable le_rfl
  have hT := condExp_comp_map (mE := (inferInstance : MeasurableSpace E)) γ hY
    (m' := observedScoreSigma Γ (Set.range e)) (observedScoreSigma_le Γ _) ℓ hint
  have hΓ1 : Γ[ℓ | observedScoreSigma Γ (Set.range e)] =ᵐ[Γ]
      cameronMartinScore Γ (Kc.starProjection e') := by
    have h1 := cameronMartinScore_condExp_projection Γ hcenter (Set.range e) Kc hKc e'
    have h2 : Γ[ℓ | observedScoreSigma Γ (Set.range e)] =ᵐ[Γ]
        Γ[cameronMartinScore Γ e' | observedScoreSigma Γ (Set.range e)] :=
      condExp_congr_ae (cameronMartinScore_dual_ae Γ hcenter ℓ).symm
    exact h2.trans h1
  rw [hmap] at hT
  have hΓ1' : (fun ω => (Γ[ℓ | observedScoreSigma Γ (Set.range e)]) (Y ω)) =ᵐ[γ]
      fun ω => cameronMartinScore Γ (Kc.starProjection e') (Y ω) :=
    ae_comp_of_ae hY hmap hΓ1
  have hVc : γ[V | MeasurableSpace.comap Y (observedScoreSigma Γ (Set.range e))] =ᵐ[γ]
      γ[(ℓ ∘ Y) | MeasurableSpace.comap Y (observedScoreSigma Γ (Set.range e))] :=
    condExp_congr_ae hVY
  have hcm : γ[V | obsSigma X] =ᵐ[γ] fun ω => cameronMartinScore Γ (Kc.starProjection e') (Y ω) :=
    (hG V).trans (hVc.trans (hT.trans hΓ1'))
  -- the variable itself
  have hVe : V =ᵐ[γ] fun ω => cameronMartinScore Γ e' (Y ω) := by
    have h1 : ∀ᵐ ω ∂γ, cameronMartinScore Γ e' (Y ω) = ℓ (Y ω) :=
      ae_comp_of_ae hY hmap (cameronMartinScore_dual_ae Γ hcenter ℓ)
    filter_upwards [hVY, h1] with ω h2 h3
    rw [h2, h3]
  have hlin : cameronMartinScore Γ (e' - Kc.starProjection e') =ᵐ[Γ]
      fun x => cameronMartinScore Γ e' x - cameronMartinScore Γ (Kc.starProjection e') x := by
    have := cameronMartinScore_linear_combination_ae Γ e' (Kc.starProjection e') 1 (-1)
    have e1 : (1 : ℝ) • e' + (-1 : ℝ) • Kc.starProjection e' = e' - Kc.starProjection e' := by
      rw [one_smul, sub_eq_add_neg]; congr 1; exact neg_one_smul ℝ (Kc.starProjection e')
    rw [e1] at this
    filter_upwards [this] with x hx
    rw [hx]; ring
  have hlinY : (fun ω => cameronMartinScore Γ (e' - Kc.starProjection e') (Y ω)) =ᵐ[γ]
      fun ω => cameronMartinScore Γ e' (Y ω) -
        cameronMartinScore Γ (Kc.starProjection e') (Y ω) :=
    ae_comp_of_ae hY hmap hlin
  filter_upwards [hVe, hcm, hlinY] with ω h1 h2 h3
  have hres : residualElem Γ ℓd ℓ = e' - Kc.starProjection e' := rfl
  rw [hres, h3, h1, h2]

theorem covariance_congr_ae' {X X' Y' Y : Ω → ℝ} (hX : X =ᵐ[γ] X') (hY : Y =ᵐ[γ] Y') :
    cov[X, Y; γ] = cov[X', Y'; γ] := by
  unfold covariance
  have h1 : ∫ ω, X ω ∂γ = ∫ ω, X' ω ∂γ := integral_congr_ae hX
  have h2 : ∫ ω, Y ω ∂γ = ∫ ω, Y' ω ∂γ := integral_congr_ae hY
  refine integral_congr_ae ?_
  filter_upwards [hX, hY] with ω h3 h4
  simp only [h1, h2, h3, h4]

theorem obs_ae_score (hcenter : ∀ L : E →L[ℝ] ℝ, (∫ x, L x ∂Γ) = 0)
    {Y : Ω → E} (hY : Measurable Y) (hmap : γ.map Y = Γ)
    {D : Type*} (ℓd : D → E →L[ℝ] ℝ) (X : D → Ω → ℝ)
    (hXY : ∀ d, X d =ᵐ[γ] fun ω => ℓd d (Y ω)) (d : D) :
    X d =ᵐ[γ] fun ω => cameronMartinScore Γ (gaussianDualInFirstChaos Γ (ℓd d)) (Y ω) := by
  have h1 : ∀ᵐ ω ∂γ, cameronMartinScore Γ (gaussianDualInFirstChaos Γ (ℓd d)) (Y ω) = ℓd d (Y ω) :=
    ae_comp_of_ae hY hmap (cameronMartinScore_dual_ae Γ hcenter (ℓd d))
  filter_upwards [hXY d, h1] with ω h2 h3
  rw [h2, h3]

/-- **Abstract Gaussian residual theorem.**  Residuals of centered Gaussian first-chaos variables after
conditioning on a countable family of observations form a centered Gaussian process independent of the
observations. -/
theorem residual_gaussian_indep (hcenter : ∀ L : E →L[ℝ] ℝ, (∫ x, L x ∂Γ) = 0)
    {Y : Ω → E} (hY : Measurable Y) (hmap : γ.map Y = Γ)
    {D : Type*} [Countable D] (ℓd : D → E →L[ℝ] ℝ) (X : D → Ω → ℝ)
    (hX : ∀ d, Measurable (X d)) (hXY : ∀ d, X d =ᵐ[γ] fun ω => ℓd d (Y ω))
    {J : Type*} (ℓ : J → E →L[ℝ] ℝ) (V : J → Ω → ℝ) (hV : ∀ j, Measurable (V j))
    (hVY : ∀ j, V j =ᵐ[γ] fun ω => ℓ j (Y ω)) :
    IsGaussianProcess (fun j ω => V j ω - (γ[V j | obsSigma X]) ω) γ ∧
    (∀ j, ∫ ω, (V j ω - (γ[V j | obsSigma X]) ω) ∂γ = 0) ∧
    IndepFun (fun ω j => V j ω - (γ[V j | obsSigma X]) ω) (fun ω d => X d ω) γ := by
  have := cmComplete Γ
  have := cmProj Γ (Set.range fun d => gaussianDualInFirstChaos Γ (ℓd d))
  have hΓprob : IsProbabilityMeasure Γ := by rw [← hmap]; infer_instance
  set Kc := (Submodule.span ℝ (Set.range fun d => gaussianDualInFirstChaos Γ (ℓd d))).topologicalClosure
    with hKc
  let k : J ⊕ D → CameronMartinSpace Γ :=
    Sum.elim (fun j => residualElem Γ ℓd (ℓ j)) (fun d => gaussianDualInFirstChaos Γ (ℓd d))
  have hproc := isGaussianProcess_cameronMartinScore Γ hcenter
  have hpY := isGaussianProcess_comp_map γ hY hmap (hproc.comp_right k)
  have hZae : ∀ j, (fun ω => V j ω - (γ[V j | obsSigma X]) ω) =ᵐ[γ]
      fun ω => cameronMartinScore Γ (residualElem Γ ℓd (ℓ j)) (Y ω) := fun j =>
    residual_ae_score Γ γ hcenter hY hmap ℓd X hX hXY (ℓ j) (V j) (hVY j)
  have hF : IsGaussianProcess (Sum.elim (fun j ω => V j ω - (γ[V j | obsSigma X]) ω)
      (fun d ω => X d ω)) γ := by
    refine hpY.congr (fun i => ?_)
    rcases i with j | d
    · exact (hZae j).symm
    · exact (obs_ae_score Γ γ hcenter hY hmap ℓd X hXY d).symm
  have hZmeas : ∀ j, Measurable fun ω => V j ω - (γ[V j | obsSigma X]) ω := by
    intro j
    have hcm : StronglyMeasurable[obsSigma X] (γ[V j | obsSigma X]) := stronglyMeasurable_condExp
    exact (hV j).sub (hcm.mono (obsSigma_le X hX)).measurable
  refine ⟨?_, ?_, ?_⟩
  · exact hF.comp_right Sum.inl
  · intro j
    have h1 : ∫ ω, (V j ω - (γ[V j | obsSigma X]) ω) ∂γ =
        ∫ ω, cameronMartinScore Γ (residualElem Γ ℓd (ℓ j)) (Y ω) ∂γ := integral_congr_ae (hZae j)
    rw [h1, ← integral_map hY.aemeasurable
      (cameronMartinScore_measurable Γ _).aestronglyMeasurable, hmap]
    exact cameronMartinScore_integral_eq_zero Γ hcenter _
  · refine IsGaussianProcess.indepFun_of_covariance_eq_zero hF (fun j => (hZmeas j).aemeasurable)
      (fun d => (hX d).aemeasurable) (fun j d => ?_)
    have hc : cov[fun ω => cameronMartinScore Γ (residualElem Γ ℓd (ℓ j)) (Y ω),
        fun ω => cameronMartinScore Γ (gaussianDualInFirstChaos Γ (ℓd d)) (Y ω); γ] = 0 := by
      have := covariance_map_fun (μ := γ) (Z := Y)
        (X := cameronMartinScore Γ (residualElem Γ ℓd (ℓ j)))
        (Y := cameronMartinScore Γ (gaussianDualInFirstChaos Γ (ℓd d)))
        (by rw [hmap]; exact (cameronMartinScore_measurable Γ _).aestronglyMeasurable)
        (by rw [hmap]; exact (cameronMartinScore_measurable Γ _).aestronglyMeasurable)
        hY.aemeasurable
      rw [hmap, cameronMartinScore_covariance_eq_inner Γ hcenter] at this
      rw [← this]
      have hmem : gaussianDualInFirstChaos Γ (ℓd d) ∈ Kc :=
        Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨d, rfl⟩)
      exact Submodule.inner_left_of_mem_orthogonal hmem
        (Submodule.sub_starProjection_mem_orthogonal (K := Kc) (gaussianDualInFirstChaos Γ (ℓ j)))
    rw [covariance_congr_ae' γ (hZae j) (obs_ae_score Γ γ hcenter hY hmap ℓd X hXY d)]
    exact hc

omit [IsGaussian Γ] in
/-- Variant with the Gaussianity of `Γ` as an explicit argument (instance paths of concrete Hilbert
carriers are only definitionally equal to the synthesized ones). -/
theorem residual_gaussian_indep_of (hG : IsGaussian Γ)
    (hcenter : ∀ L : E →L[ℝ] ℝ, (∫ x, L x ∂Γ) = 0)
    {Y : Ω → E} (hY : Measurable Y) (hmap : γ.map Y = Γ)
    {D : Type*} [Countable D] (ℓd : D → E →L[ℝ] ℝ) (X : D → Ω → ℝ)
    (hX : ∀ d, Measurable (X d)) (hXY : ∀ d, X d =ᵐ[γ] fun ω => ℓd d (Y ω))
    {J : Type*} (ℓ : J → E →L[ℝ] ℝ) (V : J → Ω → ℝ) (hV : ∀ j, Measurable (V j))
    (hVY : ∀ j, V j =ᵐ[γ] fun ω => ℓ j (Y ω)) :
    IsGaussianProcess (fun j ω => V j ω - (γ[V j | obsSigma X]) ω) γ ∧
    (∀ j, ∫ ω, (V j ω - (γ[V j | obsSigma X]) ω) ∂γ = 0) ∧
    IndepFun (fun ω j => V j ω - (γ[V j | obsSigma X]) ω) (fun ω d => X d ω) γ := by
  haveI := hG
  exact residual_gaussian_indep Γ γ hcenter hY hmap ℓd X hX hXY ℓ V hV hVY

end NlsGge.Probability.Residual
