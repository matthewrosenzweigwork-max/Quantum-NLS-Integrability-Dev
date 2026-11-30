import NlsGge.InfiniteVolume.Fields.GaussianLocalizationResidualGeneric
import NlsGge.InfiniteVolume.Fields.GaussianLocalizationMean
import NlsGge.InfiniteVolume.Fields.GaussianLocalizationLiftObserved

/-!
# ST-07 R2 (static worker), part 3b: Gaussian residual of the physical smooth field

For the physical law `γ`, the smooth conditional mean `M = smoothConditionalMean ...` of
`GaussianLocalizationMean.lean`: every finite vector of real and imaginary parts of the residual
`u - M u` at finitely many real points is a centered Gaussian, and the residual field is independent of
the observation σ-algebra `smoothRestrictionSigma L O`.
-/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section

namespace NlsGge.Thermodynamic.GaussianLocalization
open NlsGge.InfiniteVolume NlsGge.Signed.Periodic NlsGge.Probability NlsGge.Probability.Residual

theorem exists_gaussian_residual
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : NlsGge.Signed.IsConvexReference p b sc)
    (L : ℝ) (hL : 0 < L) (s : ℝ) (hs : (1 : ℝ) / 2 < s) (O : TopologicalSpace.Opens ℝ) :
    let γ := physicalGaussianLaw p b hp hb sc hsc L hL
    ∃ M : SmoothPeriodic L → SmoothPeriodic L,
      Measurable[smoothRestrictionSigma L O, borel (SmoothPeriodic L)] M ∧
      (∀ x : ℝ, Integrable (fun u : SmoothPeriodic L => u.val.toFun x) γ ∧
        (fun u => (M u).val.toFun x) =ᵐ[γ]
          γ[fun u : SmoothPeriodic L => u.val.toFun x | smoothRestrictionSigma L O]) ∧
      (∀ (n : ℕ) (x : Fin n → ℝ),
        IsGaussian (γ.map (fun u : SmoothPeriodic L =>
          (WithLp.toLp 2 (fun i : Fin n × Bool =>
            if i.2 then (u.val.toFun (x i.1) - (M u).val.toFun (x i.1)).re
            else (u.val.toFun (x i.1) - (M u).val.toFun (x i.1)).im) :
            EuclideanSpace ℝ (Fin n × Bool)))) ∧
        ∀ i : Fin n × Bool,
          (∫ u, (WithLp.toLp 2 (fun i : Fin n × Bool =>
            if i.2 then (u.val.toFun (x i.1) - (M u).val.toFun (x i.1)).re
            else (u.val.toFun (x i.1) - (M u).val.toFun (x i.1)).im) :
            EuclideanSpace ℝ (Fin n × Bool)) i ∂γ) = 0) ∧
      Indep (MeasurableSpace.comap
        (fun u : SmoothPeriodic L => fun x : ℝ => u.val.toFun x - (M u).val.toFun x)
        (inferInstance : MeasurableSpace (ℝ → ℂ))) (smoothRestrictionSigma L O) γ := by
  classical
  intro γ
  let hp₀ : 0 < p := lt_trans (by norm_num) hp
  let S := NlsGge.Signed.evenSeries sc
  let : Fact (∀ r, 0 < S r) :=
    ⟨NlsGge.Signed.IsConvexReference.evenSeries_pos hp₀ hsc⟩
  obtain ⟨_, hsum, _, _, _, _, Γ, hΓ, _⟩ :=
    gaussian_support p b hp hb sc hsc L hL s hs
  rcases hΓ with ⟨hprobΓ, _, hrep, hsq, _, _, _, _, hG, hcenter, _⟩
  obtain ⟨_, _, K, _, _, hK, _, _, hmap, hsample, _⟩ := hrep
  have : IsProbabilityMeasure Γ := hprobΓ
  have : IsGaussian Γ := hG
  have hKI : Integrable K γ := by
    have hI : Integrable id (γ.map K) := by
      rw [hmap]
      exact ((memLp_two_iff_integrable_sq_norm (by fun_prop)).2 hsq).integrable (by norm_num)
    exact hI.comp_measurable hK
  let M : SmoothPeriodic L → SmoothPeriodic L := smoothConditionalMean hp₀ hb hsc s hL γ K O
  let ev : ℝ → GaussianHilbert S L s →L[ℝ] ℂ := fun x => Lift.pointEvalC S L s hL hsum x
  have heval : ∀ x, (fun u => ev x (K u)) =ᵐ[γ] (fun u : SmoothPeriodic L => u.val.toFun x) :=
    fun x => Lift.pointEvalC_physical_ae p b hp hb sc hsc L hL s hsum K hsample x
  have hint : ∀ x, Integrable (fun u : SmoothPeriodic L => u.val.toFun x) γ := fun x =>
    ((ev x).integrable_comp hKI).congr (heval x)
  have hcond : ∀ x : ℝ, (fun u => (M u).val.toFun x) =ᵐ[γ]
      γ[fun u : SmoothPeriodic L => u.val.toFun x | smoothRestrictionSigma L O] := by
    intro x
    let H : SmoothPeriodic L → GaussianHilbert S L s := γ[K | smoothRestrictionSigma L O]
    have heq : (fun u => (M u).val.toFun x) = fun u => ev x (H u) := by
      funext u
      exact hilbertSmooth_eval hp₀ hb hsc s hL hsum x (H u)
    rw [heq]
    exact ((ev x).comp_condExp_comm hKI).trans (condExp_congr_ae (heval x))
  refine ⟨M, measurable_smoothConditionalMean hp₀ hb hsc s hL γ K O, fun x => ⟨hint x, hcond x⟩, ?_⟩
  -- observations: real and imaginary parts at a countable dense subset of `O`
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (O : Set ℝ)
  have : Countable D := hDc.to_subtype
  let fD : D → SmoothPeriodic L → ℂ := fun d u => u.val.toFun d.1.1
  let part : Bool → ℂ → ℝ := fun b z => if b then z.re else z.im
  let evR : Bool → ℝ → GaussianHilbert S L s →L[ℝ] ℝ := fun b x =>
    if b then Complex.reCLM.comp (ev x) else Complex.imCLM.comp (ev x)
  let X : D × Bool → SmoothPeriodic L → ℝ := fun p u => part p.2 (fD p.1 u)
  let ℓd : D × Bool → GaussianHilbert S L s →L[ℝ] ℝ := fun p => evR p.2 p.1.1.1
  have hevcont : ∀ x : ℝ, Measurable fun u : SmoothPeriodic L => u.val.toFun x := fun x =>
    ((smoothPeriodic_continuous_eval L).comp (continuous_id.prodMk continuous_const)).measurable
  have hpart : ∀ b, Measurable (part b) := fun b => by
    cases b
    · exact Complex.measurable_im
    · exact Complex.measurable_re
  have hX : ∀ q, Measurable (X q) := fun q => (hpart q.2).comp (hevcont _)
  have hpartev : ∀ (b : Bool) (x : ℝ) (u : SmoothPeriodic L),
      part b (ev x (K u)) = evR b x (K u) := by
    intro b x u; cases b <;> rfl
  have hXY : ∀ q, X q =ᵐ[γ] fun u => ℓd q (K u) := by
    intro q
    filter_upwards [heval q.1.1.1] with u hu
    change part q.2 (u.val.toFun q.1.1.1) = evR q.2 q.1.1.1 (K u)
    rw [← hu, hpartev]
  let J : Type := ℝ × Bool
  let V : J → SmoothPeriodic L → ℝ := fun q u => part q.2 (u.val.toFun q.1)
  have hV : ∀ j, Measurable (V j) := fun j => (hpart j.2).comp (hevcont _)
  have hVY : ∀ j, V j =ᵐ[γ] fun u => evR j.2 j.1 (K u) := by
    intro j
    filter_upwards [heval j.1] with u hu
    change part j.2 (u.val.toFun j.1) = evR j.2 j.1 (K u)
    rw [← hu, hpartev]
  have hobs : smoothRestrictionSigma L O = obsSigma X := by
    unfold smoothRestrictionSigma
    rw [Lift.observedSigma_eq_iSup_eval_dense L O D hDc hDd]
    exact (obsSigma_re_im fD).symm
  obtain ⟨hGP, hmean, hInd⟩ := residual_gaussian_indep_of Γ γ hG hcenter hK hmap ℓd X hX hXY
    (fun j => evR j.2 j.1) V hV hVY
  let Rr : J → SmoothPeriodic L → ℝ := fun j u =>
    part j.2 (u.val.toFun j.1 - (M u).val.toFun j.1)
  have hZR : ∀ j : J, (fun u => V j u - (γ[V j | obsSigma X]) u) =ᵐ[γ] Rr j := by
    intro j
    obtain ⟨x, b⟩ := j
    have hm : γ[V (x, b) | obsSigma X] = γ[V (x, b) | smoothRestrictionSigma L O] := by
      rw [hobs]
    have hle := smoothRestrictionSigma_le L O
    have hcb : (fun u => part b ((γ[fun u : SmoothPeriodic L => u.val.toFun x |
        smoothRestrictionSigma L O]) u)) =ᵐ[γ] γ[V (x, b) | smoothRestrictionSigma L O] := by
      cases b
      · exact condExp_im_ae γ hle _ (hint x)
      · exact condExp_re_ae γ hle _ (hint x)
    rw [hm]
    filter_upwards [hcb, hcond x] with u h1 h2
    rw [← h1]
    show part b (u.val.toFun x) - part b ((γ[fun u : SmoothPeriodic L => u.val.toFun x |
      smoothRestrictionSigma L O]) u) = part b (u.val.toFun x - (M u).val.toFun x)
    rw [← h2]
    cases b <;> simp [part]
  have hGP' : IsGaussianProcess Rr γ := hGP.congr hZR
  refine ⟨?_, ?_⟩
  · intro n x
    let t : Fin n × Bool → J := fun i => (x i.1, i.2)
    have hv := (hasGaussianLaw_fintuple hGP' t).toLp_pi 2
    refine ⟨hv.isGaussian_map, fun i => ?_⟩
    have h1 : (∫ u, (WithLp.toLp 2 (fun i : Fin n × Bool =>
            if i.2 then (u.val.toFun (x i.1) - (M u).val.toFun (x i.1)).re
            else (u.val.toFun (x i.1) - (M u).val.toFun (x i.1)).im) :
            EuclideanSpace ℝ (Fin n × Bool)) i ∂γ) = ∫ u, Rr (t i) u ∂γ := rfl
    rw [h1, ← integral_congr_ae (hZR (t i))]
    exact hmean (t i)
  · -- independence
    let Xf : SmoothPeriodic L → (D × Bool → ℝ) := fun ω d => X d ω
    let Zf : SmoothPeriodic L → (J → ℝ) := fun ω j => V j ω - (γ[V j | obsSigma X]) ω
    let Zq : SmoothPeriodic L → (ℚ × Bool → ℝ) := fun ω qb => Zf ω ((qb.1 : ℝ), qb.2)
    let Rq : SmoothPeriodic L → (ℚ × Bool → ℝ) := fun ω qb => Rr ((qb.1 : ℝ), qb.2) ω
    have hq : IndepFun Zq Xf γ :=
      hInd.comp (φ := fun g : J → ℝ => fun qb : ℚ × Bool => g ((qb.1 : ℝ), qb.2)) (ψ := id)
        (measurable_pi_iff.mpr fun qb => measurable_pi_apply _) measurable_id
    have hae : Zq =ᵐ[γ] Rq := by
      have : ∀ qb : ℚ × Bool, ∀ᵐ ω ∂γ, Zq ω qb = Rq ω qb := fun qb => hZR ((qb.1 : ℝ), qb.2)
      filter_upwards [ae_all_iff.mpr this] with ω hω using funext hω
    have hq2 : IndepFun Rq Xf γ := hq.congr hae (Filter.EventuallyEq.refl _ _)
    rw [IndepFun_iff_Indep] at hq2
    have hA : MeasurableSpace.comap
        (fun u : SmoothPeriodic L => fun x : ℝ => u.val.toFun x - (M u).val.toFun x)
        (inferInstance : MeasurableSpace (ℝ → ℂ)) ≤
        MeasurableSpace.comap Rq (inferInstance : MeasurableSpace (ℚ × Bool → ℝ)) := by
      rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
      refine iSup_le fun x => ?_
      rw [MeasurableSpace.comap_comp]
      refine Measurable.comap_le (m₁ := MeasurableSpace.comap Rq inferInstance) ?_
      refine measurable_of_rational (m := MeasurableSpace.comap Rq inferInstance)
        (fun u x => u.val.toFun x - (M u).val.toFun x) (fun u => ?_) (fun q => ?_) x
      · exact (smoothPeriodic_contDiff L u).continuous.sub (smoothPeriodic_contDiff L (M u)).continuous
      · have hc : ∀ b : Bool, Measurable[MeasurableSpace.comap Rq inferInstance]
            (fun u => Rq u (q, b)) := fun b =>
          (measurable_pi_apply (q, b)).comp (comap_measurable Rq)
        have hre : Measurable[MeasurableSpace.comap Rq inferInstance] (fun u =>
            (u.val.toFun (q : ℝ) - (M u).val.toFun (q : ℝ)).re) := hc true
        have him : Measurable[MeasurableSpace.comap Rq inferInstance] (fun u =>
            (u.val.toFun (q : ℝ) - (M u).val.toFun (q : ℝ)).im) := hc false
        have : (fun u : SmoothPeriodic L => u.val.toFun (q : ℝ) - (M u).val.toFun (q : ℝ)) =
            fun u => (((u.val.toFun (q : ℝ) - (M u).val.toFun (q : ℝ)).re : ℝ) : ℂ) +
              ((u.val.toFun (q : ℝ) - (M u).val.toFun (q : ℝ)).im : ℝ) * Complex.I := by
          funext u; exact (Complex.re_add_im _).symm
        rw [this]
        exact (Complex.measurable_ofReal.comp hre).add
          ((Complex.measurable_ofReal.comp him).mul_const _)
    have hB : smoothRestrictionSigma L O ≤
        MeasurableSpace.comap Xf (inferInstance : MeasurableSpace (D × Bool → ℝ)) := by
      rw [hobs]
      refine iSup_le fun d => ?_
      have : Measurable[MeasurableSpace.comap Xf inferInstance] (X d) :=
        (measurable_pi_apply d).comp (comap_measurable Xf)
      exact this.comap_le
    exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hq2 hA) hB

end NlsGge.Thermodynamic.GaussianLocalization
