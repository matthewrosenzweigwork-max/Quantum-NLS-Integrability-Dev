import NlsGge.InfiniteVolume.Specification.CollarEnergyLocality
import NlsGge.InfiniteVolume.Specification.GaussianClass
import NlsGge.InfiniteVolume.Specification.Exterior
import NlsGge.InfiniteVolume.Specification.KernelDefinitions
import NlsGge.InfiniteVolume.Specification.HSACarrierEqualities
import NlsGge.InfiniteVolume.Fields.LocalizationSymbols
import NlsGge.Signed.PeriodicGaussian

/-!
SP-03 (author `signed2`): residual package for conditioning on the restriction to an arbitrary open set `O`
(used with `O = r.collarPatch`).  `CMData` is imported from `CollarEnergyLocality`.
-/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ContDiff ENNReal
noncomputable section

namespace NlsGge.Specification.SP03

open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Probability
open NlsGge.Probability.Residual
open NlsGge.Thermodynamic.GaussianLocalization


/-- Covariance of two residual evaluations (after centering by the conditional expectation on
the observations) equals the inner product of the residual representers. -/
theorem residual_cov_eq_inner {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (Γ : Measure E) [IsGaussian Γ] (hcenter : ∀ L : E →L[ℝ] ℝ, (∫ x, L x ∂Γ) = 0)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (γ : Measure Ω) [IsProbabilityMeasure γ]
    {Y : Ω → E} (hY : Measurable Y) (hmap : γ.map Y = Γ)
    {D : Type*} [Countable D] (ℓd : D → E →L[ℝ] ℝ) (X : D → Ω → ℝ)
    (hX : ∀ d, Measurable (X d)) (hXY : ∀ d, X d =ᵐ[γ] fun t => ℓd d (Y t))
    (ℓ ℓ' : E →L[ℝ] ℝ) (V V' : Ω → ℝ)
    (hVY : V =ᵐ[γ] fun t => ℓ (Y t)) (hVY' : V' =ᵐ[γ] fun t => ℓ' (Y t)) :
    ∫ t, (V t - (γ[V | obsSigma X]) t) * (V' t - (γ[V' | obsSigma X]) t) ∂γ =
      inner ℝ (residualElem Γ ℓd ℓ) (residualElem Γ ℓd ℓ') := by
  have h1 := residual_ae_score Γ γ hcenter hY hmap ℓd X hX hXY ℓ V hVY
  have h2 := residual_ae_score Γ γ hcenter hY hmap ℓd X hX hXY ℓ' V' hVY'
  have hint : (∫ t, (V t - (γ[V | obsSigma X]) t) * (V' t - (γ[V' | obsSigma X]) t) ∂γ) =
      ∫ t, cameronMartinScore Γ (residualElem Γ ℓd ℓ) (Y t) *
        cameronMartinScore Γ (residualElem Γ ℓd ℓ') (Y t) ∂γ := by
    refine integral_congr_ae ?_
    filter_upwards [h1, h2] with t a b
    rw [a, b]
  rw [hint]
  have hsF := cameronMartinScore_measurable Γ (residualElem Γ ℓd ℓ)
  have hsG := cameronMartinScore_measurable Γ (residualElem Γ ℓd ℓ')
  have hmapint := integral_map (μ := γ) (φ := Y)
    (f := fun x => cameronMartinScore Γ (residualElem Γ ℓd ℓ) x *
      cameronMartinScore Γ (residualElem Γ ℓd ℓ') x) hY.aemeasurable
    (hsF.mul hsG).aestronglyMeasurable
  rw [hmap] at hmapint
  exact hmapint.symm.trans
    (NlsGge.Thermodynamic.HSACarrierProbe.score_prod_integral_eq_inner Γ hcenter _ _)


/-- Real/imaginary part of the residual `u - M u` evaluated at `j.1`. -/
def resEval (L : ℝ) (M : SmoothPeriodic L → SmoothPeriodic L) (j : ℝ × Bool)
    (u : SmoothPeriodic L) : ℝ :=
  if j.2 then (u.val.toFun j.1 - (M u).val.toFun j.1).re
  else (u.val.toFun j.1 - (M u).val.toFun j.1).im

section Package

variable {sc : ℕ → ℝ} [hS : Fact (∀ ξ : ℝ, 0 < evenSeries sc ξ)] {L : ℝ} (hL : 0 < L)
  (hsum : ∀ m : ℕ, Summable (fun n : ℤ =>
    physicalSobolevWeight L m n / evenSeries sc (physicalFrequency L n)))

/-- Real and imaginary parts of the point evaluation at `x`, as continuous real functionals. -/
def evRe (b : Bool) (x : ℝ) : GaussianHilbert (evenSeries sc) L 1 →L[ℝ] ℝ :=
  if b then Complex.reCLM.comp (Lift.pointEvalC (evenSeries sc) L 1 hL hsum x)
  else Complex.imCLM.comp (Lift.pointEvalC (evenSeries sc) L 1 hL hsum x)

/-- The collar-evaluation functionals over a set `D` of an open observation set. -/
def collarFamily (O : TopologicalSpace.Opens ℝ) (D : Set ↥(O : Set ℝ)) :
    D × Bool → (GaussianHilbert (evenSeries sc) L 1 →L[ℝ] ℝ) :=
  fun q => evRe hL hsum q.2 q.1.1.1

end Package

/-- Residual package for conditioning on the restriction to an open set `O`.  The realization
`K` is the everywhere-defined Fourier synthesis; `M` is the smooth conditional mean; all
covariances are expressed through the Cameron--Martin residual representers. -/
theorem residual_package
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (sc : ℕ → ℝ) (hsc : IsConvexReference p b sc)
    (L : ℝ) (hL : 0 < L) (O : TopologicalSpace.Opens ℝ) :
    ∃ hS : Fact (∀ ξ : ℝ, 0 < evenSeries sc ξ),
      letI : Fact (∀ ξ : ℝ, 0 < evenSeries sc ξ) := hS
      ∃ Γ : Measure (GaussianHilbert (evenSeries sc) L 1),
      ∃ K : SmoothPeriodic L → GaussianHilbert (evenSeries sc) L 1,
        IsProbabilityMeasure Γ ∧
        Measurable K ∧
        (physicalGaussianLaw p b hp hb sc hsc L hL).map K = Γ ∧
        (∀ᵐ u ∂physicalGaussianLaw p b hp hb sc hsc L hL,
          cmPhysicalCoefficients (evenSeries sc) L 1 (K u) =
            smoothFourierCoefficients L u) ∧
        ∃ hΓ : Γ.map (cmPhysicalCoefficients (evenSeries sc) L 1) =
          fourierCoordinateLaw (evenSeries sc) L,
        ∃ hG : @IsGaussian (GaussianHilbert (evenSeries sc) L 1) _ _
          (inferInstance : NormedSpace ℝ (GaussianHilbert (evenSeries sc) L 1)).toModule _ Γ,
        letI : @IsGaussian (GaussianHilbert (evenSeries sc) L 1) _ _
          (inferInstance : NormedSpace ℝ (GaussianHilbert (evenSeries sc) L 1)).toModule _ Γ := hG
        ∃ hCM : ∀ h : CameronMartinSpace Γ,
          Summable (fun n : ℤ => evenSeries sc (physicalFrequency L n) *
            ‖cmPhysicalCoefficients (evenSeries sc) L 1
              (cameronMartinInclusion Γ h) n‖ ^ 2),
        (∀ Λ : GaussianHilbert (evenSeries sc) L 1 →L[ℝ] ℝ, (∫ x, Λ x ∂Γ) = 0) ∧
        CMData (evenSeries sc) L Γ ∧
        ∃ hsum : ∀ m : ℕ, Summable (fun n : ℤ =>
            physicalSobolevWeight L m n / evenSeries sc (physicalFrequency L n)),
        ∃ D : Set ↥(O : Set ℝ), D.Countable ∧ Dense D ∧
        ∃ M : SmoothPeriodic L → SmoothPeriodic L,
          Measurable[smoothRestrictionSigma L O, borel (SmoothPeriodic L)] M ∧
          (∀ x : ℝ, Integrable (fun u : SmoothPeriodic L => u.val.toFun x)
              (physicalGaussianLaw p b hp hb sc hsc L hL) ∧
            (fun u : SmoothPeriodic L => (M u).val.toFun x) =ᵐ[
              physicalGaussianLaw p b hp hb sc hsc L hL]
              (physicalGaussianLaw p b hp hb sc hsc L hL)[
                fun u : SmoothPeriodic L => u.val.toFun x | smoothRestrictionSigma L O]) ∧
          Indep
            (MeasurableSpace.comap
              (fun u : SmoothPeriodic L => fun x : ℝ =>
                u.val.toFun x - (M u).val.toFun x)
              (inferInstance : MeasurableSpace (ℝ → ℂ)))
            (smoothRestrictionSigma L O)
            (physicalGaussianLaw p b hp hb sc hsc L hL) ∧
          IsGaussianProcess (fun (j : ℝ × Bool) (u : SmoothPeriodic L) => resEval L M j u)
            (physicalGaussianLaw p b hp hb sc hsc L hL) ∧
          (∀ j j' : ℝ × Bool,
            (∫ u, resEval L M j u * resEval L M j' u ∂physicalGaussianLaw p b hp hb sc hsc L hL) =
              inner ℝ (residualElem Γ (collarFamily hL hsum O D) (evRe hL hsum j.2 j.1))
                (residualElem Γ (collarFamily hL hsum O D) (evRe hL hsum j'.2 j'.1))) ∧
          (∀ j : ℝ × Bool, (∫ u, resEval L M j u ∂physicalGaussianLaw p b hp hb sc hsc L hL) = 0) ∧
          (∀ F G : GaussianHilbert (evenSeries sc) L 1 →L[ℝ] ℝ,
            Integrable (fun u => F (K (NlsGge.Thermodynamic.HSACarrierProbe.actualExteriorResidual L M u)))
              (physicalGaussianLaw p b hp hb sc hsc L hL) ∧
            (∫ u, F (K (NlsGge.Thermodynamic.HSACarrierProbe.actualExteriorResidual L M u))
              ∂physicalGaussianLaw p b hp hb sc hsc L hL) = 0 ∧
            (∫ u, F (K (NlsGge.Thermodynamic.HSACarrierProbe.actualExteriorResidual L M u)) *
                G (K (NlsGge.Thermodynamic.HSACarrierProbe.actualExteriorResidual L M u))
              ∂physicalGaussianLaw p b hp hb sc hsc L hL) =
              inner ℝ (residualElem Γ (collarFamily hL hsum O D) F)
                (residualElem Γ (collarFamily hL hsum O D) G)) := by
  classical
  obtain ⟨hS, Γ, K0, hprob, hK0, hmap0, hsample0, hΓ, hG, h0, h1, h2, h3⟩ :=
    physicalGaussianLaw_cameronMartin p b hp hb sc hsc L hL 1 (by norm_num)
  letI : Fact (∀ ξ : ℝ, 0 < evenSeries sc ξ) := hS
  letI : @IsGaussian (GaussianHilbert (evenSeries sc) L 1) _ _
    (inferInstance : NormedSpace ℝ (GaussianHilbert (evenSeries sc) L 1)).toModule _ Γ := hG
  have hCM : ∀ h : CameronMartinSpace Γ,
      Summable (fun n : ℤ => evenSeries sc (physicalFrequency L n) *
        ‖cmPhysicalCoefficients (evenSeries sc) L 1 (cameronMartinInclusion Γ h) n‖ ^ 2) :=
    fun h => (h2 h).1
  obtain ⟨-, hsum, -, hγprob, -, -, -, -, -⟩ := gaussian_support p b hp hb sc hsc L hL 1 (by norm_num)
  have hp₀ : 0 < p := lt_trans (by norm_num) hp
  let γ := physicalGaussianLaw p b hp hb sc hsc L hL
  haveI : IsProbabilityMeasure γ := hγprob
  let K : SmoothPeriodic L → GaussianHilbert (evenSeries sc) L 1 :=
    fun u => NlsGge.Thermodynamic.GaussianLocalization.coeffLift (evenSeries sc) L 1
      (smoothFourierCoefficients L u)
  have hKmeas : Measurable K :=
    measurable_coeffLift_comp (evenSeries sc) L 1 _ (measurable_smoothFourierCoefficients L)
  have hKcoef : ∀ᵐ u ∂γ, cmPhysicalCoefficients (evenSeries sc) L 1 (K u) =
      smoothFourierCoefficients L u := by
    filter_upwards [hsample0] with u hu
    exact cmPhysicalCoefficients_coeffLift_of_mem (evenSeries sc) L 1 ⟨K0 u, hu⟩
  have hKae : K =ᵐ[γ] K0 := by
    filter_upwards [hsample0, hKcoef] with u hu hu'
    exact cmPhysicalCoefficients_injective (evenSeries sc) L 1 (hu'.trans hu.symm)
  have hmapK : γ.map K = Γ := (Measure.map_congr hKae).trans hmap0
  have hKI : Integrable K γ := by
    have hI : Integrable id (γ.map K) := by
      rw [hmapK]
      exact (IsGaussian.memLp_two_id (μ := Γ)).integrable (by norm_num)
    exact hI.comp_measurable hKmeas
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (O : Set ℝ)
  have : Countable D := hDc.to_subtype
  refine ⟨hS, Γ, K, hprob, hKmeas, hmapK, hKcoef, hΓ, hG, hCM, h0,
    ⟨fun h => (h2 h).1, fun h => (h2 h).2.1, fun h => (h2 h).2.2, h3⟩, hsum, D, hDc, hDd, ?_⟩
  let M : SmoothPeriodic L → SmoothPeriodic L := smoothConditionalMean hp₀ hb hsc 1 hL γ K O
  let ev : ℝ → GaussianHilbert (evenSeries sc) L 1 →L[ℝ] ℂ :=
    fun x => Lift.pointEvalC (evenSeries sc) L 1 hL hsum x
  have heval : ∀ x, (fun u => ev x (K u)) =ᵐ[γ] (fun u : SmoothPeriodic L => u.val.toFun x) :=
    fun x => Lift.pointEvalC_physical_ae p b hp hb sc hsc L hL 1 hsum K hKcoef x
  have hint : ∀ x, Integrable (fun u : SmoothPeriodic L => u.val.toFun x) γ := fun x =>
    ((ev x).integrable_comp hKI).congr (heval x)
  have hcond : ∀ x : ℝ, (fun u => (M u).val.toFun x) =ᵐ[γ]
      γ[fun u : SmoothPeriodic L => u.val.toFun x | smoothRestrictionSigma L O] := by
    intro x
    let H : SmoothPeriodic L → GaussianHilbert (evenSeries sc) L 1 :=
      γ[K | smoothRestrictionSigma L O]
    have heq : (fun u => (M u).val.toFun x) = fun u => ev x (H u) := by
      funext u
      exact hilbertSmooth_eval hp₀ hb hsc 1 hL hsum x (H u)
    rw [heq]
    exact ((ev x).comp_condExp_comm hKI).trans (condExp_congr_ae (heval x))
  let fD : D → SmoothPeriodic L → ℂ := fun d u => u.val.toFun d.1.1
  let part : Bool → ℂ → ℝ := fun b z => if b then z.re else z.im
  let evR : Bool → ℝ → GaussianHilbert (evenSeries sc) L 1 →L[ℝ] ℝ :=
    fun b x => if b then Complex.reCLM.comp (ev x) else Complex.imCLM.comp (ev x)
  have hevR : ∀ b x, evR b x = evRe hL hsum b x := fun b x => rfl
  let X : D × Bool → SmoothPeriodic L → ℝ := fun p u => part p.2 (fD p.1 u)
  let ℓd : D × Bool → GaussianHilbert (evenSeries sc) L 1 →L[ℝ] ℝ := fun p => evR p.2 p.1.1.1
  have hℓd : ℓd = collarFamily hL hsum O D := rfl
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
  have hobs : smoothRestrictionSigma L O = obsSigma X := by
    unfold smoothRestrictionSigma
    rw [NlsGge.Probability.Lift.observedSigma_eq_iSup_eval_dense L O D hDc hDd]
    exact (obsSigma_re_im fD).symm
  let J : Type := ℝ × Bool
  let V : J → SmoothPeriodic L → ℝ := fun q u => part q.2 (u.val.toFun q.1)
  have hV : ∀ j, Measurable (V j) := fun j => (hpart j.2).comp (hevcont _)
  have hVY : ∀ j, V j =ᵐ[γ] fun u => evR j.2 j.1 (K u) := by
    intro j
    filter_upwards [heval j.1] with u hu
    change part j.2 (u.val.toFun j.1) = evR j.2 j.1 (K u)
    rw [← hu, hpartev]
  obtain ⟨hGP, hmean, hInd⟩ := residual_gaussian_indep_of Γ γ hG h0 hKmeas hmapK ℓd X hX hXY
    (fun j => evR j.2 j.1) V hV hVY
  let Rr : J → SmoothPeriodic L → ℝ := fun j u => resEval L M j u
  have hle := smoothRestrictionSigma_le L O
  have hZR : ∀ j : J, (fun u => V j u - (γ[V j | obsSigma X]) u) =ᵐ[γ] Rr j := by
    intro j
    obtain ⟨x, b⟩ := j
    have hm : γ[V (x, b) | obsSigma X] = γ[V (x, b) | smoothRestrictionSigma L O] := by
      rw [hobs]
    have hcb : (fun u => part b ((γ[fun u : SmoothPeriodic L => u.val.toFun x |
        smoothRestrictionSigma L O]) u)) =ᵐ[γ] γ[V (x, b) | smoothRestrictionSigma L O] := by
      cases b
      · exact condExp_im_ae γ hle _ (hint x)
      · exact condExp_re_ae γ hle _ (hint x)
    rw [hm]
    filter_upwards [hcb, hcond x] with u h1 h2
    rw [← h1]
    show part b (u.val.toFun x) - part b ((γ[fun u : SmoothPeriodic L => u.val.toFun x |
      smoothRestrictionSigma L O]) u) = resEval L M (x, b) u
    rw [← h2]
    cases b <;> simp [part, resEval]
  have hGP' : IsGaussianProcess Rr γ := hGP.congr hZR
  refine ⟨M, measurable_smoothConditionalMean hp₀ hb hsc 1 hL γ K O, fun x => ⟨hint x, hcond x⟩, ?_,
    hGP', ?_, ?_, ?_⟩
  · -- independence of residual field and observations
    let Xf : SmoothPeriodic L → (D × Bool → ℝ) := fun w d => X d w
    let Zf : SmoothPeriodic L → (J → ℝ) := fun w j => V j w - (γ[V j | obsSigma X]) w
    let Zq : SmoothPeriodic L → (ℚ × Bool → ℝ) := fun w qb => Zf w ((qb.1 : ℝ), qb.2)
    let Rq : SmoothPeriodic L → (ℚ × Bool → ℝ) := fun w qb => Rr ((qb.1 : ℝ), qb.2) w
    have hq : IndepFun Zq Xf γ :=
      hInd.comp (φ := fun g : J → ℝ => fun qb : ℚ × Bool => g ((qb.1 : ℝ), qb.2)) (ψ := id)
        (measurable_pi_iff.mpr fun qb => measurable_pi_apply _) measurable_id
    have hae : Zq =ᵐ[γ] Rq := by
      have : ∀ qb : ℚ × Bool, ∀ᵐ w ∂γ, Zq w qb = Rq w qb := fun qb => hZR ((qb.1 : ℝ), qb.2)
      filter_upwards [ae_all_iff.mpr this] with w hw using funext hw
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
  · -- covariance of two residual evaluations
    intro j j'
    have hc := residual_cov_eq_inner Γ h0 γ hKmeas hmapK ℓd X hX hXY (evR j.2 j.1) (evR j'.2 j'.1)
      (V j) (V j') (hVY j) (hVY j')
    refine Eq.trans ?_ hc
    refine integral_congr_ae ?_
    filter_upwards [hZR j, hZR j'] with u a c'
    rw [a, c']
  · intro j
    have := hmean j
    rw [← this]
    exact (integral_congr_ae (hZR j)).symm
  · intro F G
    have hRF : ∀ F : GaussianHilbert (evenSeries sc) L 1 →L[ℝ] ℝ,
        (fun u => F (K (NlsGge.Thermodynamic.HSACarrierProbe.actualExteriorResidual L M u))) =ᵐ[γ]
          fun u => F (K u) - (γ[fun u => F (K u) | obsSigma X]) u := by
      intro F
      have hH : ∀ u, smoothFourierCoefficients L (NlsGge.Thermodynamic.HSACarrierProbe.actualExteriorResidual L M u) =
          smoothFourierCoefficients L u - cmPhysicalCoefficients (evenSeries sc) L 1
            ((γ[K | smoothRestrictionSigma L O]) u) := by
        intro u
        rw [NlsGge.Thermodynamic.GaussianLocalization.smoothFourierCoefficients_sub L u (M u)
          (NlsGge.Thermodynamic.HSACarrierProbe.actualExteriorResidual L M u) (fun x => rfl),
          smoothConditionalMean_fourier hp₀ hb hsc 1 hL γ K O u]
      have hmemae : ∀ᵐ u ∂γ,
          (smoothFourierCoefficients L u - cmPhysicalCoefficients (evenSeries sc) L 1
            ((γ[K | smoothRestrictionSigma L O]) u)) ∈
            Set.range (cmPhysicalCoefficients (evenSeries sc) L 1) ∧
          cmPhysicalCoefficients (evenSeries sc) L 1 (K u - (γ[K | smoothRestrictionSigma L O]) u) =
            smoothFourierCoefficients L u - cmPhysicalCoefficients (evenSeries sc) L 1
              ((γ[K | smoothRestrictionSigma L O]) u) := by
        filter_upwards [hKcoef] with u hu
        have hsub : cmPhysicalCoefficients (evenSeries sc) L 1
            (K u - (γ[K | smoothRestrictionSigma L O]) u) =
            cmPhysicalCoefficients (evenSeries sc) L 1 (K u) -
              cmPhysicalCoefficients (evenSeries sc) L 1
                ((γ[K | smoothRestrictionSigma L O]) u) := rfl
        refine ⟨⟨K u - (γ[K | smoothRestrictionSigma L O]) u, ?_⟩, ?_⟩ <;> rw [hsub, hu]
      have hRae : (fun u => K (NlsGge.Thermodynamic.HSACarrierProbe.actualExteriorResidual L M u))
          =ᵐ[γ] fun u => K u - (γ[K | smoothRestrictionSigma L O]) u := by
        filter_upwards [hmemae] with u hu
        apply cmPhysicalCoefficients_injective (evenSeries sc) L 1
        have hcl := cmPhysicalCoefficients_coeffLift_of_mem (evenSeries sc) L 1
          (z := smoothFourierCoefficients L
            (NlsGge.Thermodynamic.HSACarrierProbe.actualExteriorResidual L M u))
          (by rw [hH u]; exact hu.1)
        show cmPhysicalCoefficients (evenSeries sc) L 1
          (NlsGge.Thermodynamic.GaussianLocalization.coeffLift (evenSeries sc) L 1
            (smoothFourierCoefficients L
              (NlsGge.Thermodynamic.HSACarrierProbe.actualExteriorResidual L M u))) = _
        rw [hcl, hH u, hu.2]
      filter_upwards [hRae, F.comp_condExp_comm hKI] with u h1 h2
      rw [← hobs] at *
      have h1' : K (NlsGge.Thermodynamic.HSACarrierProbe.actualExteriorResidual L M u) =
          K u - (γ[K | smoothRestrictionSigma L O]) u := h1
      show F (K (NlsGge.Thermodynamic.HSACarrierProbe.actualExteriorResidual L M u)) =
        F (K u) - (γ[fun u => F (K u) | smoothRestrictionSigma L O]) u
      rw [h1', map_sub]
      exact congrArg (fun t => F (K u) - t) h2
    obtain ⟨hGPF, hmeanF, -⟩ := residual_gaussian_indep_of Γ γ hG h0 hKmeas hmapK ℓd X hX hXY
      (fun F : GaussianHilbert (evenSeries sc) L 1 →L[ℝ] ℝ => F) (fun F u => F (K u))
      (fun F => F.continuous.measurable.comp hKmeas) (fun F => Filter.EventuallyEq.rfl)
    refine ⟨?_, ?_, ?_⟩
    · have hI1 : Integrable (fun u => F (K u)) γ := F.integrable_comp hKI
      exact (hI1.sub integrable_condExp).congr (hRF F).symm
    · rw [integral_congr_ae (hRF F)]
      exact hmeanF F
    · have hc := residual_cov_eq_inner Γ h0 γ hKmeas hmapK ℓd X hX hXY F G
        (fun u => F (K u)) (fun u => G (K u)) Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl
      refine Eq.trans ?_ hc
      refine integral_congr_ae ?_
      filter_upwards [hRF F, hRF G] with u a c'
      rw [a, c']

end NlsGge.Specification.SP03

