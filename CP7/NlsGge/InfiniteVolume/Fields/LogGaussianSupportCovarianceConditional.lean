import NlsGge.InfiniteVolume.Fields.LogGaussianSupportCovarianceCoefficients
import NlsGge.InfiniteVolume.Fields.SmoothTopology

/-! ST-08 conditional covariance block (hard-chain): residual localized energies and tails.


statement.lean, conditional block): a smooth-field-valued conditional mean `M`, measurable for the
actual observation σ-field `observedSigma L O`, whose evaluations are versions of the Gaussian
conditional expectations, and independence of the centered fluctuation `u - M u` from the
observations.  These are explicit hypotheses (ST-07 is not certified), never axioms.  The only
other input `hloc` (finite local first moments of the field) is discharged for the physical
Gaussian in `LogGaussianSupportCovariancePhysical.lean`.

Source: proof:ST-08, last paragraph ("The Gaussian orthogonal projection argument in Lemma ST-07
bounds conditional covariances by the original covariance, including after projection by
`1-P_R`").  Lean route: each localized Fourier coefficient of `u` splits as the coefficient of the
centered fluctuation (independent of the observations, mean zero) plus the coefficient of `M u`
(observation-measurable); Pythagoras for independent summands bounds the residual second moment by
the original one, coefficient by coefficient, hence for every nonnegative weighting (full energy
and the tail `1-P_R`).  Independence then makes the conditional expectation of the residual energy
equal to its expectation. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section
namespace NlsGge.Thermodynamic.LogCovariance
open NlsGge.InfiniteVolume NlsGge.Signed.Periodic NlsGge.Thermodynamic.LogGaussianLocalization

theorem continuous_eval (L x : ℝ) : Continuous fun u : SmoothPeriodic L => u.val.toFun x :=
  (smoothPeriodic_continuous_eval L).comp (continuous_id.prodMk continuous_const)

theorem continuous_field (L : ℝ) (u : SmoothPeriodic L) : Continuous u.val.toFun :=
  (smoothPeriodic_contDiff L u).continuous

/-- The actual observation σ-field is a sub-σ-field of the Borel σ-field of smooth fields. -/
theorem observedSigma_le (L : ℝ) (O : TopologicalSpace.Opens ℝ) :
    observedSigma L O ≤ (inferInstance : MeasurableSpace (SmoothPeriodic L)) := by
  unfold observedSigma
  exact ((SmoothField.continuous_restrict (show O ≤ ⊤ from le_top)).comp
    continuous_subtype_val).measurable.comap_le

/-- The approved statements write the target σ-field of `M` as `borel (SmoothPeriodic L)`; it is
the ambient (subtype) Borel structure. -/
theorem measurable_mean {L : ℝ} {O : TopologicalSpace.Opens ℝ}
    {M : SmoothPeriodic L → SmoothPeriodic L}
    (hM : Measurable[observedSigma L O, borel (SmoothPeriodic L)] M) :
    @Measurable _ _ (observedSigma L O) (inferInstance : MeasurableSpace (SmoothPeriodic L)) M := by
  rwa [@BorelSpace.measurable_eq (SmoothPeriodic L) _ _ _]

theorem measurable_mean_eval {L : ℝ} {O : TopologicalSpace.Opens ℝ}
    {M : SmoothPeriodic L → SmoothPeriodic L}
    (hM : Measurable[observedSigma L O, borel (SmoothPeriodic L)] M) (x : ℝ) :
    Measurable[observedSigma L O] fun u => (M u).val.toFun x :=
  (continuous_eval L x).measurable.comp (measurable_mean hM)

theorem measurable_mean_eval_ambient {L : ℝ} {O : TopologicalSpace.Opens ℝ}
    {M : SmoothPeriodic L → SmoothPeriodic L}
    (hM : Measurable[observedSigma L O, borel (SmoothPeriodic L)] M) (x : ℝ) :
    Measurable fun u : SmoothPeriodic L => (M u).val.toFun x :=
  (measurable_mean_eval hM x).mono (observedSigma_le L O) le_rfl

theorem measurable_residual_eval {L : ℝ} {O : TopologicalSpace.Opens ℝ}
    {M : SmoothPeriodic L → SmoothPeriodic L}
    (hM : Measurable[observedSigma L O, borel (SmoothPeriodic L)] M) (x : ℝ) :
    Measurable fun u : SmoothPeriodic L => u.val.toFun x - (M u).val.toFun x :=
  (continuous_eval L x).measurable.sub (measurable_mean_eval_ambient hM x)

/-- The σ-field of the centered fluctuation (as in ST-07) is a sub-σ-field. -/
theorem residualSigma_le {L : ℝ} {O : TopologicalSpace.Opens ℝ}
    {M : SmoothPeriodic L → SmoothPeriodic L}
    (hM : Measurable[observedSigma L O, borel (SmoothPeriodic L)] M) :
    MeasurableSpace.comap
        (fun u : SmoothPeriodic L => fun x : ℝ => u.val.toFun x - (M u).val.toFun x)
        (inferInstance : MeasurableSpace (ℝ → ℂ)) ≤
      (inferInstance : MeasurableSpace (SmoothPeriodic L)) :=
  (measurable_pi_iff.mpr fun x => measurable_residual_eval hM x).comap_le

/-- Joint measurability of a random continuous field shifted by `h`, sample first. -/
theorem measurable_shift_uncurry {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ → ℂ)
    (hXm : ∀ x, Measurable fun ω => X ω x) (hXc : ∀ ω, Continuous (X ω)) (h : ℝ) :
    Measurable (fun p : Ω × ℝ => ‖X p.1 (p.2 + h)‖ₑ) :=
  ((measurable_field_uncurry X hXm hXc).comp
    ((measurable_snd.add_const h).prodMk measurable_fst)).enorm

/-- L¹ contraction of the conditional mean at each point. -/
theorem lintegral_mean_eval_le {L : ℝ} (γ : Measure (SmoothPeriodic L))
    {O : TopologicalSpace.Opens ℝ} {M : SmoothPeriodic L → SmoothPeriodic L}
    (hcond : ∀ x : ℝ, Integrable (fun u : SmoothPeriodic L => u.val.toFun x) γ ∧
      (fun u => (M u).val.toFun x) =ᵐ[γ]
        γ[fun u : SmoothPeriodic L => u.val.toFun x | observedSigma L O]) (y : ℝ) :
    ∫⁻ u, ‖(M u).val.toFun y‖ₑ ∂γ ≤ ∫⁻ u, ‖u.val.toFun y‖ₑ ∂γ := by
  calc ∫⁻ u, ‖(M u).val.toFun y‖ₑ ∂γ
      = ∫⁻ u, ‖(γ[fun u : SmoothPeriodic L => u.val.toFun y | observedSigma L O]) u‖ₑ ∂γ :=
        lintegral_congr_ae ((hcond y).2.mono fun u hu => congrArg (‖·‖ₑ) hu)
    _ = eLpNorm (γ[fun u : SmoothPeriodic L => u.val.toFun y | observedSigma L O]) 1 γ :=
        (eLpNorm_one_eq_lintegral_enorm integrable_condExp.aestronglyMeasurable).symm
    _ ≤ eLpNorm (fun u : SmoothPeriodic L => u.val.toFun y) 1 γ :=
        eLpNorm_condExp_le_eLpNorm _ le_rfl
    _ = ∫⁻ u, ‖u.val.toFun y‖ₑ ∂γ :=
        eLpNorm_one_eq_lintegral_enorm (continuous_eval L y).aestronglyMeasurable

/-- Per-coefficient conditional-covariance comparison (scalar Gaussian projection bound). -/
theorem residual_coeff_sq_le {L : ℝ} (γ : Measure (SmoothPeriodic L)) [IsProbabilityMeasure γ]
    (O : TopologicalSpace.Opens ℝ) (M : SmoothPeriodic L → SmoothPeriodic L)
    (hM : Measurable[observedSigma L O, borel (SmoothPeriodic L)] M)
    (hcond : ∀ x : ℝ, Integrable (fun u : SmoothPeriodic L => u.val.toFun x) γ ∧
      (fun u => (M u).val.toFun x) =ᵐ[γ]
        γ[fun u : SmoothPeriodic L => u.val.toFun x | observedSigma L O])
    (hind : Indep (MeasurableSpace.comap
        (fun u : SmoothPeriodic L => fun x : ℝ => u.val.toFun x - (M u).val.toFun x)
        (inferInstance : MeasurableSpace (ℝ → ℂ))) (observedSigma L O) γ)
    (hloc : ∀ K : Set ℝ, IsCompact K → ∀ h : ℝ,
      ∫⁻ u, (∫⁻ x in K, ‖u.val.toFun (x + h)‖ₑ) ∂γ < ⊤)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hχc : HasCompactSupport χ) (T h : ℝ) (n : ℤ) :
    ∫⁻ u, (‖cellFourierCoeff T (localizedField χ h
        (fun x => u.val.toFun x - (M u).val.toFun x)) n‖₊ : ℝ≥0∞) ^ 2 ∂γ ≤
      ∫⁻ u, (‖cellFourierCoeff T (localizedField χ h u.val.toFun) n‖₊ : ℝ≥0∞) ^ 2 ∂γ := by
  set D : SmoothPeriodic L → ℝ → ℂ := fun u x => u.val.toFun x - (M u).val.toFun x with hDdef
  have hDc : ∀ u, Continuous (D u) := fun u =>
    (continuous_field L u).sub (continuous_field L (M u))
  have hMc : ∀ u, Continuous (M u).val.toFun := fun u => continuous_field L (M u)
  -- integrability of the conditional mean evaluations
  have hMint : ∀ y, Integrable (fun u => (M u).val.toFun y) γ := fun y =>
    integrable_condExp.congr (hcond y).2.symm
  have hD0 : ∀ y, ∫ u, D u y ∂γ = 0 := by
    intro y
    simp only [hDdef]
    rw [integral_sub (hcond y).1 (hMint y), integral_congr_ae (hcond y).2,
      integral_condExp (observedSigma_le L O), sub_self]
  have hDloc : ∀ K : Set ℝ, IsCompact K → ∀ h' : ℝ,
      ∫⁻ u, (∫⁻ x in K, ‖D u (x + h')‖ₑ) ∂γ < ⊤ := by
    intro K hK h'
    have hA := hloc K hK h'
    have hm1 := measurable_shift_uncurry (fun u : SmoothPeriodic L => u.val.toFun)
      (fun x => (continuous_eval L x).measurable) (continuous_field L) h'
    have hm2 := measurable_shift_uncurry (fun u => (M u).val.toFun)
      (measurable_mean_eval_ambient hM) hMc h'
    have hswap : ∫⁻ u, (∫⁻ x in K, ‖(M u).val.toFun (x + h')‖ₑ) ∂γ ≤
        ∫⁻ u, (∫⁻ x in K, ‖u.val.toFun (x + h')‖ₑ) ∂γ := by
      calc ∫⁻ u, (∫⁻ x in K, ‖(M u).val.toFun (x + h')‖ₑ) ∂γ
          = ∫⁻ x in K, (∫⁻ u, ‖(M u).val.toFun (x + h')‖ₑ ∂γ) :=
            lintegral_lintegral_swap hm2.aemeasurable
        _ ≤ ∫⁻ x in K, (∫⁻ u, ‖u.val.toFun (x + h')‖ₑ ∂γ) :=
            lintegral_mono fun x => lintegral_mean_eval_le γ hcond (x + h')
        _ = ∫⁻ u, (∫⁻ x in K, ‖u.val.toFun (x + h')‖ₑ) ∂γ :=
            (lintegral_lintegral_swap hm1.aemeasurable).symm
    calc ∫⁻ u, (∫⁻ x in K, ‖D u (x + h')‖ₑ) ∂γ
        ≤ ∫⁻ u, ((∫⁻ x in K, ‖u.val.toFun (x + h')‖ₑ) +
            ∫⁻ x in K, ‖(M u).val.toFun (x + h')‖ₑ) ∂γ := by
          refine lintegral_mono fun u => ?_
          calc ∫⁻ x in K, ‖D u (x + h')‖ₑ
              ≤ ∫⁻ x in K, (‖u.val.toFun (x + h')‖ₑ + ‖(M u).val.toFun (x + h')‖ₑ) :=
                lintegral_mono fun x => enorm_sub_le
            _ = _ := lintegral_add_left ((continuous_field L u).comp
                (continuous_id.add continuous_const)).measurable.enorm _
      _ = (∫⁻ u, (∫⁻ x in K, ‖u.val.toFun (x + h')‖ₑ) ∂γ) +
            ∫⁻ u, (∫⁻ x in K, ‖(M u).val.toFun (x + h')‖ₑ) ∂γ :=
          lintegral_add_left (hm1.lintegral_prod_right') _
      _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hA, lt_of_le_of_lt hswap hA⟩
  obtain ⟨hYi, hY0⟩ := localizedCoeff_integrable_mean_zero γ D
    (fun x => measurable_residual_eval hM x) hDc hD0 hDloc hχ hχc T h n
  -- measurability for the two independent σ-fields
  have hY : Measurable[MeasurableSpace.comap
        (fun u : SmoothPeriodic L => fun x : ℝ => u.val.toFun x - (M u).val.toFun x)
        (inferInstance : MeasurableSpace (ℝ → ℂ))]
      (fun u => cellFourierCoeff T (localizedField χ h (D u)) n) :=
    @measurable_localizedCoeff (SmoothPeriodic L) (MeasurableSpace.comap
        (fun u : SmoothPeriodic L => fun x : ℝ => u.val.toFun x - (M u).val.toFun x)
        (inferInstance : MeasurableSpace (ℝ → ℂ))) D
      (fun x => (measurable_pi_apply (X := fun _ : ℝ => ℂ) x).comp
        (comap_measurable (m := (inferInstance : MeasurableSpace (ℝ → ℂ)))
          (fun u : SmoothPeriodic L => fun x : ℝ => u.val.toFun x - (M u).val.toFun x)))
      hDc χ hχ T h n
  have hZ : Measurable[observedSigma L O]
      (fun u => cellFourierCoeff T (localizedField χ h (M u).val.toFun) n) :=
    @measurable_localizedCoeff (SmoothPeriodic L) (observedSigma L O)
      (fun u => (M u).val.toFun) (measurable_mean_eval hM) hMc χ hχ T h n
  have key := lintegral_sq_le_of_indep γ (residualSigma_le hM) (observedSigma_le L O) hind
    hY hZ hYi hY0
  have hsum : ∀ u : SmoothPeriodic L,
      cellFourierCoeff T (localizedField χ h (D u)) n +
        cellFourierCoeff T (localizedField χ h (M u).val.toFun) n =
      cellFourierCoeff T (localizedField χ h u.val.toFun) n := fun u =>
    cellFourierCoeff_localized_sub_add hχ hχc T h n (continuous_field L u) (hMc u)
  simp only [hsum] at key
  simpa only [enorm_eq_nnnorm] using key

end NlsGge.Thermodynamic.LogCovariance
