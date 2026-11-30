import NlsGge.InfiniteVolume.Fields.LogGaussianSupportCovarianceConditional

/-! ST-08 conditional covariance block (hard-chain): exported interface.

Residual (conditionally centered) localized energies and frequency tails, in the exact forms of the

almost-sure finiteness, integrability of the `.toReal` value, and the a.e. bound of its conditional
expectation given `observedSigma L O` by the SAME constant that bounds the unconditional
expectation.  Hypotheses `hM, hcond, hind` are verbatim sub-conclusions of the approved ST-07
conditional block; `hloc` is discharged for the physical Gaussian in
`LogGaussianSupportCovariancePhysical.lean`.  Arbitrary positive weight `w` (in particular
`logSobolevWeight S hS q` for every real `q`), arbitrary finite tuples. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section
namespace NlsGge.Thermodynamic.LogCovariance
open NlsGge.InfiniteVolume NlsGge.Signed.Periodic NlsGge.Thermodynamic.LogGaussianLocalization

/-- Weighted comparison: every nonnegative weighting of the localized coefficients. -/
theorem residual_weighted_le {L : ℝ} (γ : Measure (SmoothPeriodic L)) [IsProbabilityMeasure γ]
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
    {k : ℕ} (χ : Fin k → ℝ → ℝ) (hχ : ∀ i, Continuous (χ i))
    (hχc : ∀ i, HasCompactSupport (χ i)) (T h : Fin k → ℝ) (a : Fin k → ℤ → ℝ≥0∞) :
    ∫⁻ u, ∑ i : Fin k, ∑' n : ℤ, a i n * (‖cellFourierCoeff (T i) (localizedField (χ i) (h i)
        (fun x => u.val.toFun x - (M u).val.toFun x)) n‖₊ : ℝ≥0∞) ^ 2 ∂γ ≤
      ∫⁻ u, ∑ i : Fin k, ∑' n : ℤ, a i n * (‖cellFourierCoeff (T i) (localizedField (χ i) (h i)
        u.val.toFun) n‖₊ : ℝ≥0∞) ^ 2 ∂γ := by
  have hm : ∀ (X : SmoothPeriodic L → ℝ → ℂ), (∀ x, Measurable fun u => X u x) →
      (∀ u, Continuous (X u)) → ∀ i n, Measurable fun u =>
        a i n * (‖cellFourierCoeff (T i) (localizedField (χ i) (h i) (X u)) n‖₊ : ℝ≥0∞) ^ 2 :=
    fun X hXm hXc i n => measurable_const.mul
      ((measurable_localizedCoeff X hXm hXc (hχ i) (T i) (h i) n).nnnorm.coe_nnreal_ennreal.pow_const 2)
  have hR := hm (fun u x => u.val.toFun x - (M u).val.toFun x)
    (measurable_residual_eval hM) (fun u => (continuous_field L u).sub (continuous_field L (M u)))
  have hU := hm (fun u => u.val.toFun) (fun x => (continuous_eval L x).measurable)
    (continuous_field L)
  rw [lintegral_finsetSum _ fun i _ => Measurable.tsum fun n => hR i n,
    lintegral_finsetSum _ fun i _ => Measurable.tsum fun n => hU i n]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [lintegral_tsum fun n => (hR i n).aemeasurable, lintegral_tsum fun n => (hU i n).aemeasurable]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [lintegral_const_mul _ ((measurable_localizedCoeff _ (measurable_residual_eval hM)
      (fun u => (continuous_field L u).sub (continuous_field L (M u))) (hχ i) (T i) (h i)
      n).nnnorm.coe_nnreal_ennreal.pow_const 2),
    lintegral_const_mul _ ((measurable_localizedCoeff _ (fun x => (continuous_eval L x).measurable)
      (continuous_field L) (hχ i) (T i) (h i) n).nnnorm.coe_nnreal_ennreal.pow_const 2)]
  exact mul_le_mul_right (residual_coeff_sq_le γ O M hM hcond hind hloc (hχ i) (hχc i)
    (T i) (h i) n) _

/-- Conditional bound for every nonnegative weighting, with the SAME constant. -/
theorem residual_weighted_conditional {L : ℝ} (γ : Measure (SmoothPeriodic L))
    [IsProbabilityMeasure γ]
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
    {k : ℕ} (χ : Fin k → ℝ → ℝ) (hχ : ∀ i, Continuous (χ i))
    (hχc : ∀ i, HasCompactSupport (χ i)) (T h : Fin k → ℝ) (a : Fin k → ℤ → ℝ≥0∞)
    (C : ℝ) (hC : 0 ≤ C)
    (hE : ∫⁻ u, ∑ i : Fin k, ∑' n : ℤ, a i n * (‖cellFourierCoeff (T i)
        (localizedField (χ i) (h i) u.val.toFun) n‖₊ : ℝ≥0∞) ^ 2 ∂γ ≤ ENNReal.ofReal C) :
    (∀ᵐ u ∂γ, (∑ i : Fin k, ∑' n : ℤ, a i n * (‖cellFourierCoeff (T i)
        (localizedField (χ i) (h i) (fun x => u.val.toFun x - (M u).val.toFun x)) n‖₊ : ℝ≥0∞) ^ 2)
          < ⊤) ∧
    Integrable (fun v : SmoothPeriodic L => (∑ i : Fin k, ∑' n : ℤ, a i n * (‖cellFourierCoeff (T i)
        (localizedField (χ i) (h i) (fun x => v.val.toFun x - (M v).val.toFun x)) n‖₊ : ℝ≥0∞) ^ 2).toReal)
        γ ∧
    (∀ᵐ u ∂γ, γ[fun v : SmoothPeriodic L => (∑ i : Fin k, ∑' n : ℤ, a i n *
        (‖cellFourierCoeff (T i) (localizedField (χ i) (h i)
          (fun x => v.val.toFun x - (M v).val.toFun x)) n‖₊ : ℝ≥0∞) ^ 2).toReal |
            observedSigma L O] u ≤ C) := by
  set F : SmoothPeriodic L → ℝ≥0∞ := fun v => ∑ i : Fin k, ∑' n : ℤ, a i n *
    (‖cellFourierCoeff (T i) (localizedField (χ i) (h i)
      (fun x => v.val.toFun x - (M v).val.toFun x)) n‖₊ : ℝ≥0∞) ^ 2 with hF
  have hFm : Measurable F := measurable_weightedCoeffSum _ (measurable_residual_eval hM)
    (fun u => (continuous_field L u).sub (continuous_field L (M u))) χ hχ T h a
  have hFR : Measurable[MeasurableSpace.comap
        (fun u : SmoothPeriodic L => fun x : ℝ => u.val.toFun x - (M u).val.toFun x)
        (inferInstance : MeasurableSpace (ℝ → ℂ))] F :=
    @measurable_weightedCoeffSum (SmoothPeriodic L) (MeasurableSpace.comap
        (fun u : SmoothPeriodic L => fun x : ℝ => u.val.toFun x - (M u).val.toFun x)
        (inferInstance : MeasurableSpace (ℝ → ℂ))) _
      (fun x => (measurable_pi_apply (X := fun _ : ℝ => ℂ) x).comp
        (comap_measurable (m := (inferInstance : MeasurableSpace (ℝ → ℂ)))
          (fun u : SmoothPeriodic L => fun x : ℝ => u.val.toFun x - (M u).val.toFun x)))
      (fun u => (continuous_field L u).sub (continuous_field L (M u))) k χ hχ T h a
  have hle : ∫⁻ u, F u ∂γ ≤ ENNReal.ofReal C :=
    (residual_weighted_le γ O M hM hcond hind hloc χ hχ hχc T h a).trans hE
  have hne : ∫⁻ u, F u ∂γ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hae : ∀ᵐ u ∂γ, F u < ⊤ := ae_lt_top hFm hne
  refine ⟨hae, integrable_toReal_of_lintegral_ne_top hFm.aemeasurable hne, ?_⟩
  have hsm : StronglyMeasurable[MeasurableSpace.comap
        (fun u : SmoothPeriodic L => fun x : ℝ => u.val.toFun x - (M u).val.toFun x)
        (inferInstance : MeasurableSpace (ℝ → ℂ))] (fun v => (F v).toReal) :=
    hFR.ennreal_toReal.stronglyMeasurable
  have hce := condExp_indep_eq (residualSigma_le hM) (observedSigma_le L O) hsm hind
  have hint : ∫ v, (F v).toReal ∂γ ≤ C := by
    rw [integral_toReal hFm.aemeasurable hae]
    calc (∫⁻ u, F u ∂γ).toReal ≤ (ENNReal.ofReal C).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
      _ = C := ENNReal.toReal_ofReal hC
  filter_upwards [hce] with u hu
  rw [hu]
  exact hint

/-- ST-08 conditional clauses for the localized energy, in the exact approved form. -/
theorem residual_localizedEnergy_conditional {L : ℝ} (γ : Measure (SmoothPeriodic L))
    [IsProbabilityMeasure γ]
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
    {k : ℕ} (χ : Fin k → ℝ → ℝ) (hχ : ∀ i, Continuous (χ i))
    (hχc : ∀ i, HasCompactSupport (χ i)) (T h : Fin k → ℝ) (w : PositiveWeight)
    (C : ℝ) (hC : 0 ≤ C)
    (hE : (∫⁻ u : SmoothPeriodic L,
      ∑ i : Fin k, localizedEnergy w (T i) (χ i) (h i) u.val.toFun ∂γ) ≤ ENNReal.ofReal C) :
    (∀ᵐ u ∂γ,
      (∑ i : Fin k, localizedEnergy w (T i) (χ i) (h i)
        (fun x => u.val.toFun x - (M u).val.toFun x)) < ⊤) ∧
    Integrable (fun v : SmoothPeriodic L =>
      (∑ i : Fin k, localizedEnergy w (T i) (χ i) (h i)
        (fun x => v.val.toFun x - (M v).val.toFun x)).toReal) γ ∧
    (∀ᵐ u ∂γ,
      γ[fun v : SmoothPeriodic L =>
        (∑ i : Fin k, localizedEnergy w (T i) (χ i) (h i)
          (fun x => v.val.toFun x - (M v).val.toFun x)).toReal |
            observedSigma L O] u ≤ C) :=
  residual_weighted_conditional γ O M hM hcond hind hloc χ hχ hχc T h
    (fun i n => ENNReal.ofReal (w.toFun (freq (T i) n))) C hC hE

/-- The frequency tail as a weighted coefficient series. -/
theorem localizedTail_eq (w : PositiveWeight) (T R : ℝ) (χ : ℝ → ℝ) (h : ℝ) (f : ℝ → ℂ) :
    localizedTail w T R χ h f = ∑' n : ℤ, (if R < |freq T n| then
      ENNReal.ofReal (w.toFun (freq T n)) else 0) *
        (‖cellFourierCoeff T (localizedField χ h f) n‖₊ : ℝ≥0∞) ^ 2 := by
  unfold localizedTail
  refine tsum_congr fun n => ?_
  split_ifs <;> simp

/-- ST-08 conditional clauses for the tail `1 - P_R`, in the exact approved form. -/
theorem residual_localizedTail_conditional {L : ℝ} (γ : Measure (SmoothPeriodic L))
    [IsProbabilityMeasure γ]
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
    {k : ℕ} (χ : Fin k → ℝ → ℝ) (hχ : ∀ i, Continuous (χ i))
    (hχc : ∀ i, HasCompactSupport (χ i)) (T h : Fin k → ℝ) (w : PositiveWeight)
    (R B : ℝ) (hB : 0 ≤ B)
    (hE : (∫⁻ u : SmoothPeriodic L,
      ∑ i : Fin k, localizedTail w (T i) R (χ i) (h i) u.val.toFun ∂γ) ≤ ENNReal.ofReal B) :
    Integrable (fun v : SmoothPeriodic L =>
      (∑ i : Fin k, localizedTail w (T i) R (χ i) (h i)
        (fun x => v.val.toFun x - (M v).val.toFun x)).toReal) γ ∧
    (∀ᵐ u ∂γ,
      γ[fun v : SmoothPeriodic L =>
        (∑ i : Fin k, localizedTail w (T i) R (χ i) (h i)
          (fun x => v.val.toFun x - (M v).val.toFun x)).toReal |
            observedSigma L O] u ≤ B) := by
  simp only [localizedTail_eq] at hE ⊢
  exact (residual_weighted_conditional γ O M hM hcond hind hloc χ hχ hχc T h
    (fun i n => if R < |freq (T i) n| then ENNReal.ofReal (w.toFun (freq (T i) n)) else 0)
    B hB hE).2

end NlsGge.Thermodynamic.LogCovariance
