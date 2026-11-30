import NlsGge.InfiniteVolume.Nls.PeriodicStationarityConditional
import NlsGge.InfiniteVolume.Nls.PeriodicRectangles
import NlsGge.Signed.PeriodicInvarianceCharges
import NlsGge.InfiniteVolume.PositiveEnergy.LocalizedTightness

/-! Canonical positive-density expectations at the original radius.
All conditional inputs below are the complete approved Props, unfolded literally.
The pointwise mean is derived from spatial invariance and Tonelli, before finiteness
or conversion to a real mean is used. -/
set_option autoImplicit false
noncomputable section
open scoped ENNReal ContDiff
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Signed
open NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7FP08Probe
namespace NlsGge.InfiniteVolume.Nls

section ExactFP08Density

variable (hFP08 :
    ∀ (p b : ℝ), 2 < p → 0 < b → ∀ β : ℕ → ℝ, IsAdmissible p b β →
    ∀ (L : ℝ) (hL : 0 < L) (μ : Measure (SmoothPeriodic L)), IsProbabilityMeasure μ →
      IsFourierCanonicalLimit β L hL μ →
    ∀ S : ℝ → SmoothPeriodic L → SmoothPeriodic L,
      (∀ u, S 0 u = u) →
      (∀ u : SmoothPeriodic L,
        Continuous (fun q : ℝ × ℝ => (S q.1 u).val.toFun q.2) ∧
        Continuous (fun q : ℝ × ℝ => deriv (S q.1 u).val.toFun q.2) ∧
        Continuous (fun q : ℝ × ℝ => iteratedDeriv 2 (S q.1 u).val.toFun q.2)) →
      (∀ (u : SmoothPeriodic L) (t x : ℝ),
        HasDerivAt (fun s => (S s u).val.toFun x)
          (-Complex.I * (-iteratedDeriv 2 (S t u).val.toFun x +
            2 * ((‖(S t u).val.toFun x‖ ^ 2 : ℝ) : ℂ) * (S t u).val.toFun x)) t) →
      (∀ m : ℕ, 1 ≤ m → @Measurable (SmoothPeriodic L) (PeriodicSobolev L m) _
        (borel (PeriodicSobolev L m)) (physicalSobolevEmbedding L hL m)) ∧
      (∀ t : ℝ, Measurable (S t) ∧ μ.map (S t) = μ) ∧
      (∀ y : ℝ, Measurable (CP7FP08Probe.periodTranslate L y) ∧
        μ.map (CP7FP08Probe.periodTranslate L y) = μ) ∧
      (∀ α : ℝ, Measurable (phaseRotate L α) ∧ μ.map (phaseRotate L α) = μ))

include hFP08

/-- Spatial invariance from the full FP-08 Prop, applied to the SAME flow. -/
theorem periodic_initial_spatial_invariant_of_FP08
    (hFlow : PeriodicLawsConditional.FlowStatement)
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (hβ : IsAdmissible p b β)
    (L : ℝ) (hL : 0 < L) (ν : ProbabilityMeasure (SmoothPeriodic L))
    (hν : IsFourierCanonicalLimit β L hL (ν : Measure (SmoothPeriodic L))) (y : ℝ) :
    Measurable (CP7FP08Probe.periodTranslate L y) ∧
      (ν : Measure (SmoothPeriodic L)).map (CP7FP08Probe.periodTranslate L y) = ν := by
  have hS := (hFlow L hL).choose_spec
  exact (hFP08 p b hp hb β hβ L hL ν inferInstance hν _ hS.1
    (fun u => ⟨(hS.2.2.2.1 u).1, (hS.2.2.2.1 u).2.1,
      (hS.2.2.2.1 u).2.2.1⟩) hS.2.2.2.2.1).2.2.1 y

/-- The extended density mean is spatially constant. No integrability assumption. -/
theorem periodic_density_mean_constant_of_FP08
    (hFlow : PeriodicLawsConditional.FlowStatement)
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (hβ : IsAdmissible p b β)
    (L : ℝ) (hL : 0 < L) (ν : ProbabilityMeasure (SmoothPeriodic L))
    (hν : IsFourierCanonicalLimit β L hL (ν : Measure (SmoothPeriodic L))) (j : ℕ) (x : ℝ) :
    (∫⁻ u, ENNReal.ofReal (NlsGge.Hierarchy.Positive.density j u.val.toFun x)
      ∂(ν : Measure (SmoothPeriodic L))) =
    ∫⁻ u, ENNReal.ofReal (NlsGge.Hierarchy.Positive.density j u.val.toFun 0)
      ∂(ν : Measure (SmoothPeriodic L)) := by
  let f : SmoothPeriodic L → ℝ≥0∞ := fun u =>
    ENNReal.ofReal (NlsGge.Hierarchy.Positive.density j u.val.toFun 0)
  have hf : Measurable f := by
    exact ((NlsGge.Thermodynamic.LocalizedTightness.continuous_density_eval j).comp
      (continuous_subtype_val.prodMk continuous_const)).measurable.ennreal_ofReal
  have hi := periodic_initial_spatial_invariant_of_FP08 hFP08 hFlow p b hp hb β hβ L hL ν hν x
  have h := congrArg (fun ρ : Measure (SmoothPeriodic L) => ∫⁻ u, f u ∂ρ) hi.2
  rw [lintegral_map hf hi.1] at h
  convert h using 1
  apply lintegral_congr
  intro u
  exact congrArg ENNReal.ofReal (by
    change NlsGge.Hierarchy.Positive.density j u.val.toFun x =
      NlsGge.Hierarchy.Positive.density j (fun z => u.val.toFun (z + x)) 0
    rw [Invariance.density_translate, zero_add])

/-- Spatial Tonelli identifies L times the pointwise mean with the full
period charge mean, still in ENNReal. -/
theorem periodic_density_mean_mul_length_of_FP08
    (hFlow : PeriodicLawsConditional.FlowStatement)
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (hβ : IsAdmissible p b β)
    (L : ℝ) (hL : 0 < L) (ν : ProbabilityMeasure (SmoothPeriodic L))
    (hν : IsFourierCanonicalLimit β L hL (ν : Measure (SmoothPeriodic L))) (j : ℕ) (x : ℝ) :
    ENNReal.ofReal L *
      (∫⁻ u, ENNReal.ofReal (NlsGge.Hierarchy.Positive.density j u.val.toFun x)
        ∂(ν : Measure (SmoothPeriodic L))) =
    ∫⁻ u, ENNReal.ofReal (NlsGge.Hierarchy.Positive.periodCharge j L u.val.toFun)
      ∂(ν : Measure (SmoothPeriodic L)) := by
  have hc : Measurable (fun q : SmoothPeriodic L × ℝ =>
      ENNReal.ofReal (NlsGge.Hierarchy.Positive.density j q.1.val.toFun q.2)) :=
    ((NlsGge.Thermodynamic.LocalizedTightness.continuous_density_eval j).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).measurable.ennreal_ofReal
  calc
    _ = ∫⁻ y in Set.Icc (0 : ℝ) L, ∫⁻ u,
        ENNReal.ofReal (NlsGge.Hierarchy.Positive.density j u.val.toFun y)
        ∂(ν : Measure (SmoothPeriodic L)) := by
      simp_rw [periodic_density_mean_constant_of_FP08 hFP08 hFlow p b hp hb β hβ L hL ν hν j]
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, mul_comm]
    _ = ∫⁻ u, (∫⁻ y in Set.Icc (0 : ℝ) L,
        ENNReal.ofReal (NlsGge.Hierarchy.Positive.density j u.val.toFun y))
        ∂(ν : Measure (SmoothPeriodic L)) := (lintegral_lintegral_swap hc.aemeasurable).symm
    _ = _ := by
      apply lintegral_congr
      intro u
      rw [← ofReal_integral_eq_lintegral_ofReal
        ((NlsGge.Hierarchy.Positive.continuous_density (smoothPeriodic_contDiff L u) j).continuousOn.integrableOn_compact isCompact_Icc)
        (Filter.Eventually.of_forall fun y => NlsGge.Hierarchy.Positive.density_nonneg j _ y)]
      congr 1
      rw [NlsGge.Hierarchy.Positive.periodCharge, intervalIntegral.integral_of_le hL.le,
        integral_Icc_eq_integral_Ioc]

/-- Time stationarity transports the extended density expectation from the
SAME path law to its canonical initial law. -/
theorem periodic_density_lintegral_of_FP08
    (hFlow : PeriodicLawsConditional.FlowStatement)
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (hβ : IsAdmissible p b β)
    (L : ℝ) (hL : 0 < L) (ν : ProbabilityMeasure (SmoothPeriodic L))
    (hν : IsFourierCanonicalLimit β L hL (ν : Measure (SmoothPeriodic L)))
    (j : ℕ) (t x : ℝ) :
    let T := (PeriodicLawsConditional.approved_flow_smooth_borel_trajectory hFlow L hL).2.choose
    (∫⁻ u, ENNReal.ofReal (NlsGge.Hierarchy.Positive.density j (slice u t) x)
      ∂((ν : Measure (SmoothPeriodic L)).map T)) =
    ∫⁻ u, ENNReal.ofReal (NlsGge.Hierarchy.Positive.density j u.val.toFun x)
      ∂(ν : Measure (SmoothPeriodic L)) := by
  dsimp only
  let f : SmoothLocal → ℝ≥0∞ := fun v =>
    ENNReal.ofReal (NlsGge.Hierarchy.Positive.density j v.toFun x)
  have hf : Measurable f :=
    ((NlsGge.Thermodynamic.LocalizedTightness.continuous_density_eval j).comp
      (continuous_id.prodMk continuous_const)).measurable.ennreal_ofReal
  have he : Measurable (evaluate t : SmoothNlsPath → SmoothLocal) :=
    (continuous_evaluate.comp (continuous_const.prodMk continuous_id)).measurable
  have hi : Measurable (fun u : SmoothPeriodic L => u.val) := measurable_subtype_coe
  have h := congrArg (fun μ : Measure SmoothLocal => ∫⁻ v, f v ∂μ)
    (periodic_pathLaw_evaluate_of_FP08 hFP08 hFlow p b hp hb β hβ L hL ν hν t)
  rw [lintegral_map hf he, lintegral_map hf hi] at h
  exact h

/-- After the period-charge mean is finite, the pointwise expectation equals
its real mean divided by the positive physical length. -/
theorem periodic_density_mean_eq_of_charge_finite
    (hFlow : PeriodicLawsConditional.FlowStatement)
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (hβ : IsAdmissible p b β)
    (L : ℝ) (hL : 0 < L) (ν : ProbabilityMeasure (SmoothPeriodic L))
    (hν : IsFourierCanonicalLimit β L hL (ν : Measure (SmoothPeriodic L)))
    (j : ℕ)
    (hfin : (∫⁻ u, ENNReal.ofReal (NlsGge.Hierarchy.Positive.periodCharge j L u.val.toFun)
      ∂(ν : Measure (SmoothPeriodic L))) < ⊤) (t x : ℝ) :
    let T := (PeriodicLawsConditional.approved_flow_smooth_borel_trajectory hFlow L hL).2.choose
    (∫⁻ u, ENNReal.ofReal (NlsGge.Hierarchy.Positive.density j (slice u t) x)
      ∂((ν : Measure (SmoothPeriodic L)).map T)) =
    ENNReal.ofReal ((∫⁻ u, ENNReal.ofReal
      (NlsGge.Hierarchy.Positive.periodCharge j L u.val.toFun)
      ∂(ν : Measure (SmoothPeriodic L))).toReal / L) := by
  dsimp only
  rw [periodic_density_lintegral_of_FP08 hFP08 hFlow p b hp hb β hβ L hL ν hν]
  rw [ENNReal.ofReal_div_of_pos hL, ENNReal.ofReal_toReal hfin.ne]
  exact (ENNReal.eq_div_iff (ENNReal.ofReal_pos.mpr hL).ne' ENNReal.ofReal_ne_top).mpr
    (periodic_density_mean_mul_length_of_FP08 hFP08 hFlow p b hp hb β hβ L hL ν hν j x)

end ExactFP08Density
end NlsGge.InfiniteVolume.Nls
