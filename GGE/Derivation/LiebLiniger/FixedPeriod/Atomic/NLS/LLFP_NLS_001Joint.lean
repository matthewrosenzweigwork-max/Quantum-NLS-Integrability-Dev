import LiebLiniger.FixedPeriod.Atomic.NLS.LLFP_NLS_001Polar

/-! The full one-site law: the original action and phase have the product of
the rate-a exponential law and normalized Haar measure. The argument uses
only nonnegative polar integrals and the already proved action marginal. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set NlsGge.Measure
open scoped ENNReal
namespace LiebLiniger.FixedPeriod.GaussianPolar
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem angularMass_volume (t : Set (AddCircle (2 * Real.pi)))
    (ht : MeasurableSet t) :
    angularMass t = (volume : Measure (AddCircle (2 * Real.pi))) t := by
  classical
  unfold angularMass
  rw [Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ)))]
  have he : -Real.pi + 2 * Real.pi = Real.pi := by ring
  calc
    (∫⁻ θ in Ioc (-Real.pi) Real.pi,
      if (θ : AddCircle (2 * Real.pi)) ∈ t then (1 : ℝ≥0∞) else 0) =
      ∫⁻ θ in Ioc (-Real.pi) Real.pi,
        t.indicator (1 : AddCircle (2 * Real.pi) → ℝ≥0∞)
          (θ : AddCircle (2 * Real.pi)) := rfl
    _ = ∫⁻ θ : AddCircle (2 * Real.pi), t.indicator 1 θ := by
      simpa only [he] using
        (AddCircle.lintegral_preimage (2 * Real.pi) (-Real.pi)
          (t.indicator (1 : AddCircle (2 * Real.pi) → ℝ≥0∞)))
    _ = _ := lintegral_indicator_one ht

theorem angularMass_haar (t : Set (AddCircle (2 * Real.pi)))
    (ht : MeasurableSet t) :
    angularMass t = ENNReal.ofReal (2 * Real.pi) *
      (AddCircle.haarAddCircle (T := 2 * Real.pi)) t := by
  rw [angularMass_volume t ht, AddCircle.volume_eq_smul_haarAddCircle,
    Measure.smul_apply, smul_eq_mul]

/-- The original action and phase, jointly, not just the two marginal laws. -/
theorem complexGaussian_actionPhase (a : ℝ) (ha : 0 < a) :
    (complexGaussian a).map actionPhase =
      (expMeasure a).prod (AddCircle.haarAddCircle (T := 2 * Real.pi)) := by
  have : IsProbabilityMeasure (expMeasure a) := isProbabilityMeasure_expMeasure ha
  apply Measure.ext_prod
  intro s t hs ht
  have hr := actionPhase_rectangle a ha s hs univ MeasurableSet.univ
  have hm : (complexGaussian a).map actionPhase
      (s ×ˢ (univ : Set (AddCircle (2 * Real.pi)))) = expMeasure a s := by
    rw [Measure.map_apply measurable_actionPhase (hs.prod MeasurableSet.univ),
      ← map_sqNorm_complexGaussian a ha,
      Measure.map_apply (by fun_prop) hs]
    congr 1
    ext z
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true, actionPhase]
  rw [hm, angularMass_haar univ MeasurableSet.univ, measure_univ, mul_one] at hr
  rw [actionPhase_rectangle a ha s hs t ht, Measure.prod_prod,
    angularMass_haar t ht, ← mul_assoc, ← hr]

end LiebLiniger.FixedPeriod.GaussianPolar
end
