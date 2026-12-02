import LiebLiniger.FixedPeriod.Atomic.S5.S5Charge13Sum
import LiebLiniger.FixedPeriod.Discharged.S5012Discharged
import Mathlib.Topology.Algebra.MvPolynomial

/-! Support-only S5-013: polynomial envelope (S5-012), dominated convergence with the
S5-008 density, and the classical identification for unbounded continuous tests.
No source theorem or node acceptance is claimed. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set
open scoped BoundedContinuousFunction Topology ENNReal
namespace LiebLiniger.FixedPeriod.S5Charge
open Spectral Quantum S5003 S5005 Conditional Conditional.Nls004 Conditional.Nls004Node S5Density
open PhysicalQuantiles Conditional.F0007Chain Quantum.PeriodSpectralRescaling NlsGge.Pilot

attribute [local instance] physicalMeasurable physicalBorel
local instance haarProbability13 : IsProbabilityMeasure nls004AngleLaw :=
  (inferInstance : IsProbabilityMeasure NlsTwo.circlePhaseLaw)

/-- A polynomial evaluated at a real charge vector (complex values). -/
def polyEval {F : Finset ℕ} (P : MvPolynomial F ℂ) (x : F → ℝ) : ℂ :=
  MvPolynomial.eval (fun j => (x j : ℂ)) P

theorem polyEval_continuous {F : Finset ℕ} (P : MvPolynomial F ℂ) : Continuous (polyEval P) :=
  (MvPolynomial.continuous_eval P).comp
    (continuous_pi fun j => Complex.continuous_ofReal.comp (continuous_apply j))

section Envelope
variable (L : ℝ) [Fact (0 < L)] {c : ℕ → ℝ} (hc : NlsGge.CoefficientBounds c) (F : Finset ℕ)

/-- Quantum and classical polynomial envelope from S5-012 on the admissible set. -/
theorem envelope_package (P : MvPolynomial F ℂ) :
    ∃ G : (ℤ → ℝ) → ℝ, (∀ E, 0 ≤ G E) ∧ Integrable G (fullWeightActionLaw hc L) ∧
      ∀ E ∈ admissibleActionSet c L,
        (∀ (ε : ℝ) (hε : 0 < ε), ‖polyEval P (labelChargeVector L hc F ε E)‖ ≤ G E) ∧
        ‖polyEval P (actionChargeVector L F E)‖ ≤ G E := by
  obtain ⟨G, hG0, hGm, hGb⟩ := Discharged.LLFPS5012_discharged L hc F P
  refine ⟨G, hG0, ?_, fun E hE => ?_⟩
  · simpa only [Real.rpow_one] using hGm 1 zero_le_one
  · have hS := (actionsOfAdmissible L hc E hE).admissible
    obtain ⟨hq, hcl⟩ := hGb E hE.1 hS
    refine ⟨fun ε hε => ?_, ?_⟩
    · have hfun : (fun j : F => ((labelChargeVector L hc F ε E j : ℝ) : ℂ)) =
          fun j : F => ((ε * ∑ a : Fin ((actionsOfAdmissible L hc E hE).count ε),
            ((actionsOfAdmissible L hc E hE).roots ε hε a) ^ (2 * (j : ℕ)) : ℝ) : ℂ) := by
        funext j
        congr 1
        exact (quantumEvenCharge_eq_evenRootMoment L hc E hE j.val ε).trans
          (evenRootMoment_of_pos _ _ hε)
      unfold polyEval
      rw [hfun]
      exact hq ε hε
    · set φ' := circlePhases (fun n => (fun _ : ℤ => (1 : Circle)) (-n)) with hφ'
      obtain ⟨⟨U, hU, hper, hu⟩, hall⟩ := hcl φ'
      have hfield : g30InverseActionAngle L (E, fun _ => 1) = smoothPeriodL2 L U hU hper :=
        (g30_inverse_source L E (fun _ => 1)).trans hu
      have hvec : actionChargeVector L F E = fun j : F => periodLocalCharge L U j.val := by
        funext j
        unfold actionChargeVector classicalChargeVector
        rw [hfield]
        exact (G25_QENN_smooth L U hU hper j.val).2
      unfold polyEval
      rw [hvec]
      exact hall U hU hper hu

end Envelope

section Limit
variable (L : ℝ) [Fact (0 < L)] {c : ℕ → ℝ} (hc : NlsGge.CoefficientBounds c) (F : Finset ℕ)

/-- For every `ε > 0` the weighted lifted function is integrable under an envelope. -/
theorem lifted_integrable (ε : ℝ) (hε : 0 < ε) (φ : (F → ℝ) → ℝ) (hφ : Continuous φ)
    (G : (ℤ → ℝ) → ℝ) (hG0 : ∀ E, 0 ≤ G E) (hGi : Integrable G (fullWeightActionLaw hc L))
    (hb : ∀ᵐ E ∂fullWeightActionLaw hc L, |φ (labelChargeVector L hc F ε E)| ≤ G E) :
    Integrable (fun E => quantumDensity L hc ε E * φ (labelChargeVector L hc F ε E))
      (fullWeightActionLaw hc L) := by
  have hN := quantumNormalizer_pos L hc ε hε
  refine Integrable.mono' (hGi.const_mul (1 / quantumNormalizer L hc ε))
    ((quantumDensity_measurable L hc ε).mul
      (hφ.measurable.comp (labelChargeVector_measurable L hc F ε))).aestronglyMeasurable ?_
  filter_upwards [hb] with E hE
  have hq0 := quantumDensity_nonneg' L ε hε hc E
  have hq1 : quantumDensity L hc ε E ≤ 1 / quantumNormalizer L hc ε :=
    div_le_div_of_nonneg_right (quantumWeight_bounds L hc ε E).2 hN.le
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hq0, Real.norm_eq_abs]
  exact mul_le_mul hq1 hE (abs_nonneg _) (by positivity)

/-- Dominated convergence of the lifted expectations. -/
theorem lifted_tendsto (φ : (F → ℝ) → ℝ) (hφ : Continuous φ)
    (G : (ℤ → ℝ) → ℝ) (hGi : Integrable G (fullWeightActionLaw hc L))
    (hb : ∀ᵐ E ∂fullWeightActionLaw hc L,
      (∀ (ε : ℝ), 0 < ε → |φ (labelChargeVector L hc F ε E)| ≤ G E) ∧
        |φ (actionChargeVector L F E)| ≤ G E) :
    Tendsto (fun ε : ℝ => ∫ E, quantumDensity L hc ε E * φ (labelChargeVector L hc F ε E)
        ∂fullWeightActionLaw hc L) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ E, classicalDensity L (c := c) E * φ (actionChargeVector L F E)
        ∂fullWeightActionLaw hc L)) := by
  apply tendsto_integral_filter_of_dominated_convergence
    (fun E => (2 / g30TargetNormalizer L c) * G E)
  · exact Filter.Eventually.of_forall fun ε =>
      ((quantumDensity_measurable L hc ε).mul
        (hφ.measurable.comp (labelChargeVector_measurable L hc F ε))).aestronglyMeasurable
  · filter_upwards [quantumNormalizer_eventually_lower L hc, self_mem_nhdsWithin] with ε hε hpos
    have hpos' : 0 < ε := hpos
    filter_upwards [hb] with E hE
    have hbd := quantumDensity_bound_of_lower L hc ε hε E
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hbd.1, Real.norm_eq_abs]
    exact mul_le_mul hbd.2 (hE.1 ε hpos')
      (abs_nonneg _) (div_nonneg (by norm_num) (classicalNormalizer_pos L hc).le)
  · exact hGi.const_mul _
  · filter_upwards [(llfp_s5_008 L hc).2.1, charge_vector_limit_ae L hc F] with E hD hQ
    exact hD.mul ((hφ.tendsto _).comp (hQ (fun _ => 1)))

end Limit

section Classical
variable (L : ℝ) [Fact (0 < L)] {c : ℕ → ℝ} (hc : NlsGge.CoefficientBounds c) (F : Finset ℕ)

/-- Identification of the classical Gibbs expectation of an unbounded continuous test with
the action-torus integral, with integrability proved first. -/
theorem classical_charge_fun (φ : (F → ℝ) → ℝ) (hφ : Continuous φ)
    (G : (ℤ → ℝ) → ℝ) (hGi : Integrable G (fullWeightActionLaw hc L))
    (hb : ∀ᵐ E ∂fullWeightActionLaw hc L, |φ (actionChargeVector L F E)| ≤ G E) :
    Integrable (fun u => φ (classicalChargeVector L F u)) (g30TargetLaw L c) ∧
    ∫ u, φ (classicalChargeVector L F u) ∂g30TargetLaw L c =
      ∫ E, classicalDensity L (c := c) E * φ (actionChargeVector L F E)
        ∂fullWeightActionLaw hc L := by
  let PA := (fullWeightActionLaw hc L).withDensity
    (fun E => ENNReal.ofReal (classicalDensity L (c := c) E))
  haveI : IsProbabilityMeasure PA := classical_tilt_probability L hc
  have hmu := (gibbs_node_statement L c hc).2.2.2.2.2.2.2.2.2.2.2.1
  have hmeasA : Measurable (fun E => φ (actionChargeVector L F E)) :=
    hφ.measurable.comp (actionChargeVector_measurable L F)
  have hh : Integrable (fun E => φ (actionChargeVector L F E)) PA := by
    rw [integrable_withDensity_iff_integrable_smul'
      (classicalDensity_measurable L hc).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hcongr : (fun E => (ENNReal.ofReal (classicalDensity L (c := c) E)).toReal •
        φ (actionChargeVector L F E)) =
        fun E => classicalDensity L (c := c) E * φ (actionChargeVector L F E) := by
      funext E
      rw [ENNReal.toReal_ofReal (classicalDensity_bounds L hc E).1, smul_eq_mul]
    rw [hcongr]
    refine Integrable.mono' (hGi.const_mul (1 / g30TargetNormalizer L c))
      ((classicalDensity_measurable L hc).mul hmeasA).aestronglyMeasurable ?_
    filter_upwards [hb] with E hE
    have hd := classicalDensity_bounds L hc E
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hd.1, Real.norm_eq_abs]
    exact mul_le_mul hd.2 hE (abs_nonneg _)
      (div_nonneg zero_le_one (classicalNormalizer_pos L hc).le)
  have hA : ∀ᵐ E ∂PA, E ∈ admissibleActionSet c L :=
    (withDensity_absolutelyContinuous (fullWeightActionLaw hc L) _).ae_le
      (admissibleActionSet_ae hc L)
  have hint : Integrable
      (fun p => φ (classicalChargeVector L F (g30InverseActionAngle L p)))
      (PA.prod nls004AngleLaw) := by
    refine (hh.comp_fst nls004AngleLaw).congr ?_
    filter_upwards [(Measure.quasiMeasurePreserving_fst
      (μ := PA) (ν := nls004AngleLaw)).ae hA] with p hp
    exact (congrArg φ (classicalChargeVector_phase_eq L hc F p.1 hp p.2)).symm
  have hmeas : Measurable (fun u : LLFPPeriodPhysicalL2 L => φ (classicalChargeVector L F u)) :=
    hφ.measurable.comp (classicalChargeVector_measurable L F)
  have hIntegrable : Integrable (fun u => φ (classicalChargeVector L F u)) (g30TargetLaw L c) := by
    rw [hmu, integrable_map_measure hmeas.aestronglyMeasurable
      (g30_inverse_measurable L).aemeasurable]
    exact hint
  refine ⟨hIntegrable, ?_⟩
  rw [hmu, integral_map (g30_inverse_measurable L).aemeasurable hmeas.aestronglyMeasurable]
  change (∫ p, φ (classicalChargeVector L F (g30InverseActionAngle L p))
    ∂PA.prod nls004AngleLaw) = _
  rw [integral_prod _ hint]
  change (∫ E, (∫ θ, φ (classicalChargeVector L F
    (g30InverseActionAngle L (E, θ))) ∂nls004AngleLaw)
      ∂(fullWeightActionLaw hc L).withDensity
        (fun E => ENNReal.ofReal (classicalDensity L (c := c) E))) = _
  rw [integral_withDensity_eq_integral_toReal_smul
    (classicalDensity_measurable L hc).ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [admissibleActionSet_ae hc L] with E hE
  simp_rw [classicalChargeVector_phase_eq L hc F E hE]
  rw [integral_const, probReal_univ, one_smul,
    ENNReal.toReal_ofReal (classicalDensity_bounds L hc E).1, smul_eq_mul]

end Classical

end LiebLiniger.FixedPeriod.S5Charge
