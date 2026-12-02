import LiebLiniger.FixedPeriod.Atomic.G.G015Bridge

/-! Support-only LLFP-G-015, classical side.  The classical mixed charge-Weyl integral under the
retained physical Gibbs law equals the action-space integral of the (bounded) Haar-slice Weyl
average against the charge value on the action torus, with integrability proved first.
No source theorem or node acceptance is claimed. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal
namespace LiebLiniger.FixedPeriod.G015
open Spectral Quantum S5003 S5005 Conditional Conditional.Nls004 Conditional.Nls004Node
open G001 S5Charge S5Density PhysicalQuantiles EXT NlsGge.Pilot
open Quantum.PeriodSpectralRescaling

attribute [local instance] S5Charge.physicalMeasurable S5Charge.physicalBorel
local instance haarProbability15 : IsProbabilityMeasure nls004AngleLaw :=
  (inferInstance : IsProbabilityMeasure NlsTwo.circlePhaseLaw)

section Phase
variable (L : ℝ) [Fact (0 < L)]

/-- The Weyl phase `u ↦ exp(2 i Re ⟨f,u⟩)` on the physical space. -/
def weylPhase (f : Lp ℂ 2 (volume : Measure (AddCircle L))) (u : LLFPPeriodPhysicalL2 L) : ℂ :=
  Complex.exp (2 * Complex.I * (((inner ℂ f u).re : ℝ) : ℂ))

theorem weylPhase_continuous (f : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    Continuous (weylPhase L f) := by
  unfold weylPhase
  exact Complex.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_ofReal.comp (Complex.continuous_re.comp
      (continuous_const.inner continuous_id))))

theorem norm_weylPhase (f : Lp ℂ 2 (volume : Measure (AddCircle L)))
    (u : LLFPPeriodPhysicalL2 L) : ‖weylPhase L f u‖ = 1 := by
  unfold weylPhase
  have : (2 : ℂ) * Complex.I * (((inner ℂ f u).re : ℝ) : ℂ) =
      ((2 * (inner ℂ f u).re : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this]
  exact Complex.norm_exp_ofReal_mul_I _

/-- The Haar-slice Weyl average on the action torus of `E`. -/
def weylSlice (f : Lp ℂ 2 (volume : Measure (AddCircle L))) (E : ℤ → ℝ) : ℂ :=
  ∫ θ, weylPhase L f (g30InverseActionAngle L (E, θ)) ∂nls004AngleLaw

/-- The slice average is the Q6-003 angle-law integral (admissible `E`). -/
theorem weylSlice_eq_angleLaw {c : ℕ → ℝ} (hc : NlsGge.CoefficientBounds c)
    (E : ℤ → ℝ) (hE : E ∈ admissibleActionSet c L)
    (f : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    weylSlice L f E =
      ∫ u, Complex.exp (2 * Complex.I * (((inner ℂ f u).re : ℝ) : ℂ))
        ∂(LLFPAngleLaw L Phi_actual E hE.1 (actionsOfAdmissible L hc E hE).mass_summable) := by
  have hs := slice_eq_angleLaw L E hE.1 (actionsOfAdmissible L hc E hE).mass_summable
  have hm : AEMeasurable (fun θ => g30InverseActionAngle L (E, θ)) nls004AngleLaw :=
    ((g30_inverse_measurable L).comp (measurable_const.prodMk measurable_id)).aemeasurable
  unfold weylSlice
  change _ = ∫ u, weylPhase L f u ∂(LLFPAngleLaw L actualPhiEquiv E hE.1
    (actionsOfAdmissible L hc E hE).mass_summable)
  rw [← hs, integral_map hm (weylPhase_continuous L f).aestronglyMeasurable]

end Phase

section Mixed
variable (L : ℝ) [Fact (0 < L)] {c : ℕ → ℝ} (hc : NlsGge.CoefficientBounds c) (F : Finset ℕ)
  (P : MvPolynomial F ℂ) (f : Lp ℂ 2 (volume : Measure (AddCircle L)))

/-- The classical mixed charge-Weyl observable is integrable under the Gibbs law and its integral is
the action-space integral of density times charge on the torus times the Haar-slice Weyl average. -/
theorem classical_mixed_integral :
    Integrable (fun u => polyEval P (classicalChargeVector L F u) * weylPhase L f u)
      (g30TargetLaw L c) ∧
    ∫ u, polyEval P (classicalChargeVector L F u) * weylPhase L f u ∂g30TargetLaw L c =
      ∫ E, (classicalDensity L (c := c) E : ℂ) * polyEval P (actionChargeVector L F E) *
        weylSlice L f E ∂fullWeightActionLaw hc L := by
  obtain ⟨G, hG0, hGi, hGb⟩ := envelope_package L hc F P
  let PA := (fullWeightActionLaw hc L).withDensity
    (fun E => ENNReal.ofReal (classicalDensity L (c := c) E))
  have : IsProbabilityMeasure PA := classical_tilt_probability L hc
  have hmu := (gibbs_node_statement L c hc).2.2.2.2.2.2.2.2.2.2.2.1
  have hmeasA : Measurable (fun E => polyEval P (actionChargeVector L F E)) :=
    (polyEval_continuous P).measurable.comp (actionChargeVector_measurable L F)
  have hh : Integrable (fun E => polyEval P (actionChargeVector L F E)) PA := by
    rw [integrable_withDensity_iff_integrable_smul'
      (classicalDensity_measurable L hc).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hcongr : (fun E => (ENNReal.ofReal (classicalDensity L (c := c) E)).toReal •
        polyEval P (actionChargeVector L F E)) =
        fun E => (classicalDensity L (c := c) E : ℂ) * polyEval P (actionChargeVector L F E) := by
      funext E
      rw [ENNReal.toReal_ofReal (classicalDensity_bounds L hc E).1, Complex.real_smul]
    rw [hcongr]
    refine Integrable.mono' (hGi.const_mul (1 / g30TargetNormalizer L c))
      ((Complex.measurable_ofReal.comp (classicalDensity_measurable L hc)).mul
        hmeasA).aestronglyMeasurable ?_
    filter_upwards [admissibleActionSet_ae hc L] with E hE
    have hd := classicalDensity_bounds L hc E
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hd.1]
    exact mul_le_mul hd.2 (hGb E hE).2 (norm_nonneg _)
      (div_nonneg zero_le_one (classicalNormalizer_pos L hc).le)
  have hA : ∀ᵐ E ∂PA, E ∈ admissibleActionSet c L :=
    (withDensity_absolutelyContinuous (fullWeightActionLaw hc L) _).ae_le
      (admissibleActionSet_ae hc L)
  have hmeasU : Measurable (fun u : LLFPPeriodPhysicalL2 L =>
      polyEval P (classicalChargeVector L F u) * weylPhase L f u) :=
    ((polyEval_continuous P).measurable.comp (classicalChargeVector_measurable L F)).mul
      (weylPhase_continuous L f).measurable
  have hint : Integrable (fun p => polyEval P (classicalChargeVector L F
      (g30InverseActionAngle L p)) * weylPhase L f (g30InverseActionAngle L p))
      (PA.prod nls004AngleLaw) := by
    refine Integrable.mono' (hh.norm.comp_fst nls004AngleLaw)
      (hmeasU.comp (g30_inverse_measurable L)).aestronglyMeasurable ?_
    filter_upwards [(Measure.quasiMeasurePreserving_fst
      (μ := PA) (ν := nls004AngleLaw)).ae hA] with p hp
    rw [norm_mul, norm_weylPhase, mul_one, classicalChargeVector_phase_eq L hc F p.1 hp p.2]
  have hIntegrable : Integrable (fun u => polyEval P (classicalChargeVector L F u) *
      weylPhase L f u) (g30TargetLaw L c) := by
    rw [hmu, integrable_map_measure hmeasU.aestronglyMeasurable
      (g30_inverse_measurable L).aemeasurable]
    exact hint
  refine ⟨hIntegrable, ?_⟩
  rw [hmu, integral_map (g30_inverse_measurable L).aemeasurable hmeasU.aestronglyMeasurable]
  change (∫ p, polyEval P (classicalChargeVector L F (g30InverseActionAngle L p)) *
    weylPhase L f (g30InverseActionAngle L p) ∂PA.prod nls004AngleLaw) = _
  rw [integral_prod _ hint]
  change (∫ E, (∫ θ, polyEval P (classicalChargeVector L F (g30InverseActionAngle L (E, θ))) *
    weylPhase L f (g30InverseActionAngle L (E, θ)) ∂nls004AngleLaw)
      ∂(fullWeightActionLaw hc L).withDensity
        (fun E => ENNReal.ofReal (classicalDensity L (c := c) E))) = _
  rw [integral_withDensity_eq_integral_toReal_smul
    (classicalDensity_measurable L hc).ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [admissibleActionSet_ae hc L] with E hE
  simp_rw [classicalChargeVector_phase_eq L hc F E hE]
  rw [integral_const_mul, ENNReal.toReal_ofReal (classicalDensity_bounds L hc E).1,
    Complex.real_smul, mul_assoc]
  rfl

end Mixed

end LiebLiniger.FixedPeriod.G015
