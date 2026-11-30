import NlsGge.Signed.FiniteGapLimitEnergy
import NlsGge.Signed.FiniteGapLimitPieces
import NlsGge.Signed.FiniteGapChartDensity
import NlsGge.Sobolev.PhysicalProjection

/-! CP7 FP-04 (M2, normalizers): along the coordinate projection `P_Λ`, `Φ_L⁻¹(P_Λ z)` is the finite-gap chart field;
the remainder is summable at EVERY input, `e^{-R(Φ_L⁻¹P_Λ z)}` is integrable, and
`Z^{fg}_{S;S,L,Λ} = ∫ e^{-R(Φ_L⁻¹P_Λ z)} dΓ(z)`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace NlsGge.Signed.Periodic
open NlsGge.Signed NlsGge.Pilot NlsGge.GKDefinitionDesign NlsGge.Probability
open NlsGge.Signed.Periodic.FiniteGap CP7PhysicalPeriodProbe

section Norm
variable {σ : ℕ → ℝ} [Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ)]

/-- Coordinates of `x ∈ H` on the active set. -/
def activeCoords (L s : ℝ) (Λ : Finset ℤ) (x : GaussianHilbert (evenSeries σ) L s) : Λ → ℂ :=
  fun i => cmPhysicalCoefficients (evenSeries σ) L s x i.1

theorem measurable_activeCoords (L s : ℝ) (Λ : Finset ℤ) :
    Measurable (activeCoords (σ := σ) L s Λ) := by
  refine measurable_pi_iff.mpr fun i => ?_
  exact (measurable_pi_apply i.1).comp (continuous_cmPhysicalCoefficients (evenSeries σ) L s).measurable

/-- `Φ_L⁻¹(P_Λ x)` is the chart field of the active coordinates of `x`. -/
theorem projected_field (L : ℝ) (s : ℝ) (Λ : Finset ℤ)
    (ℓ : GaussianHilbert (evenSeries σ) L s →L[ℝ] lp (fun _ : ℤ => ℂ) 2)
    (hℓ : ∀ x n, (ℓ x : ℤ → ℂ) n = cmPhysicalCoefficients (evenSeries σ) L s x n)
    (x : GaussianHilbert (evenSeries σ) L s) :
    physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ (weightedRealProjectionContinuous
        (cmPhysicalAmbientWeight (evenSeries σ) L s) Λ x)) =
      unitChartL2 L Λ (activeCoords L s Λ x) := by
  have hl : (Real.sqrt L : ℂ) • ℓ (weightedRealProjectionContinuous
        (cmPhysicalAmbientWeight (evenSeries σ) L s) Λ x) =
      physicalBirkhoff (unitChartL2 L Λ (activeCoords L s Λ x)) := by
    rw [physicalBirkhoff_unitChartL2]
    congr 1
    apply Subtype.ext
    funext m
    rw [hℓ]
    show cmPhysicalCoefficients (evenSeries σ) L s (weightedRealProjectionContinuous
        (cmPhysicalAmbientWeight (evenSeries σ) L s) Λ x) m = extZeroFun Λ (activeCoords L s Λ x) m
    unfold cmPhysicalCoefficients
    rw [weightedRealProjection_apply]
    by_cases hm : m ∈ Λ
    · simp [extZeroFun, hm, activeCoords, cmPhysicalCoefficients]
    · simp [extZeroFun, hm]
  rw [hl]
  exact (NlsGge.GKDefinitionDesign.G6013.2.2.2.2.1) _

theorem activeCoords_map (L : ℝ) (s : ℝ) (Λ : Finset ℤ)
    (Γ : Measure (GaussianHilbert (evenSeries σ) L s))
    (hΓm : Γ.map (cmPhysicalCoefficients (evenSeries σ) L s) = fourierCoordinateLaw (evenSeries σ) L) :
    Γ.map (activeCoords (σ := σ) L s Λ) =
      NlsGge.Measure.finiteComplexGaussian (fun i : Λ => evenSeries σ (2 * Real.pi * (i : ℤ) / L)) := by
  have hmeas : Measurable (cmPhysicalCoefficients (evenSeries σ) L s) :=
    (continuous_cmPhysicalCoefficients (evenSeries σ) L s).measurable
  have hres : Measurable (fun z : ℤ → ℂ => Λ.restrict z) := measurable_pi_iff.mpr fun i => measurable_pi_apply i.1
  have h1 : activeCoords (σ := σ) L s Λ = (fun z : ℤ → ℂ => Λ.restrict z) ∘
      cmPhysicalCoefficients (evenSeries σ) L s := rfl
  rw [h1, ← Measure.map_map hres hmeas, hΓm]
  exact NlsGge.Measure.countableComplexGaussian_map_finiteRestriction _ Λ

/-- Identification of the finite-gap relative normalizer: summability of the remainder at EVERY input, integrability of
`e^{-R(Φ_L⁻¹ P_Λ z)}`, and `Z^{fg}_{S;S,L,Λ} = ∫ e^{-R(Φ_L⁻¹ P_Λ z)} dΓ`. -/
theorem finiteGap_relNorm_eq {p b : ℝ} (hp : 2 < p) (hb : 0 < b) (hσ : IsConvexReference p b σ)
    (L : ℝ) (hL : 0 < L) (s : ℝ)
    (Γ : Measure (GaussianHilbert (evenSeries σ) L s))
    (hΓm : Γ.map (cmPhysicalCoefficients (evenSeries σ) L s) = fourierCoordinateLaw (evenSeries σ) L)
    (ℓ : GaussianHilbert (evenSeries σ) L s →L[ℝ] lp (fun _ : ℤ => ℂ) 2)
    (hℓ : ∀ x n, (ℓ x : ℤ → ℂ) n = cmPhysicalCoefficients (evenSeries σ) L s x n)
    (Λ : Finset ℤ) (hE : FiniteGapEnergySummable σ L hL Λ) :
    (∀ x : GaussianHilbert (evenSeries σ) L s,
      Summable (fun n : ℤ => |remainderTermFP (evenSeries σ) L (physicalInverseBirkhoff ((Real.sqrt L : ℂ) •
        ℓ (weightedRealProjectionContinuous (cmPhysicalAmbientWeight (evenSeries σ) L s) Λ x))) n|)) ∧
    Integrable (fun x => Real.exp (-remainderLFP (evenSeries σ) L (physicalInverseBirkhoff ((Real.sqrt L : ℂ) •
        ℓ (weightedRealProjectionContinuous (cmPhysicalAmbientWeight (evenSeries σ) L s) Λ x))))) Γ ∧
    finiteGapRelNorm σ L hL Λ hE = ∫ x, Real.exp (-remainderLFP (evenSeries σ) L (physicalInverseBirkhoff ((Real.sqrt L : ℂ) •
        ℓ (weightedRealProjectionContinuous (cmPhysicalAmbientWeight (evenSeries σ) L s) Λ x)))) ∂Γ := by
  have hproj := projected_field (σ := σ) L s Λ ℓ hℓ
  simp_rw [hproj]
  set Rc : (Λ → ℂ) → ℝ := fun ζ => remainderLFP (evenSeries σ) L (unitChartL2 L Λ ζ) with hRc
  refine ⟨fun x => (remainder_identity hp hb hσ L hL Λ _).1, ?_⟩
  set a : Λ → ℝ := fun i => evenSeries σ (2 * Real.pi * (i : ℤ) / L) with ha
  have hapos : ∀ i, 0 < a i := fun i => (Fact.out : ∀ ξ : ℝ, 0 < evenSeries σ ξ) _
  have hpi := Real.pi_pos
  have hmap := activeCoords_map (σ := σ) L s Λ Γ hΓm
  have hmeasA := measurable_activeCoords (σ := σ) L s Λ
  have hRceq : ∀ ζ, Rc ζ = finiteGapEnergy σ L hL Λ hE ζ - ∑ i : Λ, a i * ‖ζ i‖ ^ 2 :=
    fun ζ => (remainder_identity hp hb hσ L hL Λ ζ).2
  have hRcm : Measurable Rc := by
    have : Rc = fun ζ => finiteGapEnergy σ L hL Λ hE ζ - ∑ i : Λ, a i * ‖ζ i‖ ^ 2 := funext hRceq
    rw [this]
    exact (measurable_finiteGapEnergy σ L hL Λ hE).sub (by fun_prop)
  obtain ⟨hE', hpos, hfin⟩ := finiteGap_guard hp hb hσ L hL Λ
  have hZ : finiteGapPartition σ L hL Λ hE < ⊤ := hfin
  set pdf : (Λ → ℂ) → ℝ := fun ζ => ∏ i : Λ, (a i / Real.pi) * Real.exp (-a i * ‖ζ i‖ ^ 2) with hpdf
  have hden : NlsGge.Measure.finiteComplexGaussian a =
      (volume : Measure (Λ → ℂ)).withDensity (fun ζ => ENNReal.ofReal (pdf ζ)) :=
    NlsGge.Measure.finiteComplexGaussian_density a hapos
  have hpdfm : Measurable pdf := NlsGge.Measure.measurable_finiteGaussianPDF a
  have hpdfnn : ∀ ζ, 0 ≤ pdf ζ := fun ζ => Finset.prod_nonneg fun i _ =>
    mul_nonneg (div_nonneg (hapos i).le hpi.le) (Real.exp_pos _).le
  set C : ℝ := ∏ i : Λ, a i / Real.pi with hC
  have hprod : ∀ ζ, pdf ζ * Real.exp (-Rc ζ) = C * Real.exp (-finiteGapEnergy σ L hL Λ hE ζ) := by
    intro ζ
    have e1 : pdf ζ = C * Real.exp (-∑ i : Λ, a i * ‖ζ i‖ ^ 2) := by
      simp only [hpdf, hC]
      rw [Finset.prod_mul_distrib, ← Real.exp_sum]
      congr 2
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1, hRceq ζ, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hprod' : ∀ ζ, Real.exp (-Rc ζ) * pdf ζ = C * Real.exp (-finiteGapEnergy σ L hL Λ hE ζ) :=
    fun ζ => by rw [mul_comm]; exact hprod ζ
  have hdens : Measurable (fun ζ : Λ → ℂ => ENNReal.ofReal (pdf ζ)) :=
    ENNReal.measurable_ofReal.comp hpdfm
  have hsm : ∀ ζ, (ENNReal.ofReal (pdf ζ)).toReal = pdf ζ := fun ζ => ENNReal.toReal_ofReal (hpdfnn ζ)
  have hexpm : Measurable (fun ζ => Real.exp (-Rc ζ)) := Real.measurable_exp.comp hRcm.neg
  have hEm := (measurable_finiteGapEnergy σ L hL Λ hE)
  have hint0 : Integrable (fun ζ => Real.exp (-finiteGapEnergy σ L hL Λ hE ζ)) (volume : Measure (Λ → ℂ)) := by
    refine ⟨(Real.measurable_exp.comp hEm.neg).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun ζ => (Real.exp_pos _).le)]
    have : (fun ζ => ENNReal.ofReal (Real.exp (-finiteGapEnergy σ L hL Λ hE ζ))) =
        fun ζ => ENNReal.ofReal (finiteGapDensity σ L hL Λ hE ζ) := rfl
    rw [this]
    exact hZ
  have hint1 : Integrable (fun ζ => Real.exp (-Rc ζ)) (Measure.map (activeCoords (σ := σ) L s Λ) Γ) := by
    rw [hmap, hden, integrable_withDensity_iff hdens (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [hsm, smul_eq_mul, hprod']
    exact hint0.const_mul C
  refine ⟨(integrable_map_measure hexpm.aestronglyMeasurable hmeasA.aemeasurable).mp hint1, ?_⟩
  rw [← integral_map hmeasA.aemeasurable hexpm.aestronglyMeasurable, hmap, hden,
    integral_withDensity_eq_integral_toReal_smul hdens (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [hsm, smul_eq_mul, hprod]
  rw [integral_const_mul]
  have hZr : ∫ ζ, Real.exp (-finiteGapEnergy σ L hL Λ hE ζ) = (finiteGapPartition σ L hL Λ hE).toReal := by
    unfold finiteGapPartition
    exact integral_eq_lintegral_of_nonneg_ae (f := fun ζ => Real.exp (-finiteGapEnergy σ L hL Λ hE ζ))
      (Filter.Eventually.of_forall fun ζ => (Real.exp_pos _).le)
      (Real.measurable_exp.comp hEm.neg).aestronglyMeasurable
  rw [hZr]
  unfold finiteGapRelNorm
  have hP : ∏ n ∈ Λ, (Real.pi / evenSeries σ (2 * Real.pi * n / L)) = ∏ i : Λ, Real.pi / a i :=
    (Finset.prod_coe_sort Λ (fun n => Real.pi / evenSeries σ (2 * Real.pi * n / L))).symm
  rw [hP]
  have hC' : C = (∏ i : Λ, Real.pi / a i)⁻¹ := by
    simp only [hC]
    rw [← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun i _ => (inv_div _ _).symm
  rw [hC', div_eq_inv_mul]

end Norm

end NlsGge.Signed.Periodic
