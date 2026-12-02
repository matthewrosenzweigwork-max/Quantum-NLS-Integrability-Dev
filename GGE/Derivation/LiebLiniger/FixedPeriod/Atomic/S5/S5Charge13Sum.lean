import LiebLiniger.FixedPeriod.Atomic.S5.LLFP_S5_014

/-! Support-only S5-013: the exact-state expectation of a function of the commuting
scaled even charges, read as the diagonal trace of the diagonal self-adjoint operator
of the ORIGINAL Bethe eigenbasis (`LLFPExtDiag`, as for `LLFPExtChargeFockOp`).
Absolute summability of the diagonal terms is proved before any tsum is used.
No source theorem or node acceptance is claimed. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set
open scoped BoundedContinuousFunction Topology ENNReal InnerProductSpace
namespace LiebLiniger.FixedPeriod.S5Charge
open Spectral Quantum S5003 S5005 Conditional S5Density EXT

attribute [local instance] cfgMeasurableSpace cfgDiscreteMeasurableSpace

section Operator
variable (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε) (F : Finset ℕ)

/-- `φ(ε Q̂)` for a real function `φ` of the simultaneous scaled eigenvalues: the diagonal
(maximal-domain, self-adjoint) operator of the Bethe eigenbasis with symbol
`φ ∘ jointChargeEigenvalues`; the same construction `LLFPExtDiag` as `LLFPExtChargeFockOp`. -/
def jointChargeDiagOp (φ : (F → ℝ) → ℝ) :
    FockSpace (volume : Measure (AddCircle L)) →ₗ.[ℂ]
      FockSpace (volume : Measure (AddCircle L)) :=
  LLFPExtDiag (LLFPExtChargeFockBasis L ε hε) (fun i => φ (jointChargeEigenvalues L ε hε F i))

theorem basis_mem_jointChargeDiagOp_domain (φ : (F → ℝ) → ℝ) (i : FockIdx) :
    LLFPExtChargeFockBasis L ε hε i ∈ (jointChargeDiagOp L ε hε F φ).domain :=
  (LLFPExtDiag_eigen (LLFPExtChargeFockBasis L ε hε)
    (fun i => φ (jointChargeEigenvalues L ε hε F i)) i).1

/-- The domain condition, stated. -/
theorem mem_jointChargeDiagOp_domain_iff (φ : (F → ℝ) → ℝ)
    (u : FockSpace (volume : Measure (AddCircle L))) :
    u ∈ (jointChargeDiagOp L ε hε F φ).domain ↔
      Summable (fun i : FockIdx => φ (jointChargeEigenvalues L ε hε F i) ^ 2 *
        ‖⟪LLFPExtChargeFockBasis L ε hε i, u⟫_ℂ‖ ^ 2) :=
  LLFPExtDiag_mem_domain_iff _ _ u

/-- The diagonal term `⟨e_i, Γ φ(εQ̂) e_i⟩`. -/
def jointChargeTerm {c : ℕ → ℝ} (hc : NlsGge.CoefficientBounds c)
    (φ : (F → ℝ) → ℝ) (i : FockIdx) : ℂ :=
  ⟪LLFPExtChargeFockBasis L ε hε i,
    gge L ε hε c hc ((jointChargeDiagOp L ε hε F φ)
      ⟨LLFPExtChargeFockBasis L ε hε i, basis_mem_jointChargeDiagOp_domain L ε hε F φ i⟩)⟫_ℂ

/-- The exact-state expectation `Tr Γ φ(ε Q̂)` as the diagonal sum over the Bethe basis. -/
def jointChargeExpectation {c : ℕ → ℝ} (hc : NlsGge.CoefficientBounds c)
    (φ : (F → ℝ) → ℝ) : ℂ :=
  ∑' i : FockIdx, jointChargeTerm L ε hε F hc φ i

variable {c : ℕ → ℝ} (hc : NlsGge.CoefficientBounds c)

theorem jointChargeTerm_eq (φ : (F → ℝ) → ℝ) (i : FockIdx) :
    jointChargeTerm L ε hε F hc φ i =
      ((ggeSymbol L ε hε c i * φ (jointChargeEigenvalues L ε hε F i) : ℝ) : ℂ) := by
  have h := (LLFPExtDiag_eigen (LLFPExtChargeFockBasis L ε hε)
    (fun i => φ (jointChargeEigenvalues L ε hε F i)) i).2
  have h' : (jointChargeDiagOp L ε hε F φ)
        ⟨LLFPExtChargeFockBasis L ε hε i, basis_mem_jointChargeDiagOp_domain L ε hε F φ i⟩ =
      (φ (jointChargeEigenvalues L ε hε F i) : ℂ) • LLFPExtChargeFockBasis L ε hε i := h
  unfold jointChargeTerm
  rw [h', map_smul, inner_smul_right, gge_diagonal L ε hε hc]
  push_cast
  ring

end Operator

section Sum
variable (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε) (F : Finset ℕ)
  {c : ℕ → ℝ} (hc : NlsGge.CoefficientBounds c)

/-- The joint charge law is the countable Dirac sum on the Bethe labels. -/
theorem quantumChargeLaw_eq_sum :
    quantumChargeLaw L ε hε c F =
      Measure.sum (fun n : ℤ →₀ ℕ => ENNReal.ofReal (ggeSymbol L ε hε c (configLabel n)) •
        Measure.dirac (configChargeVector L ε hε F n)) := by
  have hm := configChargeVector_measurable L ε hε F
  unfold quantumChargeLaw quantumOccupationLaw
  rw [Measure.map_sum hm.aemeasurable]
  congr 1
  funext n
  rw [Measure.map_smul, Measure.map_dirac' hm]
  · rfl
  · exact hm.aemeasurable

include hε in
theorem quantumDensity_nonneg' (E : ℤ → ℝ) : 0 ≤ quantumDensity L hc ε E := by
  rw [quantumDensity_eq_labelDensity L hc ε hε E]
  exact G001.labelDensity_nonneg L ε hε hc E

/-- Integrability of a continuous function against the charge law, in lifted form. -/
theorem integrable_quantumChargeLaw_iff (φ : (F → ℝ) → ℝ) (hφ : Continuous φ) :
    Integrable φ (quantumChargeLaw L ε hε c F) ↔
      Integrable (fun E => quantumDensity L hc ε E * φ (labelChargeVector L hc F ε E))
        (fullWeightActionLaw hc L) := by
  rw [quantumChargeLaw_eq_label_map L hc ε hε F,
    integrable_map_measure hφ.aestronglyMeasurable
      (labelChargeVector_measurable L hc F ε).aemeasurable,
    integrable_withDensity_iff_integrable_smul'
      (quantumDensity_measurable L hc ε).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integrable_congr (Filter.Eventually.of_forall fun E => ?_)
  dsimp only [Function.comp_apply]
  rw [ENNReal.toReal_ofReal (quantumDensity_nonneg' L ε hε hc E), smul_eq_mul]

/-- Lifted integral of a continuous function against the charge law. -/
theorem integral_quantumChargeLaw_fun (φ : (F → ℝ) → ℝ) (hφ : Continuous φ) :
    ∫ x, φ x ∂quantumChargeLaw L ε hε c F =
      ∫ E, quantumDensity L hc ε E * φ (labelChargeVector L hc F ε E)
        ∂fullWeightActionLaw hc L := by
  rw [quantumChargeLaw_eq_label_map L hc ε hε F,
    integral_map (labelChargeVector_measurable L hc F ε).aemeasurable
      hφ.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul
      (quantumDensity_measurable L hc ε).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun E => by
    dsimp only
    rw [ENNReal.toReal_ofReal (quantumDensity_nonneg' L ε hε hc E), smul_eq_mul]

/-- The Bethe-basis diagonal terms of a continuous symbol are summable with the exact sum
the lifted integral, provided the lifted function is integrable. -/
theorem hasSum_jointCharge_terms (φ : (F → ℝ) → ℝ) (hφ : Continuous φ)
    (h : Integrable (fun E => quantumDensity L hc ε E * φ (labelChargeVector L hc F ε E))
      (fullWeightActionLaw hc L)) :
    HasSum (fun i : FockIdx => ggeSymbol L ε hε c i * φ (jointChargeEigenvalues L ε hε F i))
      (∫ E, quantumDensity L hc ε E * φ (labelChargeVector L hc F ε E)
        ∂fullWeightActionLaw hc L) := by
  have hI := (integrable_quantumChargeLaw_iff L ε hε F hc φ hφ).mpr h
  rw [← integral_quantumChargeLaw_fun L ε hε F hc φ hφ]
  have hI' := hI
  rw [quantumChargeLaw_eq_sum L ε hε F] at hI'
  have hfin : ∀ n : ℤ →₀ ℕ, ENNReal.ofReal (ggeSymbol L ε hε c (configLabel n)) ≠ ⊤ :=
    fun _ => ENNReal.ofReal_ne_top
  have hsum := (integrable_sum_dirac_iff (f := φ) hfin).mp hI'
  have hs := hasSum_integral_sum_dirac (f := φ) hfin hsum
  rw [← quantumChargeLaw_eq_sum L ε hε F] at hs
  have hfun : (fun n : ℤ →₀ ℕ => (ENNReal.ofReal (ggeSymbol L ε hε c (configLabel n))).toReal •
      φ (configChargeVector L ε hε F n)) =
      fun n => ggeSymbol L ε hε c (configLabel n) * φ (configChargeVector L ε hε F n) := by
    funext n
    rw [ENNReal.toReal_ofReal (ggeSymbol_nonneg L ε hε (configLabel n)), smul_eq_mul]
  rw [hfun] at hs
  exact (Equiv.hasSum_iff (f := fun i : FockIdx =>
    ggeSymbol L ε hε c i * φ (jointChargeEigenvalues L ε hε F i)) labelConfigEquiv.symm).mp hs

/-- Absolute summability FIRST (norms of the Bethe-basis diagonal terms), then the
value of the diagonal trace. -/
theorem jointChargeExpectation_of_integrable (φ : (F → ℝ) → ℝ) (hφ : Continuous φ)
    (h : Integrable (fun E => quantumDensity L hc ε E * φ (labelChargeVector L hc F ε E))
      (fullWeightActionLaw hc L)) :
    Summable (fun i : FockIdx => ‖jointChargeTerm L ε hε F hc φ i‖) ∧
    HasSum (fun i : FockIdx => jointChargeTerm L ε hε F hc φ i)
      ((∫ E, quantumDensity L hc ε E * φ (labelChargeVector L hc F ε E)
        ∂fullWeightActionLaw hc L : ℝ) : ℂ) ∧
    jointChargeExpectation L ε hε F hc φ =
      ((∫ E, quantumDensity L hc ε E * φ (labelChargeVector L hc F ε E)
        ∂fullWeightActionLaw hc L : ℝ) : ℂ) := by
  have habs : Integrable (fun E => quantumDensity L hc ε E *
      |φ (labelChargeVector L hc F ε E)|) (fullWeightActionLaw hc L) := by
    refine h.norm.congr (Filter.Eventually.of_forall fun E => ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (quantumDensity_nonneg' L ε hε hc E)]
  have hA := hasSum_jointCharge_terms L ε hε F hc (fun x => |φ x|) (continuous_abs.comp hφ) habs
  have hnorm : Summable (fun i : FockIdx => ‖jointChargeTerm L ε hε F hc φ i‖) := by
    refine hA.summable.congr fun i => ?_
    rw [jointChargeTerm_eq L ε hε F hc, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (ggeSymbol_nonneg L ε hε i)]
  have hR := hasSum_jointCharge_terms L ε hε F hc φ hφ h
  have hC : HasSum (fun i : FockIdx => jointChargeTerm L ε hε F hc φ i)
      ((∫ E, quantumDensity L hc ε E * φ (labelChargeVector L hc F ε E)
        ∂fullWeightActionLaw hc L : ℝ) : ℂ) := by
    simp_rw [jointChargeTerm_eq L ε hε F hc]
    exact Complex.hasSum_ofReal.mpr hR
  exact ⟨hnorm, hC, hC.tsum_eq⟩

end Sum

end LiebLiniger.FixedPeriod.S5Charge
