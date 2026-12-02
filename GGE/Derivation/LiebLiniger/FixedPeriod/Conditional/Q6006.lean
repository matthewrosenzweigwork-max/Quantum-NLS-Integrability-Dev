import LiebLiniger.FixedPeriod.Conditional.Q6001
import LiebLiniger.FixedPeriod.Conditional.TraceBBochner
import LiebLiniger.FixedPeriod.Conditional.TraceBPositive

/-!
# LLFP-Q6-006, CONDITIONAL on `LLFP-EXT-BIRKHOFF` (support-only, no ledger credit, no node credit)

Frozen source `handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex` (SHA-256
`25a48388...fd561`), `fld:eq:traces` (l.1193-1201): *for fixed `k`, `T = ∫ |u^{⊗k}⟩⟨u^{⊗k}| λ_E(du)` is
positive and trace class, `Tr T = ∫ ‖u‖^{2k} dλ_E = M^k`; the mass equality is `fld:eq:noloss`.*

`λ_E` is `LLFPQ6_angleLaw L Φ E` (Q6-001 module): the image of the countable-product Haar probability of the
phase torus `ℤ → Circle` under `θ ↦ Φ_L⁻¹((√E_{-n} θ_n)_n)`.  Trace class = the TRACEB quotient space
`LLFPB6_TraceClass (Sym^k L²(T_L))` (norm = trace norm of the nuclear realization), the integral is the Bochner
integral in that Banach space; positivity is positivity of the operator image `LLFPB6_toOperator T`;
trace is the descended trace `LLFPB6_trace`.

Provider contract: `LLFPExtBirkhoffContract Φ`.  Fields used: `toCanonicalMap.analytic_symm` (BK1, continuity of `Φ⁻¹`,
hence of `Φ_L⁻¹`: strong measurability of the field) and `toCanonicalMap.mass` (BK2, `‖Φ_L⁻¹ z‖ = ‖z‖`, the mass equality `fld:eq:noloss`).
-/

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Filter Topology NlsGge NlsGge.Pilot
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Spectral

section Defs

variable (L : ℝ) [Fact (0 < L)]

/-- The classical reduced density `T_k(E) = ∫ |u^{⊗k}⟩⟨u^{⊗k}| λ_E(du)` (Bochner integral in the trace-class space). -/
def LLFPQ6006_classicalRDM (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates) (E : ℤ → ℝ) (k : ℕ) :
    LLFPB6_TraceClass (SymmetricSector (volume : Measure (AddCircle L)) k) :=
  ∫ u, LLFPB6_physicalTC (volume : Measure (AddCircle L)) k u ∂(LLFPQ6_angleLaw L Φ E)

end Defs

section Field

variable (L : ℝ) [Fact (0 < L)] {Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates}

/-- Continuity of the period-`L` inverse Birkhoff map (from BK1 `analytic_symm`). -/
theorem LLFPQ6006_inv_continuous (h : LLFPBirkhoffCanonicalMap Φ) :
    Continuous (LLFPCond_aux_F6_inv L Φ) :=
  continuousOn_univ.mp (LLFPCond_aux_F6_inv_analytic L Φ h).continuousOn

/-- Mass equality for the inverse of the period transport (from BK2 `mass`). -/
theorem LLFPQ6006_inv_norm (h : LLFPBirkhoffCanonicalMap Φ) (y : LLFPBirkhoffCoordinates) :
    ‖LLFPCond_aux_F6_inv L Φ y‖ = ‖y‖ := by
  have := LLFPCond_aux_F6_mass L Φ h (LLFPCond_aux_F6_inv L Φ y)
  rw [LLFPCond_aux_F6_right_inv] at this
  exact this.symm

/-- The physical field at one phase configuration of a finite-mass action. -/
def LLFPQ6006_field (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates) (E : ℤ → ℝ)
    (hE : E ∈ LLFPB6_FiniteMass) (θ : ℤ → Circle) : Lp ℂ 2 (volume : Measure (AddCircle L)) :=
  LLFPCond_aux_F6_inv L Φ (LLFPB6_actionAngleCoord (Equiv.neg ℤ) E θ hE)

theorem LLFPQ6006_field_stronglyMeasurable (h : LLFPBirkhoffCanonicalMap Φ)
    (E : ℤ → ℝ) (hE : E ∈ LLFPB6_FiniteMass) :
    StronglyMeasurable (LLFPQ6006_field L Φ E hE) :=
  LLFPB6_actionAngle_field_stronglyMeasurable (volume : Measure (AddCircle L)) (Equiv.neg ℤ)
    (fun _ : ℤ → Circle => E) (fun θ => θ) measurable_const measurable_id (fun _ => hE)
    (LLFPCond_aux_F6_inv L Φ) (LLFPQ6006_inv_continuous L h)

/-- The mass identity on the support: `‖u‖² = ∑ E` for `u = Φ_L⁻¹ z`, `|z_{-m}|² = E_m` (`fld:eq:noloss`). -/
theorem LLFPQ6006_field_norm_sq (h : LLFPBirkhoffCanonicalMap Φ)
    (E : ℤ → ℝ) (hE : E ∈ LLFPB6_FiniteMass) (θ : ℤ → Circle) :
    ‖LLFPQ6006_field L Φ E hE θ‖ ^ 2 = ∑' m, E m := by
  unfold LLFPQ6006_field
  rw [LLFPQ6006_inv_norm L h, LLFPB6_actionAngleCoord_norm_sq]

theorem LLFPQ6006_angleLaw_eq_map (E : ℤ → ℝ) (hE : E ∈ LLFPB6_FiniteMass) :
    LLFPQ6_angleLaw L Φ E = LLFPQ6_torusHaar.map (LLFPQ6006_field L Φ E hE) := by
  unfold LLFPQ6_angleLaw
  rw [dif_pos hE]
  rfl

theorem LLFPQ6006_angleLaw_isProbability (h : LLFPBirkhoffCanonicalMap Φ)
    (E : ℤ → ℝ) (hE : E ∈ LLFPB6_FiniteMass) : IsProbabilityMeasure (LLFPQ6_angleLaw L Φ E) := by
  rw [LLFPQ6006_angleLaw_eq_map L E hE]
  have : IsProbabilityMeasure (LLFPQ6_torusHaar) := by
    unfold LLFPQ6_torusHaar
    infer_instance
  exact ⟨by
    rw [Measure.map_apply_of_aemeasurable (LLFPQ6006_field_stronglyMeasurable L h E hE).aemeasurable
      MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- Mass equality `fld:eq:noloss` under `λ_E`: `‖u‖² = M` for `λ_E`-almost every `u`. -/
theorem LLFPQ6006_angleLaw_norm_sq_ae (h : LLFPBirkhoffCanonicalMap Φ)
    (E : ℤ → ℝ) (hE : E ∈ LLFPB6_FiniteMass) :
    ∀ᵐ u ∂(LLFPQ6_angleLaw L Φ E), ‖u‖ ^ 2 = ∑' m, E m := by
  rw [LLFPQ6006_angleLaw_eq_map L E hE]
  rw [ae_map_iff (LLFPQ6006_field_stronglyMeasurable L h E hE).aemeasurable
    (isClosed_eq (by fun_prop) continuous_const).measurableSet]
  exact Filter.Eventually.of_forall (LLFPQ6006_field_norm_sq L h E hE)

end Field

section Main

variable (L : ℝ) [Fact (0 < L)] {Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates}

/-- The identity on `L²(T_L)` is a.e. strongly measurable for `λ_E` (the law is carried by the separable
closure of the range of a strongly measurable field). -/
theorem LLFPQ6006_aestronglyMeasurable_id (h : LLFPBirkhoffCanonicalMap Φ) (E : ℤ → ℝ)
    (hE : E ∈ LLFPB6_FiniteMass) :
    AEStronglyMeasurable (fun u : Lp ℂ 2 (volume : Measure (AddCircle L)) => u)
      (LLFPQ6_angleLaw L Φ E) := by
  have hφ := LLFPQ6006_field_stronglyMeasurable L h E hE
  rw [LLFPQ6006_angleLaw_eq_map L E hE]
  rw [aestronglyMeasurable_iff_aemeasurable_separable]
  refine ⟨aemeasurable_id, closure (Set.range (LLFPQ6006_field L Φ E hE)),
    hφ.isSeparable_range.closure, ?_⟩
  exact (ae_map_iff hφ.aemeasurable isClosed_closure.measurableSet).2
    (Filter.Eventually.of_forall (fun θ => subset_closure ⟨θ, rfl⟩))

/-- Core (finite-mass action): integrability, positivity, exact trace and trace norm `M^k`, and
`∫ ‖u‖^{2k} dλ_E = M^k`, from `BK1`/`BK2` (`LLFPBirkhoffCanonicalMap`). -/
theorem LLFPQ6006_core (h : LLFPBirkhoffCanonicalMap Φ) (E : ℤ → ℝ) (hE : E ∈ LLFPB6_FiniteMass)
    (k : ℕ) (hk : 1 ≤ k) :
    Integrable (fun u => LLFPB6_physicalTC (volume : Measure (AddCircle L)) k u)
        (LLFPQ6_angleLaw L Φ E) ∧
      (LLFPB6_toOperator (LLFPQ6006_classicalRDM L Φ E k)).IsPositive ∧
      LLFPB6_trace (LLFPQ6006_classicalRDM L Φ E k) = (((∑' m, E m) ^ k : ℝ) : ℂ) ∧
      ‖LLFPQ6006_classicalRDM L Φ E k‖ = (∑' m, E m) ^ k ∧
      ∫ u, ‖u‖ ^ (2 * k) ∂(LLFPQ6_angleLaw L Φ E) = (∑' m, E m) ^ k := by
  have hprob := LLFPQ6006_angleLaw_isProbability L h E hE
  have hφ := LLFPQ6006_field_stronglyMeasurable L h E hE
  have hf : AEStronglyMeasurable
      (fun u : Lp ℂ 2 (volume : Measure (AddCircle L)) =>
        LLFPB6_physicalTC (volume : Measure (AddCircle L)) k u) (LLFPQ6_angleLaw L Φ E) :=
    (LLFPB6_physicalTC_continuous (volume : Measure (AddCircle L)) k hk).comp_aestronglyMeasurable
      (LLFPQ6006_aestronglyMeasurable_id L h E hE)
  have key := LLFPB6_physicalTC_bochner_sphere (volume : Measure (AddCircle L))
    LLFPQ6_torusHaar k hk (LLFPQ6006_field L Φ E hE) hφ (∑' m, E m)
    (Filter.Eventually.of_forall (LLFPQ6006_field_norm_sq L h E hE))
  have hmap := LLFPQ6006_angleLaw_eq_map L (Φ := Φ) E hE
  have hf' : AEStronglyMeasurable
      (fun u : Lp ℂ 2 (volume : Measure (AddCircle L)) =>
        LLFPB6_physicalTC (volume : Measure (AddCircle L)) k u)
      (LLFPQ6_torusHaar.map (LLFPQ6006_field L Φ E hE)) :=
    (congrArg (fun μ => AEStronglyMeasurable
      (fun u : Lp ℂ 2 (volume : Measure (AddCircle L)) =>
        LLFPB6_physicalTC (volume : Measure (AddCircle L)) k u) μ) hmap).mp hf
  have h1 : Integrable ((fun u => LLFPB6_physicalTC (volume : Measure (AddCircle L)) k u) ∘
      (LLFPQ6006_field L Φ E hE)) LLFPQ6_torusHaar := key.1
  have hint : Integrable (fun u => LLFPB6_physicalTC (volume : Measure (AddCircle L)) k u)
      (LLFPQ6_angleLaw L Φ E) :=
    (congrArg (fun μ => Integrable
      (fun u : Lp ℂ 2 (volume : Measure (AddCircle L)) =>
        LLFPB6_physicalTC (volume : Measure (AddCircle L)) k u) μ) hmap).mpr
      ((integrable_map_measure hf' hφ.aemeasurable).2 h1)
  have hT : LLFPQ6006_classicalRDM L Φ E k =
      ∫ θ, LLFPB6_physicalTC (volume : Measure (AddCircle L)) k (LLFPQ6006_field L Φ E hE θ)
        ∂LLFPQ6_torusHaar :=
    (congrArg (fun μ => ∫ u, LLFPB6_physicalTC (volume : Measure (AddCircle L)) k u ∂μ) hmap).trans
      (integral_map hφ.aemeasurable hf')
  refine ⟨hint, ?_, ?_, ?_, ?_⟩
  · exact LLFPB6_toOperator_integral_isPositive (K := SymmetricSector (volume : Measure (AddCircle L)) k)
      (ν := LLFPQ6_angleLaw L Φ E)
      (fun u => pureSymmetricTensor (volume : Measure (AddCircle L)) k u) hint
  · exact (congrArg (LLFPB6_trace (H := SymmetricSector (volume : Measure (AddCircle L)) k)) hT).trans key.2.1
  · exact (congrArg (fun T => ‖T‖) hT).trans key.2.2
  · have hae : ∀ᵐ u ∂(LLFPQ6_angleLaw L Φ E), ‖u‖ ^ (2 * k) = (∑' m, E m) ^ k := by
      filter_upwards [LLFPQ6006_angleLaw_norm_sq_ae L h E hE] with u hu
      rw [pow_mul, hu]
    rw [integral_congr_ae hae]
    simp

end Main

section Headline

variable {c : ℕ → ℝ} (L : ℝ) [Fact (0 < L)]
  {Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates}

/-- `λ_E` is a probability measure (for any finite-mass action; needs only the continuity BK1). -/
theorem LLFPQ6006_conditional_probability (hB : LLFPExtBirkhoffContract Φ) (E : ℤ → ℝ)
    (hE0 : ∀ m, 0 ≤ E m) (hs : Summable E) : IsProbabilityMeasure (LLFPQ6_angleLaw L Φ E) :=
  LLFPQ6006_angleLaw_isProbability L hB.toCanonicalMap E ⟨hE0, hs⟩

/-- Source literal reading: `E_m ≥ 0` and `∑ E_m < ∞` (finite mass), `k ≥ 1`. -/
theorem LLFPQ6006_conditional_of_summable (hB : LLFPExtBirkhoffContract Φ) (E : ℤ → ℝ)
    (hE0 : ∀ m, 0 ≤ E m) (hs : Summable E) (k : ℕ) (hk : 1 ≤ k) :
    Integrable (fun u => LLFPB6_physicalTC (volume : Measure (AddCircle L)) k u)
        (LLFPQ6_angleLaw L Φ E) ∧
      (LLFPB6_toOperator (LLFPQ6006_classicalRDM L Φ E k)).IsPositive ∧
      LLFPB6_trace (LLFPQ6006_classicalRDM L Φ E k) = (((∑' m, E m) ^ k : ℝ) : ℂ) ∧
      ‖LLFPQ6006_classicalRDM L Φ E k‖ = (∑' m, E m) ^ k ∧
      ∫ u, ‖u‖ ^ (2 * k) ∂(LLFPQ6_angleLaw L Φ E) = (∑' m, E m) ^ k :=
  LLFPQ6006_core L hB.toCanonicalMap E ⟨hE0, hs⟩ k hk

/-- **LLFP-Q6-006, conditional on EXT-BIRKHOFF (headline).**  For the weight data `cb`, `L > 0`, every admissible
action `E` (`E_m ≥ 0`, finite full weight sum), `M = ∑ E_m`, every `k ≥ 1`, and every unit-period Birkhoff map
`Φ` satisfying the open provider contract `LLFPExtBirkhoffContract Φ`: the rank-one field
`u ↦ |u^{⊗k}⟩⟨u^{⊗k}|` is Bochner integrable (in the trace-class space) against `λ_E`; the integral
`T = classicalRDM` is a positive operator; `Tr T = M^k` and `‖T‖₁ = M^k` (trace norm, i.e. the trace is the norm of a
positive operator) and `∫ ‖u‖^{2k} dλ_E = M^k`.  Contract fields used: BK1 `analytic_symm` (continuity), BK2 `mass`. -/
theorem LLFPQ6006_conditional (cb : CoefficientBounds c) (hB : LLFPExtBirkhoffContract Φ) (E : ℤ → ℝ)
    (hE : E ∈ admissibleActionSet c L) (k : ℕ) (hk : 1 ≤ k) :
    Integrable (fun u => LLFPB6_physicalTC (volume : Measure (AddCircle L)) k u)
        (LLFPQ6_angleLaw L Φ E) ∧
      (LLFPB6_toOperator (LLFPQ6006_classicalRDM L Φ E k)).IsPositive ∧
      LLFPB6_trace (LLFPQ6006_classicalRDM L Φ E k) = (((∑' m, E m) ^ k : ℝ) : ℂ) ∧
      ‖LLFPQ6006_classicalRDM L Φ E k‖ = (∑' m, E m) ^ k ∧
      ∫ u, ‖u‖ ^ (2 * k) ∂(LLFPQ6_angleLaw L Φ E) = (∑' m, E m) ^ k :=
  LLFPQ6006_conditional_of_summable L hB E hE.1
    (admissibleActionSet_mass_energy_summable cb L (Fact.out : 0 < L) E hE).1 k hk

/-- The source chain `Tr T = ∫ ‖u‖^{2k} dλ_E = M^k` (`fld:eq:traces`, right half). -/
theorem LLFPQ6006_trace_eq_moment (cb : CoefficientBounds c) (hB : LLFPExtBirkhoffContract Φ) (E : ℤ → ℝ)
    (hE : E ∈ admissibleActionSet c L) (k : ℕ) (hk : 1 ≤ k) :
    LLFPB6_trace (LLFPQ6006_classicalRDM L Φ E k) =
        ((∫ u, ‖u‖ ^ (2 * k) ∂(LLFPQ6_angleLaw L Φ E) : ℝ) : ℂ) ∧
      ∫ u, ‖u‖ ^ (2 * k) ∂(LLFPQ6_angleLaw L Φ E) = (∑' m, E m) ^ k := by
  have h := LLFPQ6006_conditional L cb hB E hE k hk
  exact ⟨h.2.2.1.trans (congrArg (fun r : ℝ => (r : ℂ)) h.2.2.2.2.symm), h.2.2.2.2⟩

/-- Consistency with the operator-level definition: the operator image of `T` is the Bochner integral
in `B(Sym^k L²)` of the repository's `physicalRankOneTensor`, `u ↦ |u^{⊗k}⟩⟨u^{⊗k}|`. -/
theorem LLFPQ6006_toOperator_integral (hB : LLFPExtBirkhoffContract Φ) (E : ℤ → ℝ)
    (hE0 : ∀ m, 0 ≤ E m) (hs : Summable E) (k : ℕ) (hk : 1 ≤ k) :
    LLFPB6_toOperator (LLFPQ6006_classicalRDM L Φ E k) =
      ∫ u, RankOneTensor.physicalRankOneTensor (volume : Measure (AddCircle L)) k u
        ∂(LLFPQ6_angleLaw L Φ E) := by
  have hint := (LLFPQ6006_conditional_of_summable L hB E hE0 hs k hk).1
  have h1 := ContinuousLinearMap.integral_comp_comm
    (LLFPB6_toOperator (H := SymmetricSector (volume : Measure (AddCircle L)) k)) hint
  exact h1.symm.trans (integral_congr_ae (Filter.Eventually.of_forall
    (fun u => LLFPB6_physicalTC_toOperator (volume : Measure (AddCircle L)) k u)))

end Headline

end LiebLiniger.FixedPeriod.Conditional
