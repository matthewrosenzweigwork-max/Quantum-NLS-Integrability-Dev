import LiebLiniger.FixedPeriod.Conditional.F0019Conditional
import LiebLiniger.FixedPeriod.Conditional.TraceBActionAngle
import LiebLiniger.FixedPeriod.Conditional.TraceBBochner
import LiebLiniger.FixedPeriod.Conditional.TraceBPositive
import LiebLiniger.FixedPeriod.Quantum.CountableTorusHaar
import Mathlib.Probability.ProductMeasure

/-!
# LLFP-G-009, CONDITIONAL on `LLFP-EXT-BIRKHOFF` (support-only, no ledger credit, no node credit)

Frozen source `handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex` (SHA-256
`25a48388...fd561`), l.1232-1238 (proof of the density-matrix part of `fld:thm:GGE`), with the definition of
`lambda_E` at l.119-128 (`fld:eq:anglelaw`):

  *The map `(E, theta) ↦ Phi_L^{-1}((sqrt(E_m) exp(i theta_{-m}))_{-m})` is measurable on the finite-mass
  action set times the countable phase torus.  Hence `E ↦ T(E) = ∫ |u^{⊗k}⟩⟨u^{⊗k}| dlambda_E(u)` is strongly
  measurable and `‖T(E)‖₁ = M(E)^k`.*

The statement is the ORIGINAL one.  The only added hypothesis is the shared provider contract
`hB : LLFPExtBirkhoffContract Φ` (EXT-BIRKHOFF stays OPEN), entering through the conditional parents
`LLFP-F0-006` (the period-`L` map `Φ_L = LLFPBirkhoffPeriodMap L Φ` and its inverse `LLFPPeriodBirkhoffInv L Φ`
are DEFINED from the unit-period `Φ`, never assumed) and `LLFP-F0-019` (`lambda_E = LLFPAngleLaw`).

* `lambda_E` is literally the F0-019 object `LLFPAngleLaw` (push-forward of the countable product Haar probability of
  the ACTIVE phase torus under `θ ↦ Φ_L⁻¹ (actionPhaseMap θ)`).  The bridge theorem `LLFPG009L_integral_angleLaw`
  (`Mathlib.Probability.ProductMeasure.infinitePi_map_restrict'`) identifies `∫ g dlambda_E` with the integral of `g`
  over the FULL phase torus `ℤ → Circle` (phases at zero coordinates are irrelevant), which is what makes the
  `(E, θ)`-joint measurability usable.
* `T(E)` takes values in the TRACEB trace-class space `LLFPB6_TraceClass (SymmetricSector volume k)`; `‖·‖₁` is its
  quotient norm (the nuclear norm; the identification with the repository's CFC trace norm is not proved, see NOTES).

Fields of the contract used: BK1 `analytic_symm` (continuity of `Φ_L⁻¹`) and BK2 `mass` (`‖Φ_L u‖ = ‖u‖`, hence
`‖Φ_L⁻¹ z‖ = ‖z‖`), both through `hB.toCanonicalMap`; nothing else.  Aux names `LLFPCond_aux_G9_*`.
-/

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory NlsGge.Pilot LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.FiniteRotations
open scoped ENNReal

/-! ### Definitions -/

/-- The finite-mass action set (`E_m ≥ 0`, `∑ E_m < ∞`) as a type; its σ-algebra is the subspace σ-algebra of
`ℤ → ℝ`. -/
abbrev LLFPG009L_FiniteMassSet : Type := {E : ℤ → ℝ // E ∈ LLFPB6_FiniteMass}

/-- The countable product Haar probability of the full phase torus `ℤ → Circle`. -/
abbrev LLFPG009L_torusHaar : Measure (ℤ → Circle) :=
  ((LLFPUnitTorusCandidate.countableCircleHaar ℤ : ProbabilityMeasure (ℤ → Circle)) : Measure (ℤ → Circle))

section Defs

variable (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- The parametrization `(E, θ) ↦ Φ_L⁻¹ ((√(E_{-n}) θ_n)_n)` (`z_{-m} = √(E_m) e^{iθ_{-m}}`, the phase being
indexed by the Birkhoff index). -/
def LLFPG009L_param (E : LLFPG009L_FiniteMassSet) (θ : ℤ → Circle) : LLFPPeriodPhysicalL2 L :=
  LLFPPeriodBirkhoffInv L Φ (LLFPB6_actionAngleCoord (Equiv.neg ℤ) E.1 θ E.2)

variable [MeasurableSpace (LLFPPeriodPhysicalL2 L)]

/-- The classical RDM kernel `T(E) = ∫ |u^{⊗k}⟩⟨u^{⊗k}| dλ_E(u)` for a finite-mass action `E`; `λ_E` is the F0-019
angle law `LLFPAngleLaw`. -/
def LLFPG009L_actionRDM (k : ℕ) (E : LLFPG009L_FiniteMassSet) :
    LLFPB6_TraceClass (SymmetricSector (volume : Measure (AddCircle L)) k) :=
  ∫ u, LLFPB6_physicalTC (volume : Measure (AddCircle L)) k u
    ∂(LLFPAngleLaw L Φ E.1 E.2.1 E.2.2)

end Defs

/-! ### Properties of `Φ_L⁻¹` from the contract -/

section Inverse

variable (L : ℝ) [Fact (0 < L)] {Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates}

/-- BK1: continuity of `Φ_L⁻¹`. -/
theorem LLFPG009L_inv_continuous (h : LLFPBirkhoffCanonicalMap Φ) :
    Continuous (LLFPPeriodBirkhoffInv L Φ) :=
  LLFPCond_aux_F19_inv_continuous L Φ h

/-- BK2 at period `L`: `Φ_L⁻¹` preserves the norm. -/
theorem LLFPG009L_inv_norm (h : LLFPBirkhoffCanonicalMap Φ) (z : LLFPBirkhoffCoordinates) :
    ‖LLFPPeriodBirkhoffInv L Φ z‖ = ‖z‖ := by
  have h1 := LLFPCond_aux_F6_mass L Φ h (LLFPPeriodBirkhoffInv L Φ z)
  have h2 : LLFPBirkhoffPeriodMap L Φ (LLFPPeriodBirkhoffInv L Φ z) = z :=
    LLFPCond_aux_F6_right_inv L Φ z
  rw [h2] at h1
  exact h1.symm

theorem LLFPG009L_param_norm_sq (h : LLFPBirkhoffCanonicalMap Φ) (E : LLFPG009L_FiniteMassSet)
    (θ : ℤ → Circle) : ‖LLFPG009L_param L Φ E θ‖ ^ 2 = ∑' m, E.1 m := by
  unfold LLFPG009L_param
  rw [LLFPG009L_inv_norm L h, LLFPB6_actionAngleCoord_norm_sq]

/-- Part 1 (strong form): the parametrization is strongly measurable on `FiniteMass × torus`. -/
theorem LLFPG009L_param_stronglyMeasurable (h : LLFPBirkhoffCanonicalMap Φ) :
    StronglyMeasurable (fun p : LLFPG009L_FiniteMassSet × (ℤ → Circle) =>
      LLFPG009L_param L Φ p.1 p.2) :=
  LLFPB6_actionAngle_field_stronglyMeasurable (volume : Measure (AddCircle L)) (Equiv.neg ℤ)
    (fun p : LLFPG009L_FiniteMassSet × (ℤ → Circle) => p.1.1) (fun p => p.2)
    (measurable_subtype_coe.comp measurable_fst) measurable_snd (fun p => p.1.2)
    (LLFPPeriodBirkhoffInv L Φ) (LLFPG009L_inv_continuous L h)

/-- At a fixed action, the field is strongly measurable in the phases. -/
theorem LLFPG009L_field_stronglyMeasurable (h : LLFPBirkhoffCanonicalMap Φ) (E : LLFPG009L_FiniteMassSet) :
    StronglyMeasurable (fun θ : ℤ → Circle => LLFPG009L_param L Φ E θ) :=
  LLFPB6_actionAngle_field_stronglyMeasurable (volume : Measure (AddCircle L)) (Equiv.neg ℤ)
    (fun _ : ℤ → Circle => E.1) (fun θ => θ) measurable_const measurable_id (fun _ => E.2)
    (LLFPPeriodBirkhoffInv L Φ) (LLFPG009L_inv_continuous L h)

end Inverse

/-! ### The angle law as a full-torus image -/

section Bridge

variable (L : ℝ) [Fact (0 < L)] {Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates}

/-- The F0-019 angle map composed with the restriction of a full phase family to the active indices is the
`G-009` parametrization. -/
theorem LLFPCond_aux_G9_angleMap_restrict (E : LLFPG009L_FiniteMassSet) (θ : ℤ → Circle) :
    LLFPAngleMap L Φ E.1 E.2.1 E.2.2
        (({n : ℤ | 0 < LLFPF19_action E.1 n}).domRestrict θ) = LLFPG009L_param L Φ E θ := by
  unfold LLFPAngleMap LLFPG009L_param
  congr 1
  apply Subtype.ext
  funext n
  change actionPhaseCoordinate (LLFPF19_action E.1) _ n =
    ((Real.sqrt (E.1 (Equiv.neg ℤ n)) : ℝ) : ℂ) * ((θ n : Circle) : ℂ)
  unfold actionPhaseCoordinate
  by_cases hn : 0 < LLFPF19_action E.1 n
  · rw [dite_eq_left hn]
    rfl
  · rw [dite_eq_right hn]
    have h0 : E.1 (-n) = 0 :=
      le_antisymm (le_of_not_gt hn) (E.2.1 (-n))
    change (0 : ℂ) = ((Real.sqrt (E.1 (-n)) : ℝ) : ℂ) * _
    rw [h0, Real.sqrt_zero]
    simp

/-- Integrals against `λ_E` (F0-019) are integrals over the FULL phase torus of the composite with the
parametrization.  The integrand is any continuous map into a complete normed space. -/
theorem LLFPG009L_integral_angleLaw [MeasurableSpace (LLFPPeriodPhysicalL2 L)]
    [BorelSpace (LLFPPeriodPhysicalL2 L)] (h : LLFPBirkhoffCanonicalMap Φ) (E : LLFPG009L_FiniteMassSet)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (g : LLFPPeriodPhysicalL2 L → F) (hg : Continuous g) :
    ∫ u, g u ∂(LLFPAngleLaw L Φ E.1 E.2.1 E.2.2) =
      ∫ θ, g (LLFPG009L_param L Φ E θ) ∂LLFPG009L_torusHaar := by
  have hmeas := LLFPCond_aux_F19_angleMap_measurable L Φ E.1 E.2.1 E.2.2 h
  have hcont := LLFPCond_aux_F19_angleMap_continuous L Φ E.1 E.2.1 E.2.2 h
  unfold LLFPAngleLaw
  have hsupp := LLFPF19_angleLaw_support L Φ E.1 E.2.1 E.2.2 h
  have hK := LLFPF19_torus_measurableSet L Φ E.1 E.2.1 E.2.2 h
  have hKc := LLFPF19_torus_isCompact L Φ E.1 E.2.1 E.2.2 h
  have hae : AEStronglyMeasurable g (Measure.map (LLFPAngleMap L Φ E.1 E.2.1 E.2.2)
      ((LLFPUnitTorusCandidate.countableCircleHaar (ActiveAction (LLFPF19_action E.1)) :
        ProbabilityMeasure (ActionPhases (LLFPF19_action E.1))) :
        Measure (ActionPhases (LLFPF19_action E.1)))) := by
    have h1 := hg.continuousOn.aestronglyMeasurable_of_isCompact (μ := LLFPAngleLaw L Φ E.1 E.2.1 E.2.2)
      hKc hK
    have h2 : (LLFPAngleLaw L Φ E.1 E.2.1 E.2.2).restrict (LLFPActionTorus L Φ E.1) =
        LLFPAngleLaw L Φ E.1 E.2.1 E.2.2 :=
      Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hsupp.2)
    rw [h2] at h1
    exact h1
  rw [integral_map hmeas.aemeasurable hae]
  have hres : (Measure.infinitePi (fun _ : ℤ => (LLFPUnitTorusCandidate.circleUniform : Measure Circle))).map
      ({n : ℤ | 0 < LLFPF19_action E.1 n}).domRestrict =
      (Measure.infinitePi (fun _ : {n : ℤ | 0 < LLFPF19_action E.1 n} =>
        (LLFPUnitTorusCandidate.circleUniform : Measure Circle))) :=
    Measure.infinitePi_map_restrict' (μ := fun _ : ℤ => (LLFPUnitTorusCandidate.circleUniform : Measure Circle))
  have hrm : Measurable (({n : ℤ | 0 < LLFPF19_action E.1 n}).domRestrict :
      (ℤ → Circle) → ({n : ℤ | 0 < LLFPF19_action E.1 n} → Circle)) := by fun_prop
  have hG : StronglyMeasurable (fun x : ActionPhases (LLFPF19_action E.1) =>
      g (LLFPAngleMap L Φ E.1 E.2.1 E.2.2 x)) :=
    (hg.comp hcont).stronglyMeasurable
  change ∫ x, g (LLFPAngleMap L Φ E.1 E.2.1 E.2.2 x) ∂(Measure.infinitePi
      (fun _ : {n : ℤ | 0 < LLFPF19_action E.1 n} => (LLFPUnitTorusCandidate.circleUniform : Measure Circle))) = _
  rw [← hres, integral_map_of_stronglyMeasurable hrm hG]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun θ => ?_))
  simp only
  rw [LLFPCond_aux_G9_angleMap_restrict]

end Bridge

/-! ### The kernel `T(E)` -/

section Kernel

variable (L : ℝ) [Fact (0 < L)] {Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates}
  [MeasurableSpace (LLFPPeriodPhysicalL2 L)] [BorelSpace (LLFPPeriodPhysicalL2 L)]

/-- `T(E)` as the Bochner integral over the full phase torus (`k ≥ 1`). -/
theorem LLFPG009L_actionRDM_eq_torus (h : LLFPBirkhoffCanonicalMap Φ) (k : ℕ) (hk : 1 ≤ k)
    (E : LLFPG009L_FiniteMassSet) :
    LLFPG009L_actionRDM L Φ k E =
      ∫ θ, LLFPB6_physicalTC (volume : Measure (AddCircle L)) k (LLFPG009L_param L Φ E θ)
        ∂LLFPG009L_torusHaar :=
  LLFPG009L_integral_angleLaw L h E _ (LLFPB6_physicalTC_continuous (volume : Measure (AddCircle L)) k hk)

/-- Exact trace, exact trace norm and integrability, for every finite-mass action (`k ≥ 1`). -/
theorem LLFPG009L_actionRDM_bochner (h : LLFPBirkhoffCanonicalMap Φ) (k : ℕ) (hk : 1 ≤ k)
    (E : LLFPG009L_FiniteMassSet) :
    Integrable (fun θ => LLFPB6_physicalTC (volume : Measure (AddCircle L)) k
        (LLFPG009L_param L Φ E θ)) LLFPG009L_torusHaar ∧
      LLFPB6_trace (H := SymmetricSector (volume : Measure (AddCircle L)) k)
          (LLFPG009L_actionRDM L Φ k E) = (((∑' m, E.1 m) ^ k : ℝ) : ℂ) ∧
      ‖LLFPG009L_actionRDM L Φ k E‖ = (∑' m, E.1 m) ^ k := by
  have key := LLFPB6_physicalTC_bochner_sphere (volume : Measure (AddCircle L)) LLFPG009L_torusHaar k hk
    (fun θ => LLFPG009L_param L Φ E θ)
    (LLFPG009L_field_stronglyMeasurable L h E)
    (∑' m, E.1 m) (Filter.Eventually.of_forall (LLFPG009L_param_norm_sq L h E))
  have e := LLFPG009L_actionRDM_eq_torus L h k hk E
  obtain ⟨k1, k2, k3⟩ := key
  refine ⟨k1, ?_, ?_⟩
  · exact (congrArg (LLFPB6_trace (H := SymmetricSector (volume : Measure (AddCircle L)) k)) e).trans k2
  · exact (congrArg norm e).trans k3

/-- Positivity of the operator image of `T(E)` (`k ≥ 1`). -/
theorem LLFPG009L_actionRDM_isPositive (h : LLFPBirkhoffCanonicalMap Φ) (k : ℕ) (hk : 1 ≤ k)
    (E : LLFPG009L_FiniteMassSet) :
    (LLFPB6_toOperator (LLFPG009L_actionRDM L Φ k E)).IsPositive := by
  have hint := (LLFPG009L_actionRDM_bochner L h k hk E).1
  have e := LLFPG009L_actionRDM_eq_torus L h k hk E
  have hp := LLFPB6_toOperator_integral_isPositive
    (K := SymmetricSector (volume : Measure (AddCircle L)) k) (ν := LLFPG009L_torusHaar)
    (fun θ => pureSymmetricTensor (volume : Measure (AddCircle L)) k (LLFPG009L_param L Φ E θ)) hint
  exact (congrArg (fun T => (LLFPB6_toOperator T).IsPositive) e).mpr hp

/-- Part 2: `E ↦ T(E)` is strongly measurable on the finite-mass action set (`k ≥ 1`). -/
theorem LLFPG009L_actionRDM_stronglyMeasurable (h : LLFPBirkhoffCanonicalMap Φ) (k : ℕ) (hk : 1 ≤ k) :
    StronglyMeasurable (LLFPG009L_actionRDM L Φ k) := by
  have hjoint : StronglyMeasurable (fun p : LLFPG009L_FiniteMassSet × (ℤ → Circle) =>
      LLFPB6_physicalTC (volume : Measure (AddCircle L)) k (LLFPG009L_param L Φ p.1 p.2)) :=
    (LLFPB6_physicalTC_continuous (volume : Measure (AddCircle L)) k hk).comp_stronglyMeasurable
      (LLFPG009L_param_stronglyMeasurable L h)
  have h2 := hjoint.integral_prod_right' (ν := LLFPG009L_torusHaar)
  have : LLFPG009L_actionRDM L Φ k = fun E =>
      ∫ θ, LLFPB6_physicalTC (volume : Measure (AddCircle L)) k (LLFPG009L_param L Φ E θ)
        ∂LLFPG009L_torusHaar :=
    funext (fun E => LLFPG009L_actionRDM_eq_torus L h k hk E)
  rw [this]
  exact h2

/-! ### The vacuum sector `k = 0` -/

omit [MeasurableSpace (LLFPPeriodPhysicalL2 L)] [BorelSpace (LLFPPeriodPhysicalL2 L)] in
/-- For `k = 0` the lifted rank-one tensor is the same vacuum projection for every field. -/
theorem LLFPG009L_physicalTC_zero (u v : LLFPPeriodPhysicalL2 L) :
    LLFPB6_physicalTC (volume : Measure (AddCircle L)) 0 u =
      LLFPB6_physicalTC (volume : Measure (AddCircle L)) 0 v := by
  have hp : pureSymmetricTensor (volume : Measure (AddCircle L)) 0 u =
      pureSymmetricTensor (volume : Measure (AddCircle L)) 0 v := by
    set a := pureSymmetricTensor (volume : Measure (AddCircle L)) 0 u with ha
    set b := pureSymmetricTensor (volume : Measure (AddCircle L)) 0 v with hb
    have h0 : inner ℂ (a - b) (a - b) = (0 : ℂ) := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right]
      simp only [ha, hb, inner_pureSymmetricTensor, pow_zero]
      ring
    exact sub_eq_zero.1 (inner_self_eq_zero.1 h0)
  unfold LLFPB6_physicalTC
  rw [hp]

omit [BorelSpace (LLFPPeriodPhysicalL2 L)] in
/-- `T(E)` for `k = 0` is the vacuum projection (`λ_E` is a probability measure, F0-019). -/
theorem LLFPG009L_actionRDM_zero (E : LLFPG009L_FiniteMassSet) :
    LLFPG009L_actionRDM L Φ 0 E = LLFPB6_physicalTC (volume : Measure (AddCircle L)) 0 0 := by
  have hprob := LLFPF19_angleLaw_isProbabilityMeasure L Φ E.1 E.2.1 E.2.2
  unfold LLFPG009L_actionRDM
  refine (integral_congr_ae (Filter.Eventually.of_forall
    (fun u => LLFPG009L_physicalTC_zero L u 0))).trans ?_
  simp

/-! ### Headline -/

/-- The finer form: BK1/BK2 as a type (`LLFPBirkhoffCanonicalMap Φ`). -/
theorem LLFPG009L_of_canonicalMap (h : LLFPBirkhoffCanonicalMap Φ) (k : ℕ) :
    Measurable (fun p : LLFPG009L_FiniteMassSet × (ℤ → Circle) => LLFPG009L_param L Φ p.1 p.2) ∧
    StronglyMeasurable (LLFPG009L_actionRDM L Φ k) ∧
    ∀ E : LLFPG009L_FiniteMassSet, ‖LLFPG009L_actionRDM L Φ k E‖ = (∑' m, E.1 m) ^ k := by
  refine ⟨(LLFPG009L_param_stronglyMeasurable L h).measurable, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      have : LLFPG009L_actionRDM L Φ 0 = fun _ => LLFPB6_physicalTC (volume : Measure (AddCircle L)) 0 0 :=
        funext (LLFPG009L_actionRDM_zero L)
      rw [this]
      exact stronglyMeasurable_const
    · exact LLFPG009L_actionRDM_stronglyMeasurable L h k hk
  · intro E
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      rw [LLFPG009L_actionRDM_zero L E, LLFPB6_physicalTC_norm]
      simp
    · exact (LLFPG009L_actionRDM_bochner L h k hk E).2.2

/-- **LLFP-G-009, conditional on `LLFP-EXT-BIRKHOFF`.**  The parametrization
`(E, θ) ↦ Φ_L⁻¹((√E_{-n} e^{iθ_n})_n)` is measurable on the finite-mass action set times the countable phase torus;
`E ↦ T(E) = ∫ |u^{⊗k}⟩⟨u^{⊗k}| dλ_E(u)` (`λ_E` = the F0-019 angle law) is strongly measurable into the trace-class
space of the symmetric `k`-sector; and `‖T(E)‖₁ = M(E)^k`, `M(E) = ∑ E_m`. -/
theorem LLFPG009L_conditional (hB : LLFPExtBirkhoffContract Φ) (k : ℕ) :
    Measurable (fun p : LLFPG009L_FiniteMassSet × (ℤ → Circle) => LLFPG009L_param L Φ p.1 p.2) ∧
    StronglyMeasurable (LLFPG009L_actionRDM L Φ k) ∧
    ∀ E : LLFPG009L_FiniteMassSet, ‖LLFPG009L_actionRDM L Φ k E‖ = (∑' m, E.1 m) ^ k :=
  LLFPG009L_of_canonicalMap L hB.toCanonicalMap k

end Kernel

end LiebLiniger.FixedPeriod.Conditional
