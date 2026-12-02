/-
CONDITIONAL `LLFP-F0-019` (support-only, not rooted, no ledger credit): "Transport compactness and uniform-angle
probability to physical space".  Frozen source `handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex`
l.119-128 (`fld:eq:anglelaw`, `fld:eq:torus`):

  `lambda_E` is the law of `u = Phi_L^{-1}(z)`, `z_{-m} = sqrt(E_m) e^{i theta_{-m}}`, the phases of the nonzero
  coordinates independent and uniform; it is supported on the compact set
  `K_E = {Phi_L^{-1}(z) : |z_{-m}|^2 = E_m for all m}`; compactness in `H` follows from `sum E_m < infty`,
  compactness of the product of circles and continuity of `Phi_L^{-1}`.

The statement is the ORIGINAL one.  The only added hypothesis is the shared provider contract
`hB : LLFPExtBirkhoffContract Phi` (EXT-BIRKHOFF stays OPEN), which enters only through the conditional parent
`LLFP-F0-006` (`LLFPF0006Conditional_normalization` / `LLFPBirkhoffCanonicalMap`): the period-`L` map
`Phi_L = LLFPBirkhoffPeriodMap L Phi` and its inverse `Phi_L^{-1} = LLFPCond_aux_F6_inv L Phi` are DEFINED from the
unit-period `Phi` (never assumed).  Used fields: BK1 `analytic_symm` (continuity of `Phi_L^{-1}`) and, for the
vacuum case `E = 0` only, BK2 `mass` (`Phi_L^{-1}(0) = 0`).  The exact parent `LLFP-F0-018` (`Spectral/ActionTorus`:
`actionPhaseMap`, `continuous_actionPhaseMap`, `actionPhaseMap_range`) and the exact countable product Haar
probability `countableCircleHaar` (Q5-013) are imported.

The physical Borel structure on `L^2(T_L; C)` is a section parameter `[MeasurableSpace H] [BorelSpace H]` (as in
Q2-016/Q2-018), instantiated downstream by the Q2-013 instance `physicalHMeasurableSpace`.

Aux names `LLFPCond_aux_F19_*`.
-/
import LiebLiniger.FixedPeriod.Conditional.F0006Conditional
import LiebLiniger.FixedPeriod.Spectral.ActionTorus
import LiebLiniger.FixedPeriod.Quantum.CountableTorusHaar

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory NlsGge.Pilot Set
open LiebLiniger.FixedPeriod.FiniteRotations
open scoped ENNReal

/-! ### Definitions -/

/-- The source's reflected index: the Birkhoff coordinate `z_n` carries the action `E_{-n}`
(`|z_{-m}|^2 = E_m`, source l.101-103 and l.123). -/
def LLFPF19_action (E : ℤ → ℝ) : ℤ → ℝ := fun n => E (-n)

theorem LLFPCond_aux_F19_action_nonneg {E : ℤ → ℝ} (hE0 : ∀ m, 0 ≤ E m) :
    ∀ n, 0 ≤ LLFPF19_action E n := fun n => hE0 (-n)

theorem LLFPCond_aux_F19_action_summable {E : ℤ → ℝ} (hE : Summable E) :
    Summable (LLFPF19_action E) :=
  (Equiv.neg ℤ).summable_iff.mpr hE

/-- The inverse of the period-`L` Birkhoff map `Phi_L = LLFPBirkhoffPeriodMap L Phi` (F0-006 object, defined from
the unit-period `Phi`, no hypothesis). -/
abbrev LLFPPeriodBirkhoffInv (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates) :
    LLFPBirkhoffCoordinates → LLFPPeriodPhysicalL2 L :=
  LLFPCond_aux_F6_inv L Φ

/-- **The set `K_E`** of source l.128 (`fld:eq:torus`): `{Phi_L^{-1}(z) : |z_{-m}|^2 = E_m for all m}`. -/
def LLFPActionTorus (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates) (E : ℤ → ℝ) :
    Set (LLFPPeriodPhysicalL2 L) :=
  {u | ∃ z : LLFPBirkhoffCoordinates, (∀ m : ℤ, ‖(z : ℤ → ℂ) (-m)‖ ^ 2 = E m) ∧
    LLFPPeriodBirkhoffInv L Φ z = u}

/-- The angle-to-field map `theta ↦ Phi_L^{-1}((sqrt(E_{-n}) theta_n)_n)` from the product of circles over the
ACTIVE indices (`E_{-n} > 0`; zero coordinates carry no phase) to physical space. -/
def LLFPAngleMap (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates) (E : ℤ → ℝ)
    (hE0 : ∀ m, 0 ≤ E m) (hE : Summable E) (θ : ActionPhases (LLFPF19_action E)) :
    LLFPPeriodPhysicalL2 L :=
  LLFPPeriodBirkhoffInv L Φ
    (actionPhaseMap (LLFPF19_action E) (LLFPCond_aux_F19_action_nonneg hE0)
      (LLFPCond_aux_F19_action_summable hE) θ)

/-- **The angle law `lambda_E`** of source l.121-124 (`fld:eq:anglelaw`): the image of the countable product of the
normalized uniform (Haar) probability on the unit circle, over the active indices, under the angle map. -/
def LLFPAngleLaw (L : ℝ) [Fact (0 < L)] [MeasurableSpace (LLFPPeriodPhysicalL2 L)]
    (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates) (E : ℤ → ℝ) (hE0 : ∀ m, 0 ≤ E m) (hE : Summable E) :
    Measure (LLFPPeriodPhysicalL2 L) :=
  Measure.map (LLFPAngleMap L Φ E hE0 hE)
    ((LLFPUnitTorusCandidate.countableCircleHaar (ActiveAction (LLFPF19_action E)) :
      ProbabilityMeasure (ActionPhases (LLFPF19_action E))) : Measure (ActionPhases (LLFPF19_action E)))

/-! ### Continuity, range, compactness -/

section Core

variable (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

theorem LLFPCond_aux_F19_inv_continuous (h : LLFPBirkhoffCanonicalMap Φ) :
    Continuous (LLFPPeriodBirkhoffInv L Φ) :=
  continuousOn_univ.mp (LLFPCond_aux_F6_inv_analytic L Φ h).continuousOn

variable (E : ℤ → ℝ) (hE0 : ∀ m, 0 ≤ E m) (hE : Summable E)

theorem LLFPCond_aux_F19_angleMap_continuous (h : LLFPBirkhoffCanonicalMap Φ) :
    Continuous (LLFPAngleMap L Φ E hE0 hE) :=
  (LLFPCond_aux_F19_inv_continuous L Φ h).comp
    (continuous_actionPhaseMap (LLFPF19_action E) (LLFPCond_aux_F19_action_nonneg hE0)
      (LLFPCond_aux_F19_action_summable hE))

/-- `K_E` is exactly the image of the angle map (the torus homeomorphism of F0-018 followed by `Phi_L^{-1}`). -/
theorem LLFPActionTorus_eq_range :
    LLFPActionTorus L Φ E = range (LLFPAngleMap L Φ E hE0 hE) := by
  have hrange := (actionPhaseMap_range (LLFPF19_action E) (LLFPCond_aux_F19_action_nonneg hE0)
    (LLFPCond_aux_F19_action_summable hE)).2
  ext u
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz' : actionFiber (LLFPF19_action E) z := fun n => by
      simpa [LLFPF19_action] using hz (-n)
    have hzr : z ∈ range (actionPhaseMap (LLFPF19_action E) (LLFPCond_aux_F19_action_nonneg hE0)
        (LLFPCond_aux_F19_action_summable hE)) := by
      rw [hrange]; exact hz'
    obtain ⟨θ, rfl⟩ := hzr
    exact ⟨θ, rfl⟩
  · rintro ⟨θ, rfl⟩
    refine ⟨actionPhaseMap (LLFPF19_action E) (LLFPCond_aux_F19_action_nonneg hE0)
      (LLFPCond_aux_F19_action_summable hE) θ, fun m => ?_, rfl⟩
    have := actionPhaseMap_mem_fiber (LLFPF19_action E) (LLFPCond_aux_F19_action_nonneg hE0)
      (LLFPCond_aux_F19_action_summable hE) θ (-m)
    simpa [LLFPF19_action] using this

include hE0 hE in
/-- **Compactness of `K_E` in physical `L^2`** (source l.126-128). -/
theorem LLFPF19_torus_isCompact (h : LLFPBirkhoffCanonicalMap Φ) :
    IsCompact (LLFPActionTorus L Φ E) := by
  rw [LLFPActionTorus_eq_range L Φ E hE0 hE]
  exact isCompact_range (LLFPCond_aux_F19_angleMap_continuous L Φ E hE0 hE h)

/-- The angle map is injective (phases are recovered from the field). -/
theorem LLFPF19_angleMap_injective :
    Function.Injective (LLFPAngleMap L Φ E hE0 hE) := by
  intro θ φ hθφ
  have hinj := (actionPhaseMap_range (LLFPF19_action E) (LLFPCond_aux_F19_action_nonneg hE0)
    (LLFPCond_aux_F19_action_summable hE)).1
  apply hinj
  have := congrArg (LLFPBirkhoffPeriodMap L Φ) hθφ
  unfold LLFPAngleMap at this
  rwa [LLFPCond_aux_F6_right_inv, LLFPCond_aux_F6_right_inv] at this

/-- The angle map is a closed embedding of the compact product of circles onto `K_E`: the phase torus is
homeomorphic to `K_E`. -/
theorem LLFPF19_angleMap_isClosedEmbedding (h : LLFPBirkhoffCanonicalMap Φ) :
    Topology.IsClosedEmbedding (LLFPAngleMap L Φ E hE0 hE) :=
  (LLFPCond_aux_F19_angleMap_continuous L Φ E hE0 hE h).isClosedEmbedding
    (LLFPF19_angleMap_injective L Φ E hE0 hE)

end Core

/-! ### The law: probability, support, vacuum, independent uniform phases -/

section Law

variable (L : ℝ) [Fact (0 < L)] [MeasurableSpace (LLFPPeriodPhysicalL2 L)]
  [BorelSpace (LLFPPeriodPhysicalL2 L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)
  (E : ℤ → ℝ) (hE0 : ∀ m, 0 ≤ E m) (hE : Summable E)

theorem LLFPCond_aux_F19_angleMap_measurable (h : LLFPBirkhoffCanonicalMap Φ) :
    Measurable (LLFPAngleMap L Φ E hE0 hE) :=
  (LLFPCond_aux_F19_angleMap_continuous L Φ E hE0 hE h).measurable

/-- The base measure: the countable product Haar probability of the active phase torus. -/
abbrev LLFPF19_phaseHaar : Measure (ActionPhases (LLFPF19_action E)) :=
  ((LLFPUnitTorusCandidate.countableCircleHaar (ActiveAction (LLFPF19_action E)) :
    ProbabilityMeasure (ActionPhases (LLFPF19_action E))) : Measure (ActionPhases (LLFPF19_action E)))

omit [BorelSpace (LLFPPeriodPhysicalL2 L)] in
/-- No Birkhoff hypothesis is needed for the probability property (a pushforward of a probability measure). -/
theorem LLFPF19_angleLaw_isProbabilityMeasure :
    IsProbabilityMeasure (LLFPAngleLaw L Φ E hE0 hE) := by
  unfold LLFPAngleLaw
  infer_instance

include hE0 hE in
/-- `K_E` is a (closed, hence) measurable set. -/
theorem LLFPF19_torus_measurableSet (h : LLFPBirkhoffCanonicalMap Φ) :
    MeasurableSet (LLFPActionTorus L Φ E) :=
  (LLFPF19_torus_isCompact L Φ E hE0 hE h).isClosed.measurableSet

/-- The law is supported on `K_E`: full mass on it, and no mass on the complement. -/
theorem LLFPF19_angleLaw_support (h : LLFPBirkhoffCanonicalMap Φ) :
    LLFPAngleLaw L Φ E hE0 hE (LLFPActionTorus L Φ E) = 1 ∧
      LLFPAngleLaw L Φ E hE0 hE (LLFPActionTorus L Φ E)ᶜ = 0 := by
  have := LLFPF19_angleLaw_isProbabilityMeasure L Φ E hE0 hE
  have hK := LLFPF19_torus_measurableSet L Φ E hE0 hE h
  have h1 : LLFPAngleLaw L Φ E hE0 hE (LLFPActionTorus L Φ E) = 1 := by
    unfold LLFPAngleLaw
    rw [Measure.map_apply (LLFPCond_aux_F19_angleMap_measurable L Φ E hE0 hE h) hK,
      LLFPActionTorus_eq_range L Φ E hE0 hE, preimage_range]
    exact measure_univ
  exact ⟨h1, by rw [prob_compl_eq_zero_iff hK]; exact h1⟩

/-- **The phases are independent and uniform**: for a finite set `s` of active indices and measurable circle sets
`A_n`, the law of the event "the phase of coordinate `n` lies in `A_n` for all `n ∈ s`" (the image of the cylinder
under the injective angle map, a measurable subset of `K_E`) is `∏_{n∈s} Haar(A_n)`, Haar the normalized uniform
probability `circleUniform` on the unit circle. -/
theorem LLFPF19_angleLaw_cylinder (h : LLFPBirkhoffCanonicalMap Φ) (s : Finset (ActiveAction (LLFPF19_action E)))
    (A : ActiveAction (LLFPF19_action E) → Set Circle) (hA : ∀ n ∈ s, MeasurableSet (A n)) :
    LLFPAngleLaw L Φ E hE0 hE (LLFPAngleMap L Φ E hE0 hE '' (Set.pi (s : Set _) A)) =
      ∏ n ∈ s, (LLFPUnitTorusCandidate.circleUniform : Measure Circle) (A n) := by
  have hemb := (LLFPF19_angleMap_isClosedEmbedding L Φ E hE0 hE h).measurableEmbedding
  unfold LLFPAngleLaw
  rw [hemb.map_apply, (LLFPF19_angleMap_injective L Φ E hE0 hE).preimage_image]
  exact Measure.infinitePi_pi (μ := fun _ : ActiveAction (LLFPF19_action E) =>
    (LLFPUnitTorusCandidate.circleUniform : Measure Circle)) hA

omit [BorelSpace (LLFPPeriodPhysicalL2 L)] in
/-- Hazard `E = 0`: the active index set is empty, the product is a singleton and `lambda_E` is `delta_0`. -/
theorem LLFPF19_angleLaw_zero (h : LLFPBirkhoffCanonicalMap Φ) (hz : ∀ m, E m = 0) :
    LLFPAngleLaw L Φ E hE0 hE = Measure.dirac 0 := by
  have := LLFPF19_angleLaw_isProbabilityMeasure L Φ E hE0 hE
  have hempty : IsEmpty (ActiveAction (LLFPF19_action E)) :=
    ⟨fun n => by have := n.property; simp [LLFPF19_action, hz] at this⟩
  have hinv0 : LLFPPeriodBirkhoffInv L Φ 0 = 0 := by
    have h0 : Φ.symm 0 = 0 := by
      have hm := h.mass (Φ.symm 0)
      rw [Equiv.apply_symm_apply, norm_zero] at hm
      exact norm_eq_zero.mp hm.symm
    unfold LLFPPeriodBirkhoffInv LLFPCond_aux_F6_inv
    rw [smul_zero, h0, smul_zero, map_zero]
  have hmap : LLFPAngleMap L Φ E hE0 hE = fun _ => 0 := by
    funext θ
    have : actionPhaseMap (LLFPF19_action E) (LLFPCond_aux_F19_action_nonneg hE0)
        (LLFPCond_aux_F19_action_summable hE) θ = 0 := by
      apply lp.ext
      funext n
      simp only [actionPhaseMap_apply, actionPhaseCoordinate, LLFPF19_action, hz]
      simp
    unfold LLFPAngleMap
    rw [this, hinv0]
  unfold LLFPAngleLaw
  rw [hmap, Measure.map_const, measure_univ, one_smul]

end Law

/-! ### Conditional headline theorems (contract `LLFPExtBirkhoffContract`, provider EXT-BIRKHOFF OPEN) -/

section Headline

variable (L : ℝ) [Fact (0 < L)] [MeasurableSpace (LLFPPeriodPhysicalL2 L)]
  [BorelSpace (LLFPPeriodPhysicalL2 L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)
  (hB : LLFPExtBirkhoffContract Φ) (E : ℤ → ℝ) (hE0 : ∀ m, 0 ≤ E m) (hE : Summable E)

include hB

/-- **`LLFP-F0-019`, CONDITIONAL on `LLFP-EXT-BIRKHOFF`** (through the conditional `LLFP-F0-006`; exact parent
`LLFP-F0-018`): for every `L > 0`, every unit-period map `Phi` satisfying the shared contract and every
nonnegative summable action sequence `E`, the angle law `lambda_E` (image of the product of uniform phases on the
active circles under the continuous `theta ↦ Phi_L^{-1}((sqrt(E_{-n}) theta_n)_n)`) is a Borel probability on
`H = L^2(T_L; C)`, the set `K_E = {Phi_L^{-1}(z) : |z_{-m}|^2 = E_m}` is compact in `H`, and `lambda_E(K_E) = 1`. -/
theorem LLFPF0019Conditional_angleLaw :
    IsProbabilityMeasure (LLFPAngleLaw L Φ E hE0 hE) ∧ IsCompact (LLFPActionTorus L Φ E) ∧
      LLFPAngleLaw L Φ E hE0 hE (LLFPActionTorus L Φ E) = 1 :=
  ⟨LLFPF19_angleLaw_isProbabilityMeasure L Φ E hE0 hE,
    LLFPF19_torus_isCompact L Φ E hE0 hE hB.toCanonicalMap,
    (LLFPF19_angleLaw_support L Φ E hE0 hE hB.toCanonicalMap).1⟩

/-- `lambda_E` gives no mass to the complement of `K_E` (and `K_E` is measurable). -/
theorem LLFPF0019Conditional_support :
    MeasurableSet (LLFPActionTorus L Φ E) ∧ LLFPAngleLaw L Φ E hE0 hE (LLFPActionTorus L Φ E)ᶜ = 0 :=
  ⟨LLFPF19_torus_measurableSet L Φ E hE0 hE hB.toCanonicalMap,
    (LLFPF19_angleLaw_support L Φ E hE0 hE hB.toCanonicalMap).2⟩

omit [MeasurableSpace (LLFPPeriodPhysicalL2 L)] [BorelSpace (LLFPPeriodPhysicalL2 L)] in
/-- The phase torus is homeomorphic to `K_E` (closed embedding of the compact product of active circles). -/
theorem LLFPF0019Conditional_closedEmbedding :
    Topology.IsClosedEmbedding (LLFPAngleMap L Φ E hE0 hE) :=
  LLFPF19_angleMap_isClosedEmbedding L Φ E hE0 hE hB.toCanonicalMap

/-- Independent uniform phases (cylinder events). -/
theorem LLFPF0019Conditional_cylinder (s : Finset (ActiveAction (LLFPF19_action E)))
    (A : ActiveAction (LLFPF19_action E) → Set Circle) (hA : ∀ n ∈ s, MeasurableSet (A n)) :
    LLFPAngleLaw L Φ E hE0 hE (LLFPAngleMap L Φ E hE0 hE '' (Set.pi (s : Set _) A)) =
      ∏ n ∈ s, (LLFPUnitTorusCandidate.circleUniform : Measure Circle) (A n) :=
  LLFPF19_angleLaw_cylinder L Φ E hE0 hE hB.toCanonicalMap s A hA

omit [BorelSpace (LLFPPeriodPhysicalL2 L)] in
/-- Hazard `E = 0`: `lambda_0 = delta_0`. -/
theorem LLFPF0019Conditional_zero (hz : ∀ m, E m = 0) :
    LLFPAngleLaw L Φ E hE0 hE = Measure.dirac 0 :=
  LLFPF19_angleLaw_zero L Φ E hE0 hE hB.toCanonicalMap hz

end Headline

end LiebLiniger.FixedPeriod.Conditional
