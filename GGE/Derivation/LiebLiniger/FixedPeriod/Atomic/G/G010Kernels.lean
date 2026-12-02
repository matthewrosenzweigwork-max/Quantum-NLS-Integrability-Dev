import LiebLiniger.FixedPeriod.Discharged.G009Discharged
import LiebLiniger.FixedPeriod.Conditional.Q6015Bounds
import LiebLiniger.FixedPeriod.Conditional.G007G009Conditional
import LiebLiniger.FixedPeriod.Spectral.ProbabilityEnvelope

/-! Support-only bridges for LLFP-G-010, frozen source lines 1232-1238.
The classical kernel is the prescribed zero extension off the admissible set.
No new mathematical input or acceptance claim is introduced. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open LiebLiniger.FixedPeriod.Conditional LiebLiniger.FixedPeriod.Spectral
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.PhysicalQuantiles
namespace LiebLiniger.FixedPeriod.G010

variable (L : ℝ) [Fact (0 < L)] {c : ℕ → ℝ} (hc : NlsGge.CoefficientBounds c)

/-- Inclusion of admissible actions into the existing finite-mass carrier. -/
def admissibleFiniteMass (E : admissibleActionSet c L) : LLFPG009L_FiniteMassSet :=
  ⟨E.1, E.2.1, (admissibleActionSet_mass_energy_summable hc L Fact.out E.1 E.2).1⟩

/-- The actual classical RDM, extended by zero off the admissible set. -/
def classicalRDM (k : ℕ) : (ℤ → ℝ) →
    LLFPB6_TraceClass (SymmetricSector (volume : Measure (AddCircle L)) k) :=
  Function.extend (Subtype.val : admissibleActionSet c L → (ℤ → ℝ))
    (fun E => LLFPG009L_actionRDM L Phi_actual k (admissibleFiniteMass L hc E)) (fun _ => 0)

/-- On admissible actions the extension is the G-009 kernel. -/
theorem classicalRDM_eq (k : ℕ) (E : ℤ → ℝ) (hE : E ∈ admissibleActionSet c L) :
    classicalRDM L hc k E =
      LLFPG009L_actionRDM L Phi_actual k (admissibleFiniteMass L hc ⟨E, hE⟩) :=
  Subtype.coe_injective.extend_apply _ _ ⟨E, hE⟩

/-- Off the source carrier the prescribed representative vanishes. -/
theorem classicalRDM_eq_zero (k : ℕ) (E : ℤ → ℝ) (hE : E ∉ admissibleActionSet c L) :
    classicalRDM L hc k E = 0 := by
  unfold classicalRDM
  apply Function.extend_apply'
  rintro ⟨x, hx⟩
  exact hE (hx ▸ x.2)

/-- Exact identification with the full-phase angle-law Bochner integral. -/
theorem classicalRDM_eq_integral (k : ℕ) (E : ℤ → ℝ) (hE : E ∈ admissibleActionSet c L) :
    classicalRDM L hc k E = LLFPQ6006_classicalRDM L Phi_actual E k := by
  rw [classicalRDM_eq L hc k E hE]
  unfold LLFPG009L_actionRDM LLFPQ6006_classicalRDM
  rw [LLFPQ6009_angleLaw_eq L llfp_extBirkhoffContract_of_actual E hE.1
    (admissibleActionSet_mass_energy_summable hc L Fact.out E hE).1]
  rfl

/-- Measurability survives the explicit source zero extension. -/
theorem classicalRDM_stronglyMeasurable (k : ℕ) :
    StronglyMeasurable (classicalRDM L hc k) := by
  have hi : Measurable (admissibleFiniteMass L hc) :=
    measurable_subtype_coe.subtype_mk
  exact (MeasurableEmbedding.subtype_coe (admissibleActionSet_measurable c L)).stronglyMeasurable_extend
    ((Discharged.LLFPG009_discharged L k).2.1.comp_measurable hi) stronglyMeasurable_const

/-- The classical norm is the exact source mass power. -/
theorem classicalRDM_norm (k : ℕ) (E : ℤ → ℝ) (hE : E ∈ admissibleActionSet c L) :
    ‖classicalRDM L hc k E‖ = (∑' m, E m) ^ k := by
  rw [classicalRDM_eq L hc k E hE]
  exact (Discharged.LLFPG009_discharged L k).2.2 _

/-- Instantiate G-007 with the actual factorial partial trace of the Bethe vector. -/
theorem quantumRDM_stronglyMeasurable (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    StronglyMeasurable (LLFPQ6_scaledRDM hc L k ε) := by
  have h := (LLFPG007_rdm_stronglyMeasurable hc L Fact.out ε
    (LLFPGBind_configurationRDM L ε hε
      (LLFPGBind_chosenIndex (volume : Measure (AddCircle L)))
      (LLFPGBind_chosenBasis (volume : Measure (AddCircle L))) k) k).1
  change StronglyMeasurable (fun E : ℤ → ℝ => LLFPQ6_scaledRDM hc L k ε E)
  simpa only [LLFPQ6_scaledRDM, dite_eq_left hε, LLFPGBind_scaledRDM] using h

/-- The actual quantum representative is zero off the admissible set for k ≥ 1. -/
theorem quantumRDM_eq_zero (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε)
    (E : ℤ → ℝ) (hE : E ∉ admissibleActionSet c L) :
    LLFPQ6_scaledRDM hc L k ε E = 0 := by
  rw [LLFPQ6_scaledRDM, dite_eq_left hε]
  exact LLFPGBind_scaledRDM_eq_zero hc L ε hε _ _ k hk E hE

/-- Exact factorial trace bound, with only the packet's admissibility assumptions. -/
theorem quantumRDM_norm_le (k : ℕ) (ε : ℝ) (hε : 0 < ε)
    (E : ℤ → ℝ) (hE : E ∈ admissibleActionSet c L) :
    ‖LLFPQ6_scaledRDM hc L k ε E‖ ≤ (∑' m, E m) ^ k := by
  let D : Actions :=
    { L := L
      period_pos := Fact.out
      c := c
      bounds := hc
      E := E
      nonnegative := hE.1
      admissible := (fullWeightActionSum_ne_top_iff hc L E hE.1).1 hE.2.ne }
  exact (LLFPQ6015_quantum_norm_bound D k ε hε).2

/-- S4-020 gives each integer mass moment; summability on admissible actions
was proved before this real series is identified with physical mass. -/
theorem mass_pow_integrable (k : ℕ) :
    Integrable (fun E : ℤ → ℝ => (∑' m, E m) ^ k) (fullWeightActionLaw hc L) := by
  simpa only [realWeightedActionSum, massActionCoefficients, NNReal.coe_one, one_mul,
    Real.rpow_natCast] using
    (weighted_actions_all_moments hc L massActionCoefficients
      (mass_action_ratio_summable hc L Fact.out) (k : ℝ) (Nat.cast_nonneg k))

end LiebLiniger.FixedPeriod.G010
