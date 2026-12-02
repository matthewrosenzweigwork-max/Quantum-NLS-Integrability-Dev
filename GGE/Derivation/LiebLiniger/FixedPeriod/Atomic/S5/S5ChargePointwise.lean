import LiebLiniger.FixedPeriod.Atomic.S5.S5ChargeLabels
import LiebLiniger.FixedPeriod.Discharged.S3032Discharged
import LiebLiniger.FixedPeriod.Conditional.Nls004G30Inverse
import LiebLiniger.FixedPeriod.Conditional.Nls004G25Charge

/-! Support-only S5-014: literal admissible actions and pointwise charge limits.
Positive mass consumes S3-032; every vacuum clause uses S3-033's complete export.
No normalized quantile is assigned to the vacuum.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal ContDiff
namespace LiebLiniger.FixedPeriod.S5Charge
open Spectral Quantum S5003 S5005 Conditional Conditional.Nls004
open PhysicalQuantiles Conditional.F0007Chain Quantum.PeriodSpectralRescaling
open NlsGge.Pilot

variable (L : ℝ) [Fact (0 < L)] {c : ℕ → ℝ} (hc : NlsGge.CoefficientBounds c)

/-- Repackage exactly the source admissibility conditions, with no extra field. -/
def actionsOfAdmissible (E : ℤ → ℝ) (hE : E ∈ admissibleActionSet c L) : Actions where
  L := L
  period_pos := Fact.out
  c := c
  bounds := hc
  E := E
  nonnegative := hE.1
  admissible := (fullWeightActionSum_ne_top_iff hc L E hE.1).1 hE.2.ne

/-- The two deterministic parent exports use the same finite root moment. -/
theorem quantumEvenCharge_eq_evenRootMoment (E : ℤ → ℝ)
    (hE : E ∈ admissibleActionSet c L) (j : ℕ) (ε : ℝ) :
    quantumEvenCharge L hc E j ε =
      evenRootMoment (actionsOfAdmissible L hc E hE) j ε := by
  classical
  have hcfg : admissibleOccupationConfiguration hc L (Fact.out : 0 < L) ε E =
      (actionsOfAdmissible L hc E hE).configuration ε := by
    ext m
    exact admissibleOccupationConfiguration_apply hc L Fact.out ε E hE m
  unfold quantumEvenCharge evenRootMoment
  split_ifs with hε
  · rw [hcfg, canonicalRoots_configLabel]
    rfl
  · rfl

/-- Finiteness and convergence on every admissible action and every phase.
The target is the existing extended spectral charge, converted only after finiteness. -/
theorem admissible_charge_limit (E : ℤ → ℝ)
    (hE : E ∈ admissibleActionSet c L) (θ : ℤ → Circle) :
    ∀ j : ℕ, QENN L j (g30InverseActionAngle L (E, θ)) ≠ ⊤ ∧
      Tendsto (quantumEvenCharge L hc E j) (𝓝[>] (0 : ℝ))
        (𝓝 (QENN L j (g30InverseActionAngle L (E, θ))).toReal) := by
  let D := actionsOfAdmissible L hc E hE
  let φ := circlePhases (fun n => θ (-n))
  have hsource : g30InverseActionAngle L (E, θ) =
      LLFPS2001InverseBirkhoff L Phi_actual E φ := g30_inverse_source L E θ
  by_cases hM : 0 < D.mass
  · obtain ⟨U, hU, hper, hu, hlim⟩ := Discharged.LLFPS3032_discharged D φ hM
    have hfield : g30InverseActionAngle L (E, θ) = smoothPeriodL2 L U hU hper :=
      hsource.trans hu
    intro j
    rw [hfield]
    have hq := G25_QENN_smooth L U hU hper j
    refine ⟨hq.1, ?_⟩
    rw [hq.2]
    exact (hlim j).congr fun ε =>
      (quantumEvenCharge_eq_evenRootMoment L hc E hE j ε).symm
  · have hM0 : (∑' m, E m) = 0 :=
      le_antisymm (le_of_not_gt hM) (tsum_nonneg hE.1)
    have hmem := LLFPCond_aux_S2001_coords_mem E φ hE.1 D.mass_summable
    have hact : ∀ m : ℤ,
        ‖(LLFPBirkhoffPeriodMap L Phi_actual (g30InverseActionAngle L (E, θ)) :
          ℤ → ℂ) (-m)‖ ^ 2 = E m := by
      intro m
      rw [hsource, LLFPS2001_inverseBirkhoff_eq L Phi_actual E φ hmem,
        LLFPCond_aux_F6_right_inv]
      simpa only [Int.neg_neg] using LLFPCond_aux_S2001_coords_norm_sq E φ hE.1 (-m)
    have hvac := Discharged.LLFPS3033_complete_discharged L hc
      (g30InverseActionAngle L (E, θ)) E hact hE.1 D.admissible hM0
    obtain ⟨U, hU, hper, hu⟩ := LLFPS2001_conditional_smoothPeriodL2 L Phi_actual
      llfp_extBirkhoffContract_of_actual E hE.1 (fun s _ => D.polynomial_summable s) φ
    have hfield : g30InverseActionAngle L (E, θ) = smoothPeriodL2 L U hU hper :=
      hsource.trans hu
    have hrep : (g30InverseActionAngle L (E, θ) : AddCircle L → ℂ) =ᵐ[volume]
        AddCircle.liftIoc L 0 U := hfield ▸ smoothPeriodL2_coeFn L U hU hper
    intro j
    have hq := G25_QENN_finite_toReal L U hU hper
      (g30InverseActionAngle L (E, θ)) hrep j
    refine ⟨hq.1, ?_⟩
    rw [hq.2]
    exact (hvac.2.1.1 U hU hper hrep j).1

/-- All phases and all charge orders share the original full-measure admissible set. -/
theorem charge_limit_ae :
    ∀ᵐ E ∂fullWeightActionLaw hc L, ∀ θ : ℤ → Circle, ∀ j : ℕ,
      QENN L j (g30InverseActionAngle L (E, θ)) ≠ ⊤ ∧
      Tendsto (quantumEvenCharge L hc E j) (𝓝[>] (0 : ℝ))
        (𝓝 (QENN L j (g30InverseActionAngle L (E, θ))).toReal) := by
  filter_upwards [admissibleActionSet_ae hc L] with E hE
  exact admissible_charge_limit L hc E hE

/-- Arbitrary finite charge families converge componentwise in their Euclidean topology. -/
theorem charge_vector_limit_ae (F : Finset ℕ) :
    ∀ᵐ E ∂fullWeightActionLaw hc L, ∀ θ : ℤ → Circle,
      Tendsto (fun ε => labelChargeVector L hc F ε E) (𝓝[>] (0 : ℝ))
        (𝓝 (fun j : F => (QENN L j.val (g30InverseActionAngle L (E, θ))).toReal)) := by
  filter_upwards [charge_limit_ae L hc] with E hE
  intro θ
  exact tendsto_pi_nhds.mpr fun j => (hE θ j.val).2

end LiebLiniger.FixedPeriod.S5Charge
