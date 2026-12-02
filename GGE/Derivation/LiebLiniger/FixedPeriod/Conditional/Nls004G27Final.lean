import LiebLiniger.FixedPeriod.Conditional.Nls004G23Transport

/-!
# NLS-004 G27 final assembly (support only)

The three frozen G27 clauses, assembled from the accepted pieces G27a
(`fullWeightActionLaw_map_mul`), G23 transport (`Rcl_eq_physical`) and G27c
(`SL_inverse_scale`). No new hypothesis is introduced: `hc : CoefficientBounds c`,
`0 < L` and the displayed admissibility only.

Notation resolution (all literal):
* `PWphysical hc L` is the period-`L` product exponential law
  `Spectral.fullWeightActionLaw hc L` (rates `W(2πm/L)`); it is the displayed `PW L c`.
* `PgeomUnit b d` is `Measure.infinitePi (expMeasure (rate b d m))`; for bounded `d`
  it is G23a's `PW b d` (`PW_eq_PgeomUnit`).
* `admissiblePhysical c L E` is `E ∈ Spectral.admissibleActionSet c L`.
* `Runit` is G23's `Rcl` (unit period, geometric symbol `V b d`), `Rphysical` is the
  source classical remainder at zero phase with its zero extension off the admissible set.
* `inverseActionAngleL L` / `inverseActionAngle1` are the literal F0006 inverse
  `LLFPS2001InverseBirkhoff` at period `L` / `1` for `Phi_actual` with REAL phases
  `θ : ℤ → ℝ`, in the carrier `PeriodL2 L` / `PeriodL2 1` (physical volume). `SL = G25_SL`.
  The Circle/Haar `PhysicalL2` form (G23's `inverseActionAngle`) is a corollary
  (`G27_clause3_circle`); the conversion is `θ ↦ fun m => Circle.exp (θ m)`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory NlsGge NlsGge.Pilot NlsGge.Weights
open LiebLiniger.FixedPeriod.Quantum
open LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open LiebLiniger.FixedPeriod.Conditional.F0007Chain
namespace LiebLiniger.FixedPeriod.Conditional.Nls004

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- The unit-period product exponential law with geometric rates. -/
def PgeomUnit (b : ℝ) (d : ℕ → ℝ) : Measure (ℤ → ℝ) :=
  Measure.infinitePi (fun m : ℤ => expMeasure (rate b d m))

/-- The period-`L` product exponential action law (displayed `PW L c`). -/
def PWphysical {c : ℕ → ℝ} (hc : CoefficientBounds c) (L : ℝ) : Measure (ℤ → ℝ) :=
  Spectral.fullWeightActionLaw hc L

/-- Source admissibility at period `L`. -/
def admissiblePhysical (c : ℕ → ℝ) (L : ℝ) (E : ℤ → ℝ) : Prop :=
  E ∈ Spectral.admissibleActionSet c L

/-- The physical-period field rescaling `u ↦ L u(L ·)` into the unit-period carrier. -/
def SL (L : ℝ) [Fact (0 < L)] (u : PeriodL2 L) : PeriodL2 1 := G25_SL L u

/-- The literal F0006 inverse at period `L`, `Phi_actual`, real phases. -/
def inverseActionAngleL (L : ℝ) [Fact (0 < L)] (E θ : ℤ → ℝ) : PeriodL2 L :=
  LLFPS2001InverseBirkhoff L Phi_actual E θ

/-- The literal F0006 inverse at period one, `Phi_actual`, real phases. -/
def inverseActionAngle1 (E θ : ℤ → ℝ) : PeriodL2 1 :=
  LLFPS2001InverseBirkhoff 1 Phi_actual E θ

theorem PW_eq_PgeomUnit {lo up : ℝ} (b : ℝ) (d : BoundedCoefficients lo up) :
    PW b d = PgeomUnit b d.val := rfl

/-- **G27 clause 1.** Product-exponential action scaling. -/
theorem G27_clause1 {c : ℕ → ℝ} (hc : CoefficientBounds c) (L : ℝ) (hL : 0 < L) :
    (PWphysical hc L).map (fun E : ℤ → ℝ => fun m : ℤ => L * E m) =
      PgeomUnit (1 / L) (fun j : ℕ => c j / L) :=
  fullWeightActionLaw_map_mul L hL hc

/-- The remainder equality with no admissibility hypothesis: both sides vanish off the
admissible set. -/
theorem G27_clause2_all {c : ℕ → ℝ} (hc : CoefficientBounds c) (L : ℝ) (hL : 0 < L)
    (E : ℤ → ℝ) :
    Runit (1 / L) (fun j : ℕ => c j / L) (fun m : ℤ => L * E m) = Rphysical hc L hL E := by
  have h := Rcl_eq_physical hc L hL (fun m : ℤ => L * E m)
  have hfun : (fun m : ℤ => L * E m / L) = E :=
    funext fun m => mul_div_cancel_left₀ _ hL.ne'
  rw [hfun] at h
  exact h

/-- **G27 clause 2** (displayed form). `Runit` is applied to `L*E`; the displayed `θ` is
immaterial because `Runit` is the action-only remainder (see `G27_clause2_phase`). -/
theorem G27_clause2 {c : ℕ → ℝ} (hc : CoefficientBounds c) (L : ℝ) (hL : 0 < L)
    (E : ℤ → ℝ) (_hE : admissiblePhysical c L E) :
    Runit (1 / L) (fun j : ℕ => c j / L) (fun m : ℤ => L * E m) = Rphysical hc L hL E :=
  G27_clause2_all hc L hL E

/-- Phase form of clause 2: for every Circle phase the unit gap series
`m ↦ reflectedGapDifference (V (1/L) (c/L)) (inverseActionAngle (L*E, θ)) m` has sum
`Rphysical E`, after the unit remainder equality. -/
theorem G27_clause2_phase {c : ℕ → ℝ} (hc : CoefficientBounds c) (L : ℝ) (hL : 0 < L)
    (E : ℤ → ℝ) (hE : admissiblePhysical c L E) (θ : ℤ → Circle) :
    Runit (1 / L) (fun j : ℕ => c j / L) (fun m : ℤ => L * E m) = Rphysical hc L hL E ∧
      HasSum (reflectedGapDifference (V (1 / L) (fun j : ℕ => c j / L))
        (inverseActionAngle (fun m : ℤ => L * E m, θ))) (Rphysical hc L hL E) := by
  have : Fact (0 < L) := ⟨hL⟩
  have hadm : Admissible (1 / L) (fun j : ℕ => c j / L) (fun m : ℤ => L * E m) :=
    (admissible_iff_geom _ _ _).2 ((admissible_scale hc E).2 hE)
  have h2 := G27_clause2 hc L hL E hE
  refine ⟨h2, ?_⟩
  have h := hasSum_gap_transport hc L hL (fun m : ℤ => L * E m) hadm θ
  exact h2 ▸ h

/-- **G27 clause 3**, real phases, carrier `PeriodL2`: the same inverse under `SL`.
No admissibility, nonnegativity or Birkhoff contract is needed. -/
theorem G27_clause3 (L : ℝ) [Fact (0 < L)] (E θ : ℤ → ℝ) :
    SL L (inverseActionAngleL L E θ) = inverseActionAngle1 (fun m : ℤ => L * E m) θ :=
  SL_inverse_scale L Phi_actual E θ

/-- The real-phase coordinates equal G23's reflected polar at the Circle phases
`Circle.exp (θ m)`. -/
theorem coords_expCircle (E θ : ℤ → ℝ) :
    LLFPS2001Coords E θ = polar (E, fun m => Circle.exp (θ m)) := by
  funext n
  simp only [LLFPS2001Coords, polar, Circle.coe_exp]

/-- **G27 clause 3**, Circle/Haar form: for admissible `E` the physical-period inverse
field, rescaled by `L u(L ·)` into `PhysicalL2`, is G23's reflected-polar inverse at the
scaled actions and the Circle phases `exp (i θ)`. -/
theorem G27_clause3_circle {c : ℕ → ℝ} (hc : CoefficientBounds c) (L : ℝ) [Fact (0 < L)]
    (E : ℤ → ℝ) (hE : admissiblePhysical c L E) (θ : ℤ → ℝ) :
    periodRescaledPhysicalPotential L (inverseActionAngleL L E θ) =
      inverseActionAngle (fun m : ℤ => L * E m, fun m => Circle.exp (θ m)) := by
  have hL : 0 < L := Fact.out
  have hadm : Admissible (1 / L) (fun j : ℕ => c j / L) (fun m : ℤ => L * E m) :=
    (admissible_iff_geom _ _ _).2 ((admissible_scale hc E).2 hE)
  have hp : Memℓp (polar (fun m : ℤ => L * E m, fun m => Circle.exp (θ m))) 2 := by
    rw [← coords_expCircle]
    exact LLFPCond_aux_S2001_coords_mem _ θ hadm.1
      (summable_actions_transport hc L hL _ hadm)
  have hmem : Memℓp (LLFPS2001Coords (fun m : ℤ => L * E m) θ) 2 := by
    rw [coords_expCircle]
    exact hp
  have hstep := G25_SL_rescaled L (inverseActionAngleL L E θ)
  rw [← hstep]
  change periodRescaledPhysicalPotential 1 (SL L (inverseActionAngleL L E θ)) = _
  rw [G27_clause3]
  unfold inverseActionAngle1
  rw [LLFPS2001_inverseBirkhoff_eq _ _ _ _ hmem, ← periodPhysicalRescalingCLM_apply]
  change LLFPCond_aux_F6_S 1 (LLFPCond_aux_F6_inv 1 Phi_actual _) = _
  rw [LLFPCond_aux_S2001_S_inv]
  simp only [Real.sqrt_one, Complex.ofReal_one, one_smul]
  rw [G23_ii.2 _ hp]
  exact congrArg Phi_actual.symm (Subtype.ext (coords_expCircle (fun m : ℤ => L * E m) θ))

/-- **G27 final.** The three frozen clauses as one conjunction. Clause 2 carries the displayed
`θ` (a Circle phase) and additionally the transported `HasSum` of the unit gap series. -/
theorem G27_final {c : ℕ → ℝ} (hc : CoefficientBounds c) (L : ℝ) [Fact (0 < L)] :
    (PWphysical hc L).map (fun E : ℤ → ℝ => fun m : ℤ => L * E m) =
        PgeomUnit (1 / L) (fun j : ℕ => c j / L) ∧
      (∀ (E : ℤ → ℝ) (θ : ℤ → Circle), admissiblePhysical c L E →
        Runit (1 / L) (fun j : ℕ => c j / L) (fun m : ℤ => L * E m) =
            Rphysical hc L Fact.out E ∧
          HasSum (reflectedGapDifference (V (1 / L) (fun j : ℕ => c j / L))
            (inverseActionAngle (fun m : ℤ => L * E m, θ))) (Rphysical hc L Fact.out E)) ∧
      (∀ E θ : ℤ → ℝ,
        SL L (inverseActionAngleL L E θ) = inverseActionAngle1 (fun m : ℤ => L * E m) θ) :=
  ⟨G27_clause1 hc L Fact.out, fun E θ hE => G27_clause2_phase hc L Fact.out E hE θ,
    fun E θ => G27_clause3 L E θ⟩

end LiebLiniger.FixedPeriod.Conditional.Nls004
