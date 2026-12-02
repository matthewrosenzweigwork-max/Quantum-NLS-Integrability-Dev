/-
CONDITIONAL `LLFP-S2-003` (support-only, not rooted, no ledger credit; providers EXT-BIRKHOFF / NLS-UNIT stay OPEN):
"Establish bounded probability density and its second moment".  Frozen source
`handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex` l.420-424 (`sp:prop:minimizer`):
for `u_E = Phi_L^{-1}(z)`, `|z_{-m}|^2 = E_m`, `M = sum E_m > 0`, `sigma_E(dr) = (L/pi) v(-r/2) dr` and
`rho(r) = (L/(pi M)) v(-r/2)`:  `rho >= 0`, `int rho = 1`, `rho in L^1 ∩ L^2 ∩ L^infty` and
`int r^2 rho(r) dr = Q_2(u_E)/M < oo`; hence `rho dr` is atomless.

Contract fields used (see `S2003.NOTES.md`): BK5 `sobolev` (smoothness of `u_E`, through S2-001) and BK6 `action`
(label identity `I_n(u_E) = |z_n|^2`, hence `sigma_E(R) = sum E_m`, through F0-012).  The whole contract
`LLFPExtBirkhoffContract Phi` is taken by `LLFPS2003_conditional`; `LLFPS2003_of_fields` takes exactly the two fields.
BK1-BK4 (including the mass identity BK2) are NOT used.  The density bound is S2-002 (accepted, contract-free);
the second moment is F0-013 (contract-free, for a smooth representative).
Aux names `LLFPCond_aux_S2003_*`, headlines `LLFPS2003_*`.
-/
import LiebLiniger.FixedPeriod.Conditional.S2003Density
import LiebLiniger.FixedPeriod.Conditional.S2001Conditional
import LiebLiniger.FixedPeriod.Conditional.F0012Conditional

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set
open NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.Birkhoff
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open LiebLiniger.FixedPeriod.Conditional.F0007Chain
open scoped ENNReal NNReal ContDiff

/-! ### The circle map of a smooth periodic `U` and its sup norm -/

section CircleMap

variable (L : ℝ) [Fact (0 < L)] (U : ℝ → ℂ) (hU : ContDiff ℝ ∞ U) (hper : Function.Periodic U L)

/-- The continuous function on `T_L` induced by `U` (the carrier inside `smoothPeriodL2`). -/
def LLFPCond_aux_S2003_circleMap : C(AddCircle L, ℂ) :=
  ⟨AddCircle.liftIoc L 0 U,
    AddCircle.liftIoc_continuous (by simpa using (hper 0).symm) hU.continuous.continuousOn⟩

theorem LLFPCond_aux_S2003_smoothPeriodL2_eq :
    smoothPeriodL2 L U hU hper =
      ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (AddCircle L)) ℂ
        (LLFPCond_aux_S2003_circleMap L U hU hper) := rfl

theorem LLFPCond_aux_S2003_circleMap_apply (t : ℝ) :
    LLFPCond_aux_S2003_circleMap L U hU hper (t : AddCircle L) = U t :=
  LLFPCond_aux_F7_liftIoc_coe L U hper t

/-- `‖U‖_infty <= ‖circleMap‖` pointwise (so `‖circleMap‖` is the sup norm of `U`). -/
theorem LLFPCond_aux_S2003_le_norm (x : ℝ) :
    ‖U x‖ ≤ ‖LLFPCond_aux_S2003_circleMap L U hU hper‖ := by
  rw [← LLFPCond_aux_S2003_circleMap_apply L U hU hper x]
  exact ContinuousMap.norm_coe_le_norm _ _

theorem LLFPCond_aux_S2003_norm_le {B : ℝ} (hB : ∀ x, ‖U x‖ ≤ B) :
    ‖LLFPCond_aux_S2003_circleMap L U hU hper‖ ≤ B := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine (ContinuousMap.norm_le _ hB0).2 fun y => ?_
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
  rw [LLFPCond_aux_S2003_circleMap_apply]
  exact hB t

end CircleMap

/-! ### Provider-free core: the node for a smooth representative with the right total mass -/

section Core

variable (L : ℝ) [Fact (0 < L)]

/-- **Core of the node** (no contract): for a field `u in L^2(T_L)` with a smooth `L`-periodic representative `U`,
`M > 0` and total reflected mass `sigma_u(R) = M`, the density `rho = (L/(pi M)) v_u(-r/2)` satisfies every
clause of `LLFP-S2-003`. -/
theorem LLFPS2003_core (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (M : ℝ) (hM : 0 < M)
    (U : ℝ → ℂ) (hU : ContDiff ℝ ∞ U) (hper : Function.Periodic U L)
    (hu : (u : AddCircle L → ℂ) =ᵐ[(volume : Measure (AddCircle L))] AddCircle.liftIoc L 0 U)
    (hmass : reflectedGapMeasure L u univ = ENNReal.ofReal M) :
    (∀ r : ℝ, 0 ≤ LLFPS2003Density L u M r) ∧
    Integrable (LLFPS2003Density L u M) ∧
    ∫ r : ℝ, LLFPS2003Density L u M r = 1 ∧
    IsProbabilityMeasure (volume.withDensity fun r => ENNReal.ofReal (LLFPS2003Density L u M r)) ∧
    MemLp (LLFPS2003Density L u M) 2 volume ∧
    MemLp (LLFPS2003Density L u M) ⊤ volume ∧
    (∃ B : ℝ, ∀ x : ℝ, ‖U x‖ ≤ B) ∧
    (∀ B : ℝ, (∀ x : ℝ, ‖U x‖ ≤ B) → ∀ r : ℝ, LLFPS2003Density L u M r ≤ L * B / (Real.pi * M)) ∧
    Integrable (fun r : ℝ => r ^ 2 * LLFPS2003Density L u M r) ∧
    ∫ r : ℝ, r ^ 2 * LLFPS2003Density L u M r = periodLocalCharge L U 1 / M ∧
    (∀ x : ℝ, (volume.withDensity fun r => ENNReal.ofReal (LLFPS2003Density L u M r)) {x} = 0) := by
  have hus : u = smoothPeriodL2 L U hU hper :=
    Lp.ext (hu.trans (smoothPeriodL2_coeFn L U hU hper).symm)
  have hsup : ∀ B : ℝ, (∀ x : ℝ, ‖U x‖ ≤ B) → ∀ r : ℝ,
      LLFPS2003Density L u M r ≤ L * B / (Real.pi * M) := by
    intro B hB r
    have hL : 0 < L := Fact.out
    have h1 : LLFPS2003Density L u M r ≤
        L * ‖LLFPCond_aux_S2003_circleMap L U hU hper‖ / (Real.pi * M) := by
      rw [hus, LLFPCond_aux_S2003_smoothPeriodL2_eq]
      exact LLFPS2003_density_le_sup _ hM r
    refine h1.trans ?_
    have := LLFPCond_aux_S2003_norm_le L U hU hper hB
    gcongr
  have hbdd : ∃ B : ℝ, ∀ x : ℝ, ‖U x‖ ≤ B :=
    ⟨_, LLFPCond_aux_S2003_le_norm L U hU hper⟩
  obtain ⟨B, hB⟩ := hbdd
  have hmass1 := LLFPCond_aux_S2003_lintegral_density hM hmass
  obtain ⟨h1, h2, h3, h4, h5⟩ := LLFPCond_aux_S2003_lebesgue_package
    (LLFPCond_aux_S2003_density_nonneg hM) (LLFPCond_aux_S2003_density_continuous M) hmass1 (hsup B hB)
  obtain ⟨h6, h7⟩ := LLFPS2003_second_moment M U hU hper hu
  exact ⟨LLFPCond_aux_S2003_density_nonneg hM, h1, h2, h3, h4, h5, ⟨B, hB⟩, hsup, h6, h7,
    LLFPCond_aux_S2003_singleton_null _⟩

end Core

/-! ### Total mass from the action field BK6 -/

section Mass

variable (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- BK6 (`action`) only: `I_n^{(L)}(u_E) = E_{-n}` for the inverse Birkhoff field. -/
theorem LLFPCond_aux_S2003_gapAction
    (hact : ∀ (v : PhysicalL2) (n : ℤ), ‖(Φ v : ℤ → ℂ) n‖ ^ 2 = actualGapActionAllE02_38 v n)
    (E θ : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m) (hs : Summable E) (n : ℤ) :
    periodGapAction L (LLFPS2001InverseBirkhoff L Φ E θ) n = E (-n) := by
  rw [LLFPS2001_inverseBirkhoff_eq L Φ E θ (LLFPCond_aux_S2001_coords_mem E θ hE hs),
    ← LLFPF0012_actionLink_of_field L Φ hact _ n, LLFPCond_aux_F6_right_inv]
  exact LLFPCond_aux_S2001_coords_norm_sq E θ hE n

/-- BK6 (`action`) only: `sigma_E(G_m) = E_m` and `sigma_E(R) = sum_m E_m = M` for `u_E`
(the spectral measure sum of F0-012 together with the action formula; the Parseval identity `M = ‖u_E‖^2`
(BK2) is not needed). -/
theorem LLFPCond_aux_S2003_total_mass
    (hact : ∀ (v : PhysicalL2) (n : ℤ), ‖(Φ v : ℤ → ℂ) n‖ ^ 2 = actualGapActionAllE02_38 v n)
    (E θ : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m) (hs : Summable E) :
    reflectedGapMeasure L (LLFPS2001InverseBirkhoff L Φ E θ) univ = ENNReal.ofReal (∑' m : ℤ, E m) := by
  have hgap : ∀ m : ℤ, reflectedGapMeasure L (LLFPS2001InverseBirkhoff L Φ E θ)
      (reflectedGap L (LLFPS2001InverseBirkhoff L Φ E θ) m) = ENNReal.ofReal (E m) := by
    intro m
    rw [LLFPF0012_gap_measure]
    have h := LLFPCond_aux_S2003_gapAction L Φ hact E θ hE hs (-m)
    rw [neg_neg] at h
    -- `periodGapAction` is by definition the height integral
    exact congrArg ENNReal.ofReal h
  rw [LLFPF0012_total_mass, tsum_congr hgap, ENNReal.ofReal_tsum_of_nonneg hE hs]

end Mass

/-! ### Headlines -/

section Headline

variable (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- **`LLFP-S2-003`, CONDITIONAL on `LLFP-EXT-BIRKHOFF`, finer form** (exactly the two fields BK5 and BK6).
`E >= 0` with all polynomial action moments finite, `M = sum_m E_m > 0`, arbitrary phases `theta`;
`u_E = Phi_L^{-1}(z)`, `|z_{-m}|^2 = E_m`, and `rho(r) = (L/(pi M)) v_{u_E}(-r/2)`
(`LLFPS2003Density L u_E M`).  Then
1. `rho >= 0`, `rho` integrable, `int rho = 1`, `rho dr` is a probability measure, `rho in L^2` and `rho in L^infty`;
2. `u_E` has a smooth `L`-periodic representative `U` (S2-001), and for EVERY such representative: `U` is bounded,
   `rho <= L B/(pi M)` for every bound `B >= ‖U‖_infty`, `r^2 rho` is integrable and
   `int r^2 rho(r) dr = Q_2(u_E)/M` with `Q_2(u_E) = periodLocalCharge L U 1` (the physical local charge);
3. `rho dr` has no atoms. -/
theorem LLFPS2003_of_fields (hS : LLFPBirkhoffSobolev Φ)
    (hact : ∀ (v : PhysicalL2) (n : ℤ), ‖(Φ v : ℤ → ℂ) n‖ ^ 2 = actualGapActionAllE02_38 v n)
    (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hMom : ∀ s : ℝ, 0 ≤ s → Summable (fun m : ℤ => (1 + (2 * Real.pi * (m : ℝ) / L) ^ 2) ^ s * E m))
    (θ : ℤ → ℝ) (hM : 0 < ∑' m : ℤ, E m) :
    (∀ r : ℝ, 0 ≤ LLFPS2003Density L (LLFPS2001InverseBirkhoff L Φ E θ) (∑' m : ℤ, E m) r) ∧
    Integrable (LLFPS2003Density L (LLFPS2001InverseBirkhoff L Φ E θ) (∑' m : ℤ, E m)) ∧
    ∫ r : ℝ, LLFPS2003Density L (LLFPS2001InverseBirkhoff L Φ E θ) (∑' m : ℤ, E m) r = 1 ∧
    IsProbabilityMeasure (volume.withDensity fun r =>
      ENNReal.ofReal (LLFPS2003Density L (LLFPS2001InverseBirkhoff L Φ E θ) (∑' m : ℤ, E m) r)) ∧
    MemLp (LLFPS2003Density L (LLFPS2001InverseBirkhoff L Φ E θ) (∑' m : ℤ, E m)) 2 volume ∧
    MemLp (LLFPS2003Density L (LLFPS2001InverseBirkhoff L Φ E θ) (∑' m : ℤ, E m)) ⊤ volume ∧
    (∃ U : ℝ → ℂ, ContDiff ℝ ∞ U ∧ ∃ _ : Function.Periodic U L,
      ((LLFPS2001InverseBirkhoff L Φ E θ : LLFPPeriodPhysicalL2 L) : AddCircle L → ℂ) =ᵐ[(volume : Measure (AddCircle L))]
        AddCircle.liftIoc L 0 U) ∧
    (∀ (U : ℝ → ℂ) (_ : ContDiff ℝ ∞ U) (_ : Function.Periodic U L),
      ((LLFPS2001InverseBirkhoff L Φ E θ : LLFPPeriodPhysicalL2 L) : AddCircle L → ℂ) =ᵐ[(volume : Measure (AddCircle L))]
        AddCircle.liftIoc L 0 U →
      (∃ B : ℝ, ∀ x : ℝ, ‖U x‖ ≤ B) ∧
      (∀ B : ℝ, (∀ x : ℝ, ‖U x‖ ≤ B) → ∀ r : ℝ,
        LLFPS2003Density L (LLFPS2001InverseBirkhoff L Φ E θ) (∑' m : ℤ, E m) r ≤
          L * B / (Real.pi * (∑' m : ℤ, E m))) ∧
      Integrable (fun r : ℝ => r ^ 2 *
        LLFPS2003Density L (LLFPS2001InverseBirkhoff L Φ E θ) (∑' m : ℤ, E m) r) ∧
      ∫ r : ℝ, r ^ 2 * LLFPS2003Density L (LLFPS2001InverseBirkhoff L Φ E θ) (∑' m : ℤ, E m) r =
        periodLocalCharge L U 1 / (∑' m : ℤ, E m)) ∧
    (∀ x : ℝ, (volume.withDensity fun r =>
      ENNReal.ofReal (LLFPS2003Density L (LLFPS2001InverseBirkhoff L Φ E θ) (∑' m : ℤ, E m) r)) {x} = 0) := by
  have hs : Summable E := LLFPS2001_hMom_zero hMom
  have hmem : Memℓp (LLFPS2001Coords E θ) 2 := LLFPCond_aux_S2001_coords_mem E θ hE hs
  have hsm := (LLFPS2001_of_sobolev L Φ hS ⟨LLFPS2001Coords E θ, hmem⟩
    (LLFPCond_aux_S2001_coords_moments L E θ hE hMom)).2
  rw [← LLFPS2001_inverseBirkhoff_eq L Φ E θ hmem] at hsm
  obtain ⟨U₀, hU₀, hper₀, h₀⟩ := hsm
  have hlift : AddCircle.liftIoc L 0 U₀ = hper₀.lift := by
    funext x
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [hper₀.lift_coe]
    exact LLFPCond_aux_F7_liftIoc_coe L U₀ hper₀ t
  rw [← hlift] at h₀
  have hmass := LLFPCond_aux_S2003_total_mass L Φ hact E θ hE hs
  have key := fun (U : ℝ → ℂ) (hU : ContDiff ℝ ∞ U) (hper : Function.Periodic U L)
      (hu : ((LLFPS2001InverseBirkhoff L Φ E θ : LLFPPeriodPhysicalL2 L) : AddCircle L → ℂ) =ᵐ[(volume : Measure (AddCircle L))]
        AddCircle.liftIoc L 0 U) =>
    LLFPS2003_core L (LLFPS2001InverseBirkhoff L Φ E θ) (∑' m : ℤ, E m) hM U hU hper hu hmass
  obtain ⟨a1, a2, a3, a4, a5, a6, -, -, -, -, a11⟩ := key U₀ hU₀ hper₀ h₀
  refine ⟨a1, a2, a3, a4, a5, a6, ⟨U₀, hU₀, hper₀, h₀⟩, ?_, a11⟩
  intro U hU hper hu
  obtain ⟨-, -, -, -, -, -, b7, b8, b9, b10, -⟩ := key U hU hper hu
  exact ⟨b7, b8, b9, b10⟩

/-- **`LLFP-S2-003`, CONDITIONAL on `LLFP-EXT-BIRKHOFF`** (whole contract; fields really used: BK5 `sobolev` and
BK6 `action`).  Same conclusion as `LLFPS2003_of_fields`. -/
theorem LLFPS2003_conditional (hB : LLFPExtBirkhoffContract Φ)
    (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hMom : ∀ s : ℝ, 0 ≤ s → Summable (fun m : ℤ => (1 + (2 * Real.pi * (m : ℝ) / L) ^ 2) ^ s * E m))
    (θ : ℤ → ℝ) (hM : 0 < ∑' m : ℤ, E m) :
    (∀ r : ℝ, 0 ≤ LLFPS2003Density L (LLFPS2001InverseBirkhoff L Φ E θ) (∑' m : ℤ, E m) r) ∧
    Integrable (LLFPS2003Density L (LLFPS2001InverseBirkhoff L Φ E θ) (∑' m : ℤ, E m)) ∧
    ∫ r : ℝ, LLFPS2003Density L (LLFPS2001InverseBirkhoff L Φ E θ) (∑' m : ℤ, E m) r = 1 ∧
    IsProbabilityMeasure (volume.withDensity fun r =>
      ENNReal.ofReal (LLFPS2003Density L (LLFPS2001InverseBirkhoff L Φ E θ) (∑' m : ℤ, E m) r)) ∧
    MemLp (LLFPS2003Density L (LLFPS2001InverseBirkhoff L Φ E θ) (∑' m : ℤ, E m)) 2 volume ∧
    MemLp (LLFPS2003Density L (LLFPS2001InverseBirkhoff L Φ E θ) (∑' m : ℤ, E m)) ⊤ volume ∧
    (∃ U : ℝ → ℂ, ContDiff ℝ ∞ U ∧ ∃ _ : Function.Periodic U L,
      ((LLFPS2001InverseBirkhoff L Φ E θ : LLFPPeriodPhysicalL2 L) : AddCircle L → ℂ) =ᵐ[(volume : Measure (AddCircle L))]
        AddCircle.liftIoc L 0 U) ∧
    (∀ (U : ℝ → ℂ) (_ : ContDiff ℝ ∞ U) (_ : Function.Periodic U L),
      ((LLFPS2001InverseBirkhoff L Φ E θ : LLFPPeriodPhysicalL2 L) : AddCircle L → ℂ) =ᵐ[(volume : Measure (AddCircle L))]
        AddCircle.liftIoc L 0 U →
      (∃ B : ℝ, ∀ x : ℝ, ‖U x‖ ≤ B) ∧
      (∀ B : ℝ, (∀ x : ℝ, ‖U x‖ ≤ B) → ∀ r : ℝ,
        LLFPS2003Density L (LLFPS2001InverseBirkhoff L Φ E θ) (∑' m : ℤ, E m) r ≤
          L * B / (Real.pi * (∑' m : ℤ, E m))) ∧
      Integrable (fun r : ℝ => r ^ 2 *
        LLFPS2003Density L (LLFPS2001InverseBirkhoff L Φ E θ) (∑' m : ℤ, E m) r) ∧
      ∫ r : ℝ, r ^ 2 * LLFPS2003Density L (LLFPS2001InverseBirkhoff L Φ E θ) (∑' m : ℤ, E m) r =
        periodLocalCharge L U 1 / (∑' m : ℤ, E m)) ∧
    (∀ x : ℝ, (volume.withDensity fun r =>
      ENNReal.ofReal (LLFPS2003Density L (LLFPS2001InverseBirkhoff L Φ E θ) (∑' m : ℤ, E m) r)) {x} = 0) :=
  LLFPS2003_of_fields L Φ hB.sobolev hB.action E hE hMom θ hM

/-- The same, with the node's admissibility hypothesis (`CoefficientBounds c`, weight-summable `E`; S4-006
`admissible_polynomial_moments`, an exact theorem) in place of the polynomial moments.  Conclusion:
the probability-density clauses (1) and the atomlessness (3) of `LLFPS2003_of_fields`. -/
theorem LLFPS2003_conditional_of_admissible (hB : LLFPExtBirkhoffContract Φ) {c : ℕ → ℝ}
    (b : NlsGge.CoefficientBounds c) (E : ℤ → ℝ) (hE0 : ∀ m, 0 ≤ E m)
    (hE : Summable (fun m : ℤ => NlsGge.Weights.weight c (2 * Real.pi * (m : ℝ) / L) * E m /
      (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ)))
    (θ : ℤ → ℝ) (hM : 0 < ∑' m : ℤ, E m) :
    (∀ r : ℝ, 0 ≤ LLFPS2003Density L (LLFPS2001InverseBirkhoff L Φ E θ) (∑' m : ℤ, E m) r) ∧
    Integrable (LLFPS2003Density L (LLFPS2001InverseBirkhoff L Φ E θ) (∑' m : ℤ, E m)) ∧
    ∫ r : ℝ, LLFPS2003Density L (LLFPS2001InverseBirkhoff L Φ E θ) (∑' m : ℤ, E m) r = 1 ∧
    MemLp (LLFPS2003Density L (LLFPS2001InverseBirkhoff L Φ E θ) (∑' m : ℤ, E m)) 2 volume ∧
    MemLp (LLFPS2003Density L (LLFPS2001InverseBirkhoff L Φ E θ) (∑' m : ℤ, E m)) ⊤ volume ∧
    (∀ U : ℝ → ℂ, ContDiff ℝ ∞ U → ∀ _ : Function.Periodic U L,
      ((LLFPS2001InverseBirkhoff L Φ E θ : LLFPPeriodPhysicalL2 L) : AddCircle L → ℂ) =ᵐ[(volume : Measure (AddCircle L))]
        AddCircle.liftIoc L 0 U →
      Integrable (fun r : ℝ => r ^ 2 *
        LLFPS2003Density L (LLFPS2001InverseBirkhoff L Φ E θ) (∑' m : ℤ, E m) r) ∧
      ∫ r : ℝ, r ^ 2 * LLFPS2003Density L (LLFPS2001InverseBirkhoff L Φ E θ) (∑' m : ℤ, E m) r =
        periodLocalCharge L U 1 / (∑' m : ℤ, E m)) ∧
    (∀ x : ℝ, (volume.withDensity fun r =>
      ENNReal.ofReal (LLFPS2003Density L (LLFPS2001InverseBirkhoff L Φ E θ) (∑' m : ℤ, E m) r)) {x} = 0) := by
  have h := LLFPS2003_conditional L Φ hB E hE0
    (fun s _ => LiebLiniger.FixedPeriod.Spectral.admissible_polynomial_moments b L Fact.out E hE0 hE s) θ hM
  obtain ⟨a1, a2, a3, -, a5, a6, -, a8, a9⟩ := h
  exact ⟨a1, a2, a3, a5, a6, fun U hU hper hu => (fun h => ⟨h.2.2.1, h.2.2.2⟩) (a8 U hU hper hu), a9⟩

end Headline

end LiebLiniger.FixedPeriod.Conditional
