/-
CONDITIONAL `LLFP-S2-009` (support-only, not rooted, no ledger credit; providers EXT-BIRKHOFF / NLS-UNIT stay OPEN):
"Identify quantile pushforwards and individual gap restrictions".  Frozen source
`handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex` l.433-437 (`sp:eq:labelinterval`) in the
setting of `sp:prop:minimizer`: for `u_E = Phi_L^{-1}(z)`, `|z_{-m}|^2 = E_m`, `M = sum E_m > 0`, `rho(r) = (L/(pi M)) v_{u_E}(-r/2)`,
the increasing quantile `q` of `rho dr` pushes Lebesgue measure on `(0,1)` to `rho dr`, is in `L^2(0,1)`, and pushes Lebesgue
measure on `J_m` to `M^{-1} sigma_E|_{G_m}`; in particular `q(J_m) ⊂ closure G_m` a.e.

Contract fields used (see `S2009.NOTES.md`): exactly those of `LLFP-S2-003` (BK5 `sobolev`: smooth representative, second moment
of `rho`; BK6 `action`: gap masses `sigma_E(G_m) = E_m`).  Everything else (quantile, ordering of the labelled gaps, cumulative
masses) is contract-free (`S2009Quantile`, `S2009Core`).  The whole contract is taken by `LLFPS2009_conditional`;
`LLFPS2009_of_fields` takes exactly the two fields.
Aux names `LLFPCond_aux_S2009_*`, headlines `LLFPS2009_*`.
-/
import LiebLiniger.FixedPeriod.Conditional.S2009Core
import LiebLiniger.FixedPeriod.Conditional.S2003Conditional

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set
open NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.Birkhoff
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open scoped ENNReal NNReal ContDiff

section Headline

variable (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- BK6 (`action`) only: the gap masses `sigma_E(G_m) = E_m` for `u_E`. -/
theorem LLFPCond_aux_S2009_gap_mass
    (hact : ∀ (v : PhysicalL2) (n : ℤ), ‖(Φ v : ℤ → ℂ) n‖ ^ 2 = actualGapActionAllE02_38 v n)
    (E θ : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m) (hs : Summable E) (m : ℤ) :
    reflectedGapMeasure L (LLFPS2001InverseBirkhoff L Φ E θ)
      (reflectedGap L (LLFPS2001InverseBirkhoff L Φ E θ) m) = ENNReal.ofReal (E m) := by
  rw [LLFPF0012_gap_measure]
  have h := LLFPCond_aux_S2003_gapAction L Φ hact E θ hE hs (-m)
  rw [neg_neg] at h
  exact congrArg ENNReal.ofReal h

/-- **`LLFP-S2-009`, CONDITIONAL on `LLFP-EXT-BIRKHOFF`, finer form** (exactly the two fields BK5 and BK6).
`E >= 0` with all polynomial action moments finite, `M = sum_m E_m > 0`, arbitrary phases `theta`;
`u_E = Phi_L^{-1}(z)`, `|z_{-m}|^2 = E_m`, `rho = (L/(pi M)) v_{u_E}(-r/2)`, `q` the increasing quantile of `rho dr`,
`G_m` the reflected gaps, `J_m` the cumulative label intervals.  Then (`LLFPS2009Conclusion`):
`rho dr` is a probability measure, `q` is measurable and nondecreasing on `(0,1)`, `q_* Leb|_(0,1) = rho dr`, `q in L^2(0,1)`,
`q_* Leb|_{J_m} = M^{-1} sigma_E|_{G_m}` for every `m`, and `q(t) in closure G_m` for a.e. `t in J_m`. -/
theorem LLFPS2009_of_fields (hS : LLFPBirkhoffSobolev Φ)
    (hact : ∀ (v : PhysicalL2) (n : ℤ), ‖(Φ v : ℤ → ℂ) n‖ ^ 2 = actualGapActionAllE02_38 v n)
    (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hMom : ∀ s : ℝ, 0 ≤ s → Summable (fun m : ℤ => (1 + (2 * Real.pi * (m : ℝ) / L) ^ 2) ^ s * E m))
    (θ : ℤ → ℝ) (hM : 0 < ∑' m : ℤ, E m) :
    LLFPS2009Conclusion L (LLFPS2001InverseBirkhoff L Φ E θ) E := by
  have hs : Summable E := LLFPS2001_hMom_zero hMom
  obtain ⟨-, -, -, -, -, -, ⟨U, hU, hper, hu⟩, hsup, -⟩ := LLFPS2003_of_fields L Φ hS hact E hE hMom θ hM
  exact LLFPS2009_core L (LLFPS2001InverseBirkhoff L Φ E θ) hE hs hM
    (LLFPCond_aux_S2009_gap_mass L Φ hact E θ hE hs) (hsup U hU hper hu).2.2.1

/-- **`LLFP-S2-009`, CONDITIONAL on `LLFP-EXT-BIRKHOFF`** (whole contract; fields really used: BK5 `sobolev` and
BK6 `action`).  Same conclusion as `LLFPS2009_of_fields`. -/
theorem LLFPS2009_conditional (hB : LLFPExtBirkhoffContract Φ)
    (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hMom : ∀ s : ℝ, 0 ≤ s → Summable (fun m : ℤ => (1 + (2 * Real.pi * (m : ℝ) / L) ^ 2) ^ s * E m))
    (θ : ℤ → ℝ) (hM : 0 < ∑' m : ℤ, E m) :
    LLFPS2009Conclusion L (LLFPS2001InverseBirkhoff L Φ E θ) E :=
  LLFPS2009_of_fields L Φ hB.sobolev hB.action E hE hMom θ hM

/-- The same, with the node's admissibility hypothesis (`CoefficientBounds c`, weight-summable `E`; S4-006
`admissible_polynomial_moments`, an exact theorem) in place of the polynomial moments. -/
theorem LLFPS2009_conditional_of_admissible (hB : LLFPExtBirkhoffContract Φ) {c : ℕ → ℝ}
    (b : NlsGge.CoefficientBounds c) (E : ℤ → ℝ) (hE0 : ∀ m, 0 ≤ E m)
    (hE : Summable (fun m : ℤ => NlsGge.Weights.weight c (2 * Real.pi * (m : ℝ) / L) * E m /
      (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ)))
    (θ : ℤ → ℝ) (hM : 0 < ∑' m : ℤ, E m) :
    LLFPS2009Conclusion L (LLFPS2001InverseBirkhoff L Φ E θ) E :=
  LLFPS2009_conditional L Φ hB E hE0
    (fun s _ => LiebLiniger.FixedPeriod.Spectral.admissible_polynomial_moments b L Fact.out E hE0 hE s) θ hM

end Headline

end LiebLiniger.FixedPeriod.Conditional
