/-
CONDITIONAL `LLFP-S2-026` (support-only, not rooted, no ledger credit; providers EXT-BIRKHOFF / NLS-UNIT stay OPEN):
"Cancel the first variation and prove strong minimality".  Frozen source
`handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex` l.452-487, proof l.488-496 (`sp:prop:minimizer`):
in the setting of S2-005/S2-009/S2-010/S2-011/S2-023/S2-025 (`u_E = Phi_L^{-1}(z)`, `|z_{-m}|^2 = E_m`, `M = sum E_m > 0`,
`rho = (L/(pi M)) v_{u_E}(-r/2)`, `q` the increasing quantile of `rho dr`, `p = xi_m` on `J_m`), for EVERY nondecreasing
`f in L^2(0,1)` (no finiteness assumption on `F f`; `F f = +oo` allowed):

  `F_{M,p}(f) >= F_{M,p}(q) + (L/2) ||f - q||^2_{L^2(0,1)}`  in `EReal`.

Proof (record skeleton): trivial if `F f = +oo`; else expand `||f-p||^2 = ||q-p||^2 + 2 int (f-q)(q-p) + ||f-q||^2` and multiply S2-025
by `-M` (`LLFPS2025_conditional`); the linear term cancels exactly (`LLFPCond_aux_S2026_real`, `LLFPS2026_of_parts`).

Contract fields used: BK5 `sobolev`, BK6 `action`, ONLY through S2-009 (q in L^2, S2-011 `F q` real), S2-011 (p in L^2) and S2-025;
no new field.  Contract-free layer: `S2026Core`.
-/
import LiebLiniger.FixedPeriod.Conditional.S2026Core

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set Filter
open NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.Birkhoff
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open scoped ENNReal

section Headline

variable (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- **`LLFP-S2-026`, CONDITIONAL on `LLFP-EXT-BIRKHOFF`, finer form** (exactly the fields BK5 `sobolev` and BK6 `action`).
`E >= 0` with all polynomial action moments finite, `M = sum_m E_m > 0`, arbitrary phases `theta`;
`u_E = Phi_L^{-1}(z)`, `|z_{-m}|^2 = E_m`; `q` the increasing quantile of `rho dr`; `p = xi_m` on `J_m`; `F = F_{M,p}` the S2-011
extended-real functional.  For every nondecreasing `f in L^2(0,1)`:
`F_{M,p}(q) + (L/2) ||f-q||^2 <= F_{M,p}(f)` in `EReal`. -/
theorem LLFPS2026_of_fields (hS : LLFPBirkhoffSobolev Φ)
    (hact : ∀ (v : PhysicalL2) (n : ℤ), ‖(Φ v : ℤ → ℂ) n‖ ^ 2 = actualGapActionAllE02_38 v n)
    (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hMom : ∀ s : ℝ, 0 ≤ s → Summable (fun m : ℤ => (1 + (2 * Real.pi * (m : ℝ) / L) ^ 2) ^ s * E m))
    (θ : ℤ → ℝ) (hM : 0 < ∑' m : ℤ, E m)
    {f : ℝ → ℝ} (hf : MonotoneOn f (Ioo (0 : ℝ) 1)) (hf2 : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    LLFPS2026Statement L (LLFPS2001InverseBirkhoff L Φ E θ) E f := by
  have hs : Summable E := LLFPS2001_hMom_zero hMom
  obtain ⟨-, -, -, -, hL2, -, -⟩ := LLFPS2009_of_fields L Φ hS hact E hE hMom θ hM
  obtain ⟨hp, -, -, -, hFq⟩ := LLFPS2011_of_fields L Φ hS hact E hE hMom θ hM
  exact LLFPS2026_of_parts hM hs hE hp hL2 hFq hf2
    (fun hfin => LLFPS2025_of_fields L Φ hS hact E hE hMom θ hM hf hf2 hfin)

/-- **`LLFP-S2-026`, CONDITIONAL on `LLFP-EXT-BIRKHOFF`** (whole contract; fields really used: BK5 `sobolev`, BK6 `action`). -/
theorem LLFPS2026_conditional (hB : LLFPExtBirkhoffContract Φ)
    (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hMom : ∀ s : ℝ, 0 ≤ s → Summable (fun m : ℤ => (1 + (2 * Real.pi * (m : ℝ) / L) ^ 2) ^ s * E m))
    (θ : ℤ → ℝ) (hM : 0 < ∑' m : ℤ, E m)
    {f : ℝ → ℝ} (hf : MonotoneOn f (Ioo (0 : ℝ) 1)) (hf2 : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    LLFPS2026Statement L (LLFPS2001InverseBirkhoff L Φ E θ) E f :=
  LLFPS2026_of_fields L Φ hB.sobolev hB.action E hE hMom θ hM hf hf2

/-- The same, with the node's admissibility hypothesis (`CoefficientBounds c`, weight-summable `E`) in place of the polynomial moments. -/
theorem LLFPS2026_conditional_of_admissible (hB : LLFPExtBirkhoffContract Φ) {c : ℕ → ℝ}
    (b : NlsGge.CoefficientBounds c) (E : ℤ → ℝ) (hE0 : ∀ m, 0 ≤ E m)
    (hE : Summable (fun m : ℤ => NlsGge.Weights.weight c (2 * Real.pi * (m : ℝ) / L) * E m /
      (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ)))
    (θ : ℤ → ℝ) (hM : 0 < ∑' m : ℤ, E m)
    {f : ℝ → ℝ} (hf : MonotoneOn f (Ioo (0 : ℝ) 1)) (hf2 : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    LLFPS2026Statement L (LLFPS2001InverseBirkhoff L Φ E θ) E f :=
  LLFPS2026_conditional L Φ hB E hE0
    (fun s _ => LiebLiniger.FixedPeriod.Spectral.admissible_polynomial_moments b L Fact.out E hE0 hE s) θ hM hf hf2

/-- **Non-degenerate form**: the same inequality together with the finiteness of the minimum value `F_{M,p}(q)` (a real number,
S2-011), so the extended inequality is not an `+oo`/`-oo` artefact, and uniqueness modulo a.e. equality: any nondecreasing
`f in L^2(0,1)` with `F f <= F q` equals `q` a.e. on `(0,1)`. -/
theorem LLFPS2026_conditional_unique (hB : LLFPExtBirkhoffContract Φ)
    (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hMom : ∀ s : ℝ, 0 ≤ s → Summable (fun m : ℤ => (1 + (2 * Real.pi * (m : ℝ) / L) ^ 2) ^ s * E m))
    (θ : ℤ → ℝ) (hM : 0 < ∑' m : ℤ, E m) :
    (∃ r : ℝ, LLFPS2011Functional L E (LLFPS2009Q L (LLFPS2001InverseBirkhoff L Φ E θ) (∑' k : ℤ, E k)) = r) ∧
    ∀ {f : ℝ → ℝ}, MonotoneOn f (Ioo (0 : ℝ) 1) → MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)) →
      LLFPS2011Functional L E f ≤
        LLFPS2011Functional L E (LLFPS2009Q L (LLFPS2001InverseBirkhoff L Φ E θ) (∑' k : ℤ, E k)) →
      f =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] LLFPS2009Q L (LLFPS2001InverseBirkhoff L Φ E θ) (∑' k : ℤ, E k) := by
  obtain ⟨-, -, -, -, hL2, -, -⟩ := LLFPS2009_of_fields L Φ hB.sobolev hB.action E hE hMom θ hM
  obtain ⟨-, -, hne, hbot, -⟩ := LLFPS2011_of_fields L Φ hB.sobolev hB.action E hE hMom θ hM
  refine ⟨⟨_, (EReal.coe_toReal hne hbot).symm⟩, fun hf hf2 hle => ?_⟩
  exact LLFPS2026_ae_eq_of_le hf2 hL2 hne (LLFPS2026_conditional L Φ hB E hE hMom θ hM hf hf2) hle

end Headline

end LiebLiniger.FixedPeriod.Conditional
