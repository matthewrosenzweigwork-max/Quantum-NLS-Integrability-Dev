/-
CONDITIONAL `LLFP-S2-010` (support-only, not rooted, no ledger credit; providers EXT-BIRKHOFF / NLS-UNIT stay OPEN):
"Pull the Hilbert identity back to quantile coordinates".  Frozen source
`handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex` l.438-442 (`sp:eq:quantileHilbert`) and the
atomic record `LLFP-S2-010`:

  `H rho (q(t)) = L (q(t) - p(t)) / (2 M)` for almost every `t in (0,1)`,   `H rho (r) := pv int rho(s)/(r-s) ds`.

Carriers (S2-001/S2-003/S2-006/S2-007/S2-009): `u_E = LLFPS2001InverseBirkhoff L Phi E theta`, `rho = LLFPS2006Rho`, `H = LLFPS2007Hilbert`
(limit of the truncated integrals `LLFPS2006Truncated`), `q = LLFPS2009Q` (increasing quantile of `rho dr`), `p = LLFPS2010P`
(`xi_m` on `J_m = LLFPS2009J`).

Proof (record skeleton): per `m`, `q(t) in closure G_m = G_m` for a.e. `t in J_m` (S2-009), and on `G_m` the principal value is
`(L/(2M))(r - xi_m)` at EVERY point (S2-007 pointwise), `p = xi_m` on `J_m`; the countable union over `m` plus the null set of
endpoints (partition of `(0,1)`, `S2010Partition`) is null.

Contract fields used: exactly those of S2-009, i.e. BK5 `sobolev` (S2-006/S2-007 principal values; S2-009 smooth representative)
and BK6 `action` (S2-009 gap masses, i.e. the endpoints of the `J_m`).  The step to quantile coordinates itself is contract-free.
-/
import LiebLiniger.FixedPeriod.Conditional.S2007Conditional
import LiebLiniger.FixedPeriod.Conditional.S2009Conditional
import LiebLiniger.FixedPeriod.Conditional.S2010Partition

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set Filter
open scoped Topology ENNReal
open NlsGge.Pilot NlsGge.SpectralFoundations
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling

/-- **`LLFP-S2-010`, CONDITIONAL on `LLFP-EXT-BIRKHOFF`, finer form** (exactly the two fields BK5 `LLFPBirkhoffSobolev` and BK6
`hact`).  For `L > 0`, `E >= 0` with all polynomial action moments finite, phases `theta`, `M = sum E > 0`,
`u_E = Phi_L^{-1}(z)`, `|z_{-m}|^2 = E_m`, `rho = (L/(pi M)) v_{u_E}(-r/2)`, `q` the increasing quantile of `rho dr`,
`p = xi_m = 2 pi m / L` on `J_m`: for Lebesgue-almost every `t in (0,1)` the truncated integrals `H_delta rho (q t)` converge as
`delta -> 0+` to `L (q t - p t) / (2 M)`, i.e. the principal value `H rho (q t) = pv int rho(s)/(q t - s) ds` exists and
`H rho (q t) = L (q t - p t) / (2 M)`. -/
theorem LLFPS2010_of_fields (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)
    (hS : LLFPBirkhoffSobolev Φ)
    (hact : ∀ (v : PhysicalL2) (n : ℤ), ‖(Φ v : ℤ → ℂ) n‖ ^ 2 = actualGapActionAllE02_38 v n)
    (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hMom : ∀ s : ℝ, 0 ≤ s → Summable (fun m : ℤ => (1 + (2 * Real.pi * (m : ℝ) / L) ^ 2) ^ s * E m))
    (θ : ℤ → ℝ) (hM : 0 < ∑' m : ℤ, E m) :
    ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      Tendsto (fun δ : ℝ => LLFPS2006Truncated (LLFPS2006Rho L Φ E θ) δ
          (LLFPS2009Q L (LLFPS2001InverseBirkhoff L Φ E θ) (∑' m : ℤ, E m) t)) (𝓝[>] 0)
        (𝓝 ((L / (2 * ∑' m : ℤ, E m)) *
          (LLFPS2009Q L (LLFPS2001InverseBirkhoff L Φ E θ) (∑' m : ℤ, E m) t - LLFPS2010P L E t))) ∧
      LLFPS2007Hilbert (LLFPS2006Rho L Φ E θ)
          (LLFPS2009Q L (LLFPS2001InverseBirkhoff L Φ E θ) (∑' m : ℤ, E m) t) =
        (L / (2 * ∑' m : ℤ, E m)) *
          (LLFPS2009Q L (LLFPS2001InverseBirkhoff L Φ E θ) (∑' m : ℤ, E m) t - LLFPS2010P L E t) := by
  have hs : Summable E := LLFPS2001_hMom_zero hMom
  have h9 := LLFPS2009_of_fields L Φ hS hact E hE hMom θ hM
  refine LLFPS2010_ae_of_forall_J hE hs hM fun m => ?_
  obtain ⟨lo, hi, -, hG⟩ := LLFPS2009_reflectedGap_Icc L (LLFPS2001InverseBirkhoff L Φ E θ) m
  filter_upwards [h9.2.2.2.2.2.2 m, ae_restrict_mem (measurableSet_Ioo : MeasurableSet (LLFPS2009J E m))] with t ht htJ
  have hq : LLFPS2009Q L (LLFPS2001InverseBirkhoff L Φ E θ) (∑' m : ℤ, E m) t ∈
      reflectedGap L (LLFPS2001InverseBirkhoff L Φ E θ) m := by
    rw [hG] at ht ⊢
    rwa [isClosed_Icc.closure_eq] at ht
  rw [LLFPS2010_P_eq L hE hs hM htJ]
  exact LLFPS2007_pointwise L Φ hS E hE hMom θ hM m _ hq

/-- **`LLFP-S2-010`, CONDITIONAL on `LLFP-EXT-BIRKHOFF`** (whole shared contract; fields really used: BK5 `sobolev`
and BK6 `action`).  Same conclusion as `LLFPS2010_of_fields`. -/
theorem LLFPS2010_conditional (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)
    (hB : LLFPExtBirkhoffContract Φ) (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hMom : ∀ s : ℝ, 0 ≤ s → Summable (fun m : ℤ => (1 + (2 * Real.pi * (m : ℝ) / L) ^ 2) ^ s * E m))
    (θ : ℤ → ℝ) (hM : 0 < ∑' m : ℤ, E m) :
    ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      Tendsto (fun δ : ℝ => LLFPS2006Truncated (LLFPS2006Rho L Φ E θ) δ
          (LLFPS2009Q L (LLFPS2001InverseBirkhoff L Φ E θ) (∑' m : ℤ, E m) t)) (𝓝[>] 0)
        (𝓝 ((L / (2 * ∑' m : ℤ, E m)) *
          (LLFPS2009Q L (LLFPS2001InverseBirkhoff L Φ E θ) (∑' m : ℤ, E m) t - LLFPS2010P L E t))) ∧
      LLFPS2007Hilbert (LLFPS2006Rho L Φ E θ)
          (LLFPS2009Q L (LLFPS2001InverseBirkhoff L Φ E θ) (∑' m : ℤ, E m) t) =
        (L / (2 * ∑' m : ℤ, E m)) *
          (LLFPS2009Q L (LLFPS2001InverseBirkhoff L Φ E θ) (∑' m : ℤ, E m) t - LLFPS2010P L E t) :=
  LLFPS2010_of_fields L Φ hB.sobolev hB.action E hE hMom θ hM

/-- The proposed-signature form `∀ᵐ t, hilbert ρ (q t) = L/(2*M) * (q t - p t)` (second conjunct only). -/
theorem LLFPS2010_quantile_hilbert_identity (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)
    (hB : LLFPExtBirkhoffContract Φ) (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hMom : ∀ s : ℝ, 0 ≤ s → Summable (fun m : ℤ => (1 + (2 * Real.pi * (m : ℝ) / L) ^ 2) ^ s * E m))
    (θ : ℤ → ℝ) (hM : 0 < ∑' m : ℤ, E m) :
    ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      LLFPS2007Hilbert (LLFPS2006Rho L Φ E θ)
          (LLFPS2009Q L (LLFPS2001InverseBirkhoff L Φ E θ) (∑' m : ℤ, E m) t) =
        (L / (2 * ∑' m : ℤ, E m)) *
          (LLFPS2009Q L (LLFPS2001InverseBirkhoff L Φ E θ) (∑' m : ℤ, E m) t - LLFPS2010P L E t) :=
  (LLFPS2010_conditional L Φ hB E hE hMom θ hM).mono fun _ h => h.2

end LiebLiniger.FixedPeriod.Conditional
