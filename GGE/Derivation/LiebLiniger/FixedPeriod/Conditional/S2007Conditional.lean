/-
CONDITIONAL `LLFP-S2-007` (support-only, not rooted, no ledger credit; providers EXT-BIRKHOFF / NLS-UNIT stay OPEN):
"Compute the reflected Hilbert identity with the exact coefficient".  Frozen source
`handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex` l.426-431 (`sp:eq:Hilbertclassical`) and
the atomic record `LLFP-S2-007`:

  For `rho`-almost every `r in G_m`, `H rho (r) = L (r - xi_m) / (2 M)`, the principal value being
  `int rho(s)/(r-s) ds = lim_{delta -> 0+} H_delta rho (r)` and `xi_m = 2 pi m / L`.

Carriers (all from the S2-006 chain): `u_E = LLFPS2001InverseBirkhoff L Phi E theta` (S2-001), `rho = LLFPS2006Rho`
(= `LLFPS2003Density L u_E (sum E)`), `G_m = reflectedGap L u_E m = -2 g_{-m}` (F0-012), `H_delta rho = LLFPS2006Truncated`.

Contract field used: BK5 `LLFPBirkhoffSobolev Phi` (`sobolev`) ONLY, through S2-006 -> S2-001.  The reflected Hilbert identity
itself is the provider-free `LLFPS2006_value_on_gap` (`P(lambda) = -pi m / L` on `g_{-m}`, F0-012/F0-005) combined with the
existence of the principal value at every real `r` (`LLFPS2006_core`).  Nothing else is assumed.
-/
import LiebLiniger.FixedPeriod.Conditional.S2006Conditional

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set Filter
open scoped Topology ENNReal
open NlsGge.Pilot NlsGge.SpectralFoundations
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling

/-- The principal value `pv int rho(s)/(r-s) ds = lim_{delta -> 0+} H_delta rho (r)` (the limit of the truncated integrals;
the junk value of `limUnder` is irrelevant on the set where it is proved to exist below). -/
def LLFPS2007Hilbert (ρ : ℝ → ℝ) (r : ℝ) : ℝ :=
  limUnder (𝓝[>] 0) (fun δ : ℝ => LLFPS2006Truncated ρ δ r)

/-- The classical gap measure `rho dr` with `rho = LLFPS2006Rho` (the normalized `sigma_E / M`), as in S2-006. -/
def LLFPS2007RhoMeasure (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates) (E θ : ℤ → ℝ) :
    Measure ℝ :=
  volume.withDensity fun r => ENNReal.ofReal (LLFPS2006Rho L Φ E θ r)

/-- The label `xi_m = 2 pi m / L`. -/
def LLFPS2007Xi (L : ℝ) (m : ℤ) : ℝ := 2 * Real.pi * (m : ℝ) / L

/-- Pointwise form: at EVERY point `r` of the closed reflected gap `G_m` the truncated integrals converge to
`(L/(2M))(r - xi_m)`, so the principal value exists there and equals it. -/
theorem LLFPS2007_pointwise (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)
    (hS : LLFPBirkhoffSobolev Φ) (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hMom : ∀ s : ℝ, 0 ≤ s → Summable (fun m : ℤ => (1 + (2 * Real.pi * (m : ℝ) / L) ^ 2) ^ s * E m))
    (θ : ℤ → ℝ) (hM : 0 < ∑' m : ℤ, E m) (m : ℤ) (r : ℝ)
    (hr : r ∈ reflectedGap L (LLFPS2001InverseBirkhoff L Φ E θ) m) :
    Tendsto (fun δ : ℝ => LLFPS2006Truncated (LLFPS2006Rho L Φ E θ) δ r) (𝓝[>] 0)
      (𝓝 ((L / (2 * ∑' m : ℤ, E m)) * (r - LLFPS2007Xi L m))) ∧
    LLFPS2007Hilbert (LLFPS2006Rho L Φ E θ) r = (L / (2 * ∑' m : ℤ, E m)) * (r - LLFPS2007Xi L m) := by
  have h := LLFPS2006_gap_value L Φ hS E hE hMom θ hM m r hr
  exact ⟨h, h.limUnder_eq⟩

/-- **`LLFP-S2-007`, CONDITIONAL on BK5 (`LLFPBirkhoffSobolev`) of `LLFP-EXT-BIRKHOFF`.**
For `L > 0`, a unit-period `Phi` with the Sobolev restrictions BK5, nonnegative actions `E` with all polynomial moments
finite, phases `theta`, `M = sum E > 0`, `rho = (L/(pi M)) v_{u_E}(-r/2)`, and every `m`: for `rho dr`-almost every `r` in
`G_m`, the principal value `pv int rho(s)/(r-s) ds` exists and equals `(L/(2M)) (r - xi_m)`, `xi_m = 2 pi m / L`. -/
theorem LLFPS2007_of_sobolev (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)
    (hS : LLFPBirkhoffSobolev Φ) (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hMom : ∀ s : ℝ, 0 ≤ s → Summable (fun m : ℤ => (1 + (2 * Real.pi * (m : ℝ) / L) ^ 2) ^ s * E m))
    (θ : ℤ → ℝ) (hM : 0 < ∑' m : ℤ, E m) (m : ℤ) :
    ∀ᵐ r ∂((LLFPS2007RhoMeasure L Φ E θ).restrict (reflectedGap L (LLFPS2001InverseBirkhoff L Φ E θ) m)),
      Tendsto (fun δ : ℝ => LLFPS2006Truncated (LLFPS2006Rho L Φ E θ) δ r) (𝓝[>] 0)
        (𝓝 ((L / (2 * ∑' m : ℤ, E m)) * (r - LLFPS2007Xi L m))) ∧
      LLFPS2007Hilbert (LLFPS2006Rho L Φ E θ) r = (L / (2 * ∑' m : ℤ, E m)) * (r - LLFPS2007Xi L m) :=
  ae_restrict_of_forall_mem (measurableSet_reflectedGap L _ m)
    fun r hr => LLFPS2007_pointwise L Φ hS E hE hMom θ hM m r hr

/-- The same with the whole shared contract `LLFPExtBirkhoffContract` (only the field `sobolev` is used). -/
theorem LLFPS2007_conditional (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)
    (hB : LLFPExtBirkhoffContract Φ) (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hMom : ∀ s : ℝ, 0 ≤ s → Summable (fun m : ℤ => (1 + (2 * Real.pi * (m : ℝ) / L) ^ 2) ^ s * E m))
    (θ : ℤ → ℝ) (hM : 0 < ∑' m : ℤ, E m) (m : ℤ) :
    ∀ᵐ r ∂((LLFPS2007RhoMeasure L Φ E θ).restrict (reflectedGap L (LLFPS2001InverseBirkhoff L Φ E θ) m)),
      Tendsto (fun δ : ℝ => LLFPS2006Truncated (LLFPS2006Rho L Φ E θ) δ r) (𝓝[>] 0)
        (𝓝 ((L / (2 * ∑' m : ℤ, E m)) * (r - LLFPS2007Xi L m))) ∧
      LLFPS2007Hilbert (LLFPS2006Rho L Φ E θ) r = (L / (2 * ∑' m : ℤ, E m)) * (r - LLFPS2007Xi L m) :=
  LLFPS2007_of_sobolev L Φ hB.sobolev E hE hMom θ hM m

/-- The proposed-signature form `∀ᵐ r ∂(ρMeasure.restrict (G m)), hilbert ρ r = L/(2M) * (r - ξ m)` (simply the second
conjunct of `LLFPS2007_of_sobolev`). -/
theorem LLFPS2007_reflected_hilbert_identity (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)
    (hB : LLFPExtBirkhoffContract Φ) (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hMom : ∀ s : ℝ, 0 ≤ s → Summable (fun m : ℤ => (1 + (2 * Real.pi * (m : ℝ) / L) ^ 2) ^ s * E m))
    (θ : ℤ → ℝ) (hM : 0 < ∑' m : ℤ, E m) (m : ℤ) :
    ∀ᵐ r ∂((LLFPS2007RhoMeasure L Φ E θ).restrict (reflectedGap L (LLFPS2001InverseBirkhoff L Φ E θ) m)),
      LLFPS2007Hilbert (LLFPS2006Rho L Φ E θ) r = (L / (2 * ∑' m : ℤ, E m)) * (r - LLFPS2007Xi L m) :=
  (LLFPS2007_conditional L Φ hB E hE hMom θ hM m).mono fun _ h => h.2

end LiebLiniger.FixedPeriod.Conditional
