/-
CONDITIONAL `LLFP-S2-006` (support-only, not rooted, no ledger credit; providers EXT-BIRKHOFF / NLS-UNIT stay OPEN):
"Justify principal values on the interiors of classical gaps".  Frozen source
`handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex` l.402-431 (`sp:eq:classicalinput`,
`sp:eq:Hilbertclassical`) and the atomic record `LLFP-S2-006`:

  For `rho`-almost every `r`, the truncated integrals `H_delta rho (r)` converge as `delta -> 0`; at `r = -2 lambda`
  with `lambda` in an open gap, this principal value is the real boundary value of the reflected Cauchy integral.

Carriers: `u_E = LLFPS2001InverseBirkhoff L Phi E theta` (S2-001), `rho = LLFPS2003Density L u_E (sum E)` (S2-003),
`g_n = rescaledPeriodGap` (F0-005), `H_delta rho` = `LLFPS2006Truncated`, the reflected Cauchy integral =
`LLFPS2006Cauchy rho (r -+ i eta)`.

Contract field used: BK5 `LLFPBirkhoffSobolev Phi` (`sobolev`) ONLY, through S2-001 (`H^1` of `u_E`, hence of the rescaled
unit-period field).  No other field (BK1-BK4, BK6) is used; the mass normalization `sum E = M` enters only as `M > 0`.
The principal-value analysis itself is provider-free (`S2006Core`, `S2006PV`).
-/
import LiebLiniger.FixedPeriod.Conditional.S2006PV
import LiebLiniger.FixedPeriod.Conditional.S2001Conditional

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ENNReal
open NlsGge.Pilot NlsGge.SpectralFoundations
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling

/-- The classical density `rho(r) = (L/(pi M)) v_{u_E}(-r/2)`, `M = sum_m E_m`, `u_E = Phi_L^{-1}(z)`, `|z_{-m}|^2 = E_m`. -/
def LLFPS2006Rho (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates) (E θ : ℤ → ℝ) : ℝ → ℝ :=
  LLFPS2003Density L (LLFPS2001InverseBirkhoff L Φ E θ) (∑' m : ℤ, E m)

/-- BK5 gives `H^1`: the integer moment `sum (1+n^2) |u^_n|^2` of `u_E`. -/
theorem LLFPCond_aux_S2006_moment (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)
    (hS : LLFPBirkhoffSobolev Φ) (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hMom : ∀ s : ℝ, 0 ≤ s → Summable (fun m : ℤ => (1 + (2 * Real.pi * (m : ℝ) / L) ^ 2) ^ s * E m))
    (θ : ℤ → ℝ) :
    Summable (fun n : ℤ => (1 + (n : ℝ) ^ 2) *
      ‖periodFourierCoefficient L (LLFPS2001InverseBirkhoff L Φ E θ) n‖ ^ 2) := by
  have hmem : Memℓp (LLFPS2001Coords E θ) 2 :=
    LLFPCond_aux_S2001_coords_mem E θ hE (LLFPS2001_hMom_zero hMom)
  rw [LLFPS2001_inverseBirkhoff_eq L Φ E θ hmem]
  simpa using LLFPS2001_intMoments_of_bk5 L Φ hS ⟨LLFPS2001Coords E θ, hmem⟩
    (LLFPCond_aux_S2001_coords_moments L E θ hE hMom) 1

/-- **`LLFP-S2-006`, CONDITIONAL on BK5 (`LLFPBirkhoffSobolev`) of `LLFP-EXT-BIRKHOFF`.**
For `L > 0`, a unit-period `Phi` with the Sobolev restrictions BK5, `E >= 0` with all polynomial action moments finite,
phases `theta`, and `M = sum E > 0`, let `rho = (L/(pi M)) v_{u_E}(-r/2)`.  Then

1. for `rho dr`-almost every `r`, `H_delta rho (r) = int_{|r-s|>delta} rho(s)/(r-s) ds` converges as `delta -> 0+`;
2. for every `m` and every `r = -2 lambda`, `lambda` in the interior of the closed gap `g_{-m}`, the limit `h` of the
   truncated integrals is also the limit of the real part of the reflected Cauchy integral
   `int rho(s)/((r -+ i eta) - s) ds` as `eta -> 0+`, from the lower and from the upper half-plane. -/
theorem LLFPS2006_of_sobolev (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)
    (hS : LLFPBirkhoffSobolev Φ) (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hMom : ∀ s : ℝ, 0 ≤ s → Summable (fun m : ℤ => (1 + (2 * Real.pi * (m : ℝ) / L) ^ 2) ^ s * E m))
    (θ : ℤ → ℝ) (hM : 0 < ∑' m : ℤ, E m) :
    (∀ᵐ r ∂(volume.withDensity fun r => ENNReal.ofReal (LLFPS2006Rho L Φ E θ r)),
      ∃ h : ℝ, Tendsto (fun δ : ℝ => LLFPS2006Truncated (LLFPS2006Rho L Φ E θ) δ r) (𝓝[>] 0) (𝓝 h)) ∧
    (∀ (m : ℤ) (r : ℝ), r ∈ openReflectedGap L (LLFPS2001InverseBirkhoff L Φ E θ) m →
      ∃ h : ℝ, Tendsto (fun δ : ℝ => LLFPS2006Truncated (LLFPS2006Rho L Φ E θ) δ r) (𝓝[>] 0) (𝓝 h) ∧
        Tendsto (fun η : ℝ => (LLFPS2006Cauchy (LLFPS2006Rho L Φ E θ) ((r : ℂ) - Complex.I * (η : ℂ))).re)
          (𝓝[>] 0) (𝓝 h) ∧
        Tendsto (fun η : ℝ => (LLFPS2006Cauchy (LLFPS2006Rho L Φ E θ) ((r : ℂ) + Complex.I * (η : ℂ))).re)
          (𝓝[>] 0) (𝓝 h)) := by
  have hcore := fun r => LLFPS2006_core L (LLFPS2001InverseBirkhoff L Φ E θ)
    (LLFPCond_aux_S2006_moment L Φ hS E hE hMom θ) hM r
  refine ⟨Filter.Eventually.of_forall fun r => ⟨_, (hcore r).1⟩, fun m r _ => ⟨_, hcore r⟩⟩

/-- The same with the whole shared contract `LLFPExtBirkhoffContract` (only the field `sobolev` is used). -/
theorem LLFPS2006_conditional (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)
    (hB : LLFPExtBirkhoffContract Φ) (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hMom : ∀ s : ℝ, 0 ≤ s → Summable (fun m : ℤ => (1 + (2 * Real.pi * (m : ℝ) / L) ^ 2) ^ s * E m))
    (θ : ℤ → ℝ) (hM : 0 < ∑' m : ℤ, E m) :
    (∀ᵐ r ∂(volume.withDensity fun r => ENNReal.ofReal (LLFPS2006Rho L Φ E θ r)),
      ∃ h : ℝ, Tendsto (fun δ : ℝ => LLFPS2006Truncated (LLFPS2006Rho L Φ E θ) δ r) (𝓝[>] 0) (𝓝 h)) ∧
    (∀ (m : ℤ) (r : ℝ), r ∈ openReflectedGap L (LLFPS2001InverseBirkhoff L Φ E θ) m →
      ∃ h : ℝ, Tendsto (fun δ : ℝ => LLFPS2006Truncated (LLFPS2006Rho L Φ E θ) δ r) (𝓝[>] 0) (𝓝 h) ∧
        Tendsto (fun η : ℝ => (LLFPS2006Cauchy (LLFPS2006Rho L Φ E θ) ((r : ℂ) - Complex.I * (η : ℂ))).re)
          (𝓝[>] 0) (𝓝 h) ∧
        Tendsto (fun η : ℝ => (LLFPS2006Cauchy (LLFPS2006Rho L Φ E θ) ((r : ℂ) + Complex.I * (η : ℂ))).re)
          (𝓝[>] 0) (𝓝 h)) :=
  LLFPS2006_of_sobolev L Φ hB.sobolev E hE hMom θ hM

/-- Stronger form (not asserted by the source for an arbitrary `L^infty` density, but true here because `u_E` is `H^1`):
the principal value exists at EVERY real `r`, with the Cauchy boundary values from both half-planes. -/
theorem LLFPS2006_everywhere (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)
    (hS : LLFPBirkhoffSobolev Φ) (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hMom : ∀ s : ℝ, 0 ≤ s → Summable (fun m : ℤ => (1 + (2 * Real.pi * (m : ℝ) / L) ^ 2) ^ s * E m))
    (θ : ℤ → ℝ) (hM : 0 < ∑' m : ℤ, E m) (r : ℝ) :
    ∃ h : ℝ, Tendsto (fun δ : ℝ => LLFPS2006Truncated (LLFPS2006Rho L Φ E θ) δ r) (𝓝[>] 0) (𝓝 h) ∧
      Tendsto (fun η : ℝ => (LLFPS2006Cauchy (LLFPS2006Rho L Φ E θ) ((r : ℂ) - Complex.I * (η : ℂ))).re)
        (𝓝[>] 0) (𝓝 h) ∧
      Tendsto (fun η : ℝ => (LLFPS2006Cauchy (LLFPS2006Rho L Φ E θ) ((r : ℂ) + Complex.I * (η : ℂ))).re)
        (𝓝[>] 0) (𝓝 h) :=
  ⟨_, LLFPS2006_core L (LLFPS2001InverseBirkhoff L Φ E θ)
    (LLFPCond_aux_S2006_moment L Φ hS E hE hMom θ) hM r⟩

/-- The value on the closed reflected gap `G_m` is `(L/(2M))(r - xi_m)` (`sp:eq:Hilbertclassical`, pointwise on `G_m`;
this is the S2-007 identity at the points where the principal value is justified here). -/
theorem LLFPS2006_gap_value (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)
    (hS : LLFPBirkhoffSobolev Φ) (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hMom : ∀ s : ℝ, 0 ≤ s → Summable (fun m : ℤ => (1 + (2 * Real.pi * (m : ℝ) / L) ^ 2) ^ s * E m))
    (θ : ℤ → ℝ) (hM : 0 < ∑' m : ℤ, E m) (m : ℤ) (r : ℝ)
    (hr : r ∈ reflectedGap L (LLFPS2001InverseBirkhoff L Φ E θ) m) :
    Tendsto (fun δ : ℝ => LLFPS2006Truncated (LLFPS2006Rho L Φ E θ) δ r) (𝓝[>] 0)
      (𝓝 ((L / (2 * ∑' m : ℤ, E m)) * (r - 2 * Real.pi * (m : ℝ) / L))) := by
  have h := (LLFPS2006_core L (LLFPS2001InverseBirkhoff L Φ E θ)
    (LLFPCond_aux_S2006_moment L Φ hS E hE hMom θ) hM r).1
  rwa [LLFPS2006_value_on_gap L _ _ m hr] at h

end LiebLiniger.FixedPeriod.Conditional
