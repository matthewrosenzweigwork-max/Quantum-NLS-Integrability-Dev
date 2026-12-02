/-
CONDITIONAL `LLFP-S2-004` (support-only, not rooted, no ledger credit; providers EXT-BIRKHOFF / NLS-UNIT stay OPEN):
"Integrate the negative logarithmic singularity".  Frozen source
`handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex` l.420-424 (`sp:prop:minimizer`):
for `u_E = Phi_L^{-1}(z)`, `|z_{-m}|^2 = E_m`, `M = sum E_m > 0` and `rho(r) = (L/(pi M)) v_{u_E}(-r/2)`,
`sup_x int_{|x-y|<1} -log|x-y| rho(y) dy <= 2 ‖rho‖_infty`, hence the negative logarithmic part is `rho ⊗ rho`-integrable.

The estimate itself is measure theory (`S2004Log`, no contract).  The only inputs about the concrete `rho` are
`rho >= 0`, `rho` continuous and bounded (S2-002 via S2-003, contract-free for any `u in L^2`) and `int rho = 1`.
The mass `int rho = 1` is the S2-003 total-mass theorem, which needs EXACTLY the Birkhoff action field BK6 (`action`):
`LLFPS2004_of_fields` takes `hact` only; `LLFPS2004_conditional` takes the whole contract and uses `hB.action`.
BK1-BK5 are not used (smoothness of `u_E`, BK5, is NOT needed for this node).
Aux names `LLFPCond_aux_S2004_*`, headlines `LLFPS2004_*`.
-/
import LiebLiniger.FixedPeriod.Conditional.S2003Conditional
import LiebLiniger.FixedPeriod.Conditional.S2004Log

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set
open NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.Birkhoff
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open LiebLiniger.FixedPeriod.Conditional.F0007Chain
open scoped ENNReal NNReal ContDiff

section Core

variable (L : ℝ) [Fact (0 < L)]

/-- **Core of the node** (no contract): for ANY `u in L^2(T_L)` and `M > 0` with total reflected mass
`sigma_u(R) = M`, the density `rho = (L/(pi M)) v_u(-r/2)` satisfies `LLFPS2004Statement`. -/
theorem LLFPS2004_core (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (M : ℝ) (hM : 0 < M)
    (hmass : reflectedGapMeasure L u univ = ENNReal.ofReal M) :
    LLFPS2004Statement (LLFPS2003Density L u M) := by
  have hmass1 := LLFPCond_aux_S2003_lintegral_density hM hmass
  obtain ⟨-, -, -, -, h5⟩ := LLFPCond_aux_S2003_lebesgue_package
    (LLFPCond_aux_S2003_density_nonneg hM) (LLFPCond_aux_S2003_density_continuous M) hmass1
    (LLFPS2003_density_le_L1 hM)
  exact LLFPS2004_of_density (LLFPCond_aux_S2003_density_continuous M).measurable
    (LLFPCond_aux_S2003_density_nonneg hM) h5 hmass1

end Core

section Headline

variable (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- The density `rho = (L/(pi M)) v_{u_E}(-r/2)`, `u_E = Phi_L^{-1}(z)`, `|z_{-m}|^2 = E_m`, `M = sum_m E_m` of the source
(literally `LLFPS2003Density` at the inverse Birkhoff field of S2-001). -/
abbrev LLFPS2004Density (E θ : ℤ → ℝ) : ℝ → ℝ :=
  LLFPS2003Density L (LLFPS2001InverseBirkhoff L Φ E θ) (∑' m : ℤ, E m)

/-- **`LLFP-S2-004`, CONDITIONAL on `LLFP-EXT-BIRKHOFF`, finer form** (exactly the field BK6 `action`).
`E >= 0` with all polynomial action moments finite, `M = sum_m E_m > 0`, arbitrary phases `theta`;
`u_E = Phi_L^{-1}(z)`, `rho(r) = (L/(pi M)) v_{u_E}(-r/2)`.  Then for every `x`,
`int_{|x-y|<1} -log|x-y| rho(y) dy <= 2 ‖rho‖_infty` (integrand integrable on `{|x-y|<1}`), and the negative
logarithmic part is integrable against `rho ⊗ rho` (iterated and product forms; the diagonal is product-null). -/
theorem LLFPS2004_of_fields
    (hact : ∀ (v : PhysicalL2) (n : ℤ), ‖(Φ v : ℤ → ℂ) n‖ ^ 2 = actualGapActionAllE02_38 v n)
    (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hMom : ∀ s : ℝ, 0 ≤ s → Summable (fun m : ℤ => (1 + (2 * Real.pi * (m : ℝ) / L) ^ 2) ^ s * E m))
    (θ : ℤ → ℝ) (hM : 0 < ∑' m : ℤ, E m) :
    LLFPS2004Statement (LLFPS2004Density L Φ E θ) :=
  LLFPS2004_core L (LLFPS2001InverseBirkhoff L Φ E θ) (∑' m : ℤ, E m) hM
    (LLFPCond_aux_S2003_total_mass L Φ hact E θ hE (LLFPS2001_hMom_zero hMom))

/-- **`LLFP-S2-004`, CONDITIONAL on `LLFP-EXT-BIRKHOFF`** (whole contract; the only field really used is BK6 `action`).
Same conclusion as `LLFPS2004_of_fields`. -/
theorem LLFPS2004_conditional (hB : LLFPExtBirkhoffContract Φ)
    (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hMom : ∀ s : ℝ, 0 ≤ s → Summable (fun m : ℤ => (1 + (2 * Real.pi * (m : ℝ) / L) ^ 2) ^ s * E m))
    (θ : ℤ → ℝ) (hM : 0 < ∑' m : ℤ, E m) :
    LLFPS2004Statement (LLFPS2004Density L Φ E θ) :=
  LLFPS2004_of_fields L Φ hB.action E hE hMom θ hM

/-- The displayed estimate of the source, unfolded, for `u_E` (BK6 only). -/
theorem LLFPS2004_pointwise_of_fields
    (hact : ∀ (v : PhysicalL2) (n : ℤ), ‖(Φ v : ℤ → ℂ) n‖ ^ 2 = actualGapActionAllE02_38 v n)
    (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hMom : ∀ s : ℝ, 0 ≤ s → Summable (fun m : ℤ => (1 + (2 * Real.pi * (m : ℝ) / L) ^ 2) ^ s * E m))
    (θ : ℤ → ℝ) (hM : 0 < ∑' m : ℤ, E m) (x : ℝ) :
    ∫ y in {y : ℝ | |x - y| < 1}, -Real.log |x - y| *
        LLFPS2003Density L (LLFPS2001InverseBirkhoff L Φ E θ) (∑' m : ℤ, E m) y ≤
      2 * (eLpNorm (LLFPS2003Density L (LLFPS2001InverseBirkhoff L Φ E θ) (∑' m : ℤ, E m)) ⊤
        (volume : Measure ℝ)).toReal :=
  (LLFPS2004_of_fields L Φ hact E hE hMom θ hM).1 x |>.2

end Headline

end LiebLiniger.FixedPeriod.Conditional
