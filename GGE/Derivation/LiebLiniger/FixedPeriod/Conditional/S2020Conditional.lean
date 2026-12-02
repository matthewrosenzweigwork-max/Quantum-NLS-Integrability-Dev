/-
CONDITIONAL `LLFP-S2-020` (support-only, not rooted, no ledger credit; providers EXT-BIRKHOFF / NLS-UNIT stay OPEN):
"Pass to the limit in the weighted Hilbert pairing".  Frozen source
`handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex` l.472-474 (`sp:prop:minimizer`) and the atomic
record `LLFP-S2-020`: in the setting of S2-003/S2-009/S2-012/S2-013 (`u_E = Phi_L^{-1}(z)`, `|z_{-m}|^2 = E_m`, `M = sum E_m > 0`,
`rho(r) = (L/(pi M)) v_{u_E}(-r/2)`, `T` the monotone transport of S2-012),

  `∫ T rho H_delta rho -> ∫ T rho H rho` as `delta -> 0+`, and the limit is finite; the same with `T(r) = r`.

`H_delta rho(r) = ∫_{|r-s|>delta} rho(s)/(r-s) ds` is the literal `realTruncatedHilbert`; `H rho` is the accepted S2-014/015/016
`L^2` Hilbert transform `realHilbertTransformLp` (Fourier multiplier `-i pi sign xi`).  The statement carries, besides the
convergence, the integrability of every pairing integrand (so that the displayed Bochner integrals are genuine finite integrals,
not totalized `0`).  Proof (skeleton): Cauchy-Schwarz with `T rho ∈ L^2` (S2-013) and strong `L^2` convergence (S2-017);
the generic argument is `S2020Pairing` (no contract).  Contract fields used by the concrete instance: BK5 `sobolev`, BK6 `action`
(only through S2-013).  Aux names `LLFPCond_aux_S2020_*`, headlines `LLFPS2020_*`.
-/
import LiebLiniger.FixedPeriod.Conditional.S2020Pairing
import LiebLiniger.FixedPeriod.Conditional.S2013Conditional

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal NNReal ContDiff
open NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.Birkhoff
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open LLFPTruncatedHilbertCandidate

/-- The weighted pairing statement for a density `rho` and a weight `T`:  for every pair of proofs `h₁ : rho ∈ L^1`,
`h₂ : rho ∈ L^2` (so that `H rho` is defined), the pairing integrands `T rho H_delta rho` (`delta > 0`) and `T rho H rho` are
Lebesgue integrable and `∫ T rho H_delta rho -> ∫ T rho H rho` as `delta -> 0+` (the limit is a finite real number). -/
def LLFPS2020Pairing (ρ T : ℝ → ℝ) : Prop :=
  ∀ (h₁ : Integrable ρ) (h₂ : MemLp ρ 2 volume),
    (∀ δ : ℝ, 0 < δ → Integrable (fun r : ℝ => T r * ρ r * realTruncatedHilbert ρ δ r)) ∧
    Integrable (fun r : ℝ => T r * ρ r * (realHilbertTransformLp (h₂.toLp ρ) : ℝ → ℝ) r) ∧
    Tendsto (fun δ : ℝ => ∫ r : ℝ, T r * ρ r * realTruncatedHilbert ρ δ r) (𝓝[>] 0)
      (𝓝 (∫ r : ℝ, T r * ρ r * (realHilbertTransformLp (h₂.toLp ρ) : ℝ → ℝ) r))

/-- The only input of the pairing statement: `T rho ∈ L^2(R)` (no further hypothesis, no contract). -/
theorem LLFPS2020_pairing_of_memLp {ρ T : ℝ → ℝ} (hg : MemLp (fun r : ℝ => T r * ρ r) 2 volume) :
    LLFPS2020Pairing ρ T :=
  fun h₁ h₂ => LLFPS2020_pairing h₁ h₂ hg

/-- The conclusion of the node: `rho ∈ L^1 ∩ L^2` (so `H rho` exists), the S2-012 transport `T` (with its S2-012 properties) satisfies
the pairing statement, and so does `T(r) = r`. -/
def LLFPS2020Conclusion (L : ℝ) [Fact (0 < L)] (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (E : ℤ → ℝ)
    (f : ℝ → ℝ) : Prop :=
  Integrable (LLFPS2003Density L u (∑' k : ℤ, E k)) ∧ MemLp (LLFPS2003Density L u (∑' k : ℤ, E k)) 2 volume ∧
  ∃ T : ℝ → ℝ, LLFPS2013TransportSpec L u E f T ∧
    LLFPS2020Pairing (LLFPS2003Density L u (∑' k : ℤ, E k)) T ∧
    LLFPS2020Pairing (LLFPS2003Density L u (∑' k : ℤ, E k)) (fun r : ℝ => r)

section Core

variable {L : ℝ} [Fact (0 < L)] {u : Lp ℂ 2 (volume : Measure (AddCircle L))}

/-- `rho ∈ L^1 ∩ L^2` from the gap masses (mass one) and the contract-free `L^1` bound of S2-002 (no contract). -/
theorem LLFPCond_aux_S2020_rho_memLp {E : ℤ → ℝ} (hE : ∀ m, 0 ≤ E m) (hs : Summable E) (hM : 0 < ∑' m : ℤ, E m)
    (hgap : ∀ m : ℤ, reflectedGapMeasure L u (reflectedGap L u m) = ENNReal.ofReal (E m)) :
    Integrable (LLFPS2003Density L u (∑' k : ℤ, E k)) ∧
      MemLp (LLFPS2003Density L u (∑' k : ℤ, E k)) 2 volume := by
  have hρ0 := LLFPCond_aux_S2003_density_nonneg (L := L) (u := u) hM
  have hρc := LLFPCond_aux_S2003_density_continuous (L := L) (u := u) (∑' m : ℤ, E m)
  have hmass1 := LLFPCond_aux_S2003_lintegral_density hM (LLFPCond_aux_S2009_total_mass L u hE hs hgap)
  obtain ⟨hint, -, -, hl, -⟩ := LLFPCond_aux_S2003_lebesgue_package hρ0 hρc hmass1
    (LLFPS2003_density_le_L1 (L := L) (u := u) hM)
  exact ⟨hint, hl⟩

/-- **Core, every weight** (no contract): gap masses `sigma_u(G_m) = E_m`, `M = sum E > 0`, `r^2 rho` integrable, and ANY
measurable `T` with `T^2 rho` integrable: the weighted pairing converges. -/
theorem LLFPS2020_core_forall {E : ℤ → ℝ} (hE : ∀ m, 0 ≤ E m) (hs : Summable E) (hM : 0 < ∑' m : ℤ, E m)
    (hgap : ∀ m : ℤ, reflectedGapMeasure L u (reflectedGap L u m) = ENNReal.ofReal (E m))
    (hr2 : Integrable (fun r : ℝ => r ^ 2 * LLFPS2003Density L u (∑' k : ℤ, E k) r))
    {T : ℝ → ℝ} (hT : AEStronglyMeasurable T volume)
    (hT2 : Integrable (fun r : ℝ => T r ^ 2 * LLFPS2003Density L u (∑' k : ℤ, E k) r)) :
    LLFPS2020Pairing (LLFPS2003Density L u (∑' k : ℤ, E k)) T :=
  LLFPS2020_pairing_of_memLp (LLFPS2013_products_core hE hs hM hgap hr2 hT hT2).1

/-- **Core** (no contract): the S2-012 transport `T` exists and both `T` and `T(r) = r` satisfy the weighted pairing statement. -/
theorem LLFPS2020_core {E : ℤ → ℝ} (hE : ∀ m, 0 ≤ E m) (hs : Summable E) (hM : 0 < ∑' m : ℤ, E m)
    (hgap : ∀ m : ℤ, reflectedGapMeasure L u (reflectedGap L u m) = ENNReal.ofReal (E m))
    (hr2 : Integrable (fun r : ℝ => r ^ 2 * LLFPS2003Density L u (∑' k : ℤ, E k) r))
    {f : ℝ → ℝ} (hf : MonotoneOn f (Ioo (0 : ℝ) 1)) (hf2 : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    LLFPS2020Conclusion L u E f := by
  obtain ⟨T, hspec, hprod⟩ := LLFPS2013_core hE hs hM hgap hr2 hf hf2
  obtain ⟨hint, hl⟩ := LLFPCond_aux_S2020_rho_memLp hE hs hM hgap
  exact ⟨hint, hl, T, hspec, LLFPS2020_pairing_of_memLp hprod.1,
    LLFPS2020_pairing_of_memLp (T := fun r : ℝ => r) hprod.2.1⟩

end Core

section Headline

variable (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- **`LLFP-S2-020`, CONDITIONAL on `LLFP-EXT-BIRKHOFF`, finer form** (exactly the fields BK5 `sobolev` and BK6 `action`, both only
through S2-013).  `E >= 0` with all polynomial action moments finite, `M = sum_m E_m > 0`, arbitrary phases `theta`;
`u_E = Phi_L^{-1}(z)`, `|z_{-m}|^2 = E_m`; `rho = (L/(pi M)) v_{u_E}(-r/2)`; `f` nondecreasing on `(0,1)` and in `L^2(0,1)`.
Then `rho ∈ L^1 ∩ L^2` and for the S2-012 transport `T` (measurable, nondecreasing on `{0 < F_rho < 1}`, `T(q(t)) = f(t)` a.e.,
`∫ T^2 rho = ∫ f^2`): for the (arbitrary) proofs `h₁ h₂` of `rho ∈ L^1 ∩ L^2`, the integrands `T rho H_delta rho` and `T rho H rho`
are integrable and `∫ T rho H_delta rho -> ∫ T rho H rho` as `delta -> 0+`; the same with `T(r) = r`. -/
theorem LLFPS2020_of_fields (hS : LLFPBirkhoffSobolev Φ)
    (hact : ∀ (v : PhysicalL2) (n : ℤ), ‖(Φ v : ℤ → ℂ) n‖ ^ 2 = actualGapActionAllE02_38 v n)
    (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hMom : ∀ s : ℝ, 0 ≤ s → Summable (fun m : ℤ => (1 + (2 * Real.pi * (m : ℝ) / L) ^ 2) ^ s * E m))
    (θ : ℤ → ℝ) (hM : 0 < ∑' m : ℤ, E m)
    {f : ℝ → ℝ} (hf : MonotoneOn f (Ioo (0 : ℝ) 1)) (hf2 : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    LLFPS2020Conclusion L (LLFPS2001InverseBirkhoff L Φ E θ) E f :=
  LLFPS2020_core hE (LLFPS2001_hMom_zero hMom) hM
    (LLFPCond_aux_S2009_gap_mass L Φ hact E θ hE (LLFPS2001_hMom_zero hMom))
    (LLFPCond_aux_S2013_second_moment L Φ hS hact E hE hMom θ hM) hf hf2

/-- The pairing for EVERY measurable `T` with `T^2 rho` integrable (so for every transport satisfying the S2-012 conclusion),
under BK5 + BK6. -/
theorem LLFPS2020_of_fields_forall (hS : LLFPBirkhoffSobolev Φ)
    (hact : ∀ (v : PhysicalL2) (n : ℤ), ‖(Φ v : ℤ → ℂ) n‖ ^ 2 = actualGapActionAllE02_38 v n)
    (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hMom : ∀ s : ℝ, 0 ≤ s → Summable (fun m : ℤ => (1 + (2 * Real.pi * (m : ℝ) / L) ^ 2) ^ s * E m))
    (θ : ℤ → ℝ) (hM : 0 < ∑' m : ℤ, E m) {T : ℝ → ℝ} (hT : AEStronglyMeasurable T volume)
    (hT2 : Integrable (fun r : ℝ => T r ^ 2 *
      LLFPS2003Density L (LLFPS2001InverseBirkhoff L Φ E θ) (∑' m : ℤ, E m) r)) :
    LLFPS2020Pairing (LLFPS2003Density L (LLFPS2001InverseBirkhoff L Φ E θ) (∑' m : ℤ, E m)) T :=
  LLFPS2020_core_forall hE (LLFPS2001_hMom_zero hMom) hM
    (LLFPCond_aux_S2009_gap_mass L Φ hact E θ hE (LLFPS2001_hMom_zero hMom))
    (LLFPCond_aux_S2013_second_moment L Φ hS hact E hE hMom θ hM) hT hT2

/-- **`LLFP-S2-020`, CONDITIONAL on `LLFP-EXT-BIRKHOFF`** (whole contract; fields really used: BK5 `sobolev`, BK6 `action`). -/
theorem LLFPS2020_conditional (hB : LLFPExtBirkhoffContract Φ)
    (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hMom : ∀ s : ℝ, 0 ≤ s → Summable (fun m : ℤ => (1 + (2 * Real.pi * (m : ℝ) / L) ^ 2) ^ s * E m))
    (θ : ℤ → ℝ) (hM : 0 < ∑' m : ℤ, E m)
    {f : ℝ → ℝ} (hf : MonotoneOn f (Ioo (0 : ℝ) 1)) (hf2 : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    LLFPS2020Conclusion L (LLFPS2001InverseBirkhoff L Φ E θ) E f :=
  LLFPS2020_of_fields L Φ hB.sobolev hB.action E hE hMom θ hM hf hf2

/-- The same, with the node's admissibility hypothesis (`CoefficientBounds c`, weight-summable `E`) in place of the
polynomial moments. -/
theorem LLFPS2020_conditional_of_admissible (hB : LLFPExtBirkhoffContract Φ) {c : ℕ → ℝ}
    (b : NlsGge.CoefficientBounds c) (E : ℤ → ℝ) (hE0 : ∀ m, 0 ≤ E m)
    (hE : Summable (fun m : ℤ => NlsGge.Weights.weight c (2 * Real.pi * (m : ℝ) / L) * E m /
      (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ)))
    (θ : ℤ → ℝ) (hM : 0 < ∑' m : ℤ, E m)
    {f : ℝ → ℝ} (hf : MonotoneOn f (Ioo (0 : ℝ) 1)) (hf2 : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    LLFPS2020Conclusion L (LLFPS2001InverseBirkhoff L Φ E θ) E f :=
  LLFPS2020_conditional L Φ hB E hE0
    (fun s _ => LiebLiniger.FixedPeriod.Spectral.admissible_polynomial_moments b L Fact.out E hE0 hE s) θ hM hf hf2

end Headline

end LiebLiniger.FixedPeriod.Conditional
