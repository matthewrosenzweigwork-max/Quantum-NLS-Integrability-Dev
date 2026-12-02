/-
CONDITIONAL `LLFP-S2-013` (support-only, not rooted, no ledger credit; providers EXT-BIRKHOFF / NLS-UNIT stay OPEN):
"Put the transport-density products in L2".  Frozen source
`handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex` l.463-464 (`sp:prop:minimizer`) in the
setting of S2-003/S2-009/S2-012: for `u_E = Phi_L^{-1}(z)`, `|z_{-m}|^2 = E_m`, `M = sum E_m > 0`,
`rho(r) = (L/(pi M)) v_{u_E}(-r/2)` and the monotone transport `T` of S2-012 (`T(q(t)) = f(t)`, `int T^2 rho = int f^2 < oo`):
`T rho in L^2(R)`, `r rho in L^2(R)`, `int |T| rho < oo`, `int |r| rho < oo`.

Contract fields used (see `S2013.NOTES.md`): BK5 `sobolev` (smooth representative of `u_E`, only to make `r^2 rho` integrable)
and BK6 `action` (gap masses, so that `rho dr` is a probability measure and `T` exists).  The product bounds themselves
(`S2013Products`) and the core `LLFPS2013_core` are contract-free.  The boundedness of `rho` is contract-free (S2-002, `L^1` bound).
Aux names `LLFPCond_aux_S2013_*`, headlines `LLFPS2013_*`.
-/
import LiebLiniger.FixedPeriod.Conditional.S2013Products
import LiebLiniger.FixedPeriod.Conditional.S2012Conditional

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set ProbabilityTheory
open NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.Birkhoff
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open scoped ENNReal NNReal ContDiff

section Core

variable (L : ℝ) [Fact (0 < L)] (u : Lp ℂ 2 (volume : Measure (AddCircle L)))

/-- The properties of the S2-012 transport `T` (the body of `LLFPS2012Conclusion`, for a given `T`). -/
def LLFPS2013TransportSpec (E : ℤ → ℝ) (f : ℝ → ℝ) (T : ℝ → ℝ) : Prop :=
  Measurable T ∧
    LLFPS2009Rho L u (∑' k : ℤ, E k)
      {r : ℝ | 0 < LLFPS2012Dist L u (∑' k : ℤ, E k) r ∧ LLFPS2012Dist L u (∑' k : ℤ, E k) r < 1}ᶜ = 0 ∧
    MonotoneOn T {r : ℝ | 0 < LLFPS2012Dist L u (∑' k : ℤ, E k) r ∧ LLFPS2012Dist L u (∑' k : ℤ, E k) r < 1} ∧
    (∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), T (LLFPS2009Q L u (∑' k : ℤ, E k) t) = f t) ∧
    Integrable (fun r : ℝ => T r ^ 2 * LLFPS2003Density L u (∑' k : ℤ, E k) r) ∧
    ∫ r : ℝ, T r ^ 2 * LLFPS2003Density L u (∑' k : ℤ, E k) r = ∫ t in Ioo (0 : ℝ) 1, f t ^ 2

/-- `LLFPS2012Conclusion` is exactly the existence of a `T` with `LLFPS2013TransportSpec`. -/
theorem LLFPS2013_spec_iff (E : ℤ → ℝ) (f : ℝ → ℝ) :
    LLFPS2012Conclusion L u E f ↔ ∃ T, LLFPS2013TransportSpec L u E f T := Iff.rfl

/-- The products of the node, for a function `T` and the labels `E` (`M = sum E`, `rho = LLFPS2003Density L u M`):
`T rho in L^2(R)`, `r rho in L^2(R)`, `int |T| rho < oo`, `int |r| rho < oo`
(`MemLp` / `Integrable` for Lebesgue measure on `R`). -/
def LLFPS2013Products (E : ℤ → ℝ) (T : ℝ → ℝ) : Prop :=
  MemLp (fun r : ℝ => T r * LLFPS2003Density L u (∑' k : ℤ, E k) r) 2 volume ∧
  MemLp (fun r : ℝ => r * LLFPS2003Density L u (∑' k : ℤ, E k) r) 2 volume ∧
  Integrable (fun r : ℝ => |T r| * LLFPS2003Density L u (∑' k : ℤ, E k) r) ∧
  Integrable (fun r : ℝ => |r| * LLFPS2003Density L u (∑' k : ℤ, E k) r)

/-- The conclusion of the node: the transport of S2-012 exists and its density products are as claimed. -/
def LLFPS2013Conclusion (E : ℤ → ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ T : ℝ → ℝ, LLFPS2013TransportSpec L u E f T ∧ LLFPS2013Products L u E T

variable {L u}

/-- **Core products** (no contract): gap masses `sigma_u(G_m) = E_m`, `M = sum E > 0`, `r^2 rho` integrable and ANY
measurable `T` with `T^2 rho` integrable.  `rho` is bounded by the contract-free S2-002 `L^1` bound. -/
theorem LLFPS2013_products_core {E : ℤ → ℝ} (hE : ∀ m, 0 ≤ E m) (hs : Summable E) (hM : 0 < ∑' m : ℤ, E m)
    (hgap : ∀ m : ℤ, reflectedGapMeasure L u (reflectedGap L u m) = ENNReal.ofReal (E m))
    (hr2 : Integrable (fun r : ℝ => r ^ 2 * LLFPS2003Density L u (∑' k : ℤ, E k) r))
    {T : ℝ → ℝ} (hT : AEStronglyMeasurable T volume)
    (hT2 : Integrable (fun r : ℝ => T r ^ 2 * LLFPS2003Density L u (∑' k : ℤ, E k) r)) :
    LLFPS2013Products L u E T := by
  have hρ0 := LLFPCond_aux_S2003_density_nonneg (L := L) (u := u) hM
  have hρc := LLFPCond_aux_S2003_density_continuous (L := L) (u := u) (∑' m : ℤ, E m)
  have hmass1 := LLFPCond_aux_S2003_lintegral_density hM (LLFPCond_aux_S2009_total_mass L u hE hs hgap)
  obtain ⟨hint, -⟩ := LLFPCond_aux_S2003_lebesgue_package hρ0 hρc hmass1
    (LLFPS2003_density_le_L1 (L := L) (u := u) hM)
  exact LLFPS2013_products hρ0 (LLFPS2003_density_le_L1 (L := L) (u := u) hM) hρc.measurable hint hT hT2 hr2

/-- **Core** (no contract): the S2-012 transport exists and its products are in the stated spaces. -/
theorem LLFPS2013_core {E : ℤ → ℝ} (hE : ∀ m, 0 ≤ E m) (hs : Summable E) (hM : 0 < ∑' m : ℤ, E m)
    (hgap : ∀ m : ℤ, reflectedGapMeasure L u (reflectedGap L u m) = ENNReal.ofReal (E m))
    (hr2 : Integrable (fun r : ℝ => r ^ 2 * LLFPS2003Density L u (∑' k : ℤ, E k) r))
    {f : ℝ → ℝ} (hf : MonotoneOn f (Ioo (0 : ℝ) 1)) (hf2 : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    LLFPS2013Conclusion L u E f := by
  obtain ⟨T, hTm, h2, h3, h4, h5, h6⟩ := LLFPS2012_core (L := L) (u := u) hE hs hM hgap hf hf2
  exact ⟨T, ⟨hTm, h2, h3, h4, h5, h6⟩,
    LLFPS2013_products_core hE hs hM hgap hr2 hTm.aestronglyMeasurable h5⟩

end Core

section Headline

variable (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- BK5 (`sobolev`) + BK6 (`action`): `r^2 rho` is integrable for `u_E` (second moment of S2-003). -/
theorem LLFPCond_aux_S2013_second_moment (hS : LLFPBirkhoffSobolev Φ)
    (hact : ∀ (v : PhysicalL2) (n : ℤ), ‖(Φ v : ℤ → ℂ) n‖ ^ 2 = actualGapActionAllE02_38 v n)
    (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hMom : ∀ s : ℝ, 0 ≤ s → Summable (fun m : ℤ => (1 + (2 * Real.pi * (m : ℝ) / L) ^ 2) ^ s * E m))
    (θ : ℤ → ℝ) (hM : 0 < ∑' m : ℤ, E m) :
    Integrable (fun r : ℝ => r ^ 2 *
      LLFPS2003Density L (LLFPS2001InverseBirkhoff L Φ E θ) (∑' m : ℤ, E m) r) := by
  obtain ⟨-, -, -, -, -, -, ⟨U, hU, hper, hu⟩, hsup, -⟩ := LLFPS2003_of_fields L Φ hS hact E hE hMom θ hM
  exact (hsup U hU hper hu).2.2.1

/-- **`LLFP-S2-013`, CONDITIONAL on `LLFP-EXT-BIRKHOFF`, finer form** (exactly the fields BK5 `sobolev` and BK6 `action`).
`E >= 0` with all polynomial action moments finite, `M = sum_m E_m > 0`, arbitrary phases `theta`; `u_E = Phi_L^{-1}(z)`,
`|z_{-m}|^2 = E_m`; `rho = (L/(pi M)) v_{u_E}(-r/2)`; `f` nondecreasing on `(0,1)` and in `L^2(0,1)`.  Then the S2-012 transport
`T` exists (measurable, nondecreasing on `{0 < F_rho < 1}`, `T(q(t)) = f(t)` a.e., `int T^2 rho = int f^2`) and
`T rho in L^2(R)`, `r rho in L^2(R)`, `int |T| rho < oo`, `int |r| rho < oo` (`LLFPS2013Conclusion`). -/
theorem LLFPS2013_of_fields (hS : LLFPBirkhoffSobolev Φ)
    (hact : ∀ (v : PhysicalL2) (n : ℤ), ‖(Φ v : ℤ → ℂ) n‖ ^ 2 = actualGapActionAllE02_38 v n)
    (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hMom : ∀ s : ℝ, 0 ≤ s → Summable (fun m : ℤ => (1 + (2 * Real.pi * (m : ℝ) / L) ^ 2) ^ s * E m))
    (θ : ℤ → ℝ) (hM : 0 < ∑' m : ℤ, E m)
    {f : ℝ → ℝ} (hf : MonotoneOn f (Ioo (0 : ℝ) 1)) (hf2 : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    LLFPS2013Conclusion L (LLFPS2001InverseBirkhoff L Φ E θ) E f :=
  LLFPS2013_core hE (LLFPS2001_hMom_zero hMom) hM
    (LLFPCond_aux_S2009_gap_mass L Φ hact E θ hE (LLFPS2001_hMom_zero hMom))
    (LLFPCond_aux_S2013_second_moment L Φ hS hact E hE hMom θ hM) hf hf2

/-- The same products for EVERY measurable `T` with `T^2 rho` integrable (so for every transport satisfying the S2-012
conclusion), under BK5 + BK6. -/
theorem LLFPS2013_of_fields_forall (hS : LLFPBirkhoffSobolev Φ)
    (hact : ∀ (v : PhysicalL2) (n : ℤ), ‖(Φ v : ℤ → ℂ) n‖ ^ 2 = actualGapActionAllE02_38 v n)
    (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hMom : ∀ s : ℝ, 0 ≤ s → Summable (fun m : ℤ => (1 + (2 * Real.pi * (m : ℝ) / L) ^ 2) ^ s * E m))
    (θ : ℤ → ℝ) (hM : 0 < ∑' m : ℤ, E m) {T : ℝ → ℝ} (hT : AEStronglyMeasurable T volume)
    (hT2 : Integrable (fun r : ℝ => T r ^ 2 *
      LLFPS2003Density L (LLFPS2001InverseBirkhoff L Φ E θ) (∑' m : ℤ, E m) r)) :
    LLFPS2013Products L (LLFPS2001InverseBirkhoff L Φ E θ) E T :=
  LLFPS2013_products_core hE (LLFPS2001_hMom_zero hMom) hM
    (LLFPCond_aux_S2009_gap_mass L Φ hact E θ hE (LLFPS2001_hMom_zero hMom))
    (LLFPCond_aux_S2013_second_moment L Φ hS hact E hE hMom θ hM) hT hT2

/-- **`LLFP-S2-013`, CONDITIONAL on `LLFP-EXT-BIRKHOFF`** (whole contract; fields really used: BK5 `sobolev`, BK6 `action`). -/
theorem LLFPS2013_conditional (hB : LLFPExtBirkhoffContract Φ)
    (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hMom : ∀ s : ℝ, 0 ≤ s → Summable (fun m : ℤ => (1 + (2 * Real.pi * (m : ℝ) / L) ^ 2) ^ s * E m))
    (θ : ℤ → ℝ) (hM : 0 < ∑' m : ℤ, E m)
    {f : ℝ → ℝ} (hf : MonotoneOn f (Ioo (0 : ℝ) 1)) (hf2 : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    LLFPS2013Conclusion L (LLFPS2001InverseBirkhoff L Φ E θ) E f :=
  LLFPS2013_of_fields L Φ hB.sobolev hB.action E hE hMom θ hM hf hf2

/-- The same, with the node's admissibility hypothesis (`CoefficientBounds c`, weight-summable `E`) in place of the
polynomial moments. -/
theorem LLFPS2013_conditional_of_admissible (hB : LLFPExtBirkhoffContract Φ) {c : ℕ → ℝ}
    (b : NlsGge.CoefficientBounds c) (E : ℤ → ℝ) (hE0 : ∀ m, 0 ≤ E m)
    (hE : Summable (fun m : ℤ => NlsGge.Weights.weight c (2 * Real.pi * (m : ℝ) / L) * E m /
      (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ)))
    (θ : ℤ → ℝ) (hM : 0 < ∑' m : ℤ, E m)
    {f : ℝ → ℝ} (hf : MonotoneOn f (Ioo (0 : ℝ) 1)) (hf2 : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    LLFPS2013Conclusion L (LLFPS2001InverseBirkhoff L Φ E θ) E f :=
  LLFPS2013_conditional L Φ hB E hE0
    (fun s _ => LiebLiniger.FixedPeriod.Spectral.admissible_polynomial_moments b L Fact.out E hE0 hE s) θ hM hf hf2

end Headline

end LiebLiniger.FixedPeriod.Conditional
