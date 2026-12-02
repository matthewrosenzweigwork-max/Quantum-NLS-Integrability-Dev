/-
CONDITIONAL `LLFP-S2-023` (support-only, not rooted, no ledger credit; providers EXT-BIRKHOFF / NLS-UNIT stay OPEN):
"Derive the exact ratio identity in quantile coordinates".  Frozen source
`handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex` l.474-486 (`sp:eq:ratioidentityproof`,
`sp:prop:minimizer`) and the atomic record `LLFP-S2-023`: in the setting of S2-009/S2-010/S2-012/S2-021/S2-022
(`u_E = Phi_L^{-1}(z)`, `|z_{-m}|^2 = E_m`, `M = sum E_m > 0`, `rho(r) = (L/(pi M)) v_{u_E}(-r/2)`, `q` the increasing quantile of
`rho dr`, `p = xi_m` on `J_m`), for nondecreasing `f ∈ L^2(0,1)`:

  `∬_{(0,1)^2} [ (f(t)-f(s))/(q(t)-q(s)) - 1 ] dt ds = (L/M) ∫_0^1 (f-q)(q-p) dt`, and the quotient is integrable.

Proof (source): `T ∘ q = f` (S2-012), product pushforward by `q x q` to the `rho ⊗ rho` integral of S2-021 (`LLFPS2023_pullback`),
subtract the identity-transport value `1` (S2-022), `= 2 ∫ (T-r) rho H rho`; substitute the `rho`-a.e. Hilbert identity pulled back
in S2-010 (`H rho (q t) = L (q t - p t) / (2 M)`) and use the single quantile pushforward (`LLFPS2023_hilbert_pullback`).
Finiteness of the right side is obtained together with the identity (`Integrable ((f-q)(q-p))`).

`H rho` is the accepted S2-014/015/016 `L^2` Hilbert transform `realHilbertTransformLp` (Fourier multiplier `-i pi sign xi`).
Contract fields used by the concrete instance: BK5 `sobolev`, BK6 `action` (through S2-009/S2-010/S2-013/S2-021); no new field.
The contract-free core `LLFPS2023_core` takes the explicit gap masses, the second moment and the S2-010 Hilbert identity.
Aux names `LLFPCond_aux_S2023_*`, headlines `LLFPS2023_*`.
-/
import LiebLiniger.FixedPeriod.Conditional.S2023Quantile
import LiebLiniger.FixedPeriod.Conditional.S2010Hilbert

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal NNReal ContDiff
open NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.Birkhoff
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open LLFPTruncatedHilbertCandidate

section Core

variable {L : ℝ} [Fact (0 < L)] {u : Lp ℂ 2 (volume : Measure (AddCircle L))}

/-- The statement of the node for the field `u`, the labels `E` (`M = sum_m E_m`, `q = LLFPS2009Q L u M` the increasing quantile
of `rho dr`, `p = LLFPS2010P L E` the step function `xi_m` on `J_m`) and the competitor `f`:
the quotient `(f(t)-f(s))/(q(t)-q(s)) - 1` is integrable on `(0,1)^2` (Lebesgue probability on each factor), its integral equals
`(L/M) ∫_0^1 (f-q)(q-p)`, and `(f-q)(q-p)` is integrable on `(0,1)`. -/
def LLFPS2023Statement (L : ℝ) [Fact (0 < L)] (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (E : ℤ → ℝ) (f : ℝ → ℝ) : Prop :=
  Integrable (fun ts : ℝ × ℝ => (f ts.1 - f ts.2) /
      (LLFPS2009Q L u (∑' k : ℤ, E k) ts.1 - LLFPS2009Q L u (∑' k : ℤ, E k) ts.2) - 1)
    ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) ∧
  Integrable (fun ts : ℝ × ℝ => (f ts.1 - f ts.2) /
      (LLFPS2009Q L u (∑' k : ℤ, E k) ts.1 - LLFPS2009Q L u (∑' k : ℤ, E k) ts.2))
    ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) ∧
  ∫ ts : ℝ × ℝ, ((f ts.1 - f ts.2) /
      (LLFPS2009Q L u (∑' k : ℤ, E k) ts.1 - LLFPS2009Q L u (∑' k : ℤ, E k) ts.2) - 1)
    ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) =
    L / (∑' k : ℤ, E k) * ∫ t in Ioo (0 : ℝ) 1,
      (f t - LLFPS2009Q L u (∑' k : ℤ, E k) t) * (LLFPS2009Q L u (∑' k : ℤ, E k) t - LLFPS2010P L E t) ∧
  Integrable (fun t : ℝ => (f t - LLFPS2009Q L u (∑' k : ℤ, E k) t) *
      (LLFPS2009Q L u (∑' k : ℤ, E k) t - LLFPS2010P L E t)) (volume.restrict (Ioo (0 : ℝ) 1))

/-- **Core** (no contract): gap masses `sigma_u(G_m) = E_m`, `M = sum E > 0`, `r^2 rho` integrable, `f` nondecreasing in `L^2(0,1)`,
and the S2-010 Hilbert identity `H rho (q t) = (L / (2 M)) (q t - p t)` for a.e. `t in (0,1)` (for the canonical `L^2`
Hilbert transform, any representative). -/
theorem LLFPS2023_core {E : ℤ → ℝ} (hE : ∀ m, 0 ≤ E m) (hs : Summable E) (hM : 0 < ∑' m : ℤ, E m)
    (hgap : ∀ m : ℤ, reflectedGapMeasure L u (reflectedGap L u m) = ENNReal.ofReal (E m))
    (hr2 : Integrable (fun r : ℝ => r ^ 2 * LLFPS2003Density L u (∑' k : ℤ, E k) r))
    {f : ℝ → ℝ} (hf : MonotoneOn f (Ioo (0 : ℝ) 1)) (hf2 : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (h₂ : MemLp (LLFPS2003Density L u (∑' k : ℤ, E k)) 2 volume)
    (hHq : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      (realHilbertTransformLp (h₂.toLp (LLFPS2003Density L u (∑' k : ℤ, E k))) : ℝ → ℝ)
          (LLFPS2009Q L u (∑' k : ℤ, E k) t) =
        (L / (2 * ∑' k : ℤ, E k)) * (LLFPS2009Q L u (∑' k : ℤ, E k) t - LLFPS2010P L E t)) :
    LLFPS2023Statement L u E f := by
  have hL : 0 < L := Fact.out
  set M : ℝ := ∑' k : ℤ, E k with hMdef
  set ρ : ℝ → ℝ := LLFPS2003Density L u M with hρdef
  set Hρ : ℝ → ℝ := (realHilbertTransformLp (h₂.toLp ρ) : ℝ → ℝ) with hHdef
  have hP : IsProbabilityMeasure (LLFPS2009Rho L u M) := LLFPCond_aux_S2009_isProb L u hE hs hM hgap
  have hρ0 : ∀ r, 0 ≤ ρ r := LLFPCond_aux_S2003_density_nonneg (L := L) (u := u) hM
  have hρc : Continuous ρ := LLFPCond_aux_S2003_density_continuous (L := L) (u := u) M
  obtain ⟨-, -, T, hspec, hstat⟩ := LLFPS2021_core hE hs hM hgap hr2 hf hf2
  obtain ⟨hTm, -, -, hTq, hT2, -⟩ := hspec
  obtain ⟨-, hQint, hQval⟩ := hstat h₂
  obtain ⟨hTρ2, hrρ2, -, -⟩ := LLFPS2013_products_core hE hs hM hgap hr2 hTm.aestronglyMeasurable hT2
  obtain ⟨-, hid2⟩ := LLFPS2021_identity_core hE hs hM hgap hr2 h₂
  have hHmem : MemLp Hρ 2 volume := Lp.memLp _
  have hTH : Integrable (fun r : ℝ => T r * ρ r * Hρ r) := hTρ2.integrable_mul hHmem
  have hrH : Integrable (fun r : ℝ => r * ρ r * Hρ r) := hrρ2.integrable_mul hHmem
  -- Step 1: pull the integral back to quantile coordinates
  obtain ⟨hQf, hQfval⟩ := LLFPS2023_pullback (LLFPS2009Rho L u M) hTm hTq hQint
  -- Step 2: the `rho`-side: `2 ∫ (T - r) rho H rho`
  have hdiff : Integrable (fun r : ℝ => ρ r * ((T r - r) * Hρ r)) := by
    refine (hTH.sub hrH).congr (Eventually.of_forall fun r => ?_)
    simp only [Pi.sub_apply]; ring
  have hgm : AEStronglyMeasurable (fun r : ℝ => (T r - r) * Hρ r) volume :=
    ((hTm.sub measurable_id).aestronglyMeasurable).mul hHmem.aestronglyMeasurable
  obtain ⟨hiffq, hvalq⟩ := LLFPS2023_hilbert_pullback hρ0 hρc (LLFPS2009Rho L u M) rfl hgm
  have hgq := hiffq.1 hdiff
  have hsub : ∫ r : ℝ, ρ r * ((T r - r) * Hρ r) = (∫ r : ℝ, T r * ρ r * Hρ r) - ∫ r : ℝ, r * ρ r * Hρ r := by
    rw [← integral_sub hTH hrH]
    congr 1; funext r; ring
  -- Step 3: the a.e. identities `T (q t) = f t`, `H rho (q t) = (L/(2M)) (q t - p t)`
  have hae : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      (T (LLFPS2009Q L u M t) - LLFPS2009Q L u M t) * Hρ (LLFPS2009Q L u M t) =
        (L / (2 * M)) * ((f t - LLFPS2009Q L u M t) * (LLFPS2009Q L u M t - LLFPS2010P L E t)) := by
    filter_upwards [hTq, hHq] with t h1 h2
    rw [h1, h2]; ring
  have hM0 : M ≠ 0 := hM.ne'
  have hfin : Integrable (fun t : ℝ => (f t - LLFPS2009Q L u M t) * (LLFPS2009Q L u M t - LLFPS2010P L E t))
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have h := hgq.const_mul (2 * M / L)
    refine h.congr ?_
    filter_upwards [hae] with t ht
    change 2 * M / L * ((T (LLFPS2009Q L u M t) - LLFPS2009Q L u M t) * Hρ (LLFPS2009Q L u M t)) = _
    rw [ht]; field_simp
  have hI : ∫ t in Ioo (0 : ℝ) 1, (f t - LLFPS2009Q L u M t) * (LLFPS2009Q L u M t - LLFPS2010P L E t) =
      2 * M / L * ∫ t in Ioo (0 : ℝ) 1, (T (LLFPS2009Q L u M t) - LLFPS2009Q L u M t) * Hρ (LLFPS2009Q L u M t) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hae] with t ht
    rw [ht]; field_simp
  refine ⟨?_, hQf, ?_, hfin⟩
  · exact hQf.sub (integrable_const 1)
  · have hone : ∫ ts : ℝ × ℝ, (1 : ℝ)
        ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) = 1 := by simp
    have key : ∫ ts : ℝ × ℝ, ((f ts.1 - f ts.2) / (LLFPS2009Quantile (LLFPS2009Rho L u M) ts.1 -
          LLFPS2009Quantile (LLFPS2009Rho L u M) ts.2) - 1)
        ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) =
        (∫ rs : ℝ × ℝ, (T rs.1 - T rs.2) / (rs.1 - rs.2)
          ∂((LLFPS2009Rho L u M).prod (LLFPS2009Rho L u M))) - 1 := by
      rw [integral_sub hQf (integrable_const 1), hone, hQfval]
    refine key.trans ?_
    rw [hQval, hI]
    have hv : ∫ r : ℝ, ρ r * ((T r - r) * Hρ r) =
        ∫ t in Ioo (0 : ℝ) 1, (T (LLFPS2009Q L u M t) - LLFPS2009Q L u M t) * Hρ (LLFPS2009Q L u M t) := hvalq
    rw [hsub] at hv
    have hid2' : 2 * ∫ r : ℝ, r * ρ r * Hρ r = 1 := hid2
    rw [← hv]
    have hc : L / M * (2 * M / L * ((∫ r : ℝ, T r * ρ r * Hρ r) - ∫ r : ℝ, r * ρ r * Hρ r)) =
        2 * ((∫ r : ℝ, T r * ρ r * Hρ r) - ∫ r : ℝ, r * ρ r * Hρ r) := by
      field_simp
    rw [hc]
    linarith

/-- **Denominators vanish only on a null set** (source l.481-482, hazard of the node): `q(t) = q(s)` only on a
`Leb|(0,1) ⊗ Leb|(0,1)`-null subset of `(0,1)^2`, since `rho dr` has no atoms (S2-022 `LLFPS2022_quantile_pair_null`).
Together with `LLFPS2023_core` the Lean convention `x / 0 = 0` is therefore immaterial. -/
theorem LLFPS2023_denominator_null {E : ℤ → ℝ} (hE : ∀ m, 0 ≤ E m) (hs : Summable E) (hM : 0 < ∑' m : ℤ, E m)
    (hgap : ∀ m : ℤ, reflectedGapMeasure L u (reflectedGap L u m) = ENNReal.ofReal (E m)) :
    ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1)))
      {ts : ℝ × ℝ | LLFPS2009Q L u (∑' k : ℤ, E k) ts.1 = LLFPS2009Q L u (∑' k : ℤ, E k) ts.2} = 0 := by
  have hP := LLFPCond_aux_S2009_isProb L u hE hs hM hgap
  exact LLFPS2022_quantile_pair_null (LLFPS2009Rho L u (∑' k : ℤ, E k))

end Core

section Headline

variable (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- **`LLFP-S2-023`, CONDITIONAL on `LLFP-EXT-BIRKHOFF`, finer form** (exactly the fields BK5 `sobolev` and BK6 `action`).
`E >= 0` with all polynomial action moments finite, `M = sum_m E_m > 0`, arbitrary phases `theta`;
`u_E = Phi_L^{-1}(z)`, `|z_{-m}|^2 = E_m`; `rho = (L/(pi M)) v_{u_E}(-r/2)`; `q` the increasing quantile of `rho dr`; `p = xi_m` on `J_m`;
`f` nondecreasing on `(0,1)` and in `L^2(0,1)`.  Then (`LLFPS2023Statement`) the quotient `(f(t)-f(s))/(q(t)-q(s))` is integrable on
`(0,1)^2`, and
`∬ [(f(t)-f(s))/(q(t)-q(s)) - 1] dt ds = (L/M) ∫_0^1 (f-q)(q-p) dt`, the right side being finite. -/
theorem LLFPS2023_of_fields (hS : LLFPBirkhoffSobolev Φ)
    (hact : ∀ (v : PhysicalL2) (n : ℤ), ‖(Φ v : ℤ → ℂ) n‖ ^ 2 = actualGapActionAllE02_38 v n)
    (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hMom : ∀ s : ℝ, 0 ≤ s → Summable (fun m : ℤ => (1 + (2 * Real.pi * (m : ℝ) / L) ^ 2) ^ s * E m))
    (θ : ℤ → ℝ) (hM : 0 < ∑' m : ℤ, E m)
    {f : ℝ → ℝ} (hf : MonotoneOn f (Ioo (0 : ℝ) 1)) (hf2 : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    LLFPS2023Statement L (LLFPS2001InverseBirkhoff L Φ E θ) E f := by
  obtain ⟨h₂, hHq⟩ := LLFPS2010_hilbertLp_of_fields L Φ hS hact E hE hMom θ hM
  exact LLFPS2023_core hE (LLFPS2001_hMom_zero hMom) hM
    (LLFPCond_aux_S2009_gap_mass L Φ hact E θ hE (LLFPS2001_hMom_zero hMom))
    (LLFPCond_aux_S2013_second_moment L Φ hS hact E hE hMom θ hM) hf hf2 h₂ hHq

/-- **`LLFP-S2-023`, CONDITIONAL on `LLFP-EXT-BIRKHOFF`** (whole contract; fields really used: BK5 `sobolev`, BK6 `action`). -/
theorem LLFPS2023_conditional (hB : LLFPExtBirkhoffContract Φ)
    (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hMom : ∀ s : ℝ, 0 ≤ s → Summable (fun m : ℤ => (1 + (2 * Real.pi * (m : ℝ) / L) ^ 2) ^ s * E m))
    (θ : ℤ → ℝ) (hM : 0 < ∑' m : ℤ, E m)
    {f : ℝ → ℝ} (hf : MonotoneOn f (Ioo (0 : ℝ) 1)) (hf2 : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    LLFPS2023Statement L (LLFPS2001InverseBirkhoff L Φ E θ) E f :=
  LLFPS2023_of_fields L Φ hB.sobolev hB.action E hE hMom θ hM hf hf2

/-- The same, with the node's admissibility hypothesis (`CoefficientBounds c`, weight-summable `E`) in place of the
polynomial moments. -/
theorem LLFPS2023_conditional_of_admissible (hB : LLFPExtBirkhoffContract Φ) {c : ℕ → ℝ}
    (b : NlsGge.CoefficientBounds c) (E : ℤ → ℝ) (hE0 : ∀ m, 0 ≤ E m)
    (hE : Summable (fun m : ℤ => NlsGge.Weights.weight c (2 * Real.pi * (m : ℝ) / L) * E m /
      (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ)))
    (θ : ℤ → ℝ) (hM : 0 < ∑' m : ℤ, E m)
    {f : ℝ → ℝ} (hf : MonotoneOn f (Ioo (0 : ℝ) 1)) (hf2 : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    LLFPS2023Statement L (LLFPS2001InverseBirkhoff L Φ E θ) E f :=
  LLFPS2023_conditional L Φ hB E hE0
    (fun s _ => LiebLiniger.FixedPeriod.Spectral.admissible_polynomial_moments b L Fact.out E hE0 hE s) θ hM hf hf2

/-- The null-denominator statement for `u_E`, CONDITIONAL on `LLFP-EXT-BIRKHOFF` (only the field BK6 `action`, through the gap masses). -/
theorem LLFPS2023_denominator_null_conditional (hB : LLFPExtBirkhoffContract Φ)
    (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hMom : ∀ s : ℝ, 0 ≤ s → Summable (fun m : ℤ => (1 + (2 * Real.pi * (m : ℝ) / L) ^ 2) ^ s * E m))
    (θ : ℤ → ℝ) (hM : 0 < ∑' m : ℤ, E m) :
    ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1)))
      {ts : ℝ × ℝ | LLFPS2009Q L (LLFPS2001InverseBirkhoff L Φ E θ) (∑' k : ℤ, E k) ts.1 =
        LLFPS2009Q L (LLFPS2001InverseBirkhoff L Φ E θ) (∑' k : ℤ, E k) ts.2} = 0 :=
  LLFPS2023_denominator_null hE (LLFPS2001_hMom_zero hMom) hM
    (LLFPCond_aux_S2009_gap_mass L Φ hB.action E θ hE (LLFPS2001_hMom_zero hMom))

end Headline

end LiebLiniger.FixedPeriod.Conditional
