/-
CONDITIONAL `LLFP-S2-022` (support-only, not rooted, no ledger credit; providers EXT-BIRKHOFF / NLS-UNIT stay OPEN):
"Identify the identity-transport quotient and the null diagonal".  Frozen source
`handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex` l.474-490 (`sp:prop:minimizer`, text after
`sp:eq:singularvariation` and the sentence "Denominators vanish only on a null set") and the atomic record `LLFP-S2-022`:
in the setting of S2-003/S2-009/S2-021 (`u_E = Phi_L^{-1}(z)`, `|z_{-m}|^2 = E_m`, `M = sum E_m > 0`,
`rho(r) = (L/(pi M)) v_{u_E}(-r/2)`, `q` the increasing quantile of the probability measure `rho dr`),

  the diagonal has zero `rho ⊗ rho` measure and, with `T(r) = r`, the quotient `(T(r)-T(s))/(r-s)` equals one `rho ⊗ rho`-a.e.;
  thus `2 ∫ r rho(r) H rho(r) dr = 1`; also `q(t) = q(s)` only on a null subset of `(0,1)^2`.

`H rho` is the accepted S2-014/015/016 `L^2` Hilbert transform `realHilbertTransformLp` (Fourier multiplier `-i pi sign xi`).
Generic layer (any atomless Borel probability measure, no spectral object, no contract): `LLFPS2022_diag_null`,
`LLFPS2022_quantile_pair_null`.  The spectral instance is the S2-021 identity half (`LLFPS2021_identity_core`) together with the
two generic statements for `rho dr = LLFPS2009Rho` and `q = LLFPS2009Q`.  Contract fields used by the concrete instance:
BK5 `sobolev`, BK6 `action` (only through S2-009/S2-013/S2-021); no new field.  Aux names `LLFPCond_aux_S2022_*`, headlines
`LLFPS2022_*`.
-/
import LiebLiniger.FixedPeriod.Conditional.S2021Conditional
import LiebLiniger.FixedPeriod.Conditional.S2009Conditional

namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal NNReal ContDiff
open NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.Birkhoff
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open LLFPTruncatedHilbertCandidate

section Generic

/-- **The diagonal is null** for the product of an atomless (`NullSingletonClass`) s-finite measure with itself
(Tonelli: `(mu ⊗ mu)(diag) = ∫ mu{r} dmu(r) = 0`). -/
theorem LLFPS2022_diag_null (μ : Measure ℝ) [SFinite μ] [NullSingletonClass μ] :
    (μ.prod μ) {rs : ℝ × ℝ | rs.1 = rs.2} = 0 := by
  have h := LLFPCond_aux_S2021_ae_ne μ
  rw [ae_iff] at h
  simpa using h

/-- **Identity quotient is one a.e.**: off the diagonal `(r-s)/(r-s) = 1`. -/
theorem LLFPS2022_identity_quotient_ae_one (μ : Measure ℝ) [SFinite μ] [NullSingletonClass μ] :
    ∀ᵐ rs ∂(μ.prod μ), (rs.1 - rs.2) / (rs.1 - rs.2) = 1 := by
  filter_upwards [LLFPCond_aux_S2021_ae_ne μ] with rs h
  exact div_self (sub_ne_zero.2 h)

/-- **`q(t) = q(s)` only on a null subset of `(0,1)^2`.**  For an atomless Borel probability measure `mu` with quantile `q`
(`q_* Leb|(0,1) = mu`), the preimage of the diagonal under `q × q` is `(Leb|(0,1))^{⊗2}`-null: the push-forward of
`Leb|(0,1) ⊗ Leb|(0,1)` under `q × q` is `mu ⊗ mu`, and the diagonal is `mu ⊗ mu`-null. -/
theorem LLFPS2022_quantile_pair_null (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1)))
      {ts : ℝ × ℝ | LLFPS2009Quantile μ ts.1 = LLFPS2009Quantile μ ts.2} = 0 := by
  have hq := LLFPS2009_quantile_measurable μ
  have hmap := LLFPS2009_quantile_map μ
  have hprod : Measure.map (Prod.map (LLFPS2009Quantile μ) (LLFPS2009Quantile μ))
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) = μ.prod μ := by
    rw [← Measure.map_prod_map _ _ hq hq, hmap]
  have hd : MeasurableSet {rs : ℝ × ℝ | rs.1 = rs.2} := measurableSet_eq_fun measurable_fst measurable_snd
  have h1 := Measure.map_apply
    (μ := (volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) (hq.prodMap hq) hd
  rw [hprod, LLFPS2022_diag_null μ] at h1
  exact h1.symm

end Generic

section Core

variable {L : ℝ} [Fact (0 < L)] {u : Lp ℂ 2 (volume : Measure (AddCircle L))}

instance LLFPCond_aux_S2022_rho_nullSingleton (L : ℝ) [Fact (0 < L)] (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (M : ℝ) :
    NullSingletonClass (LLFPS2009Rho L u M) := by
  unfold LLFPS2009Rho; infer_instance

/-- The conclusion of the node for the field `u` and the labels `E` (`M = sum_m E_m`, `rho dr = LLFPS2009Rho L u M`,
`rho = LLFPS2003Density L u M`, `q = LLFPS2009Q L u M`):
1. `rho dr` is a probability measure with `rho ∈ L^2` (so `H rho` is defined);
2. the diagonal `{r = s}` has zero `rho dr ⊗ rho dr` measure;
3. with `T(r) = r`, the quotient `(T(r)-T(s))/(r-s) = (r-s)/(r-s)` equals one `rho dr ⊗ rho dr`-almost everywhere;
4. for every proof `h₂` of `rho ∈ L^2`: `∫∫ quotient d(rho⊗rho) = 1` and `2 ∫ r rho(r) (H rho)(r) dr = 1`;
5. `q(t) = q(s)` only on a null subset of `(0,1)^2` (Lebesgue probability on each factor). -/
def LLFPS2022Conclusion (L : ℝ) [Fact (0 < L)] (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (E : ℤ → ℝ) : Prop :=
  IsProbabilityMeasure (LLFPS2009Rho L u (∑' k : ℤ, E k)) ∧
  MemLp (LLFPS2003Density L u (∑' k : ℤ, E k)) 2 volume ∧
  (LLFPS2009Rho L u (∑' k : ℤ, E k)).prod (LLFPS2009Rho L u (∑' k : ℤ, E k)) {rs : ℝ × ℝ | rs.1 = rs.2} = 0 ∧
  (∀ᵐ rs ∂((LLFPS2009Rho L u (∑' k : ℤ, E k)).prod (LLFPS2009Rho L u (∑' k : ℤ, E k))),
      ((fun r : ℝ => r) rs.1 - (fun r : ℝ => r) rs.2) / (rs.1 - rs.2) = 1) ∧
  (∀ h₂ : MemLp (LLFPS2003Density L u (∑' k : ℤ, E k)) 2 volume,
    ∫ rs : ℝ × ℝ, ((fun r : ℝ => r) rs.1 - (fun r : ℝ => r) rs.2) / (rs.1 - rs.2)
        ∂((LLFPS2009Rho L u (∑' k : ℤ, E k)).prod (LLFPS2009Rho L u (∑' k : ℤ, E k))) = 1 ∧
    2 * ∫ r : ℝ, r * LLFPS2003Density L u (∑' k : ℤ, E k) r *
        (realHilbertTransformLp (h₂.toLp (LLFPS2003Density L u (∑' k : ℤ, E k))) : ℝ → ℝ) r = 1) ∧
  ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1)))
    {ts : ℝ × ℝ | LLFPS2009Q L u (∑' k : ℤ, E k) ts.1 = LLFPS2009Q L u (∑' k : ℤ, E k) ts.2} = 0

/-- **Core** (no contract): gap masses `sigma_u(G_m) = E_m`, `M = sum E > 0`, `r^2 rho` integrable. -/
theorem LLFPS2022_core {E : ℤ → ℝ} (hE : ∀ m, 0 ≤ E m) (hs : Summable E) (hM : 0 < ∑' m : ℤ, E m)
    (hgap : ∀ m : ℤ, reflectedGapMeasure L u (reflectedGap L u m) = ENNReal.ofReal (E m))
    (hr2 : Integrable (fun r : ℝ => r ^ 2 * LLFPS2003Density L u (∑' k : ℤ, E k) r)) :
    LLFPS2022Conclusion L u E := by
  have hP := LLFPCond_aux_S2009_isProb L u hE hs hM hgap
  obtain ⟨-, hl⟩ := LLFPCond_aux_S2020_rho_memLp hE hs hM hgap
  refine ⟨hP, hl, LLFPS2022_diag_null _, LLFPS2022_identity_quotient_ae_one _, fun h₂ => ?_,
    LLFPS2022_quantile_pair_null (LLFPS2009Rho L u (∑' k : ℤ, E k))⟩
  exact LLFPS2021_identity_core hE hs hM hgap hr2 h₂

end Core

section Headline

variable (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- **`LLFP-S2-022`, CONDITIONAL on `LLFP-EXT-BIRKHOFF`, finer form** (exactly the fields BK5 `sobolev` and BK6 `action`).
`E >= 0` with all polynomial action moments finite, `M = sum_m E_m > 0`, arbitrary phases `theta`;
`u_E = Phi_L^{-1}(z)`, `|z_{-m}|^2 = E_m`; `rho = (L/(pi M)) v_{u_E}(-r/2)`; `q` the increasing quantile of `rho dr`.
Then (`LLFPS2022Conclusion`) `rho dr` is a probability measure, `rho ∈ L^2`, the diagonal is `rho ⊗ rho`-null, the identity
quotient is `1` `rho ⊗ rho`-a.e., `2 ∫ r rho H rho = 1`, and `q(t) = q(s)` only on a null subset of `(0,1)^2`. -/
theorem LLFPS2022_of_fields (hS : LLFPBirkhoffSobolev Φ)
    (hact : ∀ (v : PhysicalL2) (n : ℤ), ‖(Φ v : ℤ → ℂ) n‖ ^ 2 = actualGapActionAllE02_38 v n)
    (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hMom : ∀ s : ℝ, 0 ≤ s → Summable (fun m : ℤ => (1 + (2 * Real.pi * (m : ℝ) / L) ^ 2) ^ s * E m))
    (θ : ℤ → ℝ) (hM : 0 < ∑' m : ℤ, E m) :
    LLFPS2022Conclusion L (LLFPS2001InverseBirkhoff L Φ E θ) E :=
  LLFPS2022_core hE (LLFPS2001_hMom_zero hMom) hM
    (LLFPCond_aux_S2009_gap_mass L Φ hact E θ hE (LLFPS2001_hMom_zero hMom))
    (LLFPCond_aux_S2013_second_moment L Φ hS hact E hE hMom θ hM)

/-- **`LLFP-S2-022`, CONDITIONAL on `LLFP-EXT-BIRKHOFF`** (whole contract; fields really used: BK5 `sobolev`, BK6 `action`). -/
theorem LLFPS2022_conditional (hB : LLFPExtBirkhoffContract Φ)
    (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hMom : ∀ s : ℝ, 0 ≤ s → Summable (fun m : ℤ => (1 + (2 * Real.pi * (m : ℝ) / L) ^ 2) ^ s * E m))
    (θ : ℤ → ℝ) (hM : 0 < ∑' m : ℤ, E m) :
    LLFPS2022Conclusion L (LLFPS2001InverseBirkhoff L Φ E θ) E :=
  LLFPS2022_of_fields L Φ hB.sobolev hB.action E hE hMom θ hM

/-- The same, with the node's admissibility hypothesis (`CoefficientBounds c`, weight-summable `E`) in place of the
polynomial moments. -/
theorem LLFPS2022_conditional_of_admissible (hB : LLFPExtBirkhoffContract Φ) {c : ℕ → ℝ}
    (b : NlsGge.CoefficientBounds c) (E : ℤ → ℝ) (hE0 : ∀ m, 0 ≤ E m)
    (hE : Summable (fun m : ℤ => NlsGge.Weights.weight c (2 * Real.pi * (m : ℝ) / L) * E m /
      (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ)))
    (θ : ℤ → ℝ) (hM : 0 < ∑' m : ℤ, E m) :
    LLFPS2022Conclusion L (LLFPS2001InverseBirkhoff L Φ E θ) E :=
  LLFPS2022_conditional L Φ hB E hE0
    (fun s _ => LiebLiniger.FixedPeriod.Spectral.admissible_polynomial_moments b L Fact.out E hE0 hE s) θ hM

end Headline

end LiebLiniger.FixedPeriod.Conditional
