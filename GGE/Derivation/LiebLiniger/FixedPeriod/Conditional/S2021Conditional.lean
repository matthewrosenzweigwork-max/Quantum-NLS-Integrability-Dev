/-
CONDITIONAL `LLFP-S2-021` (support-only, not rooted, no ledger credit; providers EXT-BIRKHOFF / NLS-UNIT stay OPEN):
"Remove the singular truncation by nonnegative monotone convergence".  Frozen source
`handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex` l.470-480 (`sp:eq:singularvariation`, `sp:prop:minimizer`)
and the atomic record `LLFP-S2-021`: in the setting of S2-003/S2-009/S2-012/S2-013 (`u_E = Phi_L^{-1}(z)`, `|z_{-m}|^2 = E_m`,
`M = sum E_m > 0`, `rho(r) = (L/(pi M)) v_{u_E}(-r/2)`, `T` the nondecreasing S2-012 transport),

  the quotient `(T(r)-T(s))/(r-s)` is nonnegative `rho ⊗ rho`-a.e., integrable against `rho ⊗ rho`, and its full integral equals
  `2 ∫ T rho H rho`.

`rho ⊗ rho` is the product of the probability measure `rho dr` (`LLFPS2009Rho`) with itself; `H rho` is the accepted S2-014/015/016
`L^2` Hilbert transform `realHilbertTransformLp` (Fourier multiplier `-i pi sign xi`).  Proof: nonnegative monotone convergence of
the S2-019 truncated integrals (`S2021Monotone`) whose limit is identified by S2-020; no dominated convergence.
Contract fields used by the concrete instance: BK5 `sobolev`, BK6 `action` (only through S2-013).  Aux names `LLFPCond_aux_S2021_*`,
headlines `LLFPS2021_*`.
-/
import LiebLiniger.FixedPeriod.Conditional.S2021Monotone
import LiebLiniger.FixedPeriod.Conditional.S2020Conditional

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal NNReal ContDiff
open NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.Birkhoff
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open LLFPTruncatedHilbertCandidate

section Generic

/-- The measure `rho dr`. -/
def LLFPS2021RhoMeasure (ρ : ℝ → ℝ) : Measure ℝ := volume.withDensity fun r => ENNReal.ofReal (ρ r)

instance LLFPCond_aux_S2021_nullSingleton (ρ : ℝ → ℝ) : NullSingletonClass (LLFPS2021RhoMeasure ρ) := by
  unfold LLFPS2021RhoMeasure; infer_instance

/-- The difference quotient `(T(r)-T(s))/(r-s)` (`x / 0 = 0` in Lean; the diagonal is `rho ⊗ rho`-null). -/
def LLFPS2021Quotient (T : ℝ → ℝ) (rs : ℝ × ℝ) : ℝ := (T rs.1 - T rs.2) / (rs.1 - rs.2)

theorem LLFPCond_aux_S2021_weight_meas {ρ : ℝ → ℝ} (hρm : Measurable ρ) :
    Measurable fun z : ℝ × ℝ => ENNReal.ofReal (ρ z.1) * ENNReal.ofReal (ρ z.2) :=
  (ENNReal.measurable_ofReal.comp (hρm.comp measurable_fst)).mul
    (ENNReal.measurable_ofReal.comp (hρm.comp measurable_snd))

theorem LLFPCond_aux_S2021_prod_eq {ρ : ℝ → ℝ} (hρm : Measurable ρ) :
    (LLFPS2021RhoMeasure ρ).prod (LLFPS2021RhoMeasure ρ) =
      ((volume : Measure ℝ).prod volume).withDensity
        (fun z : ℝ × ℝ => ENNReal.ofReal (ρ z.1) * ENNReal.ofReal (ρ z.2)) := by
  unfold LLFPS2021RhoMeasure
  exact prod_withDensity (ENNReal.measurable_ofReal.comp hρm) (ENNReal.measurable_ofReal.comp hρm)

/-- **Generic S2-021** (contract-free), measure form, exactly the displayed statement: against `rho ⊗ rho`
the quotient `(T(r)-T(s))/(r-s)` is a.e. nonnegative, integrable, and its integral is `2 ∫ T rho H rho`. -/
theorem LLFPS2021_full_nonnegative_ratio_integral {ρ T : ℝ → ℝ} {S : Set ℝ} (hρ0 : ∀ r, 0 ≤ ρ r) (hρm : Measurable ρ)
    (hρ1 : Integrable ρ) (hρ2 : MemLp ρ 2 volume) (hT : AEStronglyMeasurable T volume)
    (hTρ : Integrable (fun r => |T r| * ρ r)) (hTρ2 : MemLp (fun r => T r * ρ r) 2 volume)
    (hmono : MonotoneOn T S) (hS : ∀ᵐ r ∂(LLFPS2021RhoMeasure ρ), r ∈ S) :
    (∀ᵐ rs ∂((LLFPS2021RhoMeasure ρ).prod (LLFPS2021RhoMeasure ρ)), 0 ≤ LLFPS2021Quotient T rs) ∧
    Integrable (LLFPS2021Quotient T) ((LLFPS2021RhoMeasure ρ).prod (LLFPS2021RhoMeasure ρ)) ∧
    ∫ rs, LLFPS2021Quotient T rs ∂((LLFPS2021RhoMeasure ρ).prod (LLFPS2021RhoMeasure ρ)) =
      2 * ∫ r, T r * ρ r * (realHilbertTransformLp (hρ2.toLp ρ) : ℝ → ℝ) r := by
  obtain ⟨hnn, hint, hval⟩ := LLFPS2021_full_ratio_lebesgue hρ0 hρm hρ1 hρ2 hT hTρ hTρ2 hmono
    (LLFPCond_aux_S2021_ae_support hρm hS)
  have hw := LLFPCond_aux_S2021_weight_meas hρm
  have hflt : ∀ z : ℝ × ℝ, ENNReal.ofReal (ρ z.1) * ENNReal.ofReal (ρ z.2) < (⊤ : ℝ≥0∞) := fun z =>
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have htoReal : ∀ z : ℝ × ℝ, (ENNReal.ofReal (ρ z.1) * ENNReal.ofReal (ρ z.2)).toReal = ρ z.1 * ρ z.2 := fun z => by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hρ0 _), ENNReal.toReal_ofReal (hρ0 _)]
  have hconv : ∀ z : ℝ × ℝ, (ENNReal.ofReal (ρ z.1) * ENNReal.ofReal (ρ z.2)).toReal • LLFPS2021Quotient T z =
      LLFPS2021Integrand ρ T z := fun z => by
    rw [htoReal, smul_eq_mul]; unfold LLFPS2021Integrand LLFPS2021Quotient; ring
  rw [LLFPCond_aux_S2021_prod_eq hρm]
  refine ⟨?_, ?_, ?_⟩
  · rw [ae_withDensity_iff hw]
    filter_upwards [hnn] with z hz hne
    have h1 : 0 < ρ z.1 := by
      rcases (hρ0 z.1).eq_or_lt with h | h
      · exact absurd (by simp [← h]) hne
      · exact h
    have h2 : 0 < ρ z.2 := by
      rcases (hρ0 z.2).eq_or_lt with h | h
      · exact absurd (by simp [← h]) hne
      · exact h
    unfold LLFPS2021Integrand at hz
    exact nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left hz h2) h1
  · rw [integrable_withDensity_iff_integrable_smul' hw (Eventually.of_forall hflt)]
    simpa only [hconv] using hint
  · rw [integral_withDensity_eq_integral_toReal_smul hw (Eventually.of_forall hflt)]
    simp only [hconv]
    exact hval

/-- The diagonal is null for the product of an atomless measure with itself. -/
theorem LLFPCond_aux_S2021_ae_ne (μ : Measure ℝ) [SFinite μ] [NullSingletonClass μ] :
    ∀ᵐ rs ∂(μ.prod μ), rs.1 ≠ rs.2 := by
  refine (Measure.ae_prod_iff_ae_ae (p := fun rs : ℝ × ℝ => rs.1 ≠ rs.2)
    ((measurableSet_eq_fun measurable_fst measurable_snd).compl)).2 (Eventually.of_forall fun x => ?_)
  rw [ae_iff]
  have : {y : ℝ | ¬ (x, y).1 ≠ (x, y).2} = {x} := by
    ext y; simp [eq_comm]
  rw [this]
  exact measure_singleton x

/-- With `T(r) = r` the same integral is one (source l.479-480: `rho` has mass one and no atoms): the quotient is `1`
off the diagonal, so `2 ∫ r rho H rho = 1`. -/
theorem LLFPS2021_identity_ratio {ρ : ℝ → ℝ} (hρ0 : ∀ r, 0 ≤ ρ r) (hρm : Measurable ρ)
    (hρ1 : Integrable ρ) (hρ2 : MemLp ρ 2 volume) (hmass : ∫⁻ r, ENNReal.ofReal (ρ r) = 1)
    (hrρ : Integrable (fun r => |r| * ρ r)) (hrρ2 : MemLp (fun r => r * ρ r) 2 volume) :
    ∫ rs, LLFPS2021Quotient (fun r : ℝ => r) rs ∂((LLFPS2021RhoMeasure ρ).prod (LLFPS2021RhoMeasure ρ)) = 1 ∧
    2 * ∫ r, r * ρ r * (realHilbertTransformLp (hρ2.toLp ρ) : ℝ → ℝ) r = 1 := by
  have hP : IsProbabilityMeasure (LLFPS2021RhoMeasure ρ) := by
    refine ⟨?_⟩
    unfold LLFPS2021RhoMeasure
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hmass
  obtain ⟨-, -, h3⟩ := LLFPS2021_full_nonnegative_ratio_integral hρ0 hρm hρ1 hρ2
    (T := fun r : ℝ => r) (S := Set.univ) measurable_id.aestronglyMeasurable hrρ hrρ2
    (fun a _ b _ hab => hab) (Eventually.of_forall fun _ => mem_univ _)
  have hone : ∫ rs, LLFPS2021Quotient (fun r : ℝ => r) rs
      ∂((LLFPS2021RhoMeasure ρ).prod (LLFPS2021RhoMeasure ρ)) = 1 := by
    have hne := LLFPCond_aux_S2021_ae_ne (LLFPS2021RhoMeasure ρ)
    have : ∀ᵐ rs ∂((LLFPS2021RhoMeasure ρ).prod (LLFPS2021RhoMeasure ρ)),
        LLFPS2021Quotient (fun r : ℝ => r) rs = 1 := by
      filter_upwards [hne] with rs h
      unfold LLFPS2021Quotient
      exact div_self (sub_ne_zero.2 h)
    rw [integral_congr_ae this]
    simp
  exact ⟨hone, by rw [← h3, hone]⟩

end Generic

section Core

variable {L : ℝ} [Fact (0 < L)] {u : Lp ℂ 2 (volume : Measure (AddCircle L))}

/-- The statement of the node for a function `T` and labels `E` (`M = sum E`, `rho = LLFPS2003Density L u M`,
`rho dr = LLFPS2009Rho L u M`): for every proof `h₂` of `rho ∈ L^2` (so that `H rho` is defined) the quotient
`(T(r)-T(s))/(r-s)` is `rho ⊗ rho`-a.e. nonnegative, `rho ⊗ rho`-integrable, and its integral is `2 ∫ T rho H rho`. -/
def LLFPS2021Statement (L : ℝ) [Fact (0 < L)] (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (E : ℤ → ℝ) (T : ℝ → ℝ) : Prop :=
  ∀ h₂ : MemLp (LLFPS2003Density L u (∑' k : ℤ, E k)) 2 volume,
    (∀ᵐ rs ∂((LLFPS2009Rho L u (∑' k : ℤ, E k)).prod (LLFPS2009Rho L u (∑' k : ℤ, E k))),
        0 ≤ (T rs.1 - T rs.2) / (rs.1 - rs.2)) ∧
    Integrable (fun rs : ℝ × ℝ => (T rs.1 - T rs.2) / (rs.1 - rs.2))
        ((LLFPS2009Rho L u (∑' k : ℤ, E k)).prod (LLFPS2009Rho L u (∑' k : ℤ, E k))) ∧
    ∫ rs : ℝ × ℝ, (T rs.1 - T rs.2) / (rs.1 - rs.2)
        ∂((LLFPS2009Rho L u (∑' k : ℤ, E k)).prod (LLFPS2009Rho L u (∑' k : ℤ, E k))) =
      2 * ∫ r : ℝ, T r * LLFPS2003Density L u (∑' k : ℤ, E k) r *
        (realHilbertTransformLp (h₂.toLp (LLFPS2003Density L u (∑' k : ℤ, E k))) : ℝ → ℝ) r

/-- The conclusion of the node: `rho ∈ L^1 ∩ L^2` (so `H rho` exists) and the S2-012 transport `T` (with its S2-012 properties)
satisfies the statement. -/
def LLFPS2021Conclusion (L : ℝ) [Fact (0 < L)] (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (E : ℤ → ℝ) (f : ℝ → ℝ) : Prop :=
  Integrable (LLFPS2003Density L u (∑' k : ℤ, E k)) ∧ MemLp (LLFPS2003Density L u (∑' k : ℤ, E k)) 2 volume ∧
  ∃ T : ℝ → ℝ, LLFPS2013TransportSpec L u E f T ∧ LLFPS2021Statement L u E T

/-- **Core, every transport** (no contract): gap masses `sigma_u(G_m) = E_m`, `M = sum E > 0`, `r^2 rho` integrable, and ANY `T`
satisfying the S2-012/S2-013 transport specification. -/
theorem LLFPS2021_statement_of_spec {E : ℤ → ℝ} (hE : ∀ m, 0 ≤ E m) (hs : Summable E) (hM : 0 < ∑' m : ℤ, E m)
    (hgap : ∀ m : ℤ, reflectedGapMeasure L u (reflectedGap L u m) = ENNReal.ofReal (E m))
    (hr2 : Integrable (fun r : ℝ => r ^ 2 * LLFPS2003Density L u (∑' k : ℤ, E k) r))
    {f : ℝ → ℝ} {T : ℝ → ℝ} (hspec : LLFPS2013TransportSpec L u E f T) :
    LLFPS2021Statement L u E T := by
  intro h₂
  obtain ⟨hTm, hsupp, hmono, -, hT2, -⟩ := hspec
  have hρ0 := LLFPCond_aux_S2003_density_nonneg (L := L) (u := u) hM
  have hρc := LLFPCond_aux_S2003_density_continuous (L := L) (u := u) (∑' m : ℤ, E m)
  obtain ⟨hint, hl⟩ := LLFPCond_aux_S2020_rho_memLp hE hs hM hgap
  obtain ⟨hTρ2, -, hTρ, -⟩ := LLFPS2013_products_core hE hs hM hgap hr2 hTm.aestronglyMeasurable hT2
  have hS : ∀ᵐ r ∂(LLFPS2009Rho L u (∑' k : ℤ, E k)),
      r ∈ {r : ℝ | 0 < LLFPS2012Dist L u (∑' k : ℤ, E k) r ∧ LLFPS2012Dist L u (∑' k : ℤ, E k) r < 1} :=
    mem_ae_iff.2 hsupp
  exact LLFPS2021_full_nonnegative_ratio_integral hρ0 hρc.measurable hint hl hTm.aestronglyMeasurable hTρ hTρ2 hmono hS

/-- **Core** (no contract): the S2-012 transport `T` exists and satisfies the node statement. -/
theorem LLFPS2021_core {E : ℤ → ℝ} (hE : ∀ m, 0 ≤ E m) (hs : Summable E) (hM : 0 < ∑' m : ℤ, E m)
    (hgap : ∀ m : ℤ, reflectedGapMeasure L u (reflectedGap L u m) = ENNReal.ofReal (E m))
    (hr2 : Integrable (fun r : ℝ => r ^ 2 * LLFPS2003Density L u (∑' k : ℤ, E k) r))
    {f : ℝ → ℝ} (hf : MonotoneOn f (Ioo (0 : ℝ) 1)) (hf2 : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    LLFPS2021Conclusion L u E f := by
  obtain ⟨T, hspec, -⟩ := LLFPS2013_core hE hs hM hgap hr2 hf hf2
  obtain ⟨hint, hl⟩ := LLFPCond_aux_S2020_rho_memLp hE hs hM hgap
  exact ⟨hint, hl, T, hspec, LLFPS2021_statement_of_spec hE hs hM hgap hr2 hspec⟩

/-- **Core, `T(r) = r`** (no contract; source l.479-480): the same full integral is one, and `2 ∫ r rho H rho = 1`. -/
theorem LLFPS2021_identity_core {E : ℤ → ℝ} (hE : ∀ m, 0 ≤ E m) (hs : Summable E) (hM : 0 < ∑' m : ℤ, E m)
    (hgap : ∀ m : ℤ, reflectedGapMeasure L u (reflectedGap L u m) = ENNReal.ofReal (E m))
    (hr2 : Integrable (fun r : ℝ => r ^ 2 * LLFPS2003Density L u (∑' k : ℤ, E k) r))
    (h₂ : MemLp (LLFPS2003Density L u (∑' k : ℤ, E k)) 2 volume) :
    ∫ rs : ℝ × ℝ, LLFPS2021Quotient (fun r : ℝ => r)
        rs ∂((LLFPS2009Rho L u (∑' k : ℤ, E k)).prod (LLFPS2009Rho L u (∑' k : ℤ, E k))) = 1 ∧
    2 * ∫ r : ℝ, r * LLFPS2003Density L u (∑' k : ℤ, E k) r *
        (realHilbertTransformLp (h₂.toLp (LLFPS2003Density L u (∑' k : ℤ, E k))) : ℝ → ℝ) r = 1 := by
  have hρ0 := LLFPCond_aux_S2003_density_nonneg (L := L) (u := u) hM
  have hρc := LLFPCond_aux_S2003_density_continuous (L := L) (u := u) (∑' m : ℤ, E m)
  obtain ⟨hint, hl⟩ := LLFPCond_aux_S2020_rho_memLp hE hs hM hgap
  obtain ⟨-, hrρ2, -, hrρ⟩ := LLFPS2013_products_core hE hs hM hgap hr2
    (T := fun r : ℝ => r) measurable_id.aestronglyMeasurable (by simpa using hr2)
  have hmass : ∫⁻ r, ENNReal.ofReal (LLFPS2003Density L u (∑' k : ℤ, E k) r) = 1 := by
    have := (LLFPCond_aux_S2009_isProb L u hE hs hM hgap).measure_univ
    rw [LLFPS2009Rho, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
    exact this
  exact LLFPS2021_identity_ratio hρ0 hρc.measurable hint h₂ hmass hrρ hrρ2

end Core

section Headline

variable (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- **`LLFP-S2-021`, CONDITIONAL on `LLFP-EXT-BIRKHOFF`, finer form** (exactly the fields BK5 `sobolev` and BK6 `action`, both only
through S2-013).  `E >= 0` with all polynomial action moments finite, `M = sum_m E_m > 0`, arbitrary phases `theta`;
`u_E = Phi_L^{-1}(z)`, `|z_{-m}|^2 = E_m`; `rho = (L/(pi M)) v_{u_E}(-r/2)`; `f` nondecreasing on `(0,1)` and in `L^2(0,1)`.
Then `rho ∈ L^1 ∩ L^2` and for the S2-012 transport `T`: against `rho ⊗ rho` the quotient `(T(r)-T(s))/(r-s)` is a.e. nonnegative,
integrable, and its integral is `2 ∫ T rho H rho`. -/
theorem LLFPS2021_of_fields (hS : LLFPBirkhoffSobolev Φ)
    (hact : ∀ (v : PhysicalL2) (n : ℤ), ‖(Φ v : ℤ → ℂ) n‖ ^ 2 = actualGapActionAllE02_38 v n)
    (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hMom : ∀ s : ℝ, 0 ≤ s → Summable (fun m : ℤ => (1 + (2 * Real.pi * (m : ℝ) / L) ^ 2) ^ s * E m))
    (θ : ℤ → ℝ) (hM : 0 < ∑' m : ℤ, E m)
    {f : ℝ → ℝ} (hf : MonotoneOn f (Ioo (0 : ℝ) 1)) (hf2 : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    LLFPS2021Conclusion L (LLFPS2001InverseBirkhoff L Φ E θ) E f :=
  LLFPS2021_core hE (LLFPS2001_hMom_zero hMom) hM
    (LLFPCond_aux_S2009_gap_mass L Φ hact E θ hE (LLFPS2001_hMom_zero hMom))
    (LLFPCond_aux_S2013_second_moment L Φ hS hact E hE hMom θ hM) hf hf2

/-- **`LLFP-S2-021`, CONDITIONAL on `LLFP-EXT-BIRKHOFF`** (whole contract; fields really used: BK5 `sobolev`, BK6 `action`). -/
theorem LLFPS2021_conditional (hB : LLFPExtBirkhoffContract Φ)
    (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hMom : ∀ s : ℝ, 0 ≤ s → Summable (fun m : ℤ => (1 + (2 * Real.pi * (m : ℝ) / L) ^ 2) ^ s * E m))
    (θ : ℤ → ℝ) (hM : 0 < ∑' m : ℤ, E m)
    {f : ℝ → ℝ} (hf : MonotoneOn f (Ioo (0 : ℝ) 1)) (hf2 : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    LLFPS2021Conclusion L (LLFPS2001InverseBirkhoff L Φ E θ) E f :=
  LLFPS2021_of_fields L Φ hB.sobolev hB.action E hE hMom θ hM hf hf2

/-- The same, with the node's admissibility hypothesis (`CoefficientBounds c`, weight-summable `E`) in place of the
polynomial moments. -/
theorem LLFPS2021_conditional_of_admissible (hB : LLFPExtBirkhoffContract Φ) {c : ℕ → ℝ}
    (b : NlsGge.CoefficientBounds c) (E : ℤ → ℝ) (hE0 : ∀ m, 0 ≤ E m)
    (hE : Summable (fun m : ℤ => NlsGge.Weights.weight c (2 * Real.pi * (m : ℝ) / L) * E m /
      (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ)))
    (θ : ℤ → ℝ) (hM : 0 < ∑' m : ℤ, E m)
    {f : ℝ → ℝ} (hf : MonotoneOn f (Ioo (0 : ℝ) 1)) (hf2 : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    LLFPS2021Conclusion L (LLFPS2001InverseBirkhoff L Φ E θ) E f :=
  LLFPS2021_conditional L Φ hB E hE0
    (fun s _ => LiebLiniger.FixedPeriod.Spectral.admissible_polynomial_moments b L Fact.out E hE0 hE s) θ hM hf hf2

end Headline

end LiebLiniger.FixedPeriod.Conditional
