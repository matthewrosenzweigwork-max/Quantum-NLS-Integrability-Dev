/-
LLFP-S2-006, provider-free principal-value theorem (CONDITIONAL node, support-only, no ledger credit).  Source
`sp:eq:classicalinput`, `sp:eq:Hilbertclassical` (l.402-431).  For a period-`L` field `u` with the `H^1` moment
`sum (1+n^2) |u^_n|^2 < infty` and any `M > 0`, the density `rho = LLFPS2003Density L u M` has a symmetric principal value at
every real `r` (hence `rho`-almost everywhere), equal to the real boundary value of the reflected Cauchy integral from the
lower AND the upper half-plane, with value `(L/M)(Re k_L(-r/2) + r/2)`.  On the closed reflected gap `G_m` the value is
`(L/(2M))(r - xi_m)`, `xi_m = 2 pi m / L` (the identity `sp:eq:Hilbertclassical` pointwise).  No Birkhoff map, no contract.
Built from the compiled unit-period theorems `Spectral.reflectedHeight_principal_value` and
`LLFPUnitHeightPVCandidate.unit_height_principal_value_cauchy_boundary`.  Aux names `LLFPCond_aux_S2006_*`.
-/
import LiebLiniger.FixedPeriod.Conditional.S2006Core

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate
open NlsGge.Pilot NlsGge.SpectralFoundations
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling

/-- The principal value `(L/M) (Re k_L(-r/2) + r/2)`, `Re k_L = rescaledPeriodRealPart` (F0-005). -/
def LLFPS2006Value (L : ℝ) [Fact (0 < L)] (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (M r : ℝ) : ℝ :=
  (L / M) * (rescaledPeriodRealPart L u (-r / 2) + r / 2)

theorem LLFPCond_aux_S2006_cauchy_conj (ρ : ℝ → ℝ) (ζ : ℂ) :
    LLFPS2006Cauchy ρ (conj ζ) = conj (LLFPS2006Cauchy ρ ζ) := by
  unfold LLFPS2006Cauchy
  rw [← integral_conj]
  congr 1
  funext s
  simp [map_div₀]

theorem LLFPCond_aux_S2006_value_eq (L : ℝ) [Fact (0 < L)] (u : Lp ℂ 2 (volume : Measure (AddCircle L)))
    {M : ℝ} (r : ℝ) :
    (actualQuasimomentumRealPartE02_38 (periodRescaledPhysicalPotential L u) (-L * r / 2) - (-L * r / 2)) / M =
      LLFPS2006Value L u M r := by
  have hL : 0 < L := Fact.out
  have h := rescaledPeriodRealPart_eq_unit L u (-r / 2)
  rw [show L * (-r / 2) = -L * r / 2 by ring] at h
  have h2 : actualQuasimomentumRealPartE02_38 (periodRescaledPhysicalPotential L u) (-L * r / 2) =
      L * rescaledPeriodRealPart L u (-r / 2) := by
    rw [h]; field_simp
  rw [h2]
  unfold LLFPS2006Value
  by_cases hM : M = 0
  · simp [hM]
  · field_simp
    ring

theorem LLFPCond_aux_S2006_nhds_scale (L : ℝ) (hL : 0 < L) :
    Tendsto (fun η : ℝ => L * η / 2) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  have hd0 : Tendsto (fun δ : ℝ => L * δ / 2) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have hc : Continuous (fun δ : ℝ => L * δ / 2) := by fun_prop
    simpa only [mul_zero, zero_div] using hc.tendsto (0 : ℝ)
  refine tendsto_nhdsWithin_iff.mpr ⟨hd0.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact div_pos (mul_pos hL hδ) (by norm_num)

/-- **Principal value at every real point** (provider-free; `H^1` of the rescaled unit field is the hypothesis `hm`). -/
theorem LLFPS2006_core (L : ℝ) [Fact (0 < L)] (u : Lp ℂ 2 (volume : Measure (AddCircle L)))
    (hm : Summable (fun n : ℤ => (1 + (n : ℝ) ^ 2) * ‖periodFourierCoefficient L u n‖ ^ 2))
    {M : ℝ} (hM : 0 < M) (r : ℝ) :
    Tendsto (fun δ : ℝ => LLFPS2006Truncated (LLFPS2003Density L u M) δ r) (𝓝[>] 0)
      (𝓝 (LLFPS2006Value L u M r)) ∧
    Tendsto (fun η : ℝ => (LLFPS2006Cauchy (LLFPS2003Density L u M) ((r : ℂ) - Complex.I * (η : ℂ))).re)
      (𝓝[>] 0) (𝓝 (LLFPS2006Value L u M r)) ∧
    Tendsto (fun η : ℝ => (LLFPS2006Cauchy (LLFPS2003Density L u M) ((r : ℂ) + Complex.I * (η : ℂ))).re)
      (𝓝[>] 0) (𝓝 (LLFPS2006Value L u M r)) := by
  have hL : 0 < L := Fact.out
  have hu1 := LLFPCond_aux_S2006_h1 L u hm
  have hdens := LLFPCond_aux_S2006_density_eq L u M
  have hval := LLFPCond_aux_S2006_value_eq L u (M := M) r
  -- truncated integrals
  have hT : Tendsto (fun δ : ℝ => LLFPS2006Truncated (LLFPS2003Density L u M) δ r) (𝓝[>] 0)
      (𝓝 (LLFPS2006Value L u M r)) := by
    have h := LiebLiniger.FixedPeriod.Spectral.reflectedHeight_principal_value
      (periodRescaledPhysicalPotential L u) hu1 L M hL hM r
    rw [hval] at h
    unfold LLFPS2006Truncated
    simp_rw [LLFPCond_aux_S2006_truncated_set, hdens]
    exact h
  -- Cauchy integral from the lower half-plane
  have hC : Tendsto (fun η : ℝ =>
      (LLFPS2006Cauchy (LLFPS2003Density L u M) ((r : ℂ) - Complex.I * (η : ℂ))).re)
      (𝓝[>] 0) (𝓝 (LLFPS2006Value L u M r)) := by
    obtain ⟨h, _, _, hlim, hh⟩ := LLFPUnitHeightPVCandidate.unit_height_principal_value_cauchy_boundary
      (periodRescaledPhysicalPotential L u) hu1 (-L * r / 2)
    have hlim' := (hlim.comp (LLFPCond_aux_S2006_nhds_scale L hL)).const_mul (1 / (Real.pi * M))
    have hlim'' : Tendsto (fun η : ℝ => (1 / (Real.pi * M)) *
        (∫ t : ℝ, (actualGapHeightE02_38 (periodRescaledPhysicalPotential L u) t : ℂ) /
          ((t : ℂ) - (((-L * r / 2 : ℝ) : ℂ) + Complex.I * ((L * η / 2 : ℝ) : ℂ)))).re)
        (𝓝[>] 0) (𝓝 ((1 / (Real.pi * M)) * (-h))) := hlim'
    have hval' : (1 / (Real.pi * M)) * (-h) = LLFPS2006Value L u M r := by
      rw [← hval, hh]
      have : Real.pi ≠ 0 := Real.pi_ne_zero
      have : M ≠ 0 := ne_of_gt hM
      field_simp
      ring
    rw [hval'] at hlim''
    refine hlim''.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η hη
    have hdens' : LLFPS2003Density L u M =
        fun s : ℝ => actualGapHeightE02_38 (periodRescaledPhysicalPotential L u) (-L * s / 2) / (Real.pi * M) :=
      hdens
    rw [hdens', LLFPCond_aux_S2006_cauchy_transport _ L M hL hM r η hη]
    have hr : (1 / ((Real.pi : ℂ) * (M : ℂ))) = (((1 / (Real.pi * M) : ℝ)) : ℂ) := by push_cast; rfl
    rw [hr, Complex.re_ofReal_mul]
  refine ⟨hT, hC, ?_⟩
  refine hC.congr (fun η => ?_)
  have := LLFPCond_aux_S2006_cauchy_conj (LLFPS2003Density L u M) ((r : ℂ) + Complex.I * (η : ℂ))
  have hc : conj ((r : ℂ) + Complex.I * (η : ℂ)) = (r : ℂ) - Complex.I * (η : ℂ) := by
    rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [hc] at this
  rw [this, Complex.conj_re]

/-- On the closed reflected gap `G_m` the value is the source constant `(L/(2M)) (r - xi_m)`, `xi_m = 2 pi m / L`
(`sp:eq:Hilbertclassical`, sign of the reflection and coefficient `L/(2M)`): from the gap label
`Re k_L = (-m) pi / L` on `g_{-m}` (F0-005 `rescaledPeriodRealPart_on_gap`). -/
theorem LLFPS2006_value_on_gap (L : ℝ) [Fact (0 < L)] (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (M : ℝ)
    (m : ℤ) {r : ℝ} (hr : r ∈ reflectedGap L u m) :
    LLFPS2006Value L u M r = (L / (2 * M)) * (r - 2 * Real.pi * (m : ℝ) / L) := by
  have hL : 0 < L := Fact.out
  rw [LLFPCond_aux_F12_reflectedGap_eq_preimage] at hr
  have h := rescaledPeriodRealPart_on_gap L u (-m) (-r / 2) hr
  unfold LLFPS2006Value
  rw [h]
  push_cast
  by_cases hM : M = 0
  · simp [hM]
  · field_simp
    ring

theorem LLFPCond_aux_S2006_openReflectedGap_subset (L : ℝ) [Fact (0 < L)]
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (m : ℤ) :
    openReflectedGap L u m ⊆ reflectedGap L u m :=
  image_mono interior_subset

/-! ### Integrability: the limits above are limits of genuine (non-junk) Bochner integrals -/

/-- `rho` is integrable (`v` is `L^1` for an `H^1` unit field, `H^1` of the rescaled field). -/
theorem LLFPS2006_density_integrable (L : ℝ) [Fact (0 < L)] (u : Lp ℂ 2 (volume : Measure (AddCircle L)))
    (hm : Summable (fun n : ℤ => (1 + (n : ℝ) ^ 2) * ‖periodFourierCoefficient L u n‖ ^ 2))
    {M : ℝ} (hM : 0 < M) : Integrable (LLFPS2003Density L u M) := by
  have hL : 0 < L := Fact.out
  have hu1 := LLFPCond_aux_S2006_h1 L u hm
  have hv : Integrable (actualGapHeightE02_38 (periodRescaledPhysicalPotential L u)) :=
    (actualGapHeight_integral_eq_normSq_E02_38 _ hu1).1
  have ha : (-L / 2 : ℝ) ≠ 0 := by
    have : (-L / 2 : ℝ) < 0 := by linarith
    exact ne_of_lt this
  rw [LLFPCond_aux_S2006_density_eq]
  have := (hv.comp_mul_left' ha).div_const (Real.pi * M)
  refine this.congr (Filter.Eventually.of_forall fun s => ?_)
  show _ = _
  simp only [Function.comp_apply]
  rw [show -L / 2 * s = -L * s / 2 by ring]

theorem LLFPS2006_truncated_integrable (L : ℝ) [Fact (0 < L)] (u : Lp ℂ 2 (volume : Measure (AddCircle L)))
    (hm : Summable (fun n : ℤ => (1 + (n : ℝ) ^ 2) * ‖periodFourierCoefficient L u n‖ ^ 2))
    {M : ℝ} (hM : 0 < M) {δ : ℝ} (hδ : 0 < δ) (r : ℝ) :
    IntegrableOn (fun s : ℝ => LLFPS2003Density L u M s / (r - s)) {s : ℝ | δ < |r - s|} := by
  have hint := LLFPS2006_density_integrable L u hm hM
  have hc : Continuous (LLFPS2003Density L u M) := LLFPCond_aux_S2003_density_continuous M
  refine (hint.abs.div_const δ).integrableOn.mono'
    ((hc.measurable.div (measurable_const.sub measurable_id)).aestronglyMeasurable.restrict) ?_
  filter_upwards [ae_restrict_mem (measurableSet_lt measurable_const (by fun_prop))] with t ht
  rw [Real.norm_eq_abs, abs_div]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hδ ht.le

theorem LLFPS2006_cauchy_integrable (L : ℝ) [Fact (0 < L)] (u : Lp ℂ 2 (volume : Measure (AddCircle L)))
    (hm : Summable (fun n : ℤ => (1 + (n : ℝ) ^ 2) * ‖periodFourierCoefficient L u n‖ ^ 2))
    {M : ℝ} (hM : 0 < M) {z : ℂ} (hz : z.im ≠ 0) :
    Integrable (fun s : ℝ => ((LLFPS2003Density L u M s : ℝ) : ℂ) / (z - (s : ℂ))) := by
  have hint := LLFPS2006_density_integrable L u hm hM
  have hc : Continuous (LLFPS2003Density L u M) := LLFPCond_aux_S2003_density_continuous M
  have hne : ∀ s : ℝ, z - (s : ℂ) ≠ 0 := by
    intro s h
    have := congrArg Complex.im h
    simp at this
    exact hz this
  have hcont : Continuous (fun s : ℝ => ((LLFPS2003Density L u M s : ℝ) : ℂ) / (z - (s : ℂ))) :=
    (Complex.continuous_ofReal.comp hc).div (continuous_const.sub Complex.continuous_ofReal) hne
  refine (hint.norm.div_const |z.im|).mono' hcont.aestronglyMeasurable ?_
  filter_upwards with s
  rw [norm_div, Complex.norm_real]
  have hb : |z.im| ≤ ‖z - (s : ℂ)‖ := by
    have := Complex.abs_im_le_norm (z - (s : ℂ))
    simpa using this
  have hpos : 0 < |z.im| := abs_pos.mpr hz
  exact div_le_div_of_nonneg_left (norm_nonneg _) hpos hb

end LiebLiniger.FixedPeriod.Conditional
