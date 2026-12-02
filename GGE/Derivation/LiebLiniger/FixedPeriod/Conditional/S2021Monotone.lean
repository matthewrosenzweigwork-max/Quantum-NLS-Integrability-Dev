/-
LLFP-S2-021, generic layer (CONDITIONAL node, support-only, no ledger credit; contract-free, mentions no spectral object):
remove the singular truncation by nonnegative monotone convergence.  Frozen source SHA-256
25a483881c26ee04fa800ee5334abf5af5accd89bdc1f84459e09cafd36fd561
(`handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex` l.470-480, `sp:eq:singularvariation`).

For a nonnegative measurable density `rho ∈ L^1 ∩ L^2`, a.e.-measurable `T` with `|T| rho ∈ L^1`, `T rho ∈ L^2`, and `T` monotone on a
set `S` carrying `rho dr`: the quotient `(T(r)-T(s))/(r-s)` is nonnegative `rho ⊗ rho`-a.e., integrable against `rho ⊗ rho`,
and `∬ (T(r)-T(s))/(r-s) rho(r) rho(s) = 2 ∫ T rho H rho` (`H rho` the accepted `L^2` Hilbert transform).
Proof: the truncated integrands `1_{|r-s|>delta_n} (T(r)-T(s))/(r-s) rho rho` (`delta_n = 1/(n+1)`) are nonnegative a.e. and increase
to the full quotient; their integrals are `2 ∫ T rho H_{delta_n} rho` (S2-019) which converge to `2 ∫ T rho H rho` (S2-020);
the lower (Lebesgue) integral of the full quotient is therefore finite (nonnegative monotone convergence, no dominated convergence).
Aux names `LLFPCond_aux_S2021_*`, headlines `LLFPS2021_*`.
-/
import LiebLiniger.FixedPeriod.Conditional.S2019Symmetrize
import LiebLiniger.FixedPeriod.Conditional.S2020Pairing

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set Filter
open scoped Topology ENNReal
open LLFPTruncatedHilbertCandidate

/-- The nonnegative-quotient fact: for `r, s` in a set where `T` is monotone, `(T r - T s)/(r - s) ≥ 0`
(including `r = s`, where Lean's `x / 0 = 0` gives `0`). -/
theorem LLFPCond_aux_S2021_quotient_nonneg {T : ℝ → ℝ} {S : Set ℝ} (hmono : MonotoneOn T S) {r s : ℝ}
    (hr : r ∈ S) (hs : s ∈ S) : 0 ≤ (T r - T s) / (r - s) := by
  rcases lt_trichotomy r s with h | h | h
  · exact div_nonneg_of_nonpos (by linarith [hmono hr hs h.le]) (by linarith)
  · subst h; simp
  · exact div_nonneg (by linarith [hmono hs hr h.le]) (by linarith)

/-- Conversion of the support hypothesis from the measure `rho dr` to Lebesgue measure. -/
theorem LLFPCond_aux_S2021_ae_support {ρ : ℝ → ℝ} (hρm : Measurable ρ) {S : Set ℝ}
    (hS : ∀ᵐ r ∂(volume.withDensity fun r => ENNReal.ofReal (ρ r)), r ∈ S) :
    ∀ᵐ r ∂(volume : Measure ℝ), 0 < ρ r → r ∈ S := by
  have hS' := (ae_withDensity_iff (μ := (volume : Measure ℝ)) (f := fun r => ENNReal.ofReal (ρ r))
    (p := fun r => r ∈ S) (ENNReal.measurable_ofReal.comp hρm)).1 hS
  filter_upwards [hS'] with r hr h0
  exact hr (by simpa using h0)

/-- The integrand of the full ratio integral against Lebesgue measure on `R^2`. -/
def LLFPS2021Integrand (ρ T : ℝ → ℝ) (rs : ℝ × ℝ) : ℝ :=
  (T rs.1 - T rs.2) / (rs.1 - rs.2) * ρ rs.1 * ρ rs.2

theorem LLFPCond_aux_S2021_integrand_ae_nonneg {ρ T : ℝ → ℝ} {S : Set ℝ} (hρ0 : ∀ r, 0 ≤ ρ r)
    (hmono : MonotoneOn T S) (hS : ∀ᵐ r ∂(volume : Measure ℝ), 0 < ρ r → r ∈ S) :
    ∀ᵐ rs ∂((volume : Measure ℝ).prod volume), 0 ≤ LLFPS2021Integrand ρ T rs := by
  have h1 : ∀ᵐ rs ∂((volume : Measure ℝ).prod volume), 0 < ρ rs.1 → rs.1 ∈ S :=
    (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).ae (p := fun r : ℝ => 0 < ρ r → r ∈ S) hS
  have h2 : ∀ᵐ rs ∂((volume : Measure ℝ).prod volume), 0 < ρ rs.2 → rs.2 ∈ S :=
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).ae (p := fun r : ℝ => 0 < ρ r → r ∈ S) hS
  filter_upwards [h1, h2] with rs a b
  unfold LLFPS2021Integrand
  rcases (hρ0 rs.1).eq_or_lt with h | h
  · rw [← h]; simp
  rcases (hρ0 rs.2).eq_or_lt with h' | h'
  · rw [← h']; simp
  exact mul_nonneg (mul_nonneg (LLFPCond_aux_S2021_quotient_nonneg hmono (a h) (b h')) h.le) h'.le

theorem LLFPCond_aux_S2021_integrand_aesm {ρ T : ℝ → ℝ} (hρm : Measurable ρ) (hT : AEStronglyMeasurable T volume) :
    AEStronglyMeasurable (LLFPS2021Integrand ρ T) ((volume : Measure ℝ).prod volume) := by
  have h1 : AEMeasurable (fun rs : ℝ × ℝ => T rs.1) ((volume : Measure ℝ).prod volume) :=
    hT.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have h2 : AEMeasurable (fun rs : ℝ × ℝ => T rs.2) ((volume : Measure ℝ).prod volume) :=
    hT.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have h3 : Measurable (fun rs : ℝ × ℝ => ρ rs.1) := hρm.comp measurable_fst
  have h4 : Measurable (fun rs : ℝ × ℝ => ρ rs.2) := hρm.comp measurable_snd
  exact (((h1.sub h2).div (measurable_fst.sub measurable_snd).aemeasurable).mul h3.aemeasurable
    |>.mul h4.aemeasurable).aestronglyMeasurable

/-- Truncation radii `delta_n = 1/(n+1) ↓ 0`. -/
def LLFPS2021Radius (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem LLFPCond_aux_S2021_radius_pos (n : ℕ) : 0 < LLFPS2021Radius n := by
  unfold LLFPS2021Radius; positivity

theorem LLFPCond_aux_S2021_radius_anti {m n : ℕ} (h : m ≤ n) : LLFPS2021Radius n ≤ LLFPS2021Radius m := by
  unfold LLFPS2021Radius
  have : (m : ℝ) ≤ n := by exact_mod_cast h
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

theorem LLFPCond_aux_S2021_radius_tendsto :
    Tendsto LLFPS2021Radius atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
  exact Eventually.of_forall LLFPCond_aux_S2021_radius_pos

/-- **Generic S2-021** (contract-free), Lebesgue-density form: nonnegativity, integrability and the value of the full
ratio integral, by nonnegative monotone convergence from the truncated identities (S2-019) and the weighted pairing limit (S2-020). -/
theorem LLFPS2021_full_ratio_lebesgue {ρ T : ℝ → ℝ} {S : Set ℝ} (hρ0 : ∀ r, 0 ≤ ρ r) (hρm : Measurable ρ)
    (hρ1 : Integrable ρ) (hρ2 : MemLp ρ 2 volume) (hT : AEStronglyMeasurable T volume)
    (hTρ : Integrable (fun r => |T r| * ρ r)) (hTρ2 : MemLp (fun r => T r * ρ r) 2 volume)
    (hmono : MonotoneOn T S) (hS : ∀ᵐ r ∂(volume : Measure ℝ), 0 < ρ r → r ∈ S) :
    (∀ᵐ rs ∂((volume : Measure ℝ).prod volume), 0 ≤ LLFPS2021Integrand ρ T rs) ∧
    Integrable (LLFPS2021Integrand ρ T) ((volume : Measure ℝ).prod volume) ∧
    ∫ rs, LLFPS2021Integrand ρ T rs ∂((volume : Measure ℝ).prod volume) =
      2 * ∫ r, T r * ρ r * (realHilbertTransformLp (hρ2.toLp ρ) : ℝ → ℝ) r := by
  have hnn := LLFPCond_aux_S2021_integrand_ae_nonneg hρ0 hmono hS
  have hsm := LLFPCond_aux_S2021_integrand_aesm hρm hT
  set F := LLFPS2021Integrand ρ T with hF
  -- pairing limit (S2-020)
  obtain ⟨-, -, hpair⟩ := LLFPS2020_pairing hρ1 hρ2 hTρ2
  set A : ℝ := ∫ r : ℝ, T r * ρ r * (realHilbertTransformLp (hρ2.toLp ρ) : ℝ → ℝ) r with hA
  -- truncated integrals
  have hreg := fun n => LLFPCond_aux_S2018_region_measurable (LLFPS2021Radius n)
  have hint : ∀ n, Integrable ((LLFPS2018Region (LLFPS2021Radius n)).indicator F) ((volume : Measure ℝ).prod volume) :=
    fun n => (integrable_indicator_iff (hreg n)).2
      (LLFPS2019_integrable (LLFPCond_aux_S2021_radius_pos n) hρ0 hρ1 hT hTρ).1
  have hval : ∀ n, ∫ rs, (LLFPS2018Region (LLFPS2021Radius n)).indicator F rs ∂((volume : Measure ℝ).prod volume) =
      2 * ∫ r, T r * ρ r * realTruncatedHilbert ρ (LLFPS2021Radius n) r := by
    intro n
    rw [integral_indicator (hreg n)]
    exact LLFPS2019_truncated_first_variation (LLFPCond_aux_S2021_radius_pos n) hρ0 hρ1 hT hTρ
  have hnnn : ∀ n, 0 ≤ᵐ[(volume : Measure ℝ).prod volume] (LLFPS2018Region (LLFPS2021Radius n)).indicator F := by
    intro n
    filter_upwards [hnn] with rs h
    exact indicator_nonneg (fun _ _ => h) rs
  -- monotone convergence in the lower integral
  let f : ℕ → ℝ × ℝ → ℝ≥0∞ := fun n rs => ENNReal.ofReal ((LLFPS2018Region (LLFPS2021Radius n)).indicator F rs)
  have hfm : ∀ n, AEMeasurable (f n) ((volume : Measure ℝ).prod volume) := fun n =>
    ENNReal.measurable_ofReal.comp_aemeasurable (hint n).aestronglyMeasurable.aemeasurable
  have hmon : ∀ᵐ rs ∂((volume : Measure ℝ).prod volume), Monotone fun n => f n rs := by
    filter_upwards [hnn] with rs h
    intro m n hmn
    simp only [f]
    by_cases hm : rs ∈ LLFPS2018Region (LLFPS2021Radius m)
    · have hn : rs ∈ LLFPS2018Region (LLFPS2021Radius n) :=
        lt_of_le_of_lt (LLFPCond_aux_S2021_radius_anti hmn) hm
      simp [indicator_of_mem hm, indicator_of_mem hn]
    · simp [indicator_of_notMem hm]
  have htend : ∀ᵐ rs ∂((volume : Measure ℝ).prod volume),
      Tendsto (fun n => f n rs) atTop (𝓝 (ENNReal.ofReal (F rs))) := by
    refine Eventually.of_forall fun rs => ?_
    by_cases h0 : rs.1 = rs.2
    · have : F rs = 0 := by simp [hF, LLFPS2021Integrand, h0]
      have hn : ∀ n, f n rs = 0 := by
        intro n
        have : rs ∉ LLFPS2018Region (LLFPS2021Radius n) := by
          simp [LLFPS2018Region, h0, (LLFPCond_aux_S2021_radius_pos n).le]
        simp [f, indicator_of_notMem this]
      simp [hn, this]
    · have hev : ∀ᶠ n in atTop, rs ∈ LLFPS2018Region (LLFPS2021Radius n) := by
        have hpos : 0 < |rs.1 - rs.2| := abs_pos.2 (sub_ne_zero.2 h0)
        have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hpos)
        exact this.mono fun n hn => hn
      refine tendsto_const_nhds.congr' (hev.mono fun n hn => ?_)
      simp [f, indicator_of_mem hn]
  have hlim := lintegral_tendsto_of_tendsto_of_monotone hfm hmon htend
  have hlimF : Tendsto (fun n => ENNReal.ofReal (2 * ∫ r, T r * ρ r * realTruncatedHilbert ρ (LLFPS2021Radius n) r))
      atTop (𝓝 (ENNReal.ofReal (2 * A))) := by
    refine ENNReal.tendsto_ofReal ?_
    exact (hpair.comp LLFPCond_aux_S2021_radius_tendsto).const_mul 2
  have hfn : ∀ n, ∫⁻ rs, f n rs ∂((volume : Measure ℝ).prod volume) =
      ENNReal.ofReal (2 * ∫ r, T r * ρ r * realTruncatedHilbert ρ (LLFPS2021Radius n) r) := by
    intro n
    rw [← hval n]
    exact (ofReal_integral_eq_lintegral_ofReal (hint n) (hnnn n)).symm
  simp_rw [hfn] at hlim
  have hEq : ∫⁻ rs, ENNReal.ofReal (F rs) ∂((volume : Measure ℝ).prod volume) = ENNReal.ofReal (2 * A) :=
    tendsto_nhds_unique hlim hlimF
  have hA0 : 0 ≤ 2 * A := by
    refine ge_of_tendsto (hpair.comp LLFPCond_aux_S2021_radius_tendsto |>.const_mul 2) (Eventually.of_forall fun n => ?_)
    show (0 : ℝ) ≤ 2 * ∫ r, T r * ρ r * realTruncatedHilbert ρ (LLFPS2021Radius n) r
    rw [← hval n]
    exact integral_nonneg_of_ae (hnnn n)
  have hfin : ∫⁻ rs, ENNReal.ofReal (F rs) ∂((volume : Measure ℝ).prod volume) ≠ ∞ := by
    rw [hEq]; exact ENNReal.ofReal_ne_top
  refine ⟨hnn, (lintegral_ofReal_ne_top_iff_integrable hsm hnn).1 hfin, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn hsm, hEq, ENNReal.toReal_ofReal hA0]

end LiebLiniger.FixedPeriod.Conditional
