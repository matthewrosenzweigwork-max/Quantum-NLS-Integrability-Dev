/-
LLFP-S2-019, generic layer (CONDITIONAL node, support-only, no ledger credit; contract-free, mentions no spectral object):
"Symmetrize the truncated first variation" (frozen source
`handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex` l.468-473, `sp:eq:singularvariation`, first
equality, in `sp:prop:minimizer`; SHA-256 25a483881c26ee04fa800ee5334abf5af5accd89bdc1f84459e09cafd36fd561).  For every
`delta > 0`
`iint_{|r-s|>delta} (T(r)-T(s))/(r-s) rho(r) rho(s) dr ds = 2 int T(r) rho(r) H_delta rho(r) dr`,
`H_delta rho(r) = int_{|r-s|>delta} rho(s)/(r-s) ds`.  Inputs: `rho >= 0` integrable, `T` a.e.-strongly measurable, `|T| rho`
integrable (exactly the hypotheses of the S2-018 kernel integrability).  Proof (source skeleton): Fubini for the first kernel,
exchange `r <-> s` in the second (region and product density symmetric, denominator changes sign), the two terms are equal,
the inner integral is `H_delta rho`.
Aux names `LLFPCond_aux_S2019_*`, headlines `LLFPS2019_*`.
-/
import LiebLiniger.FixedPeriod.Conditional.S2018Kernel

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set
open scoped ENNReal

/-- The truncated Hilbert transform `H_delta rho (r) = int_{|r-s|>delta} rho(s)/(r-s) ds` (Lebesgue measure on `R`). -/
def LLFPS2019TruncatedHilbert (ρ : ℝ → ℝ) (δ : ℝ) (r : ℝ) : ℝ :=
  ∫ s in {s : ℝ | |r - s| > δ}, ρ s / (r - s)

/-- The truncated first variation `iint_{|r-s|>delta} (T(r)-T(s))/(r-s) rho(r) rho(s) dr ds` (product Lebesgue measure). -/
def LLFPS2019TruncatedRatioIntegral (ρ T : ℝ → ℝ) (δ : ℝ) : ℝ :=
  ∫ rs in LLFPS2018Region δ, (T rs.1 - T rs.2) / (rs.1 - rs.2) * ρ rs.1 * ρ rs.2 ∂(volume.prod volume)

/-- The pointwise decomposition of the symmetrized integrand: `(T r - T s)/(r-s) rho rho 1 = K1 - K2`. -/
theorem LLFPCond_aux_S2019_integrand_eq (T ρ : ℝ → ℝ) (δ : ℝ) :
    (LLFPS2018Region δ).indicator (fun rs : ℝ × ℝ => (T rs.1 - T rs.2) / (rs.1 - rs.2) * ρ rs.1 * ρ rs.2) =
      fun rs => LLFPS2018Kernel1 T ρ δ rs - LLFPS2018Kernel2 T ρ δ rs := by
  funext rs
  by_cases h : rs ∈ LLFPS2018Region δ
  · simp only [LLFPS2018Kernel1, LLFPS2018Kernel2, indicator_of_mem h]
    ring
  · simp [LLFPS2018Kernel1, LLFPS2018Kernel2, indicator_of_notMem h]

/-- Exchange `r <-> s`: the second kernel is the negative of the first composed with the swap (region symmetric, product density
symmetric, denominator changes sign). -/
theorem LLFPCond_aux_S2019_kernel2_eq_neg_swap (T ρ : ℝ → ℝ) (δ : ℝ) (rs : ℝ × ℝ) :
    LLFPS2018Kernel2 T ρ δ rs = - LLFPS2018Kernel1 T ρ δ rs.swap := by
  obtain ⟨r, s⟩ := rs
  have hreg : ((r, s) : ℝ × ℝ) ∈ LLFPS2018Region δ ↔ ((s, r) : ℝ × ℝ) ∈ LLFPS2018Region δ := by
    show δ < |r - s| ↔ δ < |s - r|
    rw [abs_sub_comm]
  by_cases h : ((r, s) : ℝ × ℝ) ∈ LLFPS2018Region δ
  · have h' := hreg.1 h
    simp only [LLFPS2018Kernel1, LLFPS2018Kernel2, Prod.swap_prod_mk, indicator_of_mem h, indicator_of_mem h']
    rw [show s - r = -(r - s) by ring, div_neg]
    ring
  · have h' : ((s, r) : ℝ × ℝ) ∉ LLFPS2018Region δ := fun hh => h (hreg.2 hh)
    simp [LLFPS2018Kernel1, LLFPS2018Kernel2, indicator_of_notMem h, indicator_of_notMem h']

/-- The integral of the second kernel is minus that of the first (swap is measure preserving). -/
theorem LLFPCond_aux_S2019_integral_kernel2 (T ρ : ℝ → ℝ) (δ : ℝ) :
    ∫ rs, LLFPS2018Kernel2 T ρ δ rs ∂(volume.prod volume) =
      - ∫ rs, LLFPS2018Kernel1 T ρ δ rs ∂(volume.prod volume) := by
  simp_rw [LLFPCond_aux_S2019_kernel2_eq_neg_swap T ρ δ]
  rw [integral_neg]
  congr 1
  exact integral_prod_swap (LLFPS2018Kernel1 T ρ δ)

/-- Slice identity: the `s`-slice of the first kernel at `r` is `T(r) rho(r)` times the integrand of `H_delta rho (r)`. -/
theorem LLFPCond_aux_S2019_kernel1_slice (T ρ : ℝ → ℝ) (δ : ℝ) (r : ℝ) :
    ∫ s, LLFPS2018Kernel1 T ρ δ (r, s) = T r * ρ r * LLFPS2019TruncatedHilbert ρ δ r := by
  have hms : MeasurableSet {s : ℝ | |r - s| > δ} :=
    measurableSet_lt measurable_const ((measurable_const.sub measurable_id).abs)
  have : (fun s => LLFPS2018Kernel1 T ρ δ (r, s)) =
      fun s => T r * ρ r * ({s : ℝ | |r - s| > δ}.indicator (fun s => ρ s / (r - s)) s) := by
    funext s
    by_cases h : |r - s| > δ
    · have h' : ((r, s) : ℝ × ℝ) ∈ LLFPS2018Region δ := h
      have h'' : s ∈ {s : ℝ | |r - s| > δ} := h
      simp only [LLFPS2018Kernel1, indicator_of_mem h', indicator_of_mem h'']
      ring
    · have h' : ((r, s) : ℝ × ℝ) ∉ LLFPS2018Region δ := h
      have h'' : s ∉ {s : ℝ | |r - s| > δ} := h
      simp [LLFPS2018Kernel1, indicator_of_notMem h', indicator_of_notMem h'']
  rw [this, integral_const_mul, integral_indicator hms]
  rfl

/-- **Generic S2-019** (contract-free): for every `delta > 0` the truncated first variation equals
`2 int T rho H_delta rho`; moreover the two sides' integrands are integrable. -/
theorem LLFPS2019_truncated_first_variation {ρ T : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hρ0 : ∀ r, 0 ≤ ρ r)
    (hρ : Integrable ρ) (hT : AEStronglyMeasurable T volume)
    (hTρ : Integrable (fun r => |T r| * ρ r)) :
    LLFPS2019TruncatedRatioIntegral ρ T δ =
      2 * ∫ r, T r * ρ r * LLFPS2019TruncatedHilbert ρ δ r := by
  obtain ⟨h1, h2⟩ := LLFPS2018_kernels_integrable hδ hρ0 hρ hT hTρ
  have hreg := LLFPCond_aux_S2018_region_measurable δ
  have hint : ∫ r, T r * ρ r * LLFPS2019TruncatedHilbert ρ δ r =
      ∫ rs, LLFPS2018Kernel1 T ρ δ rs ∂(volume.prod volume) := by
    rw [integral_prod _ h1]
    exact integral_congr_ae (Filter.Eventually.of_forall fun r =>
      (LLFPCond_aux_S2019_kernel1_slice T ρ δ r).symm)
  rw [LLFPS2019TruncatedRatioIntegral, ← integral_indicator hreg, LLFPCond_aux_S2019_integrand_eq,
    integral_sub h1 h2, LLFPCond_aux_S2019_integral_kernel2, hint]
  ring

/-- Integrability part of the generic S2-019 statement: the symmetrized integrand is integrable on the truncation region and
`r |-> T r rho r H_delta rho r` is integrable on `R`. -/
theorem LLFPS2019_integrable {ρ T : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hρ0 : ∀ r, 0 ≤ ρ r)
    (hρ : Integrable ρ) (hT : AEStronglyMeasurable T volume)
    (hTρ : Integrable (fun r => |T r| * ρ r)) :
    IntegrableOn (fun rs : ℝ × ℝ => (T rs.1 - T rs.2) / (rs.1 - rs.2) * ρ rs.1 * ρ rs.2)
      (LLFPS2018Region δ) (volume.prod volume) ∧
    Integrable (fun r => T r * ρ r * LLFPS2019TruncatedHilbert ρ δ r) := by
  obtain ⟨h1, h2⟩ := LLFPS2018_kernels_integrable hδ hρ0 hρ hT hTρ
  have hreg := LLFPCond_aux_S2018_region_measurable δ
  refine ⟨?_, ?_⟩
  · have hd : Integrable (fun rs => LLFPS2018Kernel1 T ρ δ rs - LLFPS2018Kernel2 T ρ δ rs)
        (volume.prod volume) := h1.sub h2
    rw [← LLFPCond_aux_S2019_integrand_eq] at hd
    exact (integrable_indicator_iff hreg).1 hd
  · have := h1.integral_prod_left
    simpa [LLFPCond_aux_S2019_kernel1_slice] using this

end LiebLiniger.FixedPeriod.Conditional
