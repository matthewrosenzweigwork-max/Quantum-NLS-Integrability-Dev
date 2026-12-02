/-
`LLFP-S3-020` (support-only, not rooted, no ledger credit), CONTRACT-FREE core: "Apply Jensen separately on ordered off-diagonal cell pairs".
Frozen source `handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex`, `sp:lem:recovery` (l.556-564):
for two different cells `C_a`, `C_b` of the equal-cell partition of `(0,1)` into `N` cells,
`ell_eps(|bar q_a - bar q_b|) >= N^2 int_{C_a} int_{C_b} ell_eps(|q(t) - q(s)|)` where `bar q_a = N int_{C_a} q` (this file),
`>= N^2 int_{C_a} int_{C_b} log|q(t) - q(s)|` (`S3020Conditional`, which needs integrability of the logarithm and a null collision set).

Proof (this file).  `q` monotone on `(0,1)`, so on a pair of distinct cells the sign of `q(t) - q(s)` is fixed.  Normalizing Lebesgue measure on
`C_a x C_b` (mass `1/N^2`) to a probability measure `P`, `|q(t) - q(s)|` has mean `|bar q_a - bar q_b|`, and `ell_eps` is concave and
continuous on `[0,infty)` (accepted `ell_concaveOn`, `ell_continuousOn`); Mathlib `ConcaveOn.le_map_integral` gives the inequality.
Integrability of `ell_eps(|q(t) - q(s)|)`: `log eps - 1 <= ell_eps r <= r + eps` (accepted `ell_monotoneOn`, `ell_zero`, `ell_le_log_add`).
No contract field, no spectral object.  Names `LLFPS3020_*`, aux `LLFPCond_aux_S3020_*`.
-/
import LiebLiniger.FixedPeriod.Conditional.S3019Core
import LiebLiniger.FixedPeriod.Spectral.FiniteEnergy

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set Filter
open LiebLiniger.FixedPeriod
open LiebLiniger.FixedPeriod.CellAveragingCandidate
open scoped ENNReal

theorem LLFPCond_aux_S3020_ell_abs_le {ε : ℝ} (hε : 0 < ε) {r : ℝ} (hr : 0 ≤ r) :
    |ell ε r| ≤ |Real.log ε - 1| + ε + r := by
  have h1 : ell ε 0 ≤ ell ε r := ell_monotoneOn hε (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hr) hr
  have h2 := ell_le_log_add hε hr
  have h3 := Real.log_le_sub_one_of_pos (by positivity : 0 < r + ε)
  rw [ell_zero hε] at h1
  have h4 := le_abs_self (Real.log ε - 1)
  have h5 := neg_abs_le (Real.log ε - 1)
  have h6 := abs_nonneg (Real.log ε - 1)
  rw [abs_le]
  constructor <;> linarith

theorem LLFPCond_aux_S3020_ell_abs_continuous {ε : ℝ} (hε : 0 < ε) : Continuous (fun r : ℝ => ell ε |r|) :=
  (ell_continuousOn hε).comp_continuous continuous_abs (fun r => abs_nonneg r)

/-- `∫ g(z.2)` over a product of restricted Lebesgue measures. -/
theorem LLFPCond_aux_S3020_integral_snd (A B : Set ℝ) (g : ℝ → ℝ) :
    ∫ z, g z.2 ∂((volume.restrict A).prod (volume.restrict B)) = volume.real A * ∫ s in B, g s := by
  have h := integral_prod_mul (μ := volume.restrict A) (ν := volume.restrict B)
    (fun _ : ℝ => (1 : ℝ)) g
  simp only [one_mul, integral_const, smul_eq_mul, mul_one] at h
  simpa [Measure.real] using h

theorem LLFPCond_aux_S3020_integral_fst (A B : Set ℝ) (g : ℝ → ℝ) :
    ∫ z, g z.1 ∂((volume.restrict A).prod (volume.restrict B)) = (∫ t in A, g t) * volume.real B := by
  have h := integral_prod_mul (μ := volume.restrict A) (ν := volume.restrict B)
    g (fun _ : ℝ => (1 : ℝ))
  simp only [mul_one, integral_const, smul_eq_mul] at h
  simpa [Measure.real] using h

/-- Integrability of `ell_eps(|q(t) - q(s)|)` on a product of restricted Lebesgue measures, from `q in L^1` on both factors. -/
theorem LLFPS3020_ell_integrable {q : ℝ → ℝ} (hq : Measurable q) {ε : ℝ} (hε : 0 < ε) {A B : Set ℝ}
    (hqA : IntegrableOn q A) (hqB : IntegrableOn q B) (hAf : volume A < ∞) (hBf : volume B < ∞) :
    Integrable (fun z : ℝ × ℝ => ell ε |q z.1 - q z.2|) ((volume.restrict A).prod (volume.restrict B)) := by
  have : IsFiniteMeasure (volume.restrict A) := ⟨by simpa using hAf⟩
  have : IsFiniteMeasure (volume.restrict B) := ⟨by simpa using hBf⟩
  have hq1 : Integrable (fun z : ℝ × ℝ => q z.1) ((volume.restrict A).prod (volume.restrict B)) :=
    hqA.comp_fst (volume.restrict B)
  have hq2 : Integrable (fun z : ℝ × ℝ => q z.2) ((volume.restrict A).prod (volume.restrict B)) :=
    hqB.comp_snd (volume.restrict A)
  have hfi := (hq1.sub hq2).abs
  have hgm : Measurable (fun z : ℝ × ℝ => ell ε |q z.1 - q z.2|) :=
    (LLFPCond_aux_S3020_ell_abs_continuous hε).measurable.comp
      ((hq.comp measurable_fst).sub (hq.comp measurable_snd))
  refine Integrable.mono' ((integrable_const (|Real.log ε - 1| + ε)).add hfi) hgm.aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs]
  exact LLFPCond_aux_S3020_ell_abs_le hε (abs_nonneg _)

/-- **Jensen on a pair of sets** (contract-free).  Two measurable sets `A`, `B` of Lebesgue measure `1/n`, `q` measurable and
integrable on both, with a fixed sign of `q(t) - q(s)` on `A x B`.  Then
`n^2 int_A int_B ell_eps(|q(t) - q(s)|) <= ell_eps(|n int_A q - n int_B q|)`. -/
theorem LLFPS3020_jensen_pair {q : ℝ → ℝ} (hq : Measurable q) {ε : ℝ} (hε : 0 < ε) {n : ℝ} (hn : 0 < n)
    {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAv : volume A = ENNReal.ofReal (1 / n)) (hBv : volume B = ENNReal.ofReal (1 / n))
    (hqA : IntegrableOn q A) (hqB : IntegrableOn q B)
    (hsign : (∀ t ∈ A, ∀ s ∈ B, q t ≤ q s) ∨ (∀ t ∈ A, ∀ s ∈ B, q s ≤ q t)) :
    n ^ 2 * ∫ t in A, ∫ s in B, ell ε |q t - q s| ≤
      ell ε |n * (∫ t in A, q t) - n * ∫ s in B, q s| := by
  have : IsFiniteMeasure (volume.restrict A) := ⟨by simp [hAv]⟩
  have : IsFiniteMeasure (volume.restrict B) := ⟨by simp [hBv]⟩
  set ν : Measure (ℝ × ℝ) := (volume.restrict A).prod (volume.restrict B) with hν
  have hA1 : volume.real A = 1 / n := by
    rw [Measure.real, hAv, ENNReal.toReal_ofReal (by positivity)]
  have hB1 : volume.real B = 1 / n := by
    rw [Measure.real, hBv, ENNReal.toReal_ofReal (by positivity)]
  have hn2 : (ENNReal.ofReal (n ^ 2)) ≠ ∞ := ENNReal.ofReal_ne_top
  set P : Measure (ℝ × ℝ) := ENNReal.ofReal (n ^ 2) • ν with hP
  have hνuniv : ν univ = ENNReal.ofReal (1 / n) * ENNReal.ofReal (1 / n) := by
    rw [← Set.univ_prod_univ, hν, Measure.prod_prod, Measure.restrict_apply_univ, Measure.restrict_apply_univ,
      hAv, hBv]
  have : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    rw [hP, Measure.smul_apply, hνuniv, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    have : n ^ 2 * (1 / n * (1 / n)) = 1 := by field_simp
    rw [this, ENNReal.ofReal_one]
  -- integrability
  have hq1 : Integrable (fun z : ℝ × ℝ => q z.1) ν := hqA.comp_fst (volume.restrict B)
  have hq2 : Integrable (fun z : ℝ × ℝ => q z.2) ν := hqB.comp_snd (volume.restrict A)
  have hfi : Integrable (fun z : ℝ × ℝ => |q z.1 - q z.2|) ν := (hq1.sub hq2).abs
  have hgi : Integrable (fun z : ℝ × ℝ => ell ε |q z.1 - q z.2|) ν :=
    LLFPS3020_ell_integrable hq hε hqA hqB (by simp [hAv]) (by simp [hBv])
  have hfiP : Integrable (fun z : ℝ × ℝ => |q z.1 - q z.2|) P := hfi.smul_measure hn2
  have hgiP : Integrable (fun z : ℝ × ℝ => ell ε |q z.1 - q z.2|) P := hgi.smul_measure hn2
  -- Jensen
  have hJ := (ell_concaveOn hε).le_map_integral (ell_continuousOn hε) isClosed_Ici
    (μ := P) (f := fun z : ℝ × ℝ => |q z.1 - q z.2|)
    (Eventually.of_forall fun z => Set.mem_Ici.2 (abs_nonneg _)) hfiP hgiP
  -- transfer P-integrals to ν-integrals
  have hscale : ∀ F : ℝ × ℝ → ℝ, ∫ z, F z ∂P = n ^ 2 * ∫ z, F z ∂ν := by
    intro F
    rw [hP, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  -- the mean of |q t - q s|
  have hνr : ν = (volume.prod volume).restrict (A ×ˢ B) := Measure.prod_restrict A B
  have hmem : ∀ᵐ z ∂ν, z ∈ A ×ˢ B := by
    rw [hνr]; exact ae_restrict_mem (hA.prod hB)
  have hs2 : ∫ z, q z.2 ∂ν = 1 / n * ∫ s in B, q s := by
    rw [hν, LLFPCond_aux_S3020_integral_snd (g := q), hA1]
  have hs1 : ∫ z, q z.1 ∂ν = (∫ t in A, q t) * (1 / n) := by
    rw [hν, LLFPCond_aux_S3020_integral_fst (g := q), hB1]
  have hmean : ∫ z, |q z.1 - q z.2| ∂P = |n * (∫ t in A, q t) - n * ∫ s in B, q s| := by
    rw [hscale]
    rcases hsign with h | h
    · have e : ∫ z, |q z.1 - q z.2| ∂ν = ∫ z, (q z.2 - q z.1) ∂ν := by
        refine integral_congr_ae ?_
        filter_upwards [hmem] with z hz
        rw [abs_sub_comm]
        exact abs_of_nonneg (sub_nonneg.2 (h _ hz.1 _ hz.2))
      have hv : ∫ z, |q z.1 - q z.2| ∂ν = 1 / n * ((∫ s in B, q s) - ∫ t in A, q t) := by
        rw [e, integral_sub hq2 hq1, hs2, hs1]
        ring
      have hnn : 0 ≤ (∫ s in B, q s) - ∫ t in A, q t := by
        have h0 : 0 ≤ ∫ z, |q z.1 - q z.2| ∂ν := integral_nonneg fun z => abs_nonneg _
        rw [hv] at h0
        exact (mul_nonneg_iff_of_pos_left (by positivity)).1 h0
      rw [hv, abs_of_nonpos (by nlinarith [mul_nonneg hn.le hnn])]
      field_simp
      ring
    · have e : ∫ z, |q z.1 - q z.2| ∂ν = ∫ z, (q z.1 - q z.2) ∂ν := by
        refine integral_congr_ae ?_
        filter_upwards [hmem] with z hz
        exact abs_of_nonneg (sub_nonneg.2 (h _ hz.1 _ hz.2))
      have hv : ∫ z, |q z.1 - q z.2| ∂ν = 1 / n * ((∫ t in A, q t) - ∫ s in B, q s) := by
        rw [e, integral_sub hq1 hq2, hs2, hs1]
        ring
      have hnn : 0 ≤ (∫ t in A, q t) - ∫ s in B, q s := by
        have h0 : 0 ≤ ∫ z, |q z.1 - q z.2| ∂ν := integral_nonneg fun z => abs_nonneg _
        rw [hv] at h0
        exact (mul_nonneg_iff_of_pos_left (by positivity)).1 h0
      rw [hv, abs_of_nonneg (by nlinarith [mul_nonneg hn.le hnn])]
      field_simp
  -- the left side as an iterated integral
  have hit : ∫ z, ell ε |q z.1 - q z.2| ∂P = n ^ 2 * ∫ t in A, ∫ s in B, ell ε |q t - q s| := by
    rw [hscale, hν, integral_prod _ (hν ▸ hgi)]
  have hJ' : ∫ z, ell ε |q z.1 - q z.2| ∂P ≤ ell ε (∫ z, |q z.1 - q z.2| ∂P) := hJ
  rw [hit, hmean] at hJ'
  exact hJ'

/-! ### The equal cells -/

theorem LLFPCond_aux_S3020_sign {q : ℝ → ℝ} (hmono : MonotoneOn q (Ioo (0 : ℝ) 1)) {N : ℕ} {a b : Fin N}
    (hab : a < b) : ∀ t ∈ openCell N a, ∀ s ∈ openCell N b, q t ≤ q s := by
  intro t ht s hs
  have hN := LLFPCond_aux_S3019_pos a
  have hba : ((a : ℕ) : ℝ) + 1 ≤ ((b : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hab
  have h1 : t ≤ s := by
    have : (((a : ℕ) : ℝ) + 1) / (N : ℝ) ≤ ((b : ℕ) : ℝ) / (N : ℝ) := div_le_div_of_nonneg_right hba hN.le
    exact ht.2.le.trans (this.trans hs.1.le)
  exact hmono (LLFPCond_aux_S3019_subset_unit a ht) (LLFPCond_aux_S3019_subset_unit b hs) h1

/-- **`LLFP-S3-020`, first inequality (contract-free).**  For a measurable `q`, monotone and integrable on `(0,1)`, every
`eps > 0`, every `N` and distinct cells `a ≠ b`:
`N^2 int_{C_a} int_{C_b} ell_eps(|q t - q s|) <= ell_eps(|N int_{C_a} q - N int_{C_b} q|)`. -/
theorem LLFPS3020_cells_jensen {q : ℝ → ℝ} (hq : Measurable q) (hmono : MonotoneOn q (Ioo (0 : ℝ) 1))
    (hqi : Integrable q (volume.restrict (Ioo (0 : ℝ) 1))) {ε : ℝ} (hε : 0 < ε) {N : ℕ} {a b : Fin N} (hab : a ≠ b) :
    (N : ℝ) ^ 2 * ∫ t in openCell N a, ∫ s in openCell N b, ell ε |q t - q s| ≤
      ell ε |(N : ℝ) * (∫ t in openCell N a, q t) - (N : ℝ) * ∫ s in openCell N b, q s| := by
  have hN := LLFPCond_aux_S3019_pos a
  refine LLFPS3020_jensen_pair hq hε hN measurableSet_Ioo measurableSet_Ioo
    (LLFPCond_aux_S3019_volume a) (LLFPCond_aux_S3019_volume b)
    (LLFPCond_aux_S3019_integrableOn a hqi) (LLFPCond_aux_S3019_integrableOn b hqi) ?_
  rcases lt_or_gt_of_ne hab with h | h
  · exact Or.inl (LLFPCond_aux_S3020_sign hmono h)
  · exact Or.inr (fun t ht s hs => LLFPCond_aux_S3020_sign hmono h s hs t ht)

end LiebLiniger.FixedPeriod.Conditional
