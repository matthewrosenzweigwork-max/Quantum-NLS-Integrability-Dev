import LiebLiniger.FixedPeriod.UnitHeightPVCandidate
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Exact negative dilation of the actual unit spectral height. This is an
analytic intermediate: identification of its literal density with the source
inverse-Birkhoff field remains a separate same-field period realization. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
open NlsGge.SpectralFoundations NlsGge.Pilot NlsGge.Analysis

namespace LiebLiniger.FixedPeriod.Spectral

private lemma height_truncation_integrable {f : ℝ → ℝ}
    (hf : Integrable f) (hc : Continuous f) (r : ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun t => f t / (r - t)) {t : ℝ | δ < |t - r|} := by
  refine (hf.abs.div_const δ).integrableOn.mono'
    ((hc.measurable.div (measurable_const.sub measurable_id)).aestronglyMeasurable.restrict) ?_
  filter_upwards [ae_restrict_mem (measurableSet_lt measurable_const (by fun_prop))] with t ht
  rw [Real.norm_eq_abs, abs_div, abs_sub_comm r t]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hδ ht.le

/-- The negative dilation reverses orientation. Its absolute Jacobian cancels
the denominator dilation, leaving the exact negative `1/(π M)` coefficient.
The integrability assertions are established before using substitution. -/
theorem reflectedHeight_truncated_integral (u : PhysicalL2)
    (hu : SobolevSquareSummable 1 (physicalFourier u))
    (L M : ℝ) (hL : 0 < L) (hM : 0 < M) (r δ : ℝ) (hδ : 0 < δ) :
    let ρ : ℝ → ℝ := fun s => actualGapHeightE02_38 u (-L * s / 2) / (Real.pi * M)
    let x : ℝ := -L * r / 2
    IntegrableOn (fun s => ρ s / (r - s)) {s : ℝ | δ < |s - r|} ∧
      (∫ s in {s : ℝ | δ < |s - r|}, ρ s / (r - s)) =
        -(1 / (Real.pi * M)) *
          (∫ t in {t : ℝ | L * δ / 2 < |t - x|}, actualGapHeightE02_38 u t / (x - t)) := by
  let ρ : ℝ → ℝ := fun s => actualGapHeightE02_38 u (-L * s / 2) / (Real.pi * M)
  let a : ℝ := -L / 2
  let x : ℝ := -L * r / 2
  let S : Set ℝ := {t | L * δ / 2 < |t - x|}
  let T : Set ℝ := {s | δ < |s - r|}
  let F : ℝ → ℝ := S.indicator (fun t => actualGapHeightE02_38 u t / (x - t))
  have ha : a < 0 := by dsimp [a]; linarith
  have hane : a ≠ 0 := ne_of_lt ha
  have hS : MeasurableSet S := measurableSet_lt measurable_const (by fun_prop)
  have hT : MeasurableSet T := measurableSet_lt measurable_const (by fun_prop)
  have hv : Integrable (actualGapHeightE02_38 u) :=
    (actualGapHeight_integral_eq_normSq_E02_38 u hu).1
  have hδ' : 0 < L * δ / 2 := div_pos (mul_pos hL hδ) (by norm_num)
  have hcut := height_truncation_integrable hv (continuous_actualGapHeightE02_38 u) x hδ'
  have hFI : Integrable F := (integrable_indicator_iff hS).2 hcut
  have hpoint : T.indicator (fun s => ρ s / (r - s)) =
      (fun s => (a / (Real.pi * M)) * F (a * s)) := by
    funext s
    have hnorm : |a * s - x| = (L / 2) * |s - r| := by
      have heq : a * s - x = a * (s - r) := by dsimp [a, x]; ring
      rw [heq, abs_mul, abs_of_neg ha]
      congr 1
      dsimp [a]
      ring
    have hs : L * δ / 2 < |a * s - x| ↔ δ < |s - r| := by
      rw [hnorm]
      rw [show L * δ / 2 = (L / 2) * δ by ring]
      exact mul_lt_mul_iff_of_pos_left (div_pos hL (by norm_num : (0 : ℝ) < 2))
    change (if δ < |s - r| then ρ s / (r - s) else 0) =
      (a / (Real.pi * M)) *
        (if L * δ / 2 < |a * s - x| then actualGapHeightE02_38 u (a * s) / (x - a * s) else 0)
    by_cases ht : δ < |s - r|
    · rw [if_pos ht, if_pos (hs.mpr ht)]
      have hrs : r - s ≠ 0 :=
        sub_ne_zero.mpr (sub_ne_zero.mp (abs_pos.mp (hδ.trans ht))).symm
      have hden : x - a * s = a * (r - s) := by dsimp [a, x]; ring
      have has : -L * s / 2 = a * s := by dsimp [a]; ring
      dsimp only [ρ]
      rw [has, hden]
      field_simp [hane, hrs, Real.pi_ne_zero, ne_of_gt hM]
      <;> ring
    · rw [if_neg ht, if_neg (mt hs.mp ht), mul_zero]
  have hHI : Integrable (T.indicator (fun s => ρ s / (r - s))) := by
    rw [hpoint]
    exact (hFI.comp_mul_left' hane).const_mul _
  have hH : IntegrableOn (fun s => ρ s / (r - s)) T :=
    (integrable_indicator_iff hT).1 hHI
  refine ⟨hH, ?_⟩
  have hcancel : (a / (Real.pi * M)) * |a⁻¹| = -(1 / (Real.pi * M)) := by
    rw [abs_of_neg (inv_neg''.mpr ha)]
    field_simp [hane, Real.pi_ne_zero, ne_of_gt hM]
    <;> ring
  calc
    (∫ s in T, ρ s / (r - s)) = ∫ s, T.indicator (fun s => ρ s / (r - s)) s :=
      (integral_indicator hT).symm
    _ = ∫ s, (a / (Real.pi * M)) * F (a * s) := by rw [hpoint]
    _ = (a / (Real.pi * M)) * (|a⁻¹| * ∫ t, F t) := by
      rw [integral_const_mul, Measure.integral_comp_mul_left, smul_eq_mul]
    _ = -(1 / (Real.pi * M)) * ∫ t, F t := by rw [← mul_assoc, hcancel]
    _ = -(1 / (Real.pi * M)) *
        (∫ t in S, actualGapHeightE02_38 u t / (x - t)) := by
      rw [show (∫ t, F t) = ∫ t in S, actualGapHeightE02_38 u t / (x - t) from
        integral_indicator hS]

/-- The actual full-height PV transports to the literal reflected density with
its source coefficient and sign. No existence of a PV is a caller premise. -/
theorem reflectedHeight_principal_value (u : PhysicalL2)
    (hu : SobolevSquareSummable 1 (physicalFourier u))
    (L M : ℝ) (hL : 0 < L) (hM : 0 < M) (r : ℝ) :
    let ρ : ℝ → ℝ := fun s => actualGapHeightE02_38 u (-L * s / 2) / (Real.pi * M)
    Tendsto (fun δ : ℝ => ∫ s in {s : ℝ | δ < |s - r|}, ρ s / (r - s))
      (𝓝[>] 0)
      (𝓝 ((actualQuasimomentumRealPartE02_38 u (-L * r / 2) - (-L * r / 2)) / M)) := by
  obtain ⟨h, hpv, hh⟩ := LLFPUnitHeightPVCandidate.unit_height_principal_value u hu (-L * r / 2)
  have hd0 : Tendsto (fun δ : ℝ => L * δ / 2) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have hc : Continuous (fun δ : ℝ => L * δ / 2) := by fun_prop
    simpa only [mul_zero, zero_div] using hc.tendsto (0 : ℝ)
  have hd : Tendsto (fun δ : ℝ => L * δ / 2) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hd0.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact div_pos (mul_pos hL hδ) (by norm_num)
  have hlim := (hpv.comp hd).const_mul (-(1 / (Real.pi * M)))
  have heq : (fun δ : ℝ =>
      ∫ s in {s : ℝ | δ < |s - r|},
        (actualGapHeightE02_38 u (-L * s / 2) / (Real.pi * M)) / (r - s)) =ᶠ[𝓝[>] 0]
      (fun δ : ℝ => -(1 / (Real.pi * M)) *
        (∫ t in {t : ℝ | L * δ / 2 < |t - (-L * r / 2)|},
          actualGapHeightE02_38 u t / ((-L * r / 2) - t))) := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact (reflectedHeight_truncated_integral u hu L M hL hM r δ hδ).2
  have hvalue : -(1 / (Real.pi * M)) * h =
      (actualQuasimomentumRealPartE02_38 u (-L * r / 2) - (-L * r / 2)) / M := by
    rw [hh]
    field_simp [Real.pi_ne_zero, ne_of_gt hM]
    <;> ring
  rw [hvalue] at hlim
  exact hlim.congr' heq.symm

end LiebLiniger.FixedPeriod.Spectral
