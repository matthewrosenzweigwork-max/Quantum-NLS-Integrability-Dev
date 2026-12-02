/-
`LLFP-S3-020` (support-only, not rooted, no ledger credit), CONTRACT-FREE logarithm layer: the second inequality of
`sp:lem:recovery` (source l.556-564),
`N^2 int_{C_a} int_{C_b} ell_eps(|q(t) - q(s)|) >= N^2 int_{C_a} int_{C_b} log|q(t) - q(s)|`,
and the integrability of `log|q(t) - q(s)|` on `(0,1)^2` that makes it meaningful ("The logarithm is absolutely integrable").

* `LLFPS3020_log_le_ell_cells`: for an atomless Borel probability measure `mu` with integrable quantile `q` and `log|q(t) - q(s)|`
  integrable on `(0,1)^2`: `ell_eps >= log` holds off the collision set `{q t = q s}` (accepted `log_le_ell`, `r > 0`), which is null
  by `LLFPS2022_quantile_pair_null` (atomlessness; the contract-free generic S2-022 statement).  At collisions Lean's `log 0 = 0`
  exceeds `ell_eps(0) = log eps - 1` for `eps < e`, so the null set is genuinely needed.
* `LLFPS3020_log_integrable`: if `mu = rho dr` with `rho` measurable, nonnegative, bounded, of mass one, and `q in L^2(0,1)`,
  then `log|q(t) - q(s)|` is integrable on `(0,1)^2`.  Positive part: `max 0 (log|x - y|) <= 2 x^2 + 2 y^2` (accepted
  `positive_log_pair_bound`, S2-005).  Negative part: push `Leb|(0,1)^{otimes 2}` forward under `q x q` to `mu otimes mu`
  (`LLFPS2009_quantile_map`) and use the accepted bounded-density estimate `density_negative_log_product_finite` (S2-004).
No contract field.  Names `LLFPS3020_*`, aux `LLFPCond_aux_S3020_*`.
-/
import LiebLiniger.FixedPeriod.Conditional.S3020Core
import LiebLiniger.FixedPeriod.Conditional.S2022Conditional
import LiebLiniger.FixedPeriod.Spectral.NegativeLogDensity
import LiebLiniger.FixedPeriod.Spectral.ExtendedLogFunctional

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set Filter
open LiebLiniger.FixedPeriod
open LiebLiniger.FixedPeriod.CellAveragingCandidate
open scoped ENNReal NNReal

theorem LLFPCond_aux_S3020_volume_lt_top {N : ℕ} (i : Fin N) : volume (openCell N i) < ∞ := by
  rw [LLFPCond_aux_S3019_volume]; exact ENNReal.ofReal_lt_top

/-- **`LLFP-S3-020`, second inequality (contract-free generic).** -/
theorem LLFPS3020_log_le_ell_cells (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hqi : Integrable (LLFPS2009Quantile μ) (volume.restrict (Ioo (0 : ℝ) 1)))
    (hlog : Integrable (fun z : ℝ × ℝ => Real.log |LLFPS2009Quantile μ z.1 - LLFPS2009Quantile μ z.2|)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))))
    {ε : ℝ} (hε : 0 < ε) {N : ℕ} (a b : Fin N) :
    ∫ t in openCell N a, ∫ s in openCell N b, Real.log |LLFPS2009Quantile μ t - LLFPS2009Quantile μ s| ≤
      ∫ t in openCell N a, ∫ s in openCell N b, ell ε |LLFPS2009Quantile μ t - LLFPS2009Quantile μ s| := by
  set Q := LLFPS2009Quantile μ with hQdef
  have hQ : Measurable Q := LLFPS2009_quantile_measurable μ
  have hle : (volume.restrict (openCell N a)).prod (volume.restrict (openCell N b)) ≤
      (volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1)) :=
    Measure.prod_mono (Measure.restrict_mono (LLFPCond_aux_S3019_subset_unit a) le_rfl)
      (Measure.restrict_mono (LLFPCond_aux_S3019_subset_unit b) le_rfl)
  have hlogν : Integrable (fun z : ℝ × ℝ => Real.log |Q z.1 - Q z.2|)
      ((volume.restrict (openCell N a)).prod (volume.restrict (openCell N b))) := hlog.mono_measure hle
  have hellν : Integrable (fun z : ℝ × ℝ => ell ε |Q z.1 - Q z.2|)
      ((volume.restrict (openCell N a)).prod (volume.restrict (openCell N b))) :=
    LLFPS3020_ell_integrable hQ hε (LLFPCond_aux_S3019_integrableOn a hqi) (LLFPCond_aux_S3019_integrableOn b hqi)
      (LLFPCond_aux_S3020_volume_lt_top a) (LLFPCond_aux_S3020_volume_lt_top b)
  have hnull : ∀ᵐ z ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))), Q z.1 ≠ Q z.2 := by
    have h := LLFPS2022_quantile_pair_null μ
    rw [ae_iff]
    simpa using h
  have hae : (fun z : ℝ × ℝ => Real.log |Q z.1 - Q z.2|) ≤ᵐ[(volume.restrict (openCell N a)).prod
      (volume.restrict (openCell N b))] fun z : ℝ × ℝ => ell ε |Q z.1 - Q z.2| := by
    filter_upwards [ae_mono hle hnull] with z hz
    exact log_le_ell hε (abs_pos.2 (sub_ne_zero.2 hz))
  have e1 := integral_prod (fun z : ℝ × ℝ => Real.log |Q z.1 - Q z.2|) hlogν
  have e2 := integral_prod (fun z : ℝ × ℝ => ell ε |Q z.1 - Q z.2|) hellν
  have := integral_mono_ae hlogν hellν hae
  rw [e1, e2] at this
  exact this

theorem LLFPCond_aux_S3020_pos_sub_neg (x : ℝ) : max 0 x - max 0 (-x) = x := by
  rcases le_total 0 x with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonpos.2 h)]; ring
  · rw [max_eq_left h, max_eq_right (neg_nonneg.2 h)]; ring

theorem LLFPCond_aux_S3020_ofReal_max (y : ℝ) : ENNReal.ofReal (max 0 y) = ENNReal.ofReal y := by
  rcases le_total 0 y with h | h
  · rw [max_eq_right h]
  · rw [max_eq_left h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]

/-- **Integrability of `log|q(t) - q(s)|` on `(0,1)^2`** for `mu = rho dr` with a bounded probability density and `q in L^2(0,1)`. -/
theorem LLFPS3020_log_integrable (ρ : ℝ → ℝ) (hρm : Measurable ρ) (hρi : Integrable ρ) (B : ℝ≥0)
    (hρpos : ∀ r, 0 ≤ ρ r) (hρB : ∀ r, ρ r ≤ B) (hρmass : ∫ r, ρ r = 1)
    (μ : Measure ℝ) (hμ : μ = volume.withDensity fun r => ENNReal.ofReal (ρ r)) [IsProbabilityMeasure μ]
    (hq2 : MemLp (LLFPS2009Quantile μ) 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    Integrable (fun z : ℝ × ℝ => Real.log |LLFPS2009Quantile μ z.1 - LLFPS2009Quantile μ z.2|)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
  set Q := LLFPS2009Quantile μ with hQdef
  have hQ : Measurable Q := LLFPS2009_quantile_measurable μ
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  set ν01 := (volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1)) with hν01
  have hdiff : Measurable (fun z : ℝ × ℝ => |Q z.1 - Q z.2|) :=
    continuous_abs.measurable.comp ((hQ.comp measurable_fst).sub (hQ.comp measurable_snd))
  have hmeas : Measurable (fun z : ℝ × ℝ => Real.log |Q z.1 - Q z.2|) := Real.measurable_log.comp hdiff
  -- positive part
  have hQ2 : Integrable (fun x => Q x ^ 2) (volume.restrict (Ioo (0 : ℝ) 1)) := hq2.integrable_sq
  have hdom : Integrable (fun z : ℝ × ℝ => 2 * Q z.1 ^ 2 + 2 * Q z.2 ^ 2) ν01 :=
    ((hQ2.comp_fst _).const_mul 2).add ((hQ2.comp_snd _).const_mul 2)
  have hpos : Integrable (fun z : ℝ × ℝ => max 0 (Real.log |Q z.1 - Q z.2|)) ν01 := by
    refine hdom.mono' (measurable_const.max hmeas).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact VariationalLimitCandidate.positive_log_pair_bound (Q z.1) (Q z.2)
  -- negative part
  have hneg : Integrable (fun z : ℝ × ℝ => max 0 (-Real.log |Q z.1 - Q z.2|)) ν01 := by
    have hnm : Measurable (fun z : ℝ × ℝ => max 0 (-Real.log |Q z.1 - Q z.2|)) :=
      measurable_const.max hmeas.neg
    refine (lintegral_ofReal_ne_top_iff_integrable (f := fun z : ℝ × ℝ => max 0 (-Real.log |Q z.1 - Q z.2|))
      hnm.aestronglyMeasurable (Eventually.of_forall fun z => le_max_left _ _)).1 ?_
    have hKm : Measurable (fun w : ℝ × ℝ => ENNReal.ofReal (-Real.log |w.1 - w.2|)) :=
      (Real.measurable_log.comp (continuous_abs.measurable.comp (measurable_fst.sub measurable_snd))).neg.ennreal_ofReal
    have hf : Measurable (fun r : ℝ => ENNReal.ofReal (ρ r)) := hρm.ennreal_ofReal
    have hprod : Measure.map (Prod.map Q Q) ν01 = μ.prod μ := by
      rw [← Measure.map_prod_map _ _ hQ hQ, LLFPS2009_quantile_map μ]
    have h1 : ∫⁻ z, ENNReal.ofReal (max 0 (-Real.log |Q z.1 - Q z.2|)) ∂ν01 =
        ∫⁻ w, ENNReal.ofReal (-Real.log |w.1 - w.2|) ∂(μ.prod μ) := by
      rw [← hprod, lintegral_map hKm (hQ.prodMap hQ)]
      simp only [Prod.map_fst, Prod.map_snd, LLFPCond_aux_S3020_ofReal_max]
    have h2 : μ.prod μ = (volume.prod volume).withDensity (fun z : ℝ × ℝ => ENNReal.ofReal (ρ z.1) * ENNReal.ofReal (ρ z.2)) := by
      rw [hμ]; exact prod_withDensity hf hf
    have h3 : ∫⁻ w, ENNReal.ofReal (-Real.log |w.1 - w.2|) ∂(μ.prod μ) =
        ∫⁻ w, (ENNReal.ofReal (ρ w.1) * ENNReal.ofReal (ρ w.2)) * ENNReal.ofReal (-Real.log |w.1 - w.2|)
          ∂(volume.prod volume) := by
      have hmul : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (ρ z.1) * ENNReal.ofReal (ρ z.2)) :=
        (hf.comp measurable_fst).mul (hf.comp measurable_snd)
      rw [h2, lintegral_withDensity_eq_lintegral_mul _ hmul hKm]
      rfl
    have hfin := NegativeLogDensityCandidate.density_negative_log_product_finite hρi B
      (Eventually.of_forall hρpos) (Eventually.of_forall hρB) hρmass
    have h4 : ∫⁻ w, (ENNReal.ofReal (ρ w.1) * ENNReal.ofReal (ρ w.2)) * ENNReal.ofReal (-Real.log |w.1 - w.2|)
          ∂(volume.prod volume) ≤
        ∫⁻ z : ℝ × ℝ, ((if z.1 = z.2 then (⊤ : ℝ≥0∞) else ENNReal.ofReal (-Real.log |z.1 - z.2|)) *
          ENNReal.ofReal (ρ z.2)) * ENNReal.ofReal (ρ z.1) ∂(volume.prod volume) := by
      refine lintegral_mono fun w => ?_
      by_cases h : w.1 = w.2
      · simp [h]
      · simp only [h, ↓reduceIte]
        exact le_of_eq (by ring)
    rw [h1, h3]
    exact (lt_of_le_of_lt h4 hfin).ne
  have : (fun z : ℝ × ℝ => Real.log |Q z.1 - Q z.2|) =
      fun z : ℝ × ℝ => max 0 (Real.log |Q z.1 - Q z.2|) - max 0 (-Real.log |Q z.1 - Q z.2|) :=
    funext fun z => (LLFPCond_aux_S3020_pos_sub_neg _).symm
  rw [this]
  exact hpos.sub hneg

end LiebLiniger.FixedPeriod.Conditional
