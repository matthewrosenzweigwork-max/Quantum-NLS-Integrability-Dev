/-
CONDITIONAL `LLFP-S2-023`, generic quantile-coordinate layer (support-only, no ledger credit; contract-free, mentions no
spectral object).  Frozen source `handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex` l.480-486
(`sp:eq:ratioidentityproof`): for an atomless-free statement we only use that `mu` is a Borel probability measure with
increasing quantile `q` (`q_* Leb|(0,1) = mu`, S2-009 generic layer):

* `(q x q)_* (Leb|(0,1) ⊗ Leb|(0,1)) = mu ⊗ mu`; hence for a measurable `T` with `T ∘ q = f` a.e. the quotient integral over
  `(0,1)^2` of `(f(t)-f(s))/(q(t)-q(s))` equals the integral of `(T(r)-T(s))/(r-s)` against `mu ⊗ mu`
  (`LLFPS2023_pullback`), together with integrability;
* for `mu = rho dr` (`rho` continuous, nonnegative) and `g` a.e.-strongly measurable:
  `int rho g dr = int_(0,1) g(q(t)) dt` and the corresponding integrability equivalence (`LLFPS2023_hilbert_pullback`).

Aux names `LLFPCond_aux_S2023_*`, headlines `LLFPS2023_*`.
-/
import LiebLiniger.FixedPeriod.Conditional.S2022Conditional

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

/-- Lebesgue probability on `(0,1)` is a probability measure. -/
instance LLFPCond_aux_S2023_prob_Ioo : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
  ⟨by simp⟩

section Generic

/-- The product of two copies of the quantile map pushes `Leb|(0,1) ⊗ Leb|(0,1)` to `mu ⊗ mu`. -/
theorem LLFPS2023_pair_map (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Measure.map (Prod.map (LLFPS2009Quantile μ) (LLFPS2009Quantile μ))
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) = μ.prod μ := by
  have hq := LLFPS2009_quantile_measurable μ
  rw [← Measure.map_prod_map _ _ hq hq, LLFPS2009_quantile_map]

/-- **Change of variables in quantile coordinates.**  If `T` is measurable, `T ∘ q = f` a.e. on `(0,1)` and the quotient
`(T(r)-T(s))/(r-s)` is `mu ⊗ mu`-integrable, then `(f(t)-f(s))/(q(t)-q(s))` is integrable on `(0,1)^2` (Lebesgue probability
on each factor) and has the same integral. -/
theorem LLFPS2023_pullback (μ : Measure ℝ) [IsProbabilityMeasure μ] {T f : ℝ → ℝ} (hT : Measurable T)
    (hTf : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), T (LLFPS2009Quantile μ t) = f t)
    (hint : Integrable (fun rs : ℝ × ℝ => (T rs.1 - T rs.2) / (rs.1 - rs.2)) (μ.prod μ)) :
    Integrable (fun ts : ℝ × ℝ => (f ts.1 - f ts.2) / (LLFPS2009Quantile μ ts.1 - LLFPS2009Quantile μ ts.2))
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) ∧
    ∫ ts : ℝ × ℝ, (f ts.1 - f ts.2) / (LLFPS2009Quantile μ ts.1 - LLFPS2009Quantile μ ts.2)
        ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) =
      ∫ rs : ℝ × ℝ, (T rs.1 - T rs.2) / (rs.1 - rs.2) ∂(μ.prod μ) := by
  have hq := LLFPS2009_quantile_measurable μ
  have hmap := LLFPS2023_pair_map μ
  have hQm : Measurable (fun rs : ℝ × ℝ => (T rs.1 - T rs.2) / (rs.1 - rs.2)) :=
    ((hT.comp measurable_fst).sub (hT.comp measurable_snd)).div (measurable_fst.sub measurable_snd)
  have hae : (fun ts : ℝ × ℝ => (f ts.1 - f ts.2) / (LLFPS2009Quantile μ ts.1 - LLFPS2009Quantile μ ts.2)) =ᵐ[
      (volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))]
      ((fun rs : ℝ × ℝ => (T rs.1 - T rs.2) / (rs.1 - rs.2)) ∘
        Prod.map (LLFPS2009Quantile μ) (LLFPS2009Quantile μ)) := by
    have h1 : ∀ᵐ ts ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))),
        T (LLFPS2009Quantile μ ts.1) = f ts.1 := Measure.quasiMeasurePreserving_fst.ae hTf
    have h2 : ∀ᵐ ts ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))),
        T (LLFPS2009Quantile μ ts.2) = f ts.2 := Measure.quasiMeasurePreserving_snd.ae hTf
    filter_upwards [h1, h2] with ts a b
    simp only [Function.comp, Prod.map, a, b]
  have hint2 : Integrable (fun rs : ℝ × ℝ => (T rs.1 - T rs.2) / (rs.1 - rs.2))
      (Measure.map (Prod.map (LLFPS2009Quantile μ) (LLFPS2009Quantile μ))
        ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1)))) := by
    rw [hmap]; exact hint
  refine ⟨?_, ?_⟩
  · refine Integrable.congr ?_ hae.symm
    exact (integrable_map_measure hQm.aestronglyMeasurable (hq.prodMap hq).aemeasurable).1 hint2
  · have h := integral_map (hq.prodMap hq).aemeasurable
      (f := fun rs : ℝ × ℝ => (T rs.1 - T rs.2) / (rs.1 - rs.2))
      (by rw [hmap]; exact hQm.aestronglyMeasurable)
    rw [hmap] at h
    rw [integral_congr_ae hae]
    exact h.symm

/-- **Single quantile pushforward for a density.**  For `rho` continuous and nonnegative with `rho dr = mu` a probability measure
and `g` a.e.-strongly measurable: `int rho g dr = int_(0,1) g(q(t)) dt`, with the integrability equivalence. -/
theorem LLFPS2023_hilbert_pullback {ρ : ℝ → ℝ} (hρ0 : ∀ r, 0 ≤ ρ r) (hρc : Continuous ρ)
    (μ : Measure ℝ) (hμ : μ = volume.withDensity fun r => ENNReal.ofReal (ρ r)) [IsProbabilityMeasure μ]
    {g : ℝ → ℝ} (hg : AEStronglyMeasurable g volume) :
    (Integrable (fun r => ρ r * g r) ↔
      Integrable (fun t => g (LLFPS2009Quantile μ t)) (volume.restrict (Ioo (0 : ℝ) 1))) ∧
    ∫ r, ρ r * g r = ∫ t in Ioo (0 : ℝ) 1, g (LLFPS2009Quantile μ t) := by
  have hq := LLFPS2009_quantile_measurable μ
  have hmap := LLFPS2009_quantile_map μ
  obtain ⟨hiff, hval⟩ := LLFPCond_aux_S2003_withDensity_integral hρ0 hρc g
  rw [← hμ] at hiff hval
  have hgμ : AEStronglyMeasurable g (Measure.map (LLFPS2009Quantile μ) (volume.restrict (Ioo (0 : ℝ) 1))) := by
    rw [hmap, hμ]; exact hg.mono_ac (withDensity_absolutelyContinuous _ _)
  have hI := integrable_map_measure hgμ hq.aemeasurable
  rw [hmap] at hI
  refine ⟨hiff.symm.trans hI, ?_⟩
  have hV := integral_map hq.aemeasurable hgμ
  rw [hmap] at hV
  rw [← hval, hV]

end Generic

end LiebLiniger.FixedPeriod.Conditional
