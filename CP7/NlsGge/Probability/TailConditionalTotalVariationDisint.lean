import Mathlib

/-! PB-20 disintegration identity (owned by the PB-20 worker; generic helper, not the main theorem).
L1: for a standard Borel Ω with probability P, a Borel map `Yn : Ω → E'`, a measurable `h : Ω → ℝ≥0∞` and a
Borel set `B ⊆ E'`, the regular conditional law `R := condDistrib id Yn P` satisfies
`∫⁻_{Yn⁻¹B} (∫⁻ h dR(Yn ω)) dP = ∫⁻_{Yn⁻¹B} h dP`. It is the set-integral form of the disintegration of `P`
along `Yn` (Mathlib `compProd_map_condDistrib`), and it is the only use of `condDistrib` in the PB-20 main proof
that needs ℝ≥0∞ integrals. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace NlsGge.Probability

theorem lintegral_condDistrib_setLIntegral {Ω E' : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    [Nonempty Ω] [MeasurableSpace E'] [StandardBorelSpace E'] (P : Measure Ω) [IsProbabilityMeasure P]
    (Yn : Ω → E') (hYn : Measurable Yn) (h : Ω → ℝ≥0∞) (hh : Measurable h)
    {B : Set E'} (hB : MeasurableSet B) :
    ∫⁻ ω in Yn ⁻¹' B, (∫⁻ ω', h ω' ∂(condDistrib (fun ω : Ω => ω) Yn P (Yn ω))) ∂P
      = ∫⁻ ω in Yn ⁻¹' B, h ω ∂P := by
  set R : Kernel E' Ω := condDistrib (fun ω : Ω => ω) Yn P with hR
  have hJ : (P.map Yn) ⊗ₘ R = P.map (fun a => (Yn a, a)) :=
    compProd_map_condDistrib hYn.aemeasurable measurable_id.aemeasurable
  -- the integrand on E' × Ω: `h` on the `B`-fibres
  set F : E' × Ω → ℝ≥0∞ := fun z => (Prod.fst ⁻¹' B).indicator (fun z => h z.2) z with hF
  have hFm : Measurable F := by
    refine Measurable.indicator (hh.comp measurable_snd) ?_
    exact measurable_fst hB
  have hmapm : Measurable (fun a : Ω => (Yn a, a)) := hYn.prodMk measurable_id
  -- left side: integrate `F` against the disintegrated law
  have hL : ∫⁻ z, F z ∂((P.map Yn) ⊗ₘ R) = ∫⁻ ω in Yn ⁻¹' B, h ω ∂P := by
    rw [hJ, lintegral_map hFm hmapm]
    rw [← lintegral_indicator (hYn hB)]
    refine lintegral_congr fun ω => ?_
    by_cases hy : Yn ω ∈ B
    · exact (Set.indicator_of_mem (show (Yn ω, ω) ∈ Prod.fst ⁻¹' B from hy) _).trans
        (Set.indicator_of_mem (show ω ∈ Yn ⁻¹' B from hy) h).symm
    · exact (Set.indicator_of_notMem (show (Yn ω, ω) ∉ Prod.fst ⁻¹' B from hy) _).trans
        (Set.indicator_of_notMem (show ω ∉ Yn ⁻¹' B from hy) h).symm
  -- right side: the inner integral is the indicator of `B` times the regular average of `h`
  have hR' : ∫⁻ z, F z ∂((P.map Yn) ⊗ₘ R)
      = ∫⁻ y in B, (∫⁻ ω', h ω' ∂(R y)) ∂(P.map Yn) := by
    rw [Measure.lintegral_compProd hFm, ← lintegral_indicator hB]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ B
    · simp [hF, hy, Set.indicator_of_mem]
    · simp [hF, hy, Set.indicator_of_notMem]
  have hgm : Measurable (fun y : E' => ∫⁻ ω', h ω' ∂(R y)) :=
    hh.lintegral_kernel
  exact (setLIntegral_map hB hgm hYn).symm.trans (hR'.symm.trans hL)

end NlsGge.Probability
