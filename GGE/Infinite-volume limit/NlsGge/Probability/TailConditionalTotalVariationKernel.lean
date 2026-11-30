import Mathlib
import NlsGge.Probability.TailConditionalTotalVariationConv

/-! PB-20 checkpoint (owned by the PB-20 worker; not the main theorem).
Kernel construction for step (b). Given a regular law `R : Kernel Y Ω` (PB-09 with U = id) and the PB-16 density
`k : E0 → E → ℝ≥0∞` of K0 (through `Y0 : Ω → E0`), define the averaged density
`kn y x = ∫ k(Y0 ω', x) dR(y)(ω')` and the Markov kernel `knKernel y = p.withDensity (knDens y)`.
Normalization: `knDens y x = kn y x` on the fibres where `∫ kn(y,·) dp = 1` and `1` elsewhere, so every fibre is a
probability measure without an almost-everywhere argument. -/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Classical

namespace NlsGge.Probability

noncomputable section

variable {Ω Y E0 E : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace E0] [MeasurableSpace E]

/-- Averaged density `kn y x = ∫ k(Y0 ω', x) dR(y)(ω')`. -/
def knAvg (R : Kernel Y Ω) (Y0 : Ω → E0) (k : E0 → E → ℝ≥0∞) : Y → E → ℝ≥0∞ :=
  fun y x => ∫⁻ ω', k (Y0 ω') x ∂(R y)

/-- Fibres on which the averaged density integrates to one. -/
def knGood (p : Measure E) (kn : Y → E → ℝ≥0∞) : Set Y :=
  {y | ∫⁻ x, kn y x ∂p = 1}

/-- Normalized density: `kn` on good fibres and `1` elsewhere. -/
def knDens (p : Measure E) (kn : Y → E → ℝ≥0∞) : Y → E → ℝ≥0∞ :=
  fun y x => if y ∈ knGood p kn then kn y x else 1

/-- The candidate kernel `K_n(y) = p.withDensity (knDens y)`. -/
def knKernel (p : Measure E) [IsProbabilityMeasure p] (kn : Y → E → ℝ≥0∞) : Kernel Y E :=
  (Kernel.const Y p).withDensity (knDens p kn)

lemma knAvg_uncurry_measurable {R : Kernel Y Ω} [IsMarkovKernel R] {Y0 : Ω → E0} (hY0 : Measurable Y0)
    {k : E0 → E → ℝ≥0∞} (hk : Measurable (Function.uncurry k)) :
    Measurable (Function.uncurry (knAvg R Y0 k)) := by
  have hF : Measurable (fun q : Ω × E => k (Y0 q.1) q.2) :=
    hk.comp ((hY0.comp measurable_fst).prodMk measurable_snd)
  exact kernel_average_measurable R (fun ω' x => k (Y0 ω') x) hF

lemma knGood_measurableSet {p : Measure E} [IsProbabilityMeasure p] {kn : Y → E → ℝ≥0∞}
    (hkn : Measurable (Function.uncurry kn)) : MeasurableSet (knGood p kn) :=
  (hkn.lintegral_prod_right' (ν := p) (f := Function.uncurry kn)) (measurableSet_singleton 1)

lemma knDens_measurable {p : Measure E} [IsProbabilityMeasure p] {kn : Y → E → ℝ≥0∞}
    (hkn : Measurable (Function.uncurry kn)) : Measurable (Function.uncurry (knDens p kn)) := by
  have hS := knGood_measurableSet (p := p) hkn
  have hS' : MeasurableSet {q : Y × E | q.1 ∈ knGood p kn} := hS.preimage measurable_fst
  exact Measurable.ite hS' hkn measurable_const

lemma knDens_lintegral_one {p : Measure E} [IsProbabilityMeasure p] (kn : Y → E → ℝ≥0∞) (y : Y) :
    ∫⁻ x, knDens p kn y x ∂p = 1 := by
  by_cases hy : y ∈ knGood p kn
  · have hy' : ∫⁻ x, kn y x ∂p = 1 := hy
    simp only [knDens, if_pos hy]
    exact hy'
  · simp only [knDens, if_neg hy]
    simp

lemma knKernel_isMarkov {p : Measure E} [IsProbabilityMeasure p] {kn : Y → E → ℝ≥0∞}
    (hkn : Measurable (Function.uncurry kn)) : IsMarkovKernel (knKernel p kn) := by
  refine ⟨fun y => ?_⟩
  have hf : Measurable (Function.uncurry (knDens p kn)) := knDens_measurable hkn
  rw [knKernel, Kernel.withDensity_apply _ hf, Kernel.const_apply]
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact knDens_lintegral_one kn y

lemma knKernel_apply {p : Measure E} [IsProbabilityMeasure p] {kn : Y → E → ℝ≥0∞}
    (hkn : Measurable (Function.uncurry kn)) (y : Y) {A : Set E} (hA : MeasurableSet A) :
    knKernel p kn y A = ∫⁻ x in A, knDens p kn y x ∂p := by
  have hf : Measurable (Function.uncurry (knDens p kn)) := knDens_measurable hkn
  rw [knKernel, Kernel.withDensity_apply' _ hf]
  simp

end

end NlsGge.Probability
