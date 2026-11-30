import Mathlib
import NlsGge.Probability.TotalVariation

/-! Formal statement. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace NlsGge.Probability

/-- Total variation is invariant under a measurable equivalence (applied to both laws). -/
lemma probabilityTV_map_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    probabilityTV (μ.map e) (ν.map e) = probabilityTV μ ν := by
  haveI : Nonempty {D : Set α // MeasurableSet D} := ⟨⟨∅, MeasurableSet.empty⟩⟩
  haveI : Nonempty {D : Set β // MeasurableSet D} := ⟨⟨∅, MeasurableSet.empty⟩⟩
  apply le_antisymm
  · unfold probabilityTV
    refine ciSup_le fun D => ?_
    simp only [Measure.real, Measure.map_apply e.measurable D.2]
    exact abs_real_sub_le_probabilityTV μ ν (e.measurable D.2)
  · unfold probabilityTV
    refine ciSup_le fun D => ?_
    have hD' : MeasurableSet (e.symm ⁻¹' D.1) := e.symm.measurable D.2
    have key := abs_real_sub_le_probabilityTV (μ.map e) (ν.map e) hD'
    have hpre : e ⁻¹' (e.symm ⁻¹' D.1) = D.1 := by
      ext x; simp
    simp only [Measure.real, Measure.map_apply e.measurable hD', hpre] at key
    exact key

/-- Congruence of total variation in both measures (instances are propositional). -/
lemma probabilityTV_congr' {α : Type*} [MeasurableSpace α] {μ μ' ν ν' : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ν'] (h1 : μ = μ') (h2 : ν = ν') :
    probabilityTV μ ν = probabilityTV μ' ν' := by
  subst h1; subst h2; rfl

/-- PB-01 (node statement): conditional total-variation identity for an arbitrary regular conditional law
`K` of `X` given `Y`. The hypothesis `hK` is the defining property of a regular conditional law: the joint law
of `(Y, X)` is the law of `Y` disintegrated along `K`. No absolute continuity is assumed. -/
theorem conditional_tv_identity {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [StandardBorelSpace X] [StandardBorelSpace Y]
    (P : Measure Ω) [IsProbabilityMeasure P] (Xr : Ω → X) (Yr : Ω → Y)
    (hXr : Measurable Xr) (hYr : Measurable Yr)
    (K : Kernel Y X) [IsMarkovKernel K]
    (hK : P.map (fun ω => (Yr ω, Xr ω)) = (P.map Yr) ⊗ₘ K) :
    Measurable (fun y => probabilityTV (K y) (P.map Xr)) ∧
    probabilityTV (P.map fun ω => (Xr ω, Yr ω)) ((P.map Xr).prod (P.map Yr)) =
      ∫ y, probabilityTV (K y) (P.map Xr) ∂(P.map Yr) := by
  have hJ : P.map (fun ω => (Xr ω, Yr ω)) = ((P.map Yr) ⊗ₘ K).map Prod.swap := by
    have h1 : P.map (fun ω => (Xr ω, Yr ω)) = (P.map (fun ω => (Yr ω, Xr ω))).map Prod.swap := by
      rw [Measure.map_map measurable_swap (hYr.prodMk hXr)]
      rfl
    rw [h1, hK]
  have hprod : (P.map Xr).prod (P.map Yr) =
      ((P.map Yr) ⊗ₘ Kernel.const Y (P.map Xr)).map Prod.swap := by
    rw [Measure.compProd_const, Measure.prod_swap]
  have hTV := totalVariation_jointKernels (P.map Yr) K (Kernel.const Y (P.map Xr))
  simp only [Kernel.const_apply] at hTV
  refine ⟨hTV.1, ?_⟩
  have hswap := probabilityTV_map_measurableEquiv (MeasurableEquiv.prodComm)
    ((P.map Yr) ⊗ₘ K) ((P.map Yr) ⊗ₘ Kernel.const Y (P.map Xr))
  refine (probabilityTV_congr' hJ hprod).trans ?_
  refine hswap.trans ?_
  exact hTV.2

/-- Canonical helper: the identity for Mathlib's canonical version `condDistrib Xr Yr P` of the regular conditional
law (it satisfies the defining property `hK` by `compProd_map_condDistrib`). Requires `Nonempty X` for the
probability instance of `condDistrib`, derived from `P` and `Xr`. -/
theorem conditional_tv_identity_canonical {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [StandardBorelSpace X] [StandardBorelSpace Y]
    (P : Measure Ω) [IsProbabilityMeasure P] (Xr : Ω → X) (Yr : Ω → Y)
    (hXr : Measurable Xr) (hYr : Measurable Yr) :
    letI : Nonempty X := ⟨Xr (nonempty_of_isProbabilityMeasure P).some⟩
    Measurable (fun y => probabilityTV (condDistrib Xr Yr P y) (P.map Xr)) ∧
    probabilityTV (P.map fun ω => (Xr ω, Yr ω)) ((P.map Xr).prod (P.map Yr)) =
      ∫ y, probabilityTV (condDistrib Xr Yr P y) (P.map Xr) ∂(P.map Yr) := by
  haveI : Nonempty X := ⟨Xr (nonempty_of_isProbabilityMeasure P).some⟩
  exact conditional_tv_identity P Xr Yr hXr hYr (condDistrib Xr Yr P)
    (compProd_map_condDistrib (μ := P) hYr.aemeasurable hXr.aemeasurable).symm

end NlsGge.Probability

