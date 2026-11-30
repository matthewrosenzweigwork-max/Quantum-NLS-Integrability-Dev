import Mathlib

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal Topology

universe u v

namespace NlsGge.Probability

theorem finite_measure_determining_algebra :
    (∀ (X : Type u) [mX : MeasurableSpace X] (μ ν : Measure X)
      [IsFiniteMeasure μ] [IsFiniteMeasure ν] (C : Set (Set X)),
      mX = MeasurableSpace.generateFrom C → IsPiSystem C → univ ∈ C →
      (∀ A ∈ C, μ A = ν A) → μ = ν) ∧
    (∀ (X : Type u) (C : Set (Set X)) (D : MeasurableSpace.DynkinSystem X),
      IsPiSystem C → (∀ A ∈ C, D.Has A) →
      ∀ A, MeasurableSet[MeasurableSpace.generateFrom C] A → D.Has A) ∧
    (∀ (X : Type u) [mX : MeasurableSpace X] [StandardBorelSpace X],
      ∃ C : Set (Set X), C.Countable ∧ IsSetAlgebra C ∧
        mX = MeasurableSpace.generateFrom C ∧
        (∀ (Y : Type v) [MeasurableSpace Y] (μ : Measure Y)
          (K L : Kernel Y X) [IsMarkovKernel K] [IsMarkovKernel L],
          (∀ A ∈ C, ∀ᵐ y ∂μ, K y A = L y A) →
          ∃ N : Set Y, MeasurableSet N ∧ μ N = 0 ∧ ∀ y ∉ N, K y = L y)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro X mX μ ν _ _ C hgen hpi huniv hagree
    exact ext_of_generate_finite C hgen hpi hagree (hagree univ huniv)
  · intro X C D hpi hD A hA
    have hDC : MeasurableSpace.DynkinSystem.generate C ≤ D :=
      MeasurableSpace.DynkinSystem.generate_le D hD
    apply hDC
    rw [MeasurableSpace.DynkinSystem.generateFrom_eq hpi] at hA
    exact hA
  · intro X mX _
    let C := generateSetAlgebra (MeasurableSpace.countableGeneratingSet X)
    have hcount : C.Countable :=
      countable_generateSetAlgebra MeasurableSpace.countable_countableGeneratingSet
    have halg : IsSetAlgebra C := isSetAlgebra_generateSetAlgebra
    have hgen : mX = MeasurableSpace.generateFrom C := by
      rw [generateFrom_generateSetAlgebra_eq, MeasurableSpace.generateFrom_countableGeneratingSet]
    have hpi : IsPiSystem C := fun s hs t ht _ => halg.inter_mem hs ht
    refine ⟨C, hcount, halg, hgen, ?_⟩
    intro Y mY μ K L _ _ hagree
    let : Countable C := hcount.to_subtype
    have hCmeas : ∀ A : C, MeasurableSet A.val := fun A =>
      hgen.symm ▸ MeasurableSpace.measurableSet_generateFrom A.property
    let N : Set Y := ⋃ A : C, {y | K y A.val ≠ L y A.val}
    have hNmeas : MeasurableSet N := MeasurableSet.iUnion (fun A =>
      (measurableSet_eq_fun (K.measurable_coe (hCmeas A)) (L.measurable_coe (hCmeas A))).compl)
    have hNnull : μ N = 0 := by
      apply measure_iUnion_null
      intro A
      exact ae_iff.1 (hagree A.val A.property)
    refine ⟨N, hNmeas, hNnull, ?_⟩
    intro y hy
    apply ext_of_generate_finite C hgen hpi
    · intro A hA
      by_contra hne
      exact hy (mem_iUnion_of_mem (⟨A, hA⟩ : C) hne)
    · simp only [measure_univ]

end NlsGge.Probability
