import Mathlib

/-! PB-10 (Lusin–Souslin, spec thm:PB-10): Mathlib wrapper; no sorry.  Names used (pinned Mathlib):
`MeasurableSet.image_of_measurable_injOn` (Mathlib/MeasureTheory/Constructions/Polish/Basic.lean:836),
`MeasurableSet.standardBorel` (:1110), `Measurable.measurableEmbedding` (:883),
`MeasurableEmbedding.equivRange` (Mathlib/MeasureTheory/MeasurableSpace/Embedding.lean:700),
`MeasurableEmbedding.equivRange_symm_apply_mk` (:776). The Polish/continuous case reduces to the
standard Borel case (`PolishSpace` + `BorelSpace` is `StandardBorelSpace`; continuous ⇒ measurable). -/

open MeasureTheory Set

namespace NlsGge.InfiniteVolume.Probability

theorem PB10_core.{u, v} {X : Type u} {Y : Type v}
    [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y]
    [MeasurableSpace.CountablySeparated Y]
    (B : Set X) (hB : MeasurableSet B) (f : X → Y) (hf : Measurable f) (hinj : InjOn f B) :
    MeasurableSet (f '' B) ∧
      ∃ g : ↥(f '' B) → ↥B, Measurable g ∧
        (∀ b : ↥B, g ⟨f b, ⟨b, b.2, rfl⟩⟩ = b) ∧ (∀ y : ↥(f '' B), f (g y) = y) := by
  refine ⟨hB.image_of_measurable_injOn hf hinj, ?_⟩
  have : StandardBorelSpace ↥B := hB.standardBorel
  set r : ↥B → Y := fun b => f b with hr
  have hrm : Measurable r := hf.comp measurable_subtype_coe
  have hri : Function.Injective r := fun a b h => Subtype.ext (hinj a.2 b.2 h)
  have he : MeasurableEmbedding r := hrm.measurableEmbedding hri
  have hmem : ∀ y : ↥(f '' B), y.1 ∈ range r := by
    rintro ⟨y, b, hb, rfl⟩; exact ⟨⟨b, hb⟩, rfl⟩
  refine ⟨fun y => he.equivRange.symm ⟨y.1, hmem y⟩, ?_, ?_, ?_⟩
  · exact he.equivRange.symm.measurable.comp
      (Measurable.subtype_mk (measurable_subtype_coe))
  · intro b
    exact he.equivRange_symm_apply_mk b
  · intro y
    have h := congrArg Subtype.val (he.equivRange.apply_symm_apply ⟨y.1, hmem y⟩)
    rw [MeasurableEmbedding.equivRange_apply] at h
    exact h

theorem borel_image_and_inverse_of_injOn.{u, v} :
    (∀ (X : Type u) (Y : Type v)
        [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
        [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
        (B : Set X) (_ : MeasurableSet B) (f : X → Y), Continuous f → InjOn f B →
        MeasurableSet (f '' B) ∧
        ∃ g : ↥(f '' B) → ↥B, Measurable g ∧
          (∀ b : ↥B, g ⟨f b, ⟨b, b.2, rfl⟩⟩ = b) ∧ (∀ y : ↥(f '' B), f (g y) = y)) ∧
    (∀ (X : Type u) (Y : Type v)
        [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
        (B : Set X) (_ : MeasurableSet B) (f : X → Y), Measurable f → InjOn f B →
        MeasurableSet (f '' B) ∧
        ∃ g : ↥(f '' B) → ↥B, Measurable g ∧
          (∀ b : ↥B, g ⟨f b, ⟨b, b.2, rfl⟩⟩ = b) ∧ (∀ y : ↥(f '' B), f (g y) = y)) := by
  refine ⟨?_, ?_⟩
  · intro X Y _ _ _ _ _ _ _ _ B hB f hf hinj
    exact PB10_core B hB f hf.measurable hinj
  · intro X Y _ _ _ _ B hB f hf hinj
    exact PB10_core B hB f hf hinj

end NlsGge.InfiniteVolume.Probability
