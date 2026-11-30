import Mathlib

/-!
# Conditional expectation and completed sigma-algebras (spec `thm:IN-MEASURE-CE`)

Production module for CP7 node IN-MEASURE-CE (crosswalk: NlsGge/Probability/ConditionalExpectation.lean).


Route: Mathlib `MeasureTheory.condExp` (`P[Z | 𝒢]`) with its integral characterization
(`setIntegral_condExp`, `ae_eq_condExp_of_forall_setIntegral_eq`). The null-augmentation clause is

statement.lean, Terra-approved): sets of `𝒢 ⊔ σ(null sets)` agree a.e. with sets of `𝒢`.
-/

open MeasureTheory Set

namespace NlsGge.Probability

/-- Conditional expectation is unchanged when the sub-σ-algebra is enlarged by sets that agree
almost everywhere with sets of the original one. -/
private lemma condExp_eq_of_ae_sets {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (𝒢 𝒢' : MeasurableSpace Ω) (h𝒢 : 𝒢 ≤ mΩ) (h𝒢' : 𝒢' ≤ mΩ)
    (h𝒢𝒢' : 𝒢 ≤ 𝒢')
    (hsets : ∀ A, MeasurableSet[𝒢'] A → ∃ B, MeasurableSet[𝒢] B ∧ A =ᵐ[P] B)
    (Z : Ω → ℝ) (hZ : Integrable Z P) :
    P[Z | 𝒢'] =ᵐ[P] P[Z | 𝒢] := by
  have hf : StronglyMeasurable[𝒢'] (P[Z | 𝒢]) := stronglyMeasurable_condExp.mono h𝒢𝒢'
  have hfi : Integrable (P[Z | 𝒢]) P := integrable_condExp
  have hint : ∀ A, MeasurableSet[𝒢'] A → (∫ x in A, P[Z | 𝒢] x ∂P) = ∫ x in A, Z x ∂P := by
    intro A hA
    obtain ⟨B, hB, hAB⟩ := hsets A hA
    calc (∫ x in A, P[Z | 𝒢] x ∂P) = ∫ x in B, P[Z | 𝒢] x ∂P := setIntegral_congr_set hAB
      _ = ∫ x in B, Z x ∂P := setIntegral_condExp h𝒢 hZ hB
      _ = ∫ x in A, Z x ∂P := (setIntegral_congr_set hAB).symm
  exact (ae_eq_condExp_of_forall_setIntegral_eq h𝒢' hZ (fun s _ _ => hfi.integrableOn)
    (fun s hs _ => hint s hs) hf.aestronglyMeasurable).symm

/-- The sets that agree almost everywhere with a set measurable for `𝒢` form a σ-algebra. -/
private abbrev aeSetsSigma {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (𝒢 : MeasurableSpace Ω) : MeasurableSpace Ω where
  MeasurableSet' A := ∃ B, MeasurableSet[𝒢] B ∧ A =ᵐ[P] B
  measurableSet_empty := ⟨∅, MeasurableSet.empty, Filter.EventuallyEq.refl _ _⟩
  measurableSet_compl := by
    rintro A ⟨B, hB, hAB⟩
    refine ⟨Bᶜ, hB.compl, ae_eq_set.2 ⟨?_, ?_⟩⟩
    · rw [compl_sdiff_compl]; exact (ae_eq_set.1 hAB).2
    · rw [compl_sdiff_compl]; exact (ae_eq_set.1 hAB).1
  measurableSet_iUnion := by
    intro f hf
    choose B hB hAB using hf
    refine ⟨⋃ n, B n, MeasurableSet.iUnion hB, ae_eq_set.2 ⟨?_, ?_⟩⟩
    · refine measure_mono_null (fun x hx => ?_)
        (measure_iUnion_null fun n => (ae_eq_set.1 (hAB n)).1)
      obtain ⟨n, hn⟩ := mem_iUnion.1 hx.1
      exact mem_iUnion.2 ⟨n, hn, fun hBn => hx.2 (mem_iUnion.2 ⟨n, hBn⟩)⟩
    · refine measure_mono_null (fun x hx => ?_)
        (measure_iUnion_null fun n => (ae_eq_set.1 (hAB n)).2)
      obtain ⟨n, hn⟩ := mem_iUnion.1 hx.1
      exact mem_iUnion.2 ⟨n, hn, fun hfn => hx.2 (mem_iUnion.2 ⟨n, hfn⟩)⟩

/-- Every set of `𝒢 ⊔ σ(null sets)` agrees almost everywhere with a set of `𝒢`. -/
private lemma sets_ae_eq_of_sup_null {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (𝒢 : MeasurableSpace Ω) :
    ∀ A, MeasurableSet[𝒢 ⊔ MeasurableSpace.generateFrom
      {A : Set Ω | @MeasurableSet Ω mΩ A ∧ P A = 0}] A → ∃ B, MeasurableSet[𝒢] B ∧ A =ᵐ[P] B := by
  have hle : 𝒢 ⊔ MeasurableSpace.generateFrom {A : Set Ω | @MeasurableSet Ω mΩ A ∧ P A = 0}
      ≤ aeSetsSigma (mΩ := mΩ) P 𝒢 :=
    sup_le (fun s hs => ⟨s, hs, Filter.EventuallyEq.refl _ _⟩)
      (MeasurableSpace.generateFrom_le fun s hs => ⟨∅, MeasurableSet.empty, ae_eq_empty.2 hs.2⟩)
  exact fun A hA => hle A hA

theorem conditional_expectation_completion {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (𝒢 : MeasurableSpace Ω) (h𝒢 : 𝒢 ≤ mΩ)
    (Z : Ω → ℝ) (hZ : Integrable Z P) :
    StronglyMeasurable[𝒢] (P[Z | 𝒢]) ∧ Integrable (P[Z | 𝒢]) P ∧
    (∀ A, MeasurableSet[𝒢] A → (∫ x in A, P[Z | 𝒢] x ∂P) = ∫ x in A, Z x ∂P) ∧
    (∀ f : Ω → ℝ, StronglyMeasurable[𝒢] f → Integrable f P →
      (∀ A, MeasurableSet[𝒢] A → (∫ x in A, f x ∂P) = ∫ x in A, Z x ∂P) →
      f =ᵐ[P] P[Z | 𝒢]) ∧
    (∀ (W : Ω → ℝ), Integrable W P → ∀ a b : ℝ,
      P[(fun x => a * Z x + b * W x) | 𝒢] =ᵐ[P]
        (fun x => a * P[Z | 𝒢] x + b * P[W | 𝒢] x)) ∧
    ((∀ᵐ x ∂P, 0 ≤ Z x) → ∀ᵐ x ∂P, 0 ≤ P[Z | 𝒢] x) ∧
    (∫ x, P[Z | 𝒢] x ∂P) = (∫ x, Z x ∂P) ∧
    (∫ x, |P[Z | 𝒢] x| ∂P) ≤ (∫ x, |Z x| ∂P) ∧
    (StronglyMeasurable[𝒢] Z → P[Z | 𝒢] =ᵐ[P] Z) ∧
    (∀ ℋ : MeasurableSpace Ω, ℋ ≤ 𝒢 →
      P[P[Z | 𝒢] | ℋ] =ᵐ[P] P[Z | ℋ]) ∧
    (∀ (V : Ω → ℝ) (C : ℝ), StronglyMeasurable[𝒢] V → (∀ x, |V x| ≤ C) →
      Integrable (fun x => V x * Z x) P ∧
      P[(fun x => V x * Z x) | 𝒢] =ᵐ[P] (fun x => V x * P[Z | 𝒢] x)) ∧
    (P[Z | 𝒢 ⊔ MeasurableSpace.generateFrom {A : Set Ω | @MeasurableSet Ω mΩ A ∧ P A = 0}]
      =ᵐ[P] P[Z | 𝒢]) ∧
    (∀ 𝒢' : MeasurableSpace Ω, 𝒢 ≤ 𝒢' → 𝒢' ≤ mΩ →
      (∀ A, MeasurableSet[𝒢'] A → ∃ B, MeasurableSet[𝒢] B ∧ A =ᵐ[P] B) →
      P[Z | 𝒢'] =ᵐ[P] P[Z | 𝒢]) := by
  refine ⟨stronglyMeasurable_condExp, integrable_condExp,
    fun A hA => setIntegral_condExp h𝒢 hZ hA, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- uniqueness among 𝒢-measurable integrable representatives
    intro f hfsm hfi hf
    exact ae_eq_condExp_of_forall_setIntegral_eq h𝒢 hZ (fun s _ _ => hfi.integrableOn)
      (fun s hs _ => hf s hs) hfsm.aestronglyMeasurable
  · -- linearity
    intro W hW a b
    have hZa : Integrable (fun x => a * Z x) P := hZ.const_mul a
    have hWb : Integrable (fun x => b * W x) P := hW.const_mul b
    have h2 : P[(fun x => a * Z x) | 𝒢] =ᵐ[P] (fun x => a * P[Z | 𝒢] x) :=
      condExp_smul a Z 𝒢
    have h3 : P[(fun x => b * W x) | 𝒢] =ᵐ[P] (fun x => b * P[W | 𝒢] x) :=
      condExp_smul b W 𝒢
    filter_upwards [condExp_add hZa hWb 𝒢, h2, h3] with x h1 h2x h3x
    exact h1.trans (by simp [h2x, h3x])
  · -- nonnegativity
    intro h
    exact condExp_nonneg h
  · -- expectation
    exact integral_condExp h𝒢
  · -- L1 contraction
    have := integral_norm_condExp_le (m := 𝒢) (μ := P) Z
    simpa [Real.norm_eq_abs] using this
  · -- fixing a 𝒢-measurable integrable function
    intro hsm
    exact (condExp_of_stronglyMeasurable h𝒢 hsm hZ).eventuallyEq
  · -- tower
    intro ℋ hℋ
    exact condExp_condExp_of_le hℋ h𝒢
  · -- pull-out of bounded 𝒢-measurable multipliers
    intro V C hVsm hVb
    have hVm : StronglyMeasurable[mΩ] V := StronglyMeasurable.mono hVsm h𝒢
    have hbdd : Integrable (fun x => V x * Z x) P :=
      Integrable.bdd_mul hZ hVm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hVb x)
    refine ⟨hbdd, ?_⟩
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hVsm hbdd hZ] with x hx
    exact hx
  · -- null augmentation (genuine completion): the null family is measurable for the ambient
    -- σ-algebra, so `𝒢 ⊔ σ(null sets)` is strictly larger than `𝒢` in general, and its sets agree
    -- a.e. with 𝒢-sets (`sets_ae_eq_of_sup_null`); invariance then gives the equality.
    have hsup : 𝒢 ⊔ MeasurableSpace.generateFrom {A : Set Ω | @MeasurableSet Ω mΩ A ∧ P A = 0}
        ≤ mΩ :=
      sup_le h𝒢 (MeasurableSpace.generateFrom_le fun s hs => hs.1)
    exact condExp_eq_of_ae_sets (mΩ := mΩ) P 𝒢 _ h𝒢 hsup le_sup_left
      (sets_ae_eq_of_sup_null (mΩ := mΩ) P 𝒢) Z hZ
  · -- invariance under sub-σ-algebras that agree a.e. with 𝒢
    intro 𝒢' h𝒢𝒢' h𝒢'mΩ hsets
    exact condExp_eq_of_ae_sets (mΩ := mΩ) P 𝒢 𝒢' h𝒢 h𝒢'mΩ h𝒢𝒢' hsets Z hZ

end NlsGge.Probability
