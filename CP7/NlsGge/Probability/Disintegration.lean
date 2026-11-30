import Mathlib
import NlsGge.Probability.KernelIntegration

/-!
# Standard-Borel conditional probabilities (spec `thm:PB-09`)

Production module for CP7 node PB-09 (crosswalk: NlsGge/Probability/Disintegration.lean).


Route: Mathlib `condDistrib` (`ProbabilityTheory.condDistrib`) with `compProd_map_condDistrib`
(joint law) and `condDistrib_ae_eq_of_measure_eq_compProd` (uniqueness); the rectangle uniqueness of
a joint law is the certified `NlsGge.Probability.kernel_integral_measurable` (IN-MEASURE-KERNEL).
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

attribute [local instance] Classical.propDecidable

namespace NlsGge.Probability

/-- A kernel reproduces the rectangle probabilities of a joint law exactly when the joint law of
`(V, U)` is the compound measure `(P.map V) ⊗ₘ L`. -/
private lemma rect_identity_iff_map_eq {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] (P : Measure Ω) [IsProbabilityMeasure P] (U : Ω → X) (V : Ω → Y)
    (hU : Measurable U) (hV : Measurable V) (L : Kernel Y X) [IsMarkovKernel L] :
    (∀ (A : Set X) (B : Set Y), MeasurableSet A → MeasurableSet B →
        P (U ⁻¹' A ∩ V ⁻¹' B) = ∫⁻ y in B, L y A ∂P.map V) ↔
      P.map (fun a => (V a, U a)) = (P.map V) ⊗ₘ L := by
  have hpair : Measurable (fun a => (V a, U a)) := hV.prodMk hU
  have hrect : ∀ (A : Set X) (B : Set Y), MeasurableSet A → MeasurableSet B →
      P.map (fun a => (V a, U a)) (B ×ˢ A) = P (U ⁻¹' A ∩ V ⁻¹' B) := by
    intro A B hA hB
    rw [Measure.map_apply hpair (hB.prod hA)]
    congr 1
    ext a
    simp [and_comm]
  constructor
  · intro h
    exact (kernel_integral_measurable (P.map V) L).2.2.1
      (P.map fun a => (V a, U a)) inferInstance
      (fun B A hB hA => by rw [hrect A B hA hB, h A B hA hB])
  · intro h A B hA hB
    rw [← hrect A B hA hB, h, Measure.compProd_apply_prod hB hA]

/-- On a null set for the law of `V`, two kernels agreeing off it give the same integrals. -/
private lemma piecewise_rect_identity {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] (P : Measure Ω) [IsProbabilityMeasure P] (V : Ω → Y)
    (K R : Kernel Y X) (N : Set Y) (hN : MeasurableSet N) (hN0 : (P.map V) N = 0) (A : Set X)
    (B : Set Y) :
    ∫⁻ y in B, Kernel.piecewise hN R K y A ∂P.map V = ∫⁻ y in B, K y A ∂P.map V := by
  have hae : ∀ᵐ y ∂(P.map V), Kernel.piecewise hN R K y A = K y A := by
    filter_upwards [ae_iff.2 (by simpa using hN0 : (P.map V) {y | ¬ y ∉ N} = 0)] with y hy
    simp [Kernel.piecewise_apply, hy]
  exact lintegral_congr_ae (ae_restrict_of_ae hae)

theorem standard_borel_conditional_probability {Ω X Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Ω → X) (V : Ω → Y) (hU : Measurable U) (hV : Measurable V) :
    ∃ K : Kernel Y X, IsMarkovKernel K ∧
      (∀ (A : Set X) (B : Set Y), MeasurableSet A → MeasurableSet B →
        P (U ⁻¹' A ∩ V ⁻¹' B) = ∫⁻ y in B, K y A ∂P.map V) ∧
      (∀ L : Kernel Y X, IsMarkovKernel L →
        (∀ (A : Set X) (B : Set Y), MeasurableSet A → MeasurableSet B →
          P (U ⁻¹' A ∩ V ⁻¹' B) = ∫⁻ y in B, L y A ∂P.map V) →
        ∃ N : Set Y, MeasurableSet N ∧ P.map V N = 0 ∧
          ∀ y ∉ N, K y = L y) ∧
      (∀ (N : Set Y) (hN : MeasurableSet N), P.map V N = 0 →
        ∀ R : Kernel Y X, IsMarkovKernel R →
          IsMarkovKernel (Kernel.piecewise hN R K) ∧
          ∀ (A : Set X) (B : Set Y), MeasurableSet A → MeasurableSet B →
            P (U ⁻¹' A ∩ V ⁻¹' B) =
              ∫⁻ y in B, Kernel.piecewise hN R K y A ∂P.map V) ∧
      (∀ (N : Set Y) (hN : MeasurableSet N), P.map V N = 0 →
        ∀ ρ : Measure X, IsProbabilityMeasure ρ →
          IsMarkovKernel (Kernel.piecewise hN (Kernel.const Y ρ) K) ∧
          ∀ (A : Set X) (B : Set Y), MeasurableSet A → MeasurableSet B →
            P (U ⁻¹' A ∩ V ⁻¹' B) =
              ∫⁻ y in B, Kernel.piecewise hN (Kernel.const Y ρ) K y A ∂P.map V) := by
  haveI : Nonempty X := ⟨U (nonempty_of_isProbabilityMeasure P).some⟩
  set K : Kernel Y X := condDistrib U V P with hK_def
  have hmap : (P.map V) ⊗ₘ K = P.map (fun a => (V a, U a)) :=
    compProd_map_condDistrib hV.aemeasurable hU.aemeasurable
  have hK_id : ∀ (A : Set X) (B : Set Y), MeasurableSet A → MeasurableSet B →
      P (U ⁻¹' A ∩ V ⁻¹' B) = ∫⁻ y in B, K y A ∂P.map V :=
    (rect_identity_iff_map_eq P U V hU hV K).2 hmap.symm
  refine ⟨K, inferInstance, hK_id, ?_, ?_, ?_⟩
  · -- uniqueness up to a P.map V-null set
    intro L hL hLid
    have hpair := (rect_identity_iff_map_eq P U V hU hV L).1 hLid
    have hae : K =ᵐ[P.map V] L :=
      condDistrib_ae_eq_of_measure_eq_compProd hV.aemeasurable hU.aemeasurable hpair
    have hnull : (P.map V) {y | ¬ K y = L y} = 0 := ae_iff.1 hae
    obtain ⟨N, hsub, hNm, hN0⟩ := exists_measurable_superset_of_null hnull
    refine ⟨N, hNm, hN0, fun y hy => ?_⟩
    by_contra hne
    exact hy (hsub hne)
  · -- replacement on a null set by an arbitrary Markov kernel
    intro N hN hN0 R hR
    refine ⟨inferInstance, fun A B hA hB => ?_⟩
    rw [hK_id A B hA hB, piecewise_rect_identity P V K R N hN hN0 A B]
  · -- replacement on a null set by a constant probability kernel
    intro N hN hN0 ρ hρ
    refine ⟨inferInstance, fun A B hA hB => ?_⟩
    rw [hK_id A B hA hB, piecewise_rect_identity P V K (Kernel.const Y ρ) N hN hN0 A B]

end NlsGge.Probability
