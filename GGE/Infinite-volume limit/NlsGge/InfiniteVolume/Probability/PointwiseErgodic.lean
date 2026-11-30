import NlsGge.InfiniteVolume.Probability.PointwiseErgodicOneSided
import NlsGge.Probability.ConditionalExpectation

/-!
# Nonergodic centered averages (CP7 PB-11)


The one-sided theorem is applied to the map and its measurable inverse.
The invariant sigma-algebras agree exactly, hence also after null augmentation.
Conditional-expectation uniqueness identifies the inverse half-average limit.
-/

open MeasureTheory Filter
open scoped Topology

namespace NlsGge.InfiniteVolume.Probability

/-- Inverse self-maps have exactly the same invariant measurable sets. -/
theorem invariants_eq_of_inverse {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {T U : Ω → Ω} (hL : Function.LeftInverse U T) (hR : Function.RightInverse U T) :
    MeasurableSpace.invariants U = MeasurableSpace.invariants T := by
  apply MeasurableSpace.ext
  intro A
  change (MeasurableSet[mΩ] A ∧ U ⁻¹' A = A) ↔
    (MeasurableSet[mΩ] A ∧ T ⁻¹' A = A)
  constructor
  · rintro ⟨hA, hUA⟩
    refine ⟨hA, ?_⟩
    ext x
    have h := Set.ext_iff.mp hUA (T x)
    simpa only [Set.mem_preimage, hL x] using h.symm
  · rintro ⟨hA, hTA⟩
    refine ⟨hA, ?_⟩
    ext x
    have h := Set.ext_iff.mp hTA (U x)
    simpa only [Set.mem_preimage, hR x] using h.symm

/-- Equality of the invariant sigma-algebras persists after ambient null augmentation. -/
theorem completed_invariants_eq_of_inverse {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) {T U : Ω → Ω}
    (hL : Function.LeftInverse U T) (hR : Function.RightInverse U T) :
    (MeasurableSpace.invariants U) ⊔
        MeasurableSpace.generateFrom {A : Set Ω | MeasurableSet[mΩ] A ∧ P A = 0} =
      (MeasurableSpace.invariants T) ⊔
        MeasurableSpace.generateFrom {A : Set Ω | MeasurableSet[mΩ] A ∧ P A = 0} := by
  rw [invariants_eq_of_inverse hL hR]

/-- PB-11, including its general one-sided assertion and invertible centered assertion.
The null-augmentation equality makes the completed-invariant formulation explicit. -/
theorem nonergodic_centered_averages {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (T : Ω → Ω) (hT : MeasurePreserving T P P)
    (F : Ω → ℝ) (hF : Integrable F P) :
    ((∀ᵐ ω ∂P,
        Tendsto (fun N : ℕ => birkhoffAverage ℝ T F N ω) atTop
          (𝓝 (P[F | @MeasurableSpace.invariants Ω mΩ T] ω))) ∧
      (∀ N : ℕ, Integrable (birkhoffAverage ℝ T F N) P) ∧
      Tendsto (fun N : ℕ => ∫ ω, |birkhoffAverage ℝ T F N ω -
        P[F | @MeasurableSpace.invariants Ω mΩ T] ω| ∂P) atTop (𝓝 0)) ∧
    (P[F | (@MeasurableSpace.invariants Ω mΩ T) ⊔
        MeasurableSpace.generateFrom {A : Set Ω | MeasurableSet[mΩ] A ∧ P A = 0}]
      =ᵐ[P] P[F | @MeasurableSpace.invariants Ω mΩ T]) ∧
    (∀ U : Ω → Ω, Measurable[mΩ, mΩ] U →
      Function.LeftInverse U T → Function.RightInverse U T →
      let C : ℕ → Ω → ℝ := fun N ω => (2 * (N : ℝ))⁻¹ *
        ((∑ k ∈ Finset.range N, F (T^[k] ω)) +
         (∑ k ∈ Finset.range N, F (U^[k + 1] ω)))
      (∀ᵐ ω ∂P, Tendsto (fun N : ℕ => C N ω) atTop
        (𝓝 (P[F | @MeasurableSpace.invariants Ω mΩ T] ω))) ∧
      (∀ N : ℕ, Integrable (C N) P) ∧
      Tendsto (fun N : ℕ => ∫ ω, |C N ω -
        P[F | @MeasurableSpace.invariants Ω mΩ T] ω| ∂P) atTop (𝓝 0)) := by
  obtain ⟨hpointT, hL1T⟩ := birkhoffAverage_tendsto_condExp hT F hF
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hcompletion, _⟩ :=
    NlsGge.Probability.conditional_expectation_completion P
      (MeasurableSpace.invariants T) (MeasurableSpace.invariants_le T) F hF
  refine ⟨⟨hpointT, integrable_birkhoffAverage hT hF, hL1T⟩, hcompletion, ?_⟩
  intro U hUm hL hR
  dsimp only
  let C : ℕ → Ω → ℝ := fun N ω => (2 * (N : ℝ))⁻¹ *
    ((∑ k ∈ Finset.range N, F (T^[k] ω)) +
     (∑ k ∈ Finset.range N, F (U^[k + 1] ω)))
  let e : Ω ≃ᵐ Ω :=
    { toFun := T
      invFun := U
      left_inv := hL
      right_inv := hR
      measurable_toFun := hT.measurable
      measurable_invFun := hUm }
  have hU : MeasurePreserving U P P := hT.symm e
  have hUemb : MeasurableEmbedding U := e.symm.measurableEmbedding
  have hI : MeasurableSpace.invariants U = MeasurableSpace.invariants T :=
    invariants_eq_of_inverse hL hR
  have hFU : Integrable (F ∘ U) P := hU.integrable_comp_of_integrable hF
  have hshift : P[F ∘ U | MeasurableSpace.invariants U] =ᵐ[P]
      P[F | MeasurableSpace.invariants T] := by
    rw [hI]
    obtain ⟨_, _, _, huniq, _⟩ :=
      NlsGge.Probability.conditional_expectation_completion P
        (MeasurableSpace.invariants T) (MeasurableSpace.invariants_le T) (F ∘ U) hFU
    apply (huniq _ stronglyMeasurable_condExp integrable_condExp ?_).symm
    intro A hA
    have hAU : MeasurableSet[MeasurableSpace.invariants U] A := hI.symm ▸ hA
    obtain ⟨hAm, hUA⟩ := MeasurableSpace.measurableSet_invariants.mp hAU
    have hUAmap : MeasurePreserving U (P.restrict A) (P.restrict A) := by
      simpa only [hUA] using hU.restrict_preimage hAm
    calc
      (∫ x in A, P[F | MeasurableSpace.invariants T] x ∂P) = ∫ x in A, F x ∂P :=
        setIntegral_condExp (MeasurableSpace.invariants_le T) hF hA
      _ = ∫ x in A, (F ∘ U) x ∂P := (hUAmap.integral_comp hUemb F).symm
  obtain ⟨hpointU, hL1U⟩ := birkhoffAverage_tendsto_condExp hU (F ∘ U) hFU
  have hL1U' : Tendsto (fun N : ℕ => ∫ x, |birkhoffAverage ℝ U (F ∘ U) N x -
      P[F | MeasurableSpace.invariants T] x| ∂P) atTop (𝓝 0) := by
    apply hL1U.congr
    intro N
    apply integral_congr_ae
    filter_upwards [hshift] with x hx
    rw [hx]
  have hC (N : ℕ) (x : Ω) : C N x = (1 / 2 : ℝ) *
      (birkhoffAverage ℝ T F N x + birkhoffAverage ℝ U (F ∘ U) N x) := by
    simp only [C, birkhoffAverage, birkhoffSum, smul_eq_mul, Function.comp_apply,
      ← Function.iterate_succ_apply']
    rw [mul_inv_rev]
    ring
  have hCi (N : ℕ) : Integrable (C N) P := by
    have h := ((integrable_birkhoffAverage hT hF N).add
      (integrable_birkhoffAverage hU hFU N)).const_mul (1 / 2 : ℝ)
    simpa only [Pi.add_apply, ← hC] using h
  refine ⟨?_, hCi, ?_⟩
  · filter_upwards [hpointT, hpointU, hshift] with x hxT hxU hxCE
    rw [hxCE] at hxU
    have hlim := (hxT.add hxU).const_mul (1 / 2 : ℝ)
    have heq : (1 / 2 : ℝ) * (P[F | MeasurableSpace.invariants T] x +
        P[F | MeasurableSpace.invariants T] x) = P[F | MeasurableSpace.invariants T] x := by
      ring
    rw [heq] at hlim
    exact hlim.congr (fun N => (hC N x).symm)
  · have hupper : Tendsto (fun N : ℕ => (1 / 2 : ℝ) *
        ((∫ x, |birkhoffAverage ℝ T F N x - P[F | MeasurableSpace.invariants T] x| ∂P) +
         (∫ x, |birkhoffAverage ℝ U (F ∘ U) N x -
           P[F | MeasurableSpace.invariants T] x| ∂P))) atTop (𝓝 0) := by
      simpa only [add_zero, mul_zero] using (hL1T.add hL1U').const_mul (1 / 2 : ℝ)
    apply squeeze_zero (fun N => integral_nonneg (fun x => abs_nonneg _)) ?_ hupper
    intro N
    have hiT : Integrable (fun x => |birkhoffAverage ℝ T F N x -
        P[F | MeasurableSpace.invariants T] x|) P :=
      ((integrable_birkhoffAverage hT hF N).sub
      (integrable_condExp (m := MeasurableSpace.invariants T) (μ := P) (f := F))).abs
    have hiU : Integrable (fun x => |birkhoffAverage ℝ U (F ∘ U) N x -
        P[F | MeasurableSpace.invariants T] x|) P :=
      ((integrable_birkhoffAverage hU hFU N).sub
      (integrable_condExp (m := MeasurableSpace.invariants T) (μ := P) (f := F))).abs
    calc
      (∫ x, |C N x - P[F | MeasurableSpace.invariants T] x| ∂P) ≤
          ∫ x, (1 / 2 : ℝ) *
            (|birkhoffAverage ℝ T F N x - P[F | MeasurableSpace.invariants T] x| +
             |birkhoffAverage ℝ U (F ∘ U) N x - P[F | MeasurableSpace.invariants T] x|) ∂P := by
        apply integral_mono ((hCi N).sub integrable_condExp).abs
          ((hiT.add hiU).const_mul (1 / 2 : ℝ))
        intro x
        dsimp only [Pi.sub_apply, Pi.add_apply]
        rw [hC]
        have heq (a b g : ℝ) : (1 / 2 : ℝ) * (a + b) - g =
            (1 / 2 : ℝ) * ((a - g) + (b - g)) := by ring
        rw [heq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
      _ = (1 / 2 : ℝ) *
          ((∫ x, |birkhoffAverage ℝ T F N x - P[F | MeasurableSpace.invariants T] x| ∂P) +
           (∫ x, |birkhoffAverage ℝ U (F ∘ U) N x -
             P[F | MeasurableSpace.invariants T] x| ∂P)) := by
        rw [integral_const_mul, integral_add hiT hiU]

end NlsGge.InfiniteVolume.Probability
