import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
CP7 PB-15: positive-functional representation on the real line, including the
extended-real open-set supremum formula.
-/

open MeasureTheory
open scoped CompactlySupported ENNReal

namespace NlsGge.InfiniteVolume.Probability

/--
Every positive real-linear functional on `C_c(ℝ, ℝ)` is represented by a unique
regular measure. The witness also satisfies the exact ENNReal open-set formula.
-/
theorem positiveFunctional_radonRepresentation
    (L : C_c(ℝ, ℝ) →ₚ[ℝ] ℝ) :
    ∃ ν : Measure ℝ,
      ν.Regular ∧
      (∀ f : C_c(ℝ, ℝ), ∫ x, f x ∂ν = L f) ∧
      (∀ O : Set ℝ, IsOpen O →
        ν O =
          ⨆ f : {f : C_c(ℝ, ℝ) //
            (∀ x : ℝ, 0 ≤ f x ∧ f x ≤ 1) ∧ tsupport f ⊆ O},
            ENNReal.ofReal (L f.1)) ∧
      (∀ μ : Measure ℝ, μ.Regular →
        (∀ f : C_c(ℝ, ℝ), ∫ x, f x ∂μ = L f) → μ = ν) := by
  let ν : Measure ℝ := RealRMK.rieszMeasure L
  have hregular : ν.Regular := by
    dsimp [ν]
    infer_instance
  have hrepresentation (f : C_c(ℝ, ℝ)) :
      ∫ x, f x ∂ν = L f := by
    simpa [ν] using RealRMK.integral_rieszMeasure (Λ := L) f
  have hopen (O : Set ℝ) (hO : IsOpen O) :
      ν O =
        ⨆ f : {f : C_c(ℝ, ℝ) //
          (∀ x : ℝ, 0 ≤ f x ∧ f x ≤ 1) ∧ tsupport f ⊆ O},
          ENNReal.ofReal (L f.1) := by
    apply le_antisymm
    · rw [IsOpen.measure_eq_iSup_isCompact hO ν]
      refine iSup_le fun K => iSup_le fun hKO => iSup_le fun hK => ?_
      obtain ⟨g, hgK, hgcompact, hgsupport, hgrange⟩ :=
        exists_continuousMap_one_of_isCompact_subset_isOpen hK hO hKO
      let f : C_c(ℝ, ℝ) := ⟨g, hasCompactSupport_def.mpr hgcompact⟩
      have hf_nonneg : ∀ x : ℝ, 0 ≤ f x := fun x => (hgrange x).1
      have hf_le_one : ∀ x : ℝ, f x ≤ 1 := fun x => (hgrange x).2
      have hf_support : tsupport f ⊆ O := hgsupport
      have hfK : ∀ x ∈ K, f x = 1 := by
        intro x hx
        exact hgK hx
      have hKle : ν K ≤ ENNReal.ofReal (L f) := by
        simpa [ν] using
          (RealRMK.rieszMeasure_le_of_eq_one (Λ := L) hf_nonneg hK hfK)
      let admissible : {f : C_c(ℝ, ℝ) //
          (∀ x : ℝ, 0 ≤ f x ∧ f x ≤ 1) ∧ tsupport f ⊆ O} :=
        ⟨f, ⟨(fun x => ⟨hf_nonneg x, hf_le_one x⟩), hf_support⟩⟩
      exact hKle.trans <| le_iSup_of_le admissible le_rfl
    · apply iSup_le
      intro f
      exact (RealRMK.le_rieszMeasure_tsupport_subset (Λ := L)
        f.property.1 f.property.2).trans_eq (by simp [ν])
  refine ⟨ν, hregular, hrepresentation, hopen, ?_⟩
  intro μ hμregular hμrepresentation
  apply MeasureTheory.Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  calc
    ∫ x, f x ∂μ = L f := hμrepresentation f
    _ = ∫ x, f x ∂ν := (hrepresentation f).symm

end NlsGge.InfiniteVolume.Probability
