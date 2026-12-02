import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.RCLike.Extend

/-! # LLFP-Q2-021, part 2: Weyl characteristic functional determines a Borel probability

On a complete separable complex Hilbert space `E`, two finite Borel measures `μ, ν` with
`∫ e^{2i Re<f,u>} dμ = ∫ e^{2i Re<f,u>} dν` for every `f ∈ E` coincide.  This is Mathlib's
`Measure.ext_of_charFunDual` (every `L ∈ E*_ℝ` is `u ↦ 2 Re<f,u>` for some `f ∈ E`, by the
`ℂ`-extension of `L` and the Riesz representation). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace LiebLiniger.FixedPeriod.Quantum

namespace LLFPQ2021

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Every continuous real-linear functional on a complex Hilbert space is `u ↦ 2 Re<f,u>`. -/
theorem exists_eq_two_re_inner (L : StrongDual ℝ E) :
    ∃ f : E, ∀ u : E, L u = 2 * (inner ℂ f u).re := by
  let L' : StrongDual ℂ E := StrongDual.extendRCLike (𝕜 := ℂ) L
  refine ⟨(1 / 2 : ℂ) • (InnerProductSpace.toDual ℂ E).symm L', fun u => ?_⟩
  rw [inner_smul_left, InnerProductSpace.toDual_symm_apply]
  have h := Module.Dual.re_extendRCLike_apply (𝕜 := ℂ) L.toLinearMap u
  have h2 : (L' u).re = L u := h
  rw [← h2]
  simp [Complex.mul_re]

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- **Characteristic-functional uniqueness** for finite Borel measures on a separable complex
Hilbert space (test functions `u ↦ e^{2i Re<f,u>}`). -/
theorem ext_of_weylChar {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ f : E, ∫ u, Complex.exp (2 * Complex.I * (((inner ℂ f u).re : ℝ) : ℂ)) ∂μ =
      ∫ u, Complex.exp (2 * Complex.I * (((inner ℂ f u).re : ℝ) : ℂ)) ∂ν) :
    μ = ν := by
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  obtain ⟨f, hf⟩ := exists_eq_two_re_inner L
  rw [charFunDual_apply, charFunDual_apply]
  have key : ∀ u : E, Complex.exp ((L u : ℂ) * Complex.I) =
      Complex.exp (2 * Complex.I * (((inner ℂ f u).re : ℝ) : ℂ)) := fun u => by
    rw [hf u]; congr 1; push_cast; ring
  simp_rw [key]
  exact h f

end LLFPQ2021

end LiebLiniger.FixedPeriod.Quantum
end
