import Mathlib.Analysis.CStarAlgebra.Exponential
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! LLFP-EXT-STONE, part 4: the exponential `exp(itC)` of a bounded self-adjoint operator `C`
(Mathlib's `NormedSpace.exp`), its unitarity and the elementary bound
`‖(exp(itC) - 1)ψ‖ ≤ |t| ‖Cψ‖` (the bounded form of `|e^{iθ} - 1| ≤ |θ|`). -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Complex intervalIntegral NormedSpace
namespace LiebLiniger.FixedPeriod.EXT.Stone
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Mathlib's exponential-unitary API asks for a `ℚ`-algebra structure; we use the one
obtained by restriction of scalars from `ℂ`. -/
local instance instNormedAlgebraRat : NormedAlgebra ℚ (H →L[ℂ] H) :=
  NormedAlgebra.restrictScalars ℚ ℂ _

/-- `exp(i t C)` for a bounded operator `C`, `t` real. -/
def expI (C : H →L[ℂ] H) (t : ℝ) : H →L[ℂ] H := exp (t • (I • C))

theorem expI_zero (C : H →L[ℂ] H) : expI C 0 = 1 := by simp [expI]

theorem expI_add (C : H →L[ℂ] H) (s t : ℝ) : expI C (s + t) = expI C s * expI C t := by
  unfold expI
  rw [add_smul]
  exact exp_add_of_commute (((Commute.refl (I • C)).smul_left s).smul_right t)

theorem star_expI {C : H →L[ℂ] H} (hC : IsSelfAdjoint C) (t : ℝ) :
    star (expI C t) = expI C (-t) := by
  unfold expI
  rw [star_exp]
  congr 1
  have : star (I • C) = -(I • C) := by
    rw [star_smul, hC.star_eq, Complex.star_def, Complex.conj_I, neg_smul]
  rw [star_smul, this, smul_neg, neg_smul, star_trivial]

theorem expI_mul_star {C : H →L[ℂ] H} (hC : IsSelfAdjoint C) (t : ℝ) :
    star (expI C t) * expI C t = 1 := by
  rw [star_expI hC, ← expI_add, neg_add_cancel, expI_zero]

theorem norm_expI_apply {C : H →L[ℂ] H} (hC : IsSelfAdjoint C) (t : ℝ) (ψ : H) :
    ‖expI C t ψ‖ = ‖ψ‖ := by
  have h2 : (star (expI C t)) (expI C t ψ) = ψ := by
    have := congrArg (fun A : H →L[ℂ] H => A ψ) (expI_mul_star hC t)
    simpa using this
  have h : ⟪expI C t ψ, expI C t ψ⟫_ℂ = ⟪ψ, ψ⟫_ℂ := by
    have := ContinuousLinearMap.adjoint_inner_left (expI C t) ψ (expI C t ψ)
    rw [← ContinuousLinearMap.star_eq_adjoint, h2] at this
    exact this.symm
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h' : ‖expI C t ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by exact_mod_cast h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h'

theorem commute_expI {C D : H →L[ℂ] H} (h : Commute C D) (t : ℝ) : Commute (expI C t) D := by
  unfold expI
  exact (((h.smul_left I).smul_left t)).exp_left

theorem hasDerivAt_expI_apply (C : H →L[ℂ] H) (ψ : H) (t : ℝ) :
    HasDerivAt (fun s : ℝ => expI C s ψ) (expI C t (I • C ψ)) t := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) (I • C) t
  have h2 := (((ContinuousLinearMap.apply ℂ H ψ).restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt t h
  simpa [expI, Function.comp_def] using h2

/-- The bounded form of `|e^{iθ} - 1| ≤ |θ|`. -/
theorem norm_expI_sub_apply_le {C : H →L[ℂ] H} (hC : IsSelfAdjoint C) (t : ℝ) (ψ : H) :
    ‖expI C t ψ - ψ‖ ≤ |t| * ‖C ψ‖ := by
  have hcont : Continuous fun s : ℝ => expI C s (I • C ψ) := by
    have : Continuous fun s : ℝ => expI C s := by
          unfold expI; fun_prop
    exact (ContinuousLinearMap.apply ℂ H (I • C ψ)).continuous.comp this
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s : ℝ => expI C s ψ) (a := 0) (b := t) (f' := fun s => expI C s (I • C ψ))
    (fun s _ => hasDerivAt_expI_apply C ψ s) (hcont.intervalIntegrable _ _)
  rw [expI_zero] at h
  simp [expI_zero] at h
  rw [← h]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
    (f := fun s => expI C s (I • C ψ)) (C := ‖C ψ‖) (fun s _ => by
      rw [norm_expI_apply hC, norm_smul]; simp)
  simpa [mul_comm] using this

end LiebLiniger.FixedPeriod.EXT.Stone
