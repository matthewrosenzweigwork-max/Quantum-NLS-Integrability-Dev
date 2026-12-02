import LiebLiniger.FixedPeriod.Atomic.EXT.LLFP_EXT_STONEUnique
import LiebLiniger.FixedPeriod.Atomic.EXT.LLFP_EXT_STONEGraph

/-! # LLFP-EXT-STONE: Stone's theorem, spectral exponential and closed-operator graphs

On a complex Hilbert space `H` (`[NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]`)

* `StronglyContinuousUnitaryGroup H` — hypothesis of Stone's theorem (a family `U : ℝ → H →L[ℂ] H`
  of unitaries with `U 0 = 1`, `U (s+t) = U s * U t`, strongly continuous in `t`);
* `W.generator : H →ₗ.[ℂ] H` — DEFINED: domain = `{ψ | t ↦ U t ψ differentiable at 0}`,
  `G ψ = -i d/dt U(t)ψ|₀`;
* `spectralExp hG t : H →L[ℂ] H` — `exp(itG)` for a self-adjoint `G` (`hG : IsSelfAdjoint G`,
  Mathlib's `LinearPMap` adjoint), defined as the strong limit `lim_n exp(it B_n)` of the
  exponentials of the bounded self-adjoint resolvent approximants
  `B_n = λ_n² G (G² + λ_n²)⁻¹ = (λ_n²/2)((G - iλ_n)⁻¹ + (G + iλ_n)⁻¹)`, `λ_n = n + 1`.

Everything below is proved; see the evidence README for the exact statements and the list of
what is NOT covered (identification with a projection-valued measure). -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped InnerProductSpace LinearPMap
open Complex
namespace LiebLiniger.FixedPeriod.EXT.Stone
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem spectralExp_congr {G G' : H →ₗ.[ℂ] H} (h : G = G') (hG : IsSelfAdjoint G)
    (hG' : IsSelfAdjoint G') (t : ℝ) : spectralExp hG t = spectralExp hG' t := by
  subst h; rfl

namespace StronglyContinuousUnitaryGroup
variable (W : StronglyContinuousUnitaryGroup H)

/-- **Stone (existence).** The generator of `U` is self-adjoint and `U(t) = exp(itG)`. -/
theorem stone_existence :
    ∃ hG : IsSelfAdjoint W.generator, ∀ t : ℝ, W.U t = spectralExp hG t := by
  refine ⟨W.isSelfAdjoint_generator, fun t => ?_⟩
  exact W.U_eq_of_generator_eq (spectralGroup W.isSelfAdjoint_generator)
    (generator_spectralGroup W.isSelfAdjoint_generator).symm t

/-- **Stone (uniqueness).** A self-adjoint `G'` with `U(t) = exp(itG')` for all `t` is the
generator of `U`. -/
theorem stone_uniqueness {G' : H →ₗ.[ℂ] H} (hG' : IsSelfAdjoint G')
    (h : ∀ t : ℝ, W.U t = spectralExp hG' t) : G' = W.generator := by
  have hW : W = spectralGroup hG' := by
    obtain ⟨U, a, b, c, d⟩ := W
    have hU : U = spectralExp hG' := funext h
    subst hU
    rfl
  rw [hW]
  exact (generator_spectralGroup hG').symm

/-- **Stone's theorem** for a strongly continuous one-parameter unitary group `U` on a
complex Hilbert space: the generator `G` (domain = strong-differentiability domain at zero)
is self-adjoint and is the unique self-adjoint operator with `U(t) = exp(itG)`; its domain is
exactly the differentiability domain and the derivative at zero is `iGψ`. -/
theorem stone_theorem :
    ∃! G : H →ₗ.[ℂ] H, ∃ hG : IsSelfAdjoint G, ∀ t : ℝ, W.U t = spectralExp hG t := by
  refine ⟨W.generator, W.stone_existence, ?_⟩
  rintro G' ⟨hG', h⟩
  exact W.stone_uniqueness hG' h

theorem generator_domain_iff (ψ : H) :
    ψ ∈ W.generator.domain ↔ ∃ w : H, HasDerivAt (fun t : ℝ => W.U t ψ) w 0 := Iff.rfl

theorem generator_hasDerivAt (ψ : W.generator.domain) :
    HasDerivAt (fun t : ℝ => W.U t (ψ : H)) (I • W.generator ψ) 0 :=
  W.hasDerivAt_generator ψ

end StronglyContinuousUnitaryGroup

/-- **The scalar-spectral inequality** `‖(exp(itG) - 1)ψ‖ ≤ |t| ‖Gψ‖` on `Dom G`, for every
self-adjoint `G`. -/
theorem norm_spectralExp_sub_le' {G : H →ₗ.[ℂ] H} (hG : IsSelfAdjoint G) (t : ℝ)
    (ψ : G.domain) : ‖spectralExp hG t (ψ : H) - (ψ : H)‖ ≤ |t| * ‖G ψ‖ :=
  norm_spectralExp_sub_le hG t ψ.2

/-- Self-adjoint operators are closed, so their graph is complete in the graph norm. -/
theorem completeSpace_graphL2_of_isSelfAdjoint {G : H →ₗ.[ℂ] H} (hG : IsSelfAdjoint G) :
    CompleteSpace (graphL2 G) :=
  completeSpace_graphL2 hG.isClosed

end LiebLiniger.FixedPeriod.EXT.Stone
