import LiebLiniger.FixedPeriod.Atomic.EXT.LLFP_EXT_STONESpectralGroup
import Mathlib.Analysis.Calculus.MeanValue

/-! LLFP-EXT-STONE, part 9: two strongly continuous unitary groups with the same generator
coincide (the uniqueness half of Stone's theorem), via the skew-symmetry of the generator
and `d/ds ⟪V(s)χ, U(s)ψ⟫ = 0`. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped InnerProductSpace LinearPMap
open Complex Filter Topology
namespace LiebLiniger.FixedPeriod.EXT.Stone
namespace StronglyContinuousUnitaryGroup
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (U V : StronglyContinuousUnitaryGroup H)

theorem inner_dU_skew {a b : H} (ha : a ∈ U.domain) (hb : b ∈ U.domain) :
    ⟪U.dU a, b⟫_ℂ + ⟪a, U.dU b⟫_ℂ = 0 := by
  have hd := HasDerivAt.inner ℂ (U.hasDerivAt_dU ha) (U.hasDerivAt_dU hb)
  have hconst : HasDerivAt (fun t : ℝ => ⟪U.U t a, U.U t b⟫_ℂ) 0 0 := by
    refine (hasDerivAt_const (0 : ℝ) (⟪a, b⟫_ℂ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_)
    exact U.inner_map t _ _
  have h0 := hd.unique hconst
  simp only [U.apply_zero] at h0
  rw [add_comm]
  exact h0

theorem dU_eq_of_generator_eq (h : U.generator = V.generator) {ψ : H} (hψ : ψ ∈ U.domain) :
    ψ ∈ V.domain ∧ V.dU ψ = U.dU ψ := by
  obtain ⟨hdom, hval⟩ := le_of_eq h
  have hV : ψ ∈ V.domain := hdom hψ
  refine ⟨hV, ?_⟩
  have h1 := hval (x := ⟨ψ, hψ⟩) (y := ⟨ψ, hV⟩) rfl
  rw [U.generator_apply, V.generator_apply] at h1
  have hI : (-I : ℂ) ≠ 0 := neg_ne_zero.2 Complex.I_ne_zero
  exact (smul_right_injective H hI h1).symm

/-- Two strongly continuous unitary groups with the same generator are equal. -/
theorem U_eq_of_generator_eq (h : U.generator = V.generator) (t : ℝ) : U.U t = V.U t := by
  have hdomV : ∀ ψ, ψ ∈ U.domain → ψ ∈ V.domain := fun ψ hψ => (U.dU_eq_of_generator_eq V h hψ).1
  have hdomU : ∀ ψ, ψ ∈ V.domain → ψ ∈ U.domain := fun ψ hψ =>
    (V.dU_eq_of_generator_eq U h.symm hψ).1
  have hdU : ∀ ψ, ψ ∈ U.domain → V.dU ψ = U.dU ψ := fun ψ hψ => (U.dU_eq_of_generator_eq V h hψ).2
  -- for `χ, ψ ∈ Dom`, `s ↦ ⟪V(s)χ, U(s)ψ⟫` is constant
  have hconst : ∀ χ ψ, χ ∈ U.domain → ψ ∈ U.domain → ∀ s : ℝ,
      ⟪V.U s χ, U.U s ψ⟫_ℂ = ⟪χ, ψ⟫_ℂ := by
    intro χ ψ hχ hψ s
    have hderiv : ∀ r : ℝ, HasDerivAt (fun s : ℝ => ⟪V.U s χ, U.U s ψ⟫_ℂ) 0 r := by
      intro r
      have h1 := V.hasDerivAt_everywhere (hdomV χ hχ) r
      have h2 := U.hasDerivAt_everywhere hψ r
      have h3 := HasDerivAt.inner ℂ h1 h2
      have hvr : V.U r χ ∈ U.domain := hdomU _ (V.map_mem_domain (hdomV χ hχ) r)
      have hur : U.U r ψ ∈ U.domain := U.map_mem_domain hψ r
      have e1 : U.U r (U.dU ψ) = U.dU (U.U r ψ) := (U.dU_map hψ r).symm
      have e2 : V.U r (V.dU χ) = U.dU (V.U r χ) := by
        rw [← V.dU_map (hdomV χ hχ) r, hdU _ hvr]
      rw [e1, e2] at h3
      have h4 := U.inner_dU_skew hvr hur
      rwa [add_comm, h4] at h3
    have hdiff : Differentiable ℝ (fun s : ℝ => ⟪V.U s χ, U.U s ψ⟫_ℂ) :=
      fun r => (hderiv r).differentiableAt
    have := is_const_of_deriv_eq_zero hdiff (fun r => (hderiv r).deriv) s 0
    simpa [V.apply_zero, U.apply_zero] using this
  have hagree : ∀ ψ, ψ ∈ U.domain → U.U t ψ = V.U t ψ := by
    intro ψ hψ
    have hzero : V.U (-t) (U.U t ψ) - ψ = 0 := by
      set w := V.U (-t) (U.U t ψ) - ψ with hw
      have hclosed : IsClosed {χ : H | ⟪χ, w⟫_ℂ = 0} :=
        isClosed_eq (continuous_id.inner continuous_const) continuous_const
      have hsub : (U.domain : Set H) ⊆ {χ : H | ⟪χ, w⟫_ℂ = 0} := by
        intro χ hχ
        show ⟪χ, w⟫_ℂ = 0
        rw [hw, inner_sub_right, ← V.inner_left, hconst χ ψ hχ hψ t, sub_self]
      have huniv : closure (U.domain : Set H) ⊆ {χ : H | ⟪χ, w⟫_ℂ = 0} :=
        closure_minimal hsub hclosed
      have hdense := U.dense_domain
      have hw0 : ⟪w, w⟫_ℂ = 0 := huniv (hdense w)
      exact inner_self_eq_zero.1 hw0
    have : V.U (-t) (U.U t ψ) = ψ := sub_eq_zero.1 hzero
    calc U.U t ψ = V.U t (V.U (-t) (U.U t ψ)) := by
          rw [← V.apply_add, add_neg_cancel, V.apply_zero]
      _ = V.U t ψ := by rw [this]
  have hfun : (⇑(U.U t) : H → H) = ⇑(V.U t) :=
    Continuous.ext_on U.dense_domain (U.U t).continuous (V.U t).continuous hagree
  exact ContinuousLinearMap.ext (fun x => congrFun hfun x)

end StronglyContinuousUnitaryGroup
end LiebLiniger.FixedPeriod.EXT.Stone
