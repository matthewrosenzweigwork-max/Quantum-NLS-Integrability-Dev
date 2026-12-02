import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! LLFP-EXT-STONE, part 2: the generator of a strongly continuous unitary group.

`StronglyContinuousUnitaryGroup H` is only the hypothesis of Stone's theorem (a unitary
representation of `ℝ` that is strongly continuous); the generator below is DEFINED from it
(domain = strong-differentiability domain at zero, `G ψ = -i d/dt U(t)ψ|₀`), and all its
properties (dense domain, symmetry, self-adjointness) are proved. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Complex
namespace LiebLiniger.FixedPeriod.EXT.Stone

/-- A strongly continuous one-parameter unitary group on a complex Hilbert space. -/
structure StronglyContinuousUnitaryGroup (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] where
  U : ℝ → H →L[ℂ] H
  map_zero : U 0 = 1
  map_add : ∀ s t, U (s + t) = U s * U t
  unitary : ∀ t, U t ∈ unitary (H →L[ℂ] H)
  continuous : ∀ x : H, Continuous fun t => U t x

namespace StronglyContinuousUnitaryGroup
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (W : StronglyContinuousUnitaryGroup H)

theorem apply_add (s t : ℝ) (x : H) : W.U (s + t) x = W.U s (W.U t x) := by
  rw [W.map_add]; rfl

theorem apply_zero (x : H) : W.U 0 x = x := by rw [W.map_zero]; rfl

theorem inner_left (t : ℝ) (x y : H) : ⟪W.U t x, y⟫_ℂ = ⟪x, W.U (-t) y⟫_ℂ := by
  have h1 : (W.U (-t)) = star (W.U t) := by
    have hU := W.unitary t
    have h2 : W.U (-t) * W.U t = 1 := by rw [← W.map_add, neg_add_cancel, W.map_zero]
    have h3 : star (W.U t) * W.U t = 1 := (Unitary.mem_iff.1 hU).1
    calc W.U (-t) = W.U (-t) * (W.U t * star (W.U t)) := by
          rw [(Unitary.mem_iff.1 hU).2, mul_one]
      _ = (W.U (-t) * W.U t) * star (W.U t) := by rw [mul_assoc]
      _ = star (W.U t) := by rw [h2, one_mul]
  rw [h1, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

theorem inner_map (t : ℝ) (x y : H) : ⟪W.U t x, W.U t y⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [W.inner_left, ← W.apply_add, neg_add_cancel, W.apply_zero]

theorem norm_map (t : ℝ) (x : H) : ‖W.U t x‖ = ‖x‖ := by
  have := W.inner_map t x x
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at this
  have h : ‖W.U t x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast this
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

theorem map_neg_apply (t : ℝ) (x : H) : W.U (-t) (W.U t x) = x := by
  rw [← W.apply_add, neg_add_cancel, W.apply_zero]

/-- Strong-differentiability domain at zero. -/
def domain : Submodule ℂ H where
  carrier := {ψ | ∃ w : H, HasDerivAt (fun t : ℝ => W.U t ψ) w 0}
  zero_mem' := ⟨0, (hasDerivAt_const (0 : ℝ) (0 : H)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => by simp)⟩
  add_mem' := by
    rintro a b ⟨u, hu⟩ ⟨v, hv⟩
    exact ⟨u + v, (hu.add hv).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp)⟩
  smul_mem' := by
    rintro c a ⟨u, hu⟩
    exact ⟨c • u, (hu.const_smul c).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp)⟩

/-- The total derivative `d/dt U(t)ψ` at `0` (meaningful on `domain`). -/
def dU (ψ : H) : H := deriv (fun t : ℝ => W.U t ψ) 0

theorem hasDerivAt_dU {ψ : H} (h : ψ ∈ W.domain) :
    HasDerivAt (fun t : ℝ => W.U t ψ) (W.dU ψ) 0 := by
  obtain ⟨w, hw⟩ := h
  rw [dU, hw.deriv]; exact hw

theorem dU_eq {ψ w : H} (hw : HasDerivAt (fun t : ℝ => W.U t ψ) w 0) : W.dU ψ = w := by
  rw [dU, hw.deriv]

theorem dU_add {a b : H} (ha : a ∈ W.domain) (hb : b ∈ W.domain) :
    W.dU (a + b) = W.dU a + W.dU b :=
  W.dU_eq ((W.hasDerivAt_dU ha).add (W.hasDerivAt_dU hb) |>.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => by simp))

theorem dU_smul (c : ℂ) {a : H} (ha : a ∈ W.domain) : W.dU (c • a) = c • W.dU a :=
  W.dU_eq ((W.hasDerivAt_dU ha).const_smul c |>.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => by simp))

/-- The generator `G ψ = -i d/dt U(t)ψ|_{t=0}` on the strong-differentiability domain. -/
def generator : H →ₗ.[ℂ] H where
  domain := W.domain
  toFun :=
    { toFun := fun x => (-I) • W.dU (x : H)
      map_add' := fun x y => by
        rw [Submodule.coe_add, W.dU_add x.2 y.2, smul_add]
      map_smul' := fun c x => by
        rw [Submodule.coe_smul, W.dU_smul c x.2, RingHom.id_apply, smul_comm] }

theorem generator_apply (ψ : W.generator.domain) : W.generator ψ = (-I) • W.dU (ψ : H) := rfl

theorem generator_domain : W.generator.domain = W.domain := rfl

theorem dU_eq_I_smul_generator (ψ : W.generator.domain) : W.dU (ψ : H) = I • W.generator ψ := by
  rw [generator_apply, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]

/-- Domain exactly the strong-differentiability domain at zero, derivative `i G`. -/
theorem hasDerivAt_generator (ψ : W.generator.domain) :
    HasDerivAt (fun t : ℝ => W.U t (ψ : H)) (I • W.generator ψ) 0 := by
  rw [← W.dU_eq_I_smul_generator]; exact W.hasDerivAt_dU ψ.2

theorem mem_generator_domain_iff (ψ : H) :
    ψ ∈ W.generator.domain ↔ ∃ w : H, HasDerivAt (fun t : ℝ => W.U t ψ) w 0 := Iff.rfl

/-- `U(s)` maps the domain into itself and commutes with `G`. -/
theorem hasDerivAt_everywhere {ψ : H} (h : ψ ∈ W.domain) (t : ℝ) :
    HasDerivAt (fun t : ℝ => W.U t ψ) (W.U t (W.dU ψ)) t := by
  have h1 : HasDerivAt (fun r : ℝ => W.U t (W.U r ψ)) (W.U t (W.dU ψ)) 0 :=
    ((W.U t).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (W.hasDerivAt_dU h)
  have h2 : HasDerivAt (fun r : ℝ => W.U t (W.U (r - t) ψ)) (W.U t (W.dU ψ)) t := by
    have := (W.U t |>.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (t - t) (by
      rw [sub_self]; exact W.hasDerivAt_dU h)
    exact (this.comp_sub_const t t)
  refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
  show W.U r ψ = W.U t (W.U (r - t) ψ)
  rw [← W.apply_add]; congr 1; ring

theorem map_mem_domain {ψ : H} (h : ψ ∈ W.domain) (s : ℝ) : W.U s ψ ∈ W.domain := by
  refine ⟨W.U s (W.dU ψ), ?_⟩
  have h1 : HasDerivAt (fun r : ℝ => W.U s (W.U r ψ)) (W.U s (W.dU ψ)) 0 :=
    ((W.U s).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (W.hasDerivAt_dU h)
  refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
  show W.U r (W.U s ψ) = W.U s (W.U r ψ)
  rw [← W.apply_add, ← W.apply_add, add_comm]

theorem dU_map {ψ : H} (h : ψ ∈ W.domain) (s : ℝ) : W.dU (W.U s ψ) = W.U s (W.dU ψ) := by
  refine W.dU_eq ?_
  have h1 : HasDerivAt (fun r : ℝ => W.U s (W.U r ψ)) (W.U s (W.dU ψ)) 0 :=
    ((W.U s).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (W.hasDerivAt_dU h)
  refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
  show W.U r (W.U s ψ) = W.U s (W.U r ψ)
  rw [← W.apply_add, ← W.apply_add, add_comm]

theorem generator_map {ψ : H} (h : ψ ∈ W.generator.domain) (s : ℝ) :
    W.generator ⟨W.U s ψ, W.map_mem_domain h s⟩ = W.U s (W.generator ⟨ψ, h⟩) := by
  rw [generator_apply, generator_apply]
  show (-I) • W.dU (W.U s ψ) = W.U s ((-I) • W.dU ψ)
  rw [W.dU_map h s, map_smul]

/-- Symmetry: `⟪Gφ, ψ⟫ = ⟪φ, Gψ⟫` on the domain. -/
theorem generator_isFormalAdjoint : W.generator.IsFormalAdjoint W.generator := by
  intro a b
  have ha := W.hasDerivAt_dU a.2
  have hb := W.hasDerivAt_dU b.2
  have hd := HasDerivAt.inner ℂ ha hb
  have hconst : HasDerivAt (fun t : ℝ => ⟪W.U t (a : H), W.U t (b : H)⟫_ℂ) 0 0 := by
    refine (hasDerivAt_const (0 : ℝ) (⟪(a : H), (b : H)⟫_ℂ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_)
    exact W.inner_map t _ _
  have h0 := hd.unique hconst
  simp only [W.apply_zero] at h0
  rw [W.dU_eq_I_smul_generator a, W.dU_eq_I_smul_generator b, inner_smul_right,
    inner_smul_left] at h0
  simp only [Complex.conj_I] at h0
  have h3 : Complex.I * (⟪(a : H), W.generator b⟫_ℂ - ⟪W.generator a, (b : H)⟫_ℂ) = 0 := by
    linear_combination h0
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact absurd h4 Complex.I_ne_zero
  · exact (sub_eq_zero.1 h4).symm

end StronglyContinuousUnitaryGroup
end LiebLiniger.FixedPeriod.EXT.Stone
