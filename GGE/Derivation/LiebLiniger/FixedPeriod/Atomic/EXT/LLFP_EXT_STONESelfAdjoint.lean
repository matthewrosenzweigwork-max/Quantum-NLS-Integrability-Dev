import LiebLiniger.FixedPeriod.Atomic.EXT.LLFP_EXT_STONEGroup
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! LLFP-EXT-STONE, part 3: the generator of a strongly continuous unitary group is densely
defined and self-adjoint (Stone's theorem, group → self-adjoint generator), proved directly
from the group law without any spectral theorem. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Complex intervalIntegral
open scoped LinearPMap
namespace LiebLiniger.FixedPeriod.EXT.Stone
namespace StronglyContinuousUnitaryGroup
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (W : StronglyContinuousUnitaryGroup H)

/-- Orbit integral `F_ψ(u) = ∫₀^u U(r)ψ dr`. -/
def orbitIntegral (ψ : H) (u : ℝ) : H := ∫ r in (0 : ℝ)..u, W.U r ψ

theorem intervalIntegrable_orbit (ψ : H) (a b : ℝ) :
    IntervalIntegrable (fun r : ℝ => W.U r ψ) volume a b :=
  (W.continuous ψ).intervalIntegrable a b

theorem hasDerivAt_orbitIntegral (ψ : H) (u : ℝ) :
    HasDerivAt (W.orbitIntegral ψ) (W.U u ψ) u :=
  integral_hasDerivAt_right (W.intervalIntegrable_orbit ψ 0 u)
    ((W.continuous ψ).stronglyMeasurableAtFilter _ _) (W.continuous ψ).continuousAt

theorem orbitIntegral_zero (ψ : H) : W.orbitIntegral ψ 0 = 0 := by
  simp [orbitIntegral]

/-- `U(t) F_ψ(ε) = F_ψ(t+ε) - F_ψ(t)`. -/
theorem map_orbitIntegral (ψ : H) (ε t : ℝ) :
    W.U t (W.orbitIntegral ψ ε) = W.orbitIntegral ψ (t + ε) - W.orbitIntegral ψ t := by
  have h1 : W.U t (W.orbitIntegral ψ ε) = ∫ r in (0 : ℝ)..ε, W.U t (W.U r ψ) :=
    ((W.U t).intervalIntegral_comp_comm (W.intervalIntegrable_orbit ψ 0 ε)).symm
  have h2 : (∫ r in (0 : ℝ)..ε, W.U t (W.U r ψ)) = ∫ r in (0 : ℝ)..ε, W.U (t + r) ψ := by
    congr 1; funext r; rw [W.apply_add]
  have h3 : (∫ r in (0 : ℝ)..ε, W.U (t + r) ψ) = ∫ r in (t + 0)..(t + ε), W.U r ψ :=
    intervalIntegral.integral_comp_add_left (fun r => W.U r ψ) t
  have h4 : (∫ r in (t + 0)..(t + ε), W.U r ψ) =
      (∫ r in (0 : ℝ)..(t + ε), W.U r ψ) - ∫ r in (0 : ℝ)..t, W.U r ψ := by
    rw [add_zero, intervalIntegral.integral_interval_sub_left
      (W.intervalIntegrable_orbit ψ 0 (t + ε)) (W.intervalIntegrable_orbit ψ 0 t)]
  rw [h1, h2, h3, h4]; rfl

/-- Smoothed vectors `F_ψ(ε)` lie in the domain, with `dU F_ψ(ε) = U(ε)ψ - ψ`. -/
theorem hasDerivAt_smoothed (ψ : H) (ε : ℝ) :
    HasDerivAt (fun t : ℝ => W.U t (W.orbitIntegral ψ ε)) (W.U ε ψ - ψ) 0 := by
  have h1 := (W.hasDerivAt_orbitIntegral ψ (0 + ε)).comp_add_const 0 ε
  have h2 := W.hasDerivAt_orbitIntegral ψ 0
  have h3 := h1.sub h2
  rw [zero_add, W.apply_zero] at h3
  refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  exact W.map_orbitIntegral ψ ε t

theorem smoothed_mem_domain (ψ : H) (ε : ℝ) : W.orbitIntegral ψ ε ∈ W.domain :=
  ⟨_, W.hasDerivAt_smoothed ψ ε⟩

/-- The generator is densely defined. -/
theorem dense_domain : Dense (W.generator.domain : Set H) := by
  intro ψ
  have hd := W.hasDerivAt_orbitIntegral ψ 0
  rw [hasDerivAt_iff_tendsto_slope_zero] at hd
  rw [W.orbitIntegral_zero] at hd
  simp only [zero_add, sub_zero, W.apply_zero] at hd
  refine mem_closure_of_tendsto hd ?_
  exact Filter.Eventually.of_forall fun t => Submodule.smul_mem _ _ (W.smoothed_mem_domain ψ t)

theorem inner_map_neg (t : ℝ) (x y : H) : ⟪W.U (-t) x, y⟫_ℂ = ⟪x, W.U t y⟫_ℂ := by
  have := W.inner_left (-t) x y
  rwa [neg_neg] at this

/-- Weak derivative of `t ↦ ⟪φ, U(t) η⟫` when `η` lies in the domain of the adjoint. -/
theorem hasDerivAt_pairing {η w' : H}
    (hadj : ∀ x : W.generator.domain, ⟪w', (x : H)⟫_ℂ = ⟪η, W.generator x⟫_ℂ)
    (φ : W.generator.domain) (t : ℝ) :
    HasDerivAt (fun t : ℝ => ⟪(φ : H), W.U t η⟫_ℂ) ⟪(φ : H), W.U t (I • w')⟫_ℂ t := by
  have hφ : φ.1 ∈ W.domain := φ.2
  have h1 : HasDerivAt (fun t : ℝ => W.U (-t) (φ : H)) ((-1 : ℝ) • W.U (-t) (W.dU φ)) t :=
    (W.hasDerivAt_everywhere hφ (-t)).scomp t (hasDerivAt_neg t)
  have h2 := HasDerivAt.inner ℂ h1 (hasDerivAt_const t η)
  have hfun : (fun t : ℝ => ⟪(φ : H), W.U t η⟫_ℂ) = fun t : ℝ => ⟪W.U (-t) (φ : H), η⟫_ℂ := by
    funext r; exact (W.inner_map_neg r _ _).symm
  rw [hfun]
  convert h2 using 1
  -- compute the derivative value
  set x : W.generator.domain := ⟨W.U (-t) (φ : H), W.map_mem_domain hφ (-t)⟩ with hx
  have hGx : W.generator x = W.U (-t) (W.generator φ) := W.generator_map hφ (-t)
  have e1 : W.U (-t) (W.dU φ) = I • W.generator x := by
    rw [W.dU_eq_I_smul_generator φ, map_smul, hGx]
  have e2 : ⟪W.generator x, η⟫_ℂ = ⟪(x : H), w'⟫_ℂ := by
    rw [← inner_conj_symm, ← hadj x, inner_conj_symm]
  simp only [inner_zero_right, zero_add]
  have e3 : ⟪(x : H), w'⟫_ℂ = ⟪(φ : H), W.U t w'⟫_ℂ := W.inner_map_neg t _ _
  rw [e1]
  simp only [neg_smul, one_smul, inner_neg_left, inner_smul_left, Complex.conj_I, e2, e3,
    map_smul, inner_smul_right]
  ring

/-- The key identity: `U(t)η - η = ∫₀^t U(s) (i G†η) ds`, tested against the dense domain. -/
theorem pairing_integral {η w' : H}
    (hadj : ∀ x : W.generator.domain, ⟪w', (x : H)⟫_ℂ = ⟪η, W.generator x⟫_ℂ)
    (φ : W.generator.domain) (t : ℝ) :
    ⟪(φ : H), W.U t η - η - ∫ s in (0 : ℝ)..t, W.U s (I • w')⟫_ℂ = 0 := by
  have hcont : Continuous fun s : ℝ => ⟪(φ : H), W.U s (I • w')⟫_ℂ :=
    continuous_const.inner (W.continuous _)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => ⟪(φ : H), W.U t η⟫_ℂ) (a := 0) (b := t)
    (f' := fun s : ℝ => ⟪(φ : H), W.U s (I • w')⟫_ℂ)
    (fun s _ => W.hasDerivAt_pairing hadj φ s) (hcont.intervalIntegrable _ _)
  have hcomm : ∫ s in (0 : ℝ)..t, ⟪(φ : H), W.U s (I • w')⟫_ℂ
      = ⟪(φ : H), ∫ s in (0 : ℝ)..t, W.U s (I • w')⟫_ℂ :=
    (innerSL ℂ (φ : H)).intervalIntegral_comp_comm (W.intervalIntegrable_orbit _ 0 t)
  rw [hcomm, W.apply_zero] at hftc
  rw [inner_sub_right, inner_sub_right, hftc]
  ring

theorem eq_orbit_integral {η w' : H}
    (hadj : ∀ x : W.generator.domain, ⟪w', (x : H)⟫_ℂ = ⟪η, W.generator x⟫_ℂ) (t : ℝ) :
    W.U t η = η + ∫ s in (0 : ℝ)..t, W.U s (I • w') := by
  set v := W.U t η - η - ∫ s in (0 : ℝ)..t, W.U s (I • w') with hv
  have hclosed : IsClosed {φ : H | ⟪φ, v⟫_ℂ = 0} :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  have hsub : (W.generator.domain : Set H) ⊆ {φ : H | ⟪φ, v⟫_ℂ = 0} :=
    fun φ hφ => W.pairing_integral hadj ⟨φ, hφ⟩ t
  have huniv := (W.dense_domain.closure_eq ▸ closure_minimal hsub hclosed)
  have hv0 : ⟪v, v⟫_ℂ = 0 := huniv (Set.mem_univ v)
  have : v = 0 := inner_self_eq_zero.1 hv0
  rw [hv, sub_sub, sub_eq_zero] at this
  exact this

theorem hasDerivAt_orbitIntegral_zero (ψ : H) : HasDerivAt (W.orbitIntegral ψ) ψ 0 := by
  simpa [W.apply_zero] using W.hasDerivAt_orbitIntegral ψ 0

/-- Every vector of the domain of the adjoint is strongly differentiable at zero with
derivative `i G† η`. -/
theorem hasDerivAt_of_adjoint (η : (W.generator†).domain) :
    HasDerivAt (fun t : ℝ => W.U t (η : H)) (I • (W.generator†) η) 0 := by
  have hd := W.dense_domain
  have hadj : ∀ x : W.generator.domain, ⟪(W.generator†) η, (x : H)⟫_ℂ
      = ⟪(η : H), W.generator x⟫_ℂ :=
    fun x => LinearPMap.adjoint_isFormalAdjoint hd η x
  have hF := W.hasDerivAt_orbitIntegral_zero (I • (W.generator†) η)
  refine (hF.const_add (η : H)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  exact W.eq_orbit_integral hadj t

/-- The adjoint of the generator is contained in the generator. -/
theorem adjoint_le_generator : W.generator† ≤ W.generator := by
  refine ⟨fun η hη => ⟨_, W.hasDerivAt_of_adjoint ⟨η, hη⟩⟩, fun η ζ hηζ => ?_⟩
  have h1 := W.hasDerivAt_of_adjoint η
  have h2 : W.dU (ζ : H) = I • (W.generator†) η := by
    apply W.dU_eq
    rw [← hηζ]; exact h1
  rw [W.generator_apply, h2, smul_smul]
  simp

/-- **Stone's theorem, group → self-adjoint generator.** The generator of a strongly
continuous unitary group is a self-adjoint operator, i.e. `G† = G`
(as `LinearPMap`s: same domain and same action). -/
theorem isSelfAdjoint_generator : IsSelfAdjoint W.generator := by
  rw [LinearPMap.isSelfAdjoint_def]
  refine le_antisymm W.adjoint_le_generator ?_
  exact LinearPMap.IsFormalAdjoint.le_adjoint W.dense_domain W.generator_isFormalAdjoint

end StronglyContinuousUnitaryGroup
end LiebLiniger.FixedPeriod.EXT.Stone
