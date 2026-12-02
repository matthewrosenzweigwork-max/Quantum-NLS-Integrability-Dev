import LiebLiniger.FixedPeriod.Atomic.EXT.LLFP_EXT_STONESpectral
import LiebLiniger.FixedPeriod.Atomic.EXT.LLFP_EXT_STONESelfAdjoint

/-! LLFP-EXT-STONE, part 8: for self-adjoint `G`, `t ↦ spectralExp G t` is a strongly
continuous unitary group, and its generator is `G`. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped InnerProductSpace LinearPMap
open Complex Filter Topology MeasureTheory intervalIntegral
namespace LiebLiniger.FixedPeriod.EXT.Stone
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {G : H →ₗ.[ℂ] H} (hG : IsSelfAdjoint G)

theorem continuous_spectralExp_dom {ψ : H} (hψ : ψ ∈ G.domain) :
    Continuous fun t : ℝ => spectralExp hG t ψ := by
  refine (LipschitzWith.of_dist_le_mul (K := ‖G ⟨ψ, hψ⟩‖₊) (fun t s => ?_)).continuous
  have h1 : spectralExp hG t ψ - spectralExp hG s ψ =
      spectralExp hG s (spectralExp hG (t - s) ψ - ψ) := by
    have := spectralExp_add hG s (t - s)
    rw [add_sub_cancel] at this
    rw [map_sub, ← ContinuousLinearMap.mul_apply, ← this]
  rw [dist_eq_norm, h1, norm_spectralExp_apply, Real.dist_eq]
  have := norm_spectralExp_sub_le hG (t - s) hψ
  simpa [mul_comm] using this

theorem continuous_spectralExp (φ : H) : Continuous fun t : ℝ => spectralExp hG t φ := by
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 (hG.dense_domain φ)
  have hunif : TendstoUniformly (fun (k : ℕ) (t : ℝ) => spectralExp hG t (u k))
      (fun t => spectralExp hG t φ) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim ε hε
    filter_upwards [eventually_ge_atTop N] with n hn t
    rw [dist_eq_norm, ← map_sub, norm_spectralExp_apply, ← dist_eq_norm, dist_comm]
    exact hN n hn
  exact hunif.continuous (Filter.Eventually.of_forall fun k => continuous_spectralExp_dom hG (hu k)).frequently

/-- `exp(i t G)` as a strongly continuous one-parameter unitary group. -/
def spectralGroup : StronglyContinuousUnitaryGroup H where
  U := spectralExp hG
  map_zero := spectralExp_zero hG
  map_add := spectralExp_add hG
  unitary := spectralExp_unitary hG
  continuous := continuous_spectralExp hG

local instance instNormedAlgebraRat'' : NormedAlgebra ℚ (H →L[ℂ] H) :=
  NormedAlgebra.restrictScalars ℚ ℂ _

theorem continuous_expI_apply (C : H →L[ℂ] H) (v : H) :
    Continuous fun s : ℝ => expI C s v := by
  have : Continuous fun s : ℝ => expI C s := by
    unfold expI; fun_prop
  exact (ContinuousLinearMap.apply ℂ H v).continuous.comp this

/-- On `Dom G`: `exp(itG)ψ - ψ = ∫₀^t exp(isG) (i G ψ) ds`. -/
theorem spectralExp_sub_eq_integral (t : ℝ) {ψ : H} (hψ : ψ ∈ G.domain) :
    spectralExp hG t ψ - ψ = ∫ s in (0 : ℝ)..t, spectralExp hG s (I • G ⟨ψ, hψ⟩) := by
  -- the approximants satisfy the same identity
  have happ : ∀ n : ℕ, approxExp hG n t ψ - ψ =
      ∫ s in (0 : ℝ)..t, approxExp hG n s (I • yosida hG ((n : ℝ) + 1) ψ) := by
    intro n
    have hcont : Continuous fun s : ℝ => approxExp hG n s (I • yosida hG ((n : ℝ) + 1) ψ) :=
      continuous_expI_apply _ _
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ => approxExp hG n s ψ) (a := 0) (b := t)
      (f' := fun s => approxExp hG n s (I • yosida hG ((n : ℝ) + 1) ψ))
      (fun s _ => hasDerivAt_expI_apply (yosida hG ((n : ℝ) + 1)) ψ s)
      (hcont.intervalIntegrable _ _)
    rw [h]
    simp [approxExp, expI_zero]
  have hv : Tendsto (fun n : ℕ => I • yosida hG ((n : ℝ) + 1) ψ) atTop (nhds (I • G ⟨ψ, hψ⟩)) :=
    ((tendsto_yosida hG hψ).comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).const_smul I
  have hint : Tendsto (fun n : ℕ => ∫ s in (0 : ℝ)..t,
        approxExp hG n s (I • yosida hG ((n : ℝ) + 1) ψ)) atTop
      (nhds (∫ s in (0 : ℝ)..t, spectralExp hG s (I • G ⟨ψ, hψ⟩))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => ‖G ⟨ψ, hψ⟩‖) (Filter.Eventually.of_forall fun n => ?_)
      (Filter.Eventually.of_forall fun n => Filter.Eventually.of_forall fun s _ => ?_)
      intervalIntegrable_const (Filter.Eventually.of_forall fun s _ => ?_)
    · exact (continuous_expI_apply _ _).aestronglyMeasurable
    · rw [approxExp, norm_expI_apply (yosida_isSelfAdjoint hG (yosida_succ_ne n)), norm_smul]
      simpa using norm_yosida_apply_le hG (by positivity : (0 : ℝ) < (n : ℝ) + 1) hψ
    · exact tendsto_approxExp_apply_of_tendsto hG s hv
  have hlim : Tendsto (fun n : ℕ => approxExp hG n t ψ - ψ) atTop
      (nhds (spectralExp hG t ψ - ψ)) := (tendsto_approxExp hG t ψ).sub_const ψ
  exact tendsto_nhds_unique hlim (hint.congr (fun n => (happ n).symm))

/-- Every `ψ ∈ Dom G` is strongly differentiable at `0` along `exp(itG)` with derivative `iGψ`. -/
theorem hasDerivAt_spectralExp {ψ : H} (hψ : ψ ∈ G.domain) :
    HasDerivAt (fun t : ℝ => spectralExp hG t ψ) (I • G ⟨ψ, hψ⟩) 0 := by
  set v := I • G ⟨ψ, hψ⟩ with hv
  have hF := (spectralGroup hG).hasDerivAt_orbitIntegral_zero v
  have hF' : HasDerivAt (fun t : ℝ => ψ + (spectralGroup hG).orbitIntegral v t) v 0 :=
    hF.const_add ψ
  refine hF'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  show spectralExp hG t ψ = ψ + ∫ s in (0 : ℝ)..t, spectralExp hG s v
  rw [← spectralExp_sub_eq_integral hG t hψ]; abel

/-- The adjoint reverses the order of densely defined operators. -/
theorem adjoint_le_adjoint {S T : H →ₗ.[ℂ] H} (hS : Dense (S.domain : Set H))
    (hT : Dense (T.domain : Set H)) (h : S ≤ T) : T† ≤ S† := by
  have key : ∀ (η : (T†).domain) (x : S.domain), ⟪(T†) η, (x : H)⟫_ℂ = ⟪(η : H), S x⟫_ℂ := by
    intro η x
    have h1 := LinearPMap.adjoint_isFormalAdjoint hT η ⟨x, h.1 x.2⟩
    have h2 : T ⟨(x : H), h.1 x.2⟩ = S x := (h.2 (x := x) (y := ⟨(x : H), h.1 x.2⟩) rfl).symm
    simpa [h2] using h1
  refine ⟨fun η hη => ?_, fun η ζ hηζ => ?_⟩
  · exact LinearPMap.mem_adjoint_domain_of_exists η ⟨(T†) ⟨η, hη⟩, fun x => key ⟨η, hη⟩ x⟩
  · have hz : (ζ : H) = η := hηζ.symm
    exact (LinearPMap.adjoint_apply_eq hS ζ (fun x => by rw [hz]; exact key η x)).symm

/-- **The generator of `exp(itG)` is `G`.** -/
theorem generator_spectralGroup : (spectralGroup hG).generator = G := by
  set W := spectralGroup hG with hW
  have hle : G ≤ W.generator := by
    refine ⟨fun ψ hψ => ⟨_, hasDerivAt_spectralExp hG hψ⟩, fun ψ ζ hψζ => ?_⟩
    have hψ : (ψ : H) ∈ G.domain := ψ.2
    have h1 : HasDerivAt (fun t : ℝ => W.U t (ζ : H)) (I • G ψ) 0 := by
      rw [← hψζ]
      exact hasDerivAt_spectralExp hG hψ
    have h2 : W.dU (ζ : H) = I • G ψ := W.dU_eq h1
    rw [W.generator_apply, h2, smul_smul]
    simp
  have hSA : IsSelfAdjoint W.generator := W.isSelfAdjoint_generator
  have hG' : G† = G := LinearPMap.isSelfAdjoint_def.1 hG
  have hW' : W.generator† = W.generator := LinearPMap.isSelfAdjoint_def.1 hSA
  refine le_antisymm ?_ hle
  have := adjoint_le_adjoint hG.dense_domain W.dense_domain hle
  rwa [hW', hG'] at this

end LiebLiniger.FixedPeriod.EXT.Stone
