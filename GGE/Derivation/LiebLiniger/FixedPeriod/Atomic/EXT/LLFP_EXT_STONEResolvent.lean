import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Topology.Algebra.Module.LinearPMap
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! LLFP-EXT-STONE, part 5: resolvents `(G - i s)⁻¹` (`s` real, nonzero) of a self-adjoint
operator `G` (Mathlib `LinearPMap`, `IsSelfAdjoint`): `G - i s` is a bijection of `Dom G`
onto `H` with bounded inverse of norm `≤ 1/|s|`. Proved from `G† = G` and closedness only. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped InnerProductSpace LinearPMap
open Complex
namespace LiebLiniger.FixedPeriod.EXT.Stone
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem sa_symm_inner {G : H →ₗ.[ℂ] H} (hG : IsSelfAdjoint G) (x y : G.domain) :
    ⟪G x, (y : H)⟫_ℂ = ⟪(x : H), G y⟫_ℂ := by
  have hd := hG.dense_domain
  have hG' : G† = G := LinearPMap.isSelfAdjoint_def.1 hG
  have := LinearPMap.adjoint_isFormalAdjoint hd
  rw [hG'] at this
  exact this x y

theorem sa_im_inner_self {G : H →ₗ.[ℂ] H} (hG : IsSelfAdjoint G) (x : G.domain) :
    (⟪G x, (x : H)⟫_ℂ).im = 0 := by
  have h := sa_symm_inner hG x x
  have h2 : (starRingEnd ℂ) ⟪G x, (x : H)⟫_ℂ = ⟪G x, (x : H)⟫_ℂ := by
    rw [inner_conj_symm, h]
  exact Complex.conj_eq_iff_im.1 h2

/-- `‖(G - i s)x‖² = ‖Gx‖² + s²‖x‖²` for a symmetric operator. -/
theorem sa_norm_shift_sq {G : H →ₗ.[ℂ] H} (hG : IsSelfAdjoint G) (s : ℝ) (x : G.domain) :
    ‖G x - ((I * s : ℂ)) • (x : H)‖ ^ 2 = ‖G x‖ ^ 2 + s ^ 2 * ‖(x : H)‖ ^ 2 := by
  rw [norm_sub_sq (𝕜 := ℂ)]
  have h1 : RCLike.re ⟪G x, ((I * s : ℂ)) • (x : H)⟫_ℂ = 0 := by
    rw [inner_smul_right]
    have := sa_im_inner_self hG x
    simp [Complex.mul_re, this]
  have h2 : ‖((I * s : ℂ)) • (x : H)‖ ^ 2 = s ^ 2 * ‖(x : H)‖ ^ 2 := by
    rw [norm_smul, mul_pow]
    simp [Complex.norm_mul, abs_pow]
  rw [h1, h2]; ring

theorem sa_norm_shift_ge {G : H →ₗ.[ℂ] H} (hG : IsSelfAdjoint G) (s : ℝ) (x : G.domain) :
    |s| * ‖(x : H)‖ ≤ ‖G x - ((I * s : ℂ)) • (x : H)‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [sa_norm_shift_sq hG, mul_pow, sq_abs]
  nlinarith [sq_nonneg ‖G x‖]

/-- The shifted operator `G - i s : Dom G → H`. -/
def shiftL (G : H →ₗ.[ℂ] H) (s : ℝ) : G.domain →ₗ[ℂ] H :=
  G.toFun - ((I * s : ℂ)) • G.domain.subtype

@[simp] theorem shiftL_apply (G : H →ₗ.[ℂ] H) (s : ℝ) (x : G.domain) :
    shiftL G s x = G x - ((I * s : ℂ)) • (x : H) := rfl

theorem shiftL_injective {G : H →ₗ.[ℂ] H} (hG : IsSelfAdjoint G) {s : ℝ} (hs : s ≠ 0) :
    Function.Injective (shiftL G s) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have h := sa_norm_shift_ge hG s x
  rw [shiftL_apply] at hx
  rw [hx, norm_zero] at h
  have : ‖(x : H)‖ = 0 := by
    by_contra hne
    have : 0 < |s| * ‖(x : H)‖ := mul_pos (abs_pos.2 hs) (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne))
    linarith
  exact Subtype.ext (norm_eq_zero.1 this)

theorem isClosed_range_shiftL {G : H →ₗ.[ℂ] H} (hG : IsSelfAdjoint G) {s : ℝ} (hs : s ≠ 0) :
    IsClosed (LinearMap.range (shiftL G s) : Set H) := by
  rw [← closure_subset_iff_isClosed]
  intro y hy
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hy
  choose x hx using fun n => hu n
  -- `x n` is Cauchy because `‖x m - x n‖ ≤ ‖u m - u n‖ / |s|`
  have hcauchy : CauchySeq (fun n => (x n : H)) := by
    have hu' : CauchySeq u := hlim.cauchySeq
    rw [Metric.cauchySeq_iff] at hu' ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu' (ε * |s|) (mul_pos hε (abs_pos.2 hs))
    refine ⟨N, fun m hm n hn => ?_⟩
    have h1 := sa_norm_shift_ge hG s (x m - x n)
    have h2 : shiftL G s (x m - x n) = u m - u n := by
      rw [map_sub, hx m, hx n]
    rw [shiftL_apply] at h2
    rw [h2] at h1
    have h3 := hN m hm n hn
    rw [dist_eq_norm] at h3 ⊢
    have h4 : ‖(x m : H) - (x n : H)‖ * |s| ≤ ‖u m - u n‖ := by
      simpa [mul_comm] using h1
    have hs' : 0 < |s| := abs_pos.2 hs
    exact lt_of_mul_lt_mul_right (lt_of_le_of_lt h4 h3) hs'.le
  obtain ⟨x0, hx0⟩ := cauchySeq_tendsto_of_complete hcauchy
  -- `G (x n) = u n + i s x n → y + i s x0`, so the graph is closed
  have hG' : Filter.Tendsto (fun n => ((x n : H), G (x n))) Filter.atTop
      (nhds (x0, y + ((I * s : ℂ)) • x0)) := by
    refine Filter.Tendsto.prodMk_nhds hx0 ?_
    have : ∀ n, G (x n) = u n + ((I * s : ℂ)) • (x n : H) := by
      intro n
      have := hx n
      rw [shiftL_apply] at this
      rw [← this]; abel
    simp_rw [this]
    exact hlim.add (hx0.const_smul _)
  have hmem : (x0, y + ((I * s : ℂ)) • x0) ∈ G.graph := by
    refine IsClosed.mem_of_tendsto hG.isClosed hG' (Filter.Eventually.of_forall fun n => ?_)
    exact G.mem_graph (x n)
  obtain ⟨z, hz1, hz2⟩ := (LinearPMap.mem_graph_iff G).1 hmem
  refine ⟨z, ?_⟩
  rw [shiftL_apply, hz2, hz1]
  simp

theorem shiftL_surjective {G : H →ₗ.[ℂ] H} (hG : IsSelfAdjoint G) {s : ℝ} (hs : s ≠ 0) :
    Function.Surjective (shiftL G s) := by
  have hd := hG.dense_domain
  have hGeq : G† = G := LinearPMap.isSelfAdjoint_def.1 hG
  have hperp : (LinearMap.range (shiftL G s))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro η hη
    rw [Submodule.mem_orthogonal] at hη
    have h1 : ∀ x : G.domain, ⟪(((-I) * s : ℂ)) • η, (x : H)⟫_ℂ = ⟪η, G x⟫_ℂ := by
      intro x
      have := hη (shiftL G s x) ⟨x, rfl⟩
      rw [shiftL_apply, inner_sub_left, inner_smul_left, sub_eq_zero] at this
      rw [inner_smul_left, ← inner_conj_symm η (G x), this]
      simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, inner_conj_symm]
    have hmem : η ∈ (G†).domain :=
      LinearPMap.mem_adjoint_domain_of_exists η ⟨(((-I) * s : ℂ)) • η, h1⟩
    have hval : (G†) ⟨η, hmem⟩ = (((-I) * s : ℂ)) • η :=
      LinearPMap.adjoint_apply_eq hd ⟨η, hmem⟩ (fun x => by simpa using h1 x)
    obtain ⟨hdom, hfun⟩ := le_of_eq hGeq
    have hmem' : η ∈ G.domain := hdom hmem
    have hG1 : G ⟨η, hmem'⟩ = (((-I) * s : ℂ)) • η := by
      rw [← hval]; exact (hfun rfl).symm
    have hker : shiftL G (-s) ⟨η, hmem'⟩ = 0 := by
      rw [shiftL_apply, hG1]
      simp only [Complex.ofReal_neg]
      rw [← sub_smul]; simp
    have := shiftL_injective hG (neg_ne_zero.2 hs) (hker.trans (map_zero _).symm)
    exact congrArg Subtype.val this
  have hcl := (Submodule.topologicalClosure_eq_top_iff).2 hperp
  intro y
  have hy : y ∈ (LinearMap.range (shiftL G s)).topologicalClosure := by rw [hcl]; trivial
  have hy' : y ∈ closure (LinearMap.range (shiftL G s) : Set H) := by
    rw [← Submodule.topologicalClosure_coe]; exact hy
  rw [(isClosed_range_shiftL hG hs).closure_eq] at hy'
  exact hy'

/-- `G - i s` as a linear isomorphism `Dom G ≃ H` (`s ≠ 0`, `G` self-adjoint). -/
def shiftEquiv {G : H →ₗ.[ℂ] H} (hG : IsSelfAdjoint G) {s : ℝ} (hs : s ≠ 0) :
    G.domain ≃ₗ[ℂ] H :=
  LinearEquiv.ofBijective (shiftL G s) ⟨shiftL_injective hG hs, shiftL_surjective hG hs⟩

theorem shiftEquiv_apply {G : H →ₗ.[ℂ] H} (hG : IsSelfAdjoint G) {s : ℝ} (hs : s ≠ 0)
    (x : G.domain) : shiftEquiv hG hs x = G x - ((I * s : ℂ)) • (x : H) := rfl

open scoped Classical in
/-- The resolvent `(G - i s)⁻¹ : H →L[ℂ] H` (for `s ≠ 0`; the value at `s = 0` is junk `0`). -/
def resolvent {G : H →ₗ.[ℂ] H} (hG : IsSelfAdjoint G) (s : ℝ) : H →L[ℂ] H :=
  if hs : s = 0 then 0 else
    LinearMap.mkContinuous (G.domain.subtype ∘ₗ (shiftEquiv hG hs).symm.toLinearMap)
      (1 / |s|) (by
        intro φ
        set x := (shiftEquiv hG hs).symm φ with hx
        have hφ : shiftEquiv hG hs x = φ := (shiftEquiv hG hs).apply_symm_apply φ
        have h := sa_norm_shift_ge hG s x
        rw [shiftEquiv_apply] at hφ
        rw [hφ] at h
        have hs' : 0 < |s| := abs_pos.2 hs
        show ‖(x : H)‖ ≤ 1 / |s| * ‖φ‖
        rw [one_div, inv_mul_eq_div, le_div_iff₀ hs']
        linarith)

section ResolventFacts
variable {G : H →ₗ.[ℂ] H} (hG : IsSelfAdjoint G) {s : ℝ}

theorem resolvent_apply (hs : s ≠ 0) (φ : H) :
    resolvent hG s φ = (((shiftEquiv hG hs).symm φ : G.domain) : H) := by
  unfold resolvent
  rw [dif_neg hs]
  rfl

theorem resolvent_mem (hs : s ≠ 0) (φ : H) : resolvent hG s φ ∈ G.domain := by
  rw [resolvent_apply hG hs]; exact ((shiftEquiv hG hs).symm φ).2

/-- `(G - i s) R φ = φ`. -/
theorem resolvent_spec (hs : s ≠ 0) (φ : H) :
    G ⟨resolvent hG s φ, resolvent_mem hG hs φ⟩ - ((I * s : ℂ)) • resolvent hG s φ = φ := by
  have := (shiftEquiv hG hs).apply_symm_apply φ
  rw [shiftEquiv_apply] at this
  convert this using 3 <;> simp [resolvent_apply hG hs]

/-- `R (G - i s) x = x` on the domain. -/
theorem resolvent_shift (hs : s ≠ 0) (x : G.domain) :
    resolvent hG s (G x - ((I * s : ℂ)) • (x : H)) = x := by
  have := (shiftEquiv hG hs).symm_apply_apply x
  rw [shiftEquiv_apply] at this
  rw [resolvent_apply hG hs, this]

theorem norm_resolvent_le (hs : s ≠ 0) (φ : H) : ‖resolvent hG s φ‖ ≤ ‖φ‖ / |s| := by
  have h := sa_norm_shift_ge hG s ⟨resolvent hG s φ, resolvent_mem hG hs φ⟩
  rw [resolvent_spec hG hs] at h
  have hs' : 0 < |s| := abs_pos.2 hs
  rw [le_div_iff₀ hs']
  simpa [mul_comm] using h

end ResolventFacts

end LiebLiniger.FixedPeriod.EXT.Stone
