import LiebLiniger.FixedPeriod.Atomic.EXT.LLFP_EXT_BetheHamNKatoOp

/-! LLFP-EXT-BETHE (support F1), layer 4: the Riesz solution of `(A+1)u = g` in the form space
`V1 = {ξ ∈ ℓ² : (1+wt)^{-1/2} ξ ∈ range cI}` by inverting `1 + ∑_j c_j T_j† T_j`, and the
self-adjointness of the Kato operator. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped InnerProductSpace ComplexConjugate ENNReal LinearPMap

namespace LiebLiniger.FixedPeriod.EXT.HamN
namespace KatoData

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (D : KatoData K)

/-- The form space: rescaled coefficient sequences whose `(1+wt)^{-1/2}`-multiple is a coefficient
sequence of a vector of `K`. -/
def V1 : Submodule ℂ (Ell2 D.ι) :=
  (LinearMap.range D.cI.toLinearMap).comap (D.Ms : Ell2 D.ι →ₗ[ℂ] Ell2 D.ι)

theorem mem_V1 (ξ : Ell2 D.ι) : ξ ∈ D.V1 ↔ ∃ u : K, D.cI u = D.Ms ξ := Iff.rfl

theorem isClosed_V1 : IsClosed (D.V1 : Set (Ell2 D.ι)) := by
  have hr : IsClosed (Set.range D.cI) := D.cI.isometry.isClosedEmbedding.isClosed_range
  exact hr.preimage D.Ms.continuous

instance : CompleteSpace D.V1 := D.isClosed_V1.completeSpace_coe

/-- The fibre-trace operator restricted to the form space. -/
def Tv (j : D.J) : D.V1 →L[ℂ] Ell2 (D.R j) := (D.Tt j).comp D.V1.subtypeL

/-- `∑_j c_j T_j† T_j` on the form space. -/
def Cop : D.V1 →L[ℂ] D.V1 :=
  ∑ j, (D.c j : ℂ) • ((D.Tv j).adjoint.comp (D.Tv j))

/-- `1 + C`. -/
def Aop : D.V1 →L[ℂ] D.V1 := ContinuousLinearMap.id ℂ D.V1 + D.Cop

theorem inner_Aop (x y : D.V1) :
    ⟪x, D.Aop y⟫_ℂ = ⟪x, y⟫_ℂ + ∑ j, (D.c j : ℂ) * ⟪D.Tv j x, D.Tv j y⟫_ℂ := by
  simp only [Aop, Cop, add_apply, ContinuousLinearMap.id_apply, sum_apply, smul_apply,
    ContinuousLinearMap.comp_apply, inner_add_right, inner_sum]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  exact (inner_smul_right (𝕜 := ℂ) x ((D.Tv j).adjoint (D.Tv j y)) (D.c j : ℂ)).trans
    (congrArg _ (ContinuousLinearMap.adjoint_inner_right (D.Tv j) x (D.Tv j y)))

theorem sq_norm_le_re_inner_Aop (x : D.V1) : ‖x‖ ^ 2 ≤ (⟪x, D.Aop x⟫_ℂ).re := by
  rw [inner_Aop, Complex.add_re, Complex.re_sum]
  have h1 : ‖x‖ ^ 2 = (⟪x, x⟫_ℂ).re := by simpa using norm_sq_eq_re_inner (𝕜 := ℂ) x
  have : 0 ≤ ∑ j, ((D.c j : ℂ) * ⟪D.Tv j x, D.Tv j x⟫_ℂ).re := by
    refine Finset.sum_nonneg fun j _ => ?_
    rw [Complex.re_ofReal_mul]
    exact mul_nonneg (D.c_nonneg j) (by simpa using inner_self_nonneg (𝕜 := ℂ) (x := D.Tv j x))
  linarith

theorem norm_le_norm_Aop (x : D.V1) : ‖x‖ ≤ ‖D.Aop x‖ := by
  have h := D.sq_norm_le_re_inner_Aop x
  have h2 : (⟪x, D.Aop x⟫_ℂ).re ≤ ‖x‖ * ‖D.Aop x‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  by_cases hx : ‖x‖ = 0
  · rw [hx]; exact norm_nonneg _
  · have hpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
    nlinarith

theorem Aop_surjective : Function.Surjective D.Aop := by
  have hanti : AntilipschitzWith 1 D.Aop :=
    D.Aop.antilipschitz_of_bound (K := 1) (fun x => by simpa using D.norm_le_norm_Aop x)
  have hclosed : IsClosed (Set.range D.Aop) := hanti.isClosed_range D.Aop.uniformContinuous
  set R : Submodule ℂ D.V1 := LinearMap.range D.Aop.toLinearMap with hR
  have hbot : Rᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro z hz
    rw [Submodule.mem_orthogonal] at hz
    have h0 : ⟪D.Aop z, z⟫_ℂ = 0 := hz _ ⟨z, rfl⟩
    have h1 : (⟪z, D.Aop z⟫_ℂ).re = 0 := by
      rw [← inner_conj_symm, Complex.conj_re, h0]; simp
    have := D.sq_norm_le_re_inner_Aop z
    rw [h1] at this
    have : ‖z‖ = 0 := by nlinarith [norm_nonneg z]
    exact norm_eq_zero.1 this
  have htop : R.topologicalClosure = ⊤ := Submodule.topologicalClosure_eq_top_iff.2 hbot
  have hcl : R.topologicalClosure = R := by
    refine SetLike.coe_injective ?_
    rw [Submodule.topologicalClosure_coe]
    exact hclosed.closure_eq
  rw [hcl] at htop
  intro h
  have : h ∈ R := by rw [htop]; trivial
  obtain ⟨x, hx⟩ := this
  exact ⟨x, hx⟩

/-- **Riesz solvability.** For every `g ∈ K` there is `u ∈ H¹` with `q(u,v) + ⟪v,u⟫ = ⟪v,g⟫` for
all `v ∈ H¹`. -/
theorem exists_solution (g : K) :
    ∃ u : D.domH1, ∀ v : D.domH1, D.formQ u v + ⟪(v : K), (u : K)⟫_ℂ = ⟪(v : K), g⟫_ℂ := by
  classical
  let ℓ : D.V1 →L[ℂ] ℂ := (innerSL ℂ (D.cI g)).comp (D.Ms.comp D.V1.subtypeL)
  let h : D.V1 := (InnerProductSpace.toDual ℂ D.V1).symm ℓ
  obtain ⟨ξ, hξ⟩ := D.Aop_surjective h
  obtain ⟨u0, hu0⟩ := (D.mem_V1 (ξ : Ell2 D.ι)).1 ξ.2
  have hu0i : ∀ i, D.cI u0 i = (D.s i : ℂ) * (ξ : Ell2 D.ι) i := fun i => by rw [hu0]; rfl
  have hu0H1 : u0 ∈ D.domH1 := by
    show Summable fun i => D.wt i * ‖D.cI u0 i‖ ^ 2
    refine Summable.of_nonneg_of_le (fun i => mul_nonneg (D.wt_nonneg i) (sq_nonneg _))
      (fun i => ?_) (summable_sq_Ell2 (ξ : Ell2 D.ι))
    rw [hu0i, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, D.s_sq,
      ← mul_assoc]
    have : D.wt i * (1 + D.wt i)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (D.one_add_wt_pos i)]; linarith
    exact mul_le_of_le_one_left (sq_nonneg _) this
  let u : D.domH1 := ⟨u0, hu0H1⟩
  have hxi : D.xi u = (ξ : Ell2 D.ι) := Ell2.ext' fun i => by
    rw [xi_apply]
    show (D.sq i : ℂ) * D.cI u0 i = _
    rw [hu0i, ← mul_assoc, ← Complex.ofReal_mul, mul_comm (D.sq i) (D.s i), D.s_mul_sq]
    simp
  refine ⟨u, fun v => ?_⟩
  rw [D.formQ_add_inner u v, hxi]
  let ηv : D.V1 := ⟨D.xi v, (D.mem_V1 _).2 ⟨v, (D.Ms_xi v).symm⟩⟩
  have hA : ⟪ηv, D.Aop ξ⟫_ℂ =
      ⟪D.xi v, (ξ : Ell2 D.ι)⟫_ℂ + ∑ j, (D.c j : ℂ) * ⟪D.Tt j (D.xi v), D.Tt j (ξ : Ell2 D.ι)⟫_ℂ := by
    rw [D.inner_Aop]; rfl
  rw [← hA, hξ]
  have hl : ⟪h, ηv⟫_ℂ = ⟪D.cI g, D.cI v⟫_ℂ := by
    show ⟪(InnerProductSpace.toDual ℂ D.V1).symm ℓ, ηv⟫_ℂ = _
    rw [InnerProductSpace.toDual_symm_apply]
    show ⟪D.cI g, D.Ms (D.xi v)⟫_ℂ = _
    rw [D.Ms_xi]
  rw [← inner_conj_symm, hl, inner_conj_symm]
  exact (D.cI.inner_map_map v g)

section Operator
variable (hD : Dense (D.domH1 : Set K))
include hD

theorem katoOp_add_one_surj (g : K) : ∃ x : D.katoOp.domain, D.katoOp x + (x : K) = g := by
  obtain ⟨u, hu⟩ := D.exists_solution g
  have hform : ∀ v : D.domH1, D.formQ u v = ⟪(v : K), g - (u : K)⟫_ℂ := fun v => by
    have := hu v
    rw [inner_sub_right]; linear_combination this
  have hmem : (u : K) ∈ D.katoOp.domain := by
    rw [D.mem_katoOp_domain_iff hD]
    exact ⟨u.2, g - u, hform⟩
  refine ⟨⟨u, hmem⟩, ?_⟩
  have : D.katoOp ⟨u, hmem⟩ = g - u := (D.katoOp_eq_iff hD _ _).2 hform
  rw [this]; simp

theorem katoOp_form_eq (x : D.katoOp.domain) :
    ⟪(x : K), D.katoOp x⟫_ℂ = D.formQ x x := by
  obtain ⟨hx, hxs⟩ := D.katoOp_spec hD x
  exact (hxs ⟨x, hx⟩).symm

/-- The Kato operator is nonnegative. -/
theorem katoOp_nonneg (x : D.katoOp.domain) :
    0 ≤ (⟪(x : K), D.katoOp x⟫_ℂ).re ∧ (⟪(x : K), D.katoOp x⟫_ℂ).im = 0 := by
  rw [D.katoOp_form_eq hD]
  exact D.formQ_self_nonneg _

theorem dense_katoOp_domain : Dense (D.katoOp.domain : Set K) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro z hz
  rw [Submodule.mem_orthogonal] at hz
  obtain ⟨x, hx⟩ := D.katoOp_add_one_surj hD z
  have h1 : ⟪(x : K), z⟫_ℂ = 0 := hz x x.2
  rw [← hx, inner_add_right, D.katoOp_form_eq hD] at h1
  have h2 := congrArg Complex.re h1
  have hq := (D.formQ_self_nonneg (x : K)).1
  have hn : ‖(x : K)‖ ^ 2 ≤ (⟪(x : K), (x : K)⟫_ℂ).re := by
    simpa using (norm_sq_eq_re_inner (𝕜 := ℂ) (x : K)).le
  rw [Complex.add_re, Complex.zero_re] at h2
  have hsq0 : ‖(x : K)‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  have hxn : ‖(x : K)‖ = 0 := pow_eq_zero_iff two_ne_zero |>.1 hsq0
  have hx0 : (x : K) = 0 := norm_eq_zero.1 hxn
  have hx0' : x = 0 := Subtype.ext hx0
  rw [← hx, hx0']
  simp

/-- **The Kato operator of the form is self-adjoint.** -/
theorem katoOp_isSelfAdjoint : IsSelfAdjoint D.katoOp :=
  isSelfAdjoint_of_symmetric_surj D.katoOp (D.dense_katoOp_domain hD) (D.katoOp_symmetric hD)
    (D.katoOp_add_one_surj hD)

end Operator

end KatoData
end LiebLiniger.FixedPeriod.EXT.HamN
