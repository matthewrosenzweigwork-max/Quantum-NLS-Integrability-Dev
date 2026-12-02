import LiebLiniger.FixedPeriod.Atomic.EXT.LLFP_EXT_BetheHamNKato

/-! LLFP-EXT-BETHE (support F1), layer 3: the Kato operator of a `KatoData`, its Riesz
solvability, and self-adjointness. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped InnerProductSpace ComplexConjugate ENNReal LinearPMap

namespace LiebLiniger.FixedPeriod.EXT.HamN

section SelfAdjointCriterion
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A densely defined symmetric operator `A` with `A + 1` onto is self-adjoint. -/
theorem isSelfAdjoint_of_symmetric_surj (A : E →ₗ.[ℂ] E) (hd : Dense (A.domain : Set E))
    (hs : ∀ x y : A.domain, ⟪A x, (y : E)⟫_ℂ = ⟪(x : E), A y⟫_ℂ)
    (hr : ∀ g : E, ∃ x : A.domain, A x + (x : E) = g) : IsSelfAdjoint A := by
  have hfa : A.IsFormalAdjoint A := fun x y => hs x y
  have hle : A ≤ A† := LinearPMap.IsFormalAdjoint.le_adjoint hd hfa
  rw [LinearPMap.isSelfAdjoint_def]
  refine le_antisymm ?_ hle
  have hdom : ∀ y : (A†).domain, (y : E) ∈ A.domain := by
    intro y
    obtain ⟨x, hx⟩ := hr (A† y + (y : E))
    have hxA : A† ⟨(x : E), hle.1 x.2⟩ = A x := (hle.2 (x := x) (y := ⟨(x : E), hle.1 x.2⟩) rfl).symm
    set z : (A†).domain := y - ⟨(x : E), hle.1 x.2⟩ with hz
    have hAz : A† z + (z : E) = 0 := by
      have : A† z = A† y - A† ⟨(x : E), hle.1 x.2⟩ := map_sub _ _ _
      rw [this, hxA]
      simp only [hz, Submodule.coe_sub]
      rw [sub_add_sub_comm, sub_eq_zero]
      exact hx.symm
    have hzero : (z : E) = 0 := by
      have hall : ∀ w : A.domain, ⟪(z : E), A w + (w : E)⟫_ℂ = 0 := by
        intro w
        have h1 := LinearPMap.adjoint_isFormalAdjoint hd z w
        rw [inner_add_right, ← h1]
        have : A† z = -(z : E) := eq_neg_of_add_eq_zero_left hAz
        rw [this, inner_neg_left, neg_add_cancel]
      obtain ⟨w, hw⟩ := hr (z : E)
      have := hall w
      rw [hw] at this
      exact inner_self_eq_zero.1 this
    have : (y : E) = (x : E) := by
      have h0 : (z : E) = (y : E) - (x : E) := by simp [hz]
      rw [hzero] at h0
      exact (sub_eq_zero.1 h0.symm)
    rw [this]; exact x.2
  refine ⟨fun y hy => hdom ⟨y, hy⟩, fun y x hxy => ?_⟩
  exact (hle.2 (x := x) (y := y) hxy.symm).symm

end SelfAdjointCriterion

namespace KatoData

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] (D : KatoData K)

theorem formQ_eq (u v : D.domH1) :
    D.formQ u v = ⟪D.xi v, D.xi u⟫_ℂ + ∑ j, (D.c j : ℂ) * ⟪D.Tt j (D.xi v), D.Tt j (D.xi u)⟫_ℂ -
      ⟪(v : K), (u : K)⟫_ℂ := by
  rw [← D.formQ_add_inner]; ring

theorem formQ_add_left (u u' v : D.domH1) :
    D.formQ ((u + u' : D.domH1) : K) v = D.formQ u v + D.formQ u' v := by
  rw [formQ_eq, formQ_eq, formQ_eq, xi_add]
  simp only [map_add, inner_add_right, mul_add, Finset.sum_add_distrib, Submodule.coe_add]
  ring

theorem formQ_smul_left (a : ℂ) (u v : D.domH1) :
    D.formQ ((a • u : D.domH1) : K) v = a * D.formQ u v := by
  rw [formQ_eq, formQ_eq, xi_smul]
  simp only [map_smul, inner_smul_right, Submodule.coe_smul, mul_left_comm _ a,
    ← Finset.mul_sum]
  ring

theorem formQ_conj (u v : D.domH1) : D.formQ v u = conj (D.formQ u v) := by
  rw [formQ_eq, formQ_eq, map_sub, map_add, map_sum]
  simp only [map_mul, Complex.conj_ofReal, inner_conj_symm]

theorem formQ_zero_left (v : K) : D.formQ 0 v = 0 := by
  simp [formQ, trK]

theorem formQ_self (u : K) :
    D.formQ u u = ((∑' i, D.wt i * ‖D.cI u i‖ ^ 2 +
      ∑ j, D.c j * ∑' r, ‖D.trK j u r‖ ^ 2 : ℝ) : ℂ) := by
  unfold formQ
  push_cast
  simp only [Complex.conj_mul']

theorem formQ_self_nonneg (u : K) : 0 ≤ (D.formQ u u).re ∧ (D.formQ u u).im = 0 := by
  rw [formQ_self, Complex.ofReal_re, Complex.ofReal_im]
  refine ⟨?_, rfl⟩
  refine add_nonneg (tsum_nonneg fun i => mul_nonneg (D.wt_nonneg i) (sq_nonneg _))
    (Finset.sum_nonneg fun j _ => mul_nonneg (D.c_nonneg j) (tsum_nonneg fun r => sq_nonneg _))

/-- The graph of the Kato operator. -/
def katoGraph : Submodule ℂ (K × K) where
  carrier := {p | ∃ hu : p.1 ∈ D.domH1, ∀ v : D.domH1, D.formQ p.1 v = ⟪(v : K), p.2⟫_ℂ}
  zero_mem' := ⟨D.domH1.zero_mem, fun v => by simp [formQ_zero_left]⟩
  add_mem' := by
    rintro ⟨u, f⟩ ⟨u', f'⟩ ⟨hu, h⟩ ⟨hu', h'⟩
    refine ⟨D.domH1.add_mem hu hu', fun v => ?_⟩
    have := D.formQ_add_left ⟨u, hu⟩ ⟨u', hu'⟩ v
    simp only [Prod.fst_add, Prod.snd_add, inner_add_right]
    rw [show u + u' = ((⟨u, hu⟩ + ⟨u', hu'⟩ : D.domH1) : K) from rfl, this, h v, h' v]
  smul_mem' := by
    rintro a ⟨u, f⟩ ⟨hu, h⟩
    refine ⟨D.domH1.smul_mem a hu, fun v => ?_⟩
    have := D.formQ_smul_left a ⟨u, hu⟩ v
    simp only [Prod.smul_fst, Prod.smul_snd, inner_smul_right]
    rw [show a • u = ((a • ⟨u, hu⟩ : D.domH1) : K) from rfl, this, h v]

section Dense
variable (hD : Dense (D.domH1 : Set K))
include hD

theorem katoGraph_vertical : ∀ x ∈ D.katoGraph, x.1 = 0 → x.2 = 0 := by
  rintro ⟨u, f⟩ ⟨hu, h⟩ h1
  simp only at h1
  subst h1
  have h0 : ∀ v : D.domH1, ⟪(v : K), f⟫_ℂ = 0 := fun v => by
    rw [← h v]; exact D.formQ_zero_left _
  have hcl : IsClosed {v : K | ⟪v, f⟫_ℂ = 0} :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  have hsub : (D.domH1 : Set K) ⊆ {v : K | ⟪v, f⟫_ℂ = 0} := fun v hv => h0 ⟨v, hv⟩
  have := closure_minimal hsub hcl
  rw [hD.closure_eq] at this
  exact inner_self_eq_zero.1 (this (Set.mem_univ f))

end Dense

/-- The Kato operator of the form. -/
def katoOp : K →ₗ.[ℂ] K := D.katoGraph.toLinearPMap

section Dense
variable (hD : Dense (D.domH1 : Set K))
include hD

theorem katoOp_graph : D.katoOp.graph = D.katoGraph :=
  Submodule.toLinearPMap_graph_eq _ (D.katoGraph_vertical hD)

theorem mem_katoOp_domain_iff (u : K) :
    u ∈ D.katoOp.domain ↔ ∃ hu : u ∈ D.domH1, ∃ f : K,
      ∀ v : D.domH1, D.formQ u v = ⟪(v : K), f⟫_ℂ := by
  rw [LinearPMap.mem_domain_iff, D.katoOp_graph hD]
  constructor
  · rintro ⟨f, hu, h⟩
    exact ⟨hu, f, h⟩
  · rintro ⟨hu, f, h⟩
    exact ⟨f, hu, h⟩

theorem katoOp_spec (u : D.katoOp.domain) :
    ∃ hu : (u : K) ∈ D.domH1, ∀ v : D.domH1, D.formQ u v = ⟪(v : K), D.katoOp u⟫_ℂ := by
  have := D.katoOp.mem_graph u
  rw [D.katoOp_graph hD] at this
  exact this

theorem katoOp_eq_iff (u : D.katoOp.domain) (f : K) :
    D.katoOp u = f ↔ ∀ v : D.domH1, D.formQ u v = ⟪(v : K), f⟫_ℂ := by
  constructor
  · rintro rfl
    exact (D.katoOp_spec hD u).2
  · intro h
    have h1 := (D.katoOp_spec hD u).2
    have h2 : D.katoOp u - f = 0 := by
      have h0 : ∀ v : D.domH1, ⟪(v : K), D.katoOp u - f⟫_ℂ = 0 := fun v => by
        rw [inner_sub_right, ← h1 v, ← h v, sub_self]
      have hcl : IsClosed {v : K | ⟪v, D.katoOp u - f⟫_ℂ = 0} :=
        isClosed_eq (continuous_id.inner continuous_const) continuous_const
      have hsub : (D.domH1 : Set K) ⊆ {v : K | ⟪v, D.katoOp u - f⟫_ℂ = 0} :=
        fun v hv => h0 ⟨v, hv⟩
      have := closure_minimal hsub hcl
      rw [hD.closure_eq] at this
      exact inner_self_eq_zero.1 (this (Set.mem_univ _))
    exact sub_eq_zero.1 h2

theorem katoOp_symmetric (x y : D.katoOp.domain) :
    ⟪D.katoOp x, (y : K)⟫_ℂ = ⟪(x : K), D.katoOp y⟫_ℂ := by
  obtain ⟨hx, hxs⟩ := D.katoOp_spec hD x
  obtain ⟨hy, hys⟩ := D.katoOp_spec hD y
  have e1 := hxs ⟨y, hy⟩
  have e2 := hys ⟨x, hx⟩
  have h3 := D.formQ_conj ⟨x, hx⟩ ⟨y, hy⟩
  simp only at e1 e2 h3
  calc ⟪D.katoOp x, (y : K)⟫_ℂ = conj ⟪(y : K), D.katoOp x⟫_ℂ := (inner_conj_symm _ _).symm
    _ = conj (D.formQ x y) := by rw [e1]
    _ = D.formQ y x := h3.symm
    _ = ⟪(x : K), D.katoOp y⟫_ℂ := e2

end Dense

end KatoData

end LiebLiniger.FixedPeriod.EXT.HamN
