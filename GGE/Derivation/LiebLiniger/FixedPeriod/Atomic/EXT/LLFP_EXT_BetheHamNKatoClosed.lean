import LiebLiniger.FixedPeriod.Atomic.EXT.LLFP_EXT_BetheHamNKatoSolve

/-! LLFP-EXT-BETHE (support F1), layer 4b: the form of a `KatoData` is closed: the form norm
`‖u‖²_q = Re q(u,u) + ‖u‖²` is equivalent to the `H¹` norm (`‖ξ_u‖²`) and therefore complete. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped InnerProductSpace ComplexConjugate ENNReal LinearPMap

namespace LiebLiniger.FixedPeriod.EXT.HamN
namespace KatoData

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (D : KatoData K)

/-- The squared form norm `Re q(u,u) + ‖u‖²`. -/
def formNorm (u : K) : ℝ := (D.formQ u u).re + ‖u‖ ^ 2

theorem xi_mem_V1 (u : D.domH1) : D.xi u ∈ D.V1 := (D.mem_V1 _).2 ⟨u, (D.Ms_xi u).symm⟩

theorem xi_sub (u v : D.domH1) : D.xi (u - v) = D.xi u - D.xi v := Ell2.ext' fun i => by
  simp only [xi_apply, Submodule.coe_sub, map_sub, lp.coeFn_sub, Pi.sub_apply, mul_sub]

/-- Every element of the form space `V1` is the rescaled coordinate sequence of an `H¹` vector. -/
theorem exists_dom_of_mem_V1 {ξ : Ell2 D.ι} (hξ : ξ ∈ D.V1) : ∃ u : D.domH1, D.xi u = ξ := by
  obtain ⟨u0, hu0⟩ := (D.mem_V1 ξ).1 hξ
  have hu0i : ∀ i, D.cI u0 i = (D.s i : ℂ) * ξ i := fun i => by rw [hu0]; rfl
  have hu0H1 : u0 ∈ D.domH1 := by
    show Summable fun i => D.wt i * ‖D.cI u0 i‖ ^ 2
    refine Summable.of_nonneg_of_le (fun i => mul_nonneg (D.wt_nonneg i) (sq_nonneg _))
      (fun i => ?_) (summable_sq_Ell2 ξ)
    rw [hu0i, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, D.s_sq,
      ← mul_assoc]
    have : D.wt i * (1 + D.wt i)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (D.one_add_wt_pos i)]; linarith
    exact mul_le_of_le_one_left (sq_nonneg _) this
  refine ⟨⟨u0, hu0H1⟩, Ell2.ext' fun i => ?_⟩
  rw [xi_apply]
  show (D.sq i : ℂ) * D.cI u0 i = _
  rw [hu0i, ← mul_assoc, ← Complex.ofReal_mul, mul_comm (D.sq i) (D.s i), D.s_mul_sq]
  simp

theorem norm_sq_xi (u : D.domH1) : ‖D.xi u‖ ^ 2 = ∑' i, (1 + D.wt i) * ‖D.cI u i‖ ^ 2 := by
  rw [norm_sq_Ell2]
  refine tsum_congr fun i => ?_
  rw [xi_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, D.sq_sq]

theorem formNorm_eq (u : D.domH1) :
    D.formNorm u = ‖D.xi u‖ ^ 2 + ∑ j, D.c j * ‖D.Tt j (D.xi u)‖ ^ 2 := by
  have h := D.formQ_add_inner u u
  have h2 := congrArg Complex.re h
  rw [Complex.add_re, Complex.add_re, Complex.re_sum] at h2
  have e1 : (⟪(u : K), (u : K)⟫_ℂ).re = ‖(u : K)‖ ^ 2 := by
    simpa using (norm_sq_eq_re_inner (𝕜 := ℂ) (u : K)).symm
  have e2 : (⟪D.xi u, D.xi u⟫_ℂ).re = ‖D.xi u‖ ^ 2 := by
    simpa using (norm_sq_eq_re_inner (𝕜 := ℂ) (D.xi u)).symm
  have e3 : ∀ j, ((D.c j : ℂ) * ⟪D.Tt j (D.xi u), D.Tt j (D.xi u)⟫_ℂ).re =
      D.c j * ‖D.Tt j (D.xi u)‖ ^ 2 := fun j => by
    rw [Complex.re_ofReal_mul]
    congr 1
    simpa using (norm_sq_eq_re_inner (𝕜 := ℂ) (D.Tt j (D.xi u))).symm
  simp only [e3] at h2
  unfold formNorm
  linarith

theorem sq_norm_xi_le_formNorm (u : D.domH1) : ‖D.xi u‖ ^ 2 ≤ D.formNorm u := by
  rw [formNorm_eq]
  have : 0 ≤ ∑ j, D.c j * ‖D.Tt j (D.xi u)‖ ^ 2 :=
    Finset.sum_nonneg fun j _ => mul_nonneg (D.c_nonneg j) (sq_nonneg _)
  linarith

theorem norm_sq_Tt_le (j : D.J) (ξ : Ell2 D.ι) : ‖D.Tt j ξ‖ ^ 2 ≤ D.B * ‖ξ‖ ^ 2 :=
  norm_sq_traceCLM_le _ _ _ D.B_nonneg ξ

/-- The form is bounded by the `H¹` norm. -/
theorem formNorm_le (u : D.domH1) :
    D.formNorm u ≤ (1 + (∑ j, D.c j) * D.B) * ‖D.xi u‖ ^ 2 := by
  rw [formNorm_eq]
  have h : ∑ j, D.c j * ‖D.Tt j (D.xi u)‖ ^ 2 ≤ ∑ j, D.c j * (D.B * ‖D.xi u‖ ^ 2) :=
    Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (D.norm_sq_Tt_le j _) (D.c_nonneg j)
  have h2 : ∑ j, D.c j * (D.B * ‖D.xi u‖ ^ 2) = (∑ j, D.c j) * D.B * ‖D.xi u‖ ^ 2 := by
    rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  nlinarith

theorem formNorm_nonneg (u : K) : 0 ≤ D.formNorm u := by
  unfold formNorm
  have := (D.formQ_self_nonneg u).1
  positivity

/-- **The form is closed**: every sequence in `H¹` that is Cauchy for the form norm converges, in the
form norm, to an element of `H¹`. -/
theorem formNorm_complete (u : ℕ → D.domH1)
    (hc : ∀ δ > 0, ∃ M : ℕ, ∀ m ≥ M, ∀ n ≥ M, D.formNorm ((u m - u n : D.domH1) : K) < δ) :
    ∃ v : D.domH1, ∀ δ > 0, ∃ M : ℕ, ∀ n ≥ M, D.formNorm ((u n - v : D.domH1) : K) < δ := by
  have hcs : CauchySeq fun n => D.xi (u n) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨M, hM⟩ := hc (ε ^ 2) (by positivity)
    refine ⟨M, fun m hm n hn => ?_⟩
    rw [dist_eq_norm, ← D.xi_sub]
    have h1 := hM m hm n hn
    have h2 := D.sq_norm_xi_le_formNorm (u m - u n)
    exact lt_of_pow_lt_pow_left₀ 2 hε.le (lt_of_le_of_lt h2 h1)
  obtain ⟨ξ, hξ⟩ := cauchySeq_tendsto_of_complete hcs
  have hξV : ξ ∈ D.V1 :=
    D.isClosed_V1.mem_of_tendsto hξ (Filter.Eventually.of_forall fun n => D.xi_mem_V1 (u n))
  obtain ⟨v, hv⟩ := D.exists_dom_of_mem_V1 hξV
  refine ⟨v, fun δ hδ => ?_⟩
  set C : ℝ := 1 + (∑ j, D.c j) * D.B with hC
  have hCpos : 0 < C := by
    have : 0 ≤ (∑ j, D.c j) * D.B :=
      mul_nonneg (Finset.sum_nonneg fun j _ => D.c_nonneg j) D.B_nonneg
    linarith
  rw [Metric.tendsto_atTop] at hξ
  obtain ⟨M, hM⟩ := hξ (Real.sqrt (δ / C)) (Real.sqrt_pos.2 (by positivity))
  refine ⟨M, fun n hn => ?_⟩
  have h1 := hM n hn
  rw [dist_eq_norm, ← hv, ← D.xi_sub] at h1
  have h2 : ‖D.xi (u n - v)‖ ^ 2 < δ / C := by
    have := pow_lt_pow_left₀ h1 (norm_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt (by positivity)] at this
  calc D.formNorm ((u n - v : D.domH1) : K) ≤ C * ‖D.xi (u n - v)‖ ^ 2 := D.formNorm_le _
    _ < C * (δ / C) := mul_lt_mul_of_pos_left h2 hCpos
    _ = δ := by field_simp

end KatoData
end LiebLiniger.FixedPeriod.EXT.HamN
