import LiebLiniger.FixedPeriod.Atomic.EXT.LLFP_EXT_STONEResolvent
import LiebLiniger.FixedPeriod.Atomic.EXT.LLFP_EXT_STONEBounded

/-! LLFP-EXT-STONE, part 6: the bounded self-adjoint approximants
`B_λ = (λ²/2)((G - iλ)⁻¹ + (G + iλ)⁻¹) = λ² G (G² + λ²)⁻¹` of a self-adjoint operator `G`
(Yosida/resolvent regularization). They commute pairwise, satisfy `‖B_λ ψ‖ ≤ ‖G ψ‖`
and `B_λ ψ → G ψ` on `Dom G`. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped InnerProductSpace LinearPMap
open Complex
namespace LiebLiniger.FixedPeriod.EXT.Stone
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {G : H →ₗ.[ℂ] H} (hG : IsSelfAdjoint G)

section Algebra
variable {s t : ℝ}

/-- Resolvent identity `R_s - R_t = i (s - t) R_s R_t`. -/
theorem resolvent_sub (hs : s ≠ 0) (ht : t ≠ 0) (φ : H) :
    resolvent hG s φ = resolvent hG t φ + ((I * ((s - t : ℝ) : ℂ))) • resolvent hG s (resolvent hG t φ) := by
  set a := resolvent hG t φ with ha
  have hmem : a ∈ G.domain := resolvent_mem hG ht φ
  have hspec : G ⟨a, hmem⟩ - ((I * t : ℂ)) • a = φ := resolvent_spec hG ht φ
  have h1 : resolvent hG s (G ⟨a, hmem⟩ - ((I * s : ℂ)) • a) = a := resolvent_shift hG hs ⟨a, hmem⟩
  have h2 : φ = (G ⟨a, hmem⟩ - ((I * s : ℂ)) • a) + ((I * ((s - t : ℝ) : ℂ))) • a := by
    rw [← hspec]
    have : ((I * ((s - t : ℝ) : ℂ))) = (I * s) - (I * t) := by push_cast; ring
    rw [this, sub_smul]; abel
  conv_lhs => rw [h2]
  rw [map_add, h1, map_smul]

theorem resolvent_comm (hs : s ≠ 0) (ht : t ≠ 0) (φ : H) :
    resolvent hG s (resolvent hG t φ) = resolvent hG t (resolvent hG s φ) := by
  by_cases hst : s = t
  · rw [hst]
  · have h1 := resolvent_sub hG hs ht φ
    have h2 := resolvent_sub hG ht hs φ
    have hc : (I * ((s - t : ℝ) : ℂ)) ≠ 0 := by
      refine mul_ne_zero Complex.I_ne_zero ?_
      exact_mod_cast sub_ne_zero.2 hst
    have hc' : (I * ((t - s : ℝ) : ℂ)) = -(I * ((s - t : ℝ) : ℂ)) := by push_cast; ring
    rw [hc', neg_smul] at h2
    have e1 : (I * ((s - t : ℝ) : ℂ)) • resolvent hG s (resolvent hG t φ)
        = resolvent hG s φ - resolvent hG t φ := by
      conv_rhs => rw [h1]
      abel
    have e2 : (I * ((s - t : ℝ) : ℂ)) • resolvent hG t (resolvent hG s φ)
        = resolvent hG s φ - resolvent hG t φ := by
      conv_rhs => rw [h2]
      abel
    exact smul_right_injective H hc (e1.trans e2.symm)

/-- `R_s† = R_{-s}`. -/
theorem resolvent_inner (hs : s ≠ 0) (φ χ : H) :
    ⟪resolvent hG s φ, χ⟫_ℂ = ⟪φ, resolvent hG (-s) χ⟫_ℂ := by
  have hs' : -s ≠ 0 := neg_ne_zero.2 hs
  set a : G.domain := ⟨resolvent hG s φ, resolvent_mem hG hs φ⟩ with ha
  set b : G.domain := ⟨resolvent hG (-s) χ, resolvent_mem hG hs' χ⟩ with hb
  have hφ : φ = G a - ((I * s : ℂ)) • (a : H) := (resolvent_spec hG hs φ).symm
  have hχ : χ = G b - ((I * ((-s : ℝ) : ℂ))) • (b : H) := (resolvent_spec hG hs' χ).symm
  have key := sa_symm_inner hG a b
  calc ⟪resolvent hG s φ, χ⟫_ℂ = ⟪(a : H), G b - ((I * ((-s : ℝ) : ℂ))) • (b : H)⟫_ℂ := by
        rw [← hχ]
    _ = ⟪G a - ((I * s : ℂ)) • (a : H), (b : H)⟫_ℂ := by
        rw [inner_sub_right, inner_sub_left, inner_smul_right, inner_smul_left, ← key]
        simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
        ring
    _ = ⟪φ, resolvent hG (-s) χ⟫_ℂ := by rw [← hφ]

theorem resolvent_commute (hs : s ≠ 0) (ht : t ≠ 0) :
    Commute (resolvent hG s) (resolvent hG t) :=
  ContinuousLinearMap.ext fun φ => resolvent_comm hG hs ht φ

end Algebra

/-- The bounded operator `J_r = r² (G - i r)⁻¹ (G + i r)⁻¹ = r² (G² + r²)⁻¹`. -/
def yosidaJ (r : ℝ) : H →L[ℂ] H := ((r ^ 2 : ℝ) : ℂ) • (resolvent hG r * resolvent hG (-r))

/-- The bounded self-adjoint approximant `B_r = (r²/2)((G - i r)⁻¹ + (G + i r)⁻¹)`. -/
def yosida (r : ℝ) : H →L[ℂ] H :=
  ((r ^ 2 / 2 : ℝ) : ℂ) • (resolvent hG r + resolvent hG (-r))

theorem yosida_isSelfAdjoint {r : ℝ} (hr : r ≠ 0) : IsSelfAdjoint (yosida hG r) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  simp only [ContinuousLinearMap.coe_coe, yosida, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.add_apply, inner_smul_left, inner_smul_right, inner_add_left,
    inner_add_right]
  rw [resolvent_inner hG hr x y, resolvent_inner hG (neg_ne_zero.2 hr) x y, neg_neg]
  simp only [Complex.conj_ofReal]
  ring

theorem yosida_commute {r r' : ℝ} (hr : r ≠ 0) (hr' : r' ≠ 0) :
    Commute (yosida hG r) (yosida hG r') := by
  unfold yosida
  refine Commute.smul_left (Commute.smul_right ?_ _) _
  exact ((resolvent_commute hG hr hr').add_right (resolvent_commute hG hr (neg_ne_zero.2 hr'))).add_left
    ((resolvent_commute hG (neg_ne_zero.2 hr) hr').add_right
      (resolvent_commute hG (neg_ne_zero.2 hr) (neg_ne_zero.2 hr')))

theorem norm_yosidaJ_apply_le {r : ℝ} (hr : 0 < r) (φ : H) : ‖yosidaJ hG r φ‖ ≤ ‖φ‖ := by
  have hr0 : r ≠ 0 := hr.ne'
  have hr1 : -r ≠ 0 := neg_ne_zero.2 hr0
  have h1 := norm_resolvent_le hG hr1 φ
  have h2 := norm_resolvent_le hG hr0 (resolvent hG (-r) φ)
  have habs : |r| = r := abs_of_pos hr
  have habs' : |-r| = r := by rw [abs_neg, habs]
  rw [habs'] at h1
  rw [habs] at h2
  simp only [yosidaJ, ContinuousLinearMap.smul_apply, ContinuousLinearMap.mul_apply, norm_smul,
    Complex.norm_real, Real.norm_eq_abs, abs_pow, habs]
  have h3 : ‖resolvent hG r (resolvent hG (-r) φ)‖ ≤ ‖φ‖ / r / r := by
    calc _ ≤ ‖resolvent hG (-r) φ‖ / r := h2
      _ ≤ ‖φ‖ / r / r := by gcongr
  calc r ^ 2 * ‖resolvent hG r (resolvent hG (-r) φ)‖ ≤ r ^ 2 * (‖φ‖ / r / r) := by gcongr
    _ = ‖φ‖ := by field_simp

/-- On `Dom G`: `R_s G ψ = ψ + i s R_s ψ`. -/
theorem resolvent_apply_gen {s : ℝ} (hs : s ≠ 0) {ψ : H} (hψ : ψ ∈ G.domain) :
    resolvent hG s (G ⟨ψ, hψ⟩) = ψ + ((I * s : ℂ)) • resolvent hG s ψ := by
  have h : resolvent hG s (G ⟨ψ, hψ⟩ - ((I * s : ℂ)) • ψ) = ψ := resolvent_shift hG hs ⟨ψ, hψ⟩
  rw [map_sub, map_smul] at h
  exact eq_add_of_sub_eq h

theorem yosida_apply_eq {r : ℝ} (hr : r ≠ 0) {ψ : H} (hψ : ψ ∈ G.domain) :
    yosida hG r ψ = yosidaJ hG r (G ⟨ψ, hψ⟩) := by
  have hr1 : -r ≠ 0 := neg_ne_zero.2 hr
  have h1 := resolvent_apply_gen hG hr1 hψ
  have h2 := resolvent_apply_gen hG hr hψ
  have h3 := resolvent_sub hG hr hr1 ψ
  have hc : (((r - -r : ℝ)) : ℂ) = 2 * r := by push_cast; ring
  rw [hc] at h3
  simp only [yosida, yosidaJ, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.mul_apply]
  rw [h1, map_add, map_smul]
  set P := resolvent hG r ψ
  set Q := resolvent hG (-r) ψ
  set X := resolvent hG r (resolvent hG (-r) ψ)
  rw [h3]
  push_cast
  module

theorem yosidaJ_sub_apply {r : ℝ} (hr : r ≠ 0) {ψ : H} (hψ : ψ ∈ G.domain) :
    yosidaJ hG r ψ - ψ =
      (-(1 / 2 : ℂ)) • (resolvent hG r (G ⟨ψ, hψ⟩) + resolvent hG (-r) (G ⟨ψ, hψ⟩)) := by
  have hr1 : -r ≠ 0 := neg_ne_zero.2 hr
  have h1 := resolvent_apply_gen hG hr1 hψ
  have h2 := resolvent_apply_gen hG hr hψ
  have h3 := resolvent_sub hG hr hr1 ψ
  have hc : (((r - -r : ℝ)) : ℂ) = 2 * r := by push_cast; ring
  rw [hc] at h3
  rw [h1, h2]
  simp only [yosidaJ, ContinuousLinearMap.smul_apply, ContinuousLinearMap.mul_apply]
  set P := resolvent hG r ψ
  set Q := resolvent hG (-r) ψ
  set X := resolvent hG r (resolvent hG (-r) ψ)
  rw [h3]
  push_cast
  match_scalars <;> first | ring1 | (ring_nf; simp only [Complex.I_sq]; ring1)

theorem norm_yosidaJ_sub_le {r : ℝ} (hr : 0 < r) {ψ : H} (hψ : ψ ∈ G.domain) :
    ‖yosidaJ hG r ψ - ψ‖ ≤ ‖G ⟨ψ, hψ⟩‖ / r := by
  have hr0 : r ≠ 0 := hr.ne'
  have hr1 : -r ≠ 0 := neg_ne_zero.2 hr0
  rw [yosidaJ_sub_apply hG hr0 hψ, norm_smul]
  have h1 := norm_resolvent_le hG hr0 (G ⟨ψ, hψ⟩)
  have h2 := norm_resolvent_le hG hr1 (G ⟨ψ, hψ⟩)
  rw [abs_of_pos hr] at h1
  rw [abs_neg, abs_of_pos hr] at h2
  have h4 := norm_add_le (resolvent hG r (G ⟨ψ, hψ⟩)) (resolvent hG (-r) (G ⟨ψ, hψ⟩))
  have h5 : ‖(-(1 / 2 : ℂ))‖ = 1 / 2 := by simp
  rw [h5]
  have : ‖resolvent hG r (G ⟨ψ, hψ⟩) + resolvent hG (-r) (G ⟨ψ, hψ⟩)‖ ≤ 2 * (‖G ⟨ψ, hψ⟩‖ / r) := by
    linarith
  calc 1 / 2 * ‖resolvent hG r (G ⟨ψ, hψ⟩) + resolvent hG (-r) (G ⟨ψ, hψ⟩)‖
      ≤ 1 / 2 * (2 * (‖G ⟨ψ, hψ⟩‖ / r)) := by gcongr
    _ = ‖G ⟨ψ, hψ⟩‖ / r := by ring

/-- `J_r φ → φ` strongly as `r → ∞`, for every `φ ∈ H`. -/
theorem tendsto_yosidaJ (φ : H) :
    Filter.Tendsto (fun r : ℝ => yosidaJ hG r φ) Filter.atTop (nhds φ) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨ψ, hψ, hdist⟩ := hG.dense_domain.exists_dist_lt φ (half_pos (half_pos hε))
  have hψ' : ψ ∈ G.domain := hψ
  set g := ‖G ⟨ψ, hψ'⟩‖ with hg
  refine ⟨max 1 (2 * g / ε + 1), fun r hr => ?_⟩
  have hr1 : 1 ≤ r := le_trans (le_max_left _ _) hr
  have hr0 : 0 < r := by linarith
  have hr2 : 2 * g / ε + 1 ≤ r := le_trans (le_max_right _ _) hr
  rw [dist_eq_norm]
  have h1 : yosidaJ hG r φ - φ = yosidaJ hG r (φ - ψ) + (yosidaJ hG r ψ - ψ) + (ψ - φ) := by
    rw [map_sub]; abel
  have h2 := norm_yosidaJ_apply_le hG hr0 (φ - ψ)
  have h3 := norm_yosidaJ_sub_le hG hr0 hψ'
  have hd : ‖φ - ψ‖ < ε / 2 / 2 := by rwa [dist_eq_norm] at hdist
  have h4 : g / r < ε / 2 := by
    rw [div_lt_iff₀ hr0]
    have : 2 * g / ε < r := by linarith
    rw [div_lt_iff₀ hε] at this
    linarith
  calc ‖yosidaJ hG r φ - φ‖
      = ‖yosidaJ hG r (φ - ψ) + (yosidaJ hG r ψ - ψ) + (ψ - φ)‖ := by rw [h1]
    _ ≤ ‖yosidaJ hG r (φ - ψ) + (yosidaJ hG r ψ - ψ)‖ + ‖ψ - φ‖ := norm_add_le _ _
    _ ≤ ‖yosidaJ hG r (φ - ψ)‖ + ‖yosidaJ hG r ψ - ψ‖ + ‖ψ - φ‖ := by
        gcongr; exact norm_add_le _ _
    _ < ε := by
        rw [norm_sub_rev ψ φ]
        have h5 : ‖yosidaJ hG r ψ - ψ‖ ≤ g / r := h3
        linarith

/-- `B_r ψ → G ψ` for `ψ ∈ Dom G`. -/
theorem tendsto_yosida {ψ : H} (hψ : ψ ∈ G.domain) :
    Filter.Tendsto (fun r : ℝ => yosida hG r ψ) Filter.atTop (nhds (G ⟨ψ, hψ⟩)) := by
  refine (tendsto_yosidaJ hG (G ⟨ψ, hψ⟩)).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with r hr
  exact (yosida_apply_eq hG hr.ne' hψ).symm

theorem norm_yosida_apply_le {r : ℝ} (hr : 0 < r) {ψ : H} (hψ : ψ ∈ G.domain) :
    ‖yosida hG r ψ‖ ≤ ‖G ⟨ψ, hψ⟩‖ := by
  rw [yosida_apply_eq hG hr.ne' hψ]
  exact norm_yosidaJ_apply_le hG hr _

end LiebLiniger.FixedPeriod.EXT.Stone
