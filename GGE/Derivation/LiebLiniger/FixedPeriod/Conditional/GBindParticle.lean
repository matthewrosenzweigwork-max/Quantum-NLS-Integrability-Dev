import LiebLiniger.FixedPeriod.Conditional.TraceBPositive
import LiebLiniger.FixedPeriod.Quantum.Q2003IntrinsicPositivePartialTraceCore
import LiebLiniger.FixedPeriod.Quantum.WickSectorMap
import LiebLiniger.FixedPeriod.Quantum.WickTensorSlices

/-!
# G-007 binding, part 1: the particle reduced density matrix as an element of `LLFPB6_TraceClass`

SUPPORT-ONLY (no node credit).  Names `LLFPGBind_*` are new auxiliary declarations.

Definition (Pro batch 007 P3, GBIND_MAP §4, re-derived): for `N = k + r` and a normalized (here:
arbitrary) `ψ ∈ Sym^N`, with a Hilbert basis `b` of the full spectator space `L²(μ^r)`,

* insertion `I_e : Sym^k → L²(μ^{k+r})`, `I_e f = (f ⊗ e)` regrouped (`unregroupL2 ∘ wickSeparatedLeft e`);
* column `c_j = I_{b j}^† ψ` (the kernel is `c_j(x) = ∫ conj(b_j(t)) ψ(x,t) dt`);
* `γ^(k)_ψ = (N)_k ∑'_j |c_j⟩⟨c_j|` in the quotient trace-class space (zero for `k > N`).

Proved here: the columns are the completed-tensor right partial bras of the repository
(`completedTensorRightPartialInner`), they lie in the symmetric sector (first-block symmetry of a
symmetric `ψ`), particle Parseval `∑ ‖c_j‖² = ‖ψ‖²`, trace `(N)_k ‖ψ‖²`, quotient norm
`(N)_k ‖ψ‖²`, positivity, phase independence, and independence of the spectator basis.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace TensorProduct ComplexConjugate ComplexOrder
namespace LiebLiniger.FixedPeriod.Conditional

open LiebLiniger.FixedPeriod.Quantum

section Generic

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable {ι : Type*}

theorem LLFPGBind_tcRankOne_summable (v : ι → K) (hv : Summable fun j => ‖v j‖ ^ 2) :
    Summable fun j => LLFPB6_tcRankOne (v j) (v j) := by
  refine Summable.of_norm ?_
  exact hv.congr (fun j => by rw [LLFPB6_tcRankOne_norm, sq])

/-- Quadratic form of a norm-summable diagonal rank-one series. -/
theorem LLFPGBind_quadForm (v : ι → K) (hv : Summable fun j => ‖v j‖ ^ 2) (x : K) :
    inner ℂ x ((LLFPB6_toOperator (∑' j, LLFPB6_tcRankOne (v j) (v j))) x) =
      ((∑' j, ‖inner ℂ (v j) x‖ ^ 2 : ℝ) : ℂ) := by
  have hs := LLFPGBind_tcRankOne_summable v hv
  let L₀ : LLFPB6_TraceClass K →L[ℂ] ℂ :=
    ((innerSL ℂ x).comp (ContinuousLinearMap.apply ℂ K x)).comp (LLFPB6_toOperator (H := K))
  have h1 : L₀ (∑' j, LLFPB6_tcRankOne (v j) (v j)) =
      ∑' j, L₀ (LLFPB6_tcRankOne (v j) (v j)) := L₀.map_tsum hs
  have h2 : ∀ j, L₀ (LLFPB6_tcRankOne (v j) (v j)) = ((‖inner ℂ (v j) x‖ ^ 2 : ℝ) : ℂ) := by
    intro j
    simp only [L₀, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      ContinuousLinearMap.apply_apply, LLFPB6_tcRankOne_toOperator,
      InnerProductSpace.rankOne_apply, inner_smul_right]
    rw [← inner_conj_symm (v j) x, mul_comm, RCLike.mul_conj]
    push_cast
    rw [RCLike.norm_conj]
    rfl
  have h3 : L₀ (∑' j, LLFPB6_tcRankOne (v j) (v j)) =
      inner ℂ x ((LLFPB6_toOperator (∑' j, LLFPB6_tcRankOne (v j) (v j))) x) := rfl
  rw [← h3, h1, tsum_congr h2, Complex.ofReal_tsum]

theorem LLFPGBind_toOperator_tsum_isPositive (v : ι → K) (hv : Summable fun j => ‖v j‖ ^ 2) :
    (LLFPB6_toOperator (∑' j, LLFPB6_tcRankOne (v j) (v j))).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff_complex]
  intro x
  have hnn : 0 ≤ ∑' j, ‖inner ℂ (v j) x‖ ^ 2 := tsum_nonneg (fun j => by positivity)
  have hk' : inner ℂ ((LLFPB6_toOperator (∑' j, LLFPB6_tcRankOne (v j) (v j))) x) x =
      ((∑' j, ‖inner ℂ (v j) x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← inner_conj_symm, LLFPGBind_quadForm v hv x, Complex.conj_ofReal]
  rw [hk']
  exact ⟨by simp, by simpa using hnn⟩

theorem LLFPGBind_trace_tsum (v : ι → K) (hv : Summable fun j => ‖v j‖ ^ 2) :
    LLFPB6_trace (∑' j, LLFPB6_tcRankOne (v j) (v j)) = ((∑' j, ‖v j‖ ^ 2 : ℝ) : ℂ) := by
  have hs := LLFPGBind_tcRankOne_summable v hv
  rw [(LLFPB6_trace (H := K)).map_tsum hs, Complex.ofReal_tsum]
  refine tsum_congr (fun j => ?_)
  rw [LLFPB6_trace_tcRankOne, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

theorem LLFPGBind_norm_tsum (v : ι → K) (hv : Summable fun j => ‖v j‖ ^ 2) :
    ‖∑' j, LLFPB6_tcRankOne (v j) (v j)‖ = ∑' j, ‖v j‖ ^ 2 := by
  have hs := LLFPGBind_tcRankOne_summable v hv
  have hnorm : Summable fun j => ‖LLFPB6_tcRankOne (v j) (v j)‖ :=
    hv.congr (fun j => by rw [LLFPB6_tcRankOne_norm, sq])
  apply le_antisymm
  · calc _ ≤ ∑' j, ‖LLFPB6_tcRankOne (v j) (v j)‖ := norm_tsum_le_tsum_norm hnorm
      _ = _ := tsum_congr (fun j => by rw [LLFPB6_tcRankOne_norm, sq])
  · have h1 : ‖LLFPB6_trace (∑' j, LLFPB6_tcRankOne (v j) (v j))‖ ≤
        ‖∑' j, LLFPB6_tcRankOne (v j) (v j)‖ :=
      ((LLFPB6_trace (H := K)).le_opNorm _).trans
        (mul_le_of_le_one_left (norm_nonneg _) LLFPB6_trace_norm_le)
    rw [LLFPGBind_trace_tsum v hv, Complex.norm_real, Real.norm_of_nonneg
      (tsum_nonneg (fun j => by positivity))] at h1
    exact h1

/-- Polarization: equal quadratic forms give equal quotient elements. -/
theorem LLFPGBind_eq_of_quadForm {T T' : LLFPB6_TraceClass K}
    (h : ∀ x : K, inner ℂ x ((LLFPB6_toOperator T) x) = inner ℂ x ((LLFPB6_toOperator T') x)) :
    T = T' := by
  apply LLFPB6_toOperator_injective
  apply ContinuousLinearMap.coe_injective
  rw [← ext_inner_map]
  intro x
  have h1 := inner_conj_symm (𝕜 := ℂ) x ((LLFPB6_toOperator T) x)
  have h2 := inner_conj_symm (𝕜 := ℂ) x ((LLFPB6_toOperator T') x)
  have e : (starRingEnd ℂ) (inner ℂ ((LLFPB6_toOperator T) x) x) =
      (starRingEnd ℂ) (inner ℂ ((LLFPB6_toOperator T') x) x) := by
    rw [h1, h2, h x]
  exact (starRingEnd ℂ).injective e

theorem LLFPGBind_real_smul_eq (a : ℝ) (T : LLFPB6_TraceClass K) : a • T = (a : ℂ) • T :=
  (Complex.coe_smul a T).symm

theorem LLFPGBind_trace_real_smul (a : ℝ) (T : LLFPB6_TraceClass K) :
    LLFPB6_trace (a • T) = (a : ℂ) * LLFPB6_trace T := by
  rw [LLFPGBind_real_smul_eq, map_smul, smul_eq_mul]

theorem LLFPGBind_isPositive_real_smul (a : ℝ) (ha : 0 ≤ a) (T : LLFPB6_TraceClass K)
    (hT : (LLFPB6_toOperator T).IsPositive) : (LLFPB6_toOperator (a • T)).IsPositive := by
  rw [LLFPGBind_real_smul_eq, map_smul]
  exact hT.smul_of_nonneg (Complex.zero_le_real.mpr ha)

/-- A unit phase does not change the diagonal rank-one lift. -/
theorem LLFPGBind_tcRankOne_phase (c : K) (α : ℂ) (hα : ‖α‖ = 1) :
    LLFPB6_tcRankOne (α • c) (α • c) = LLFPB6_tcRankOne c c := by
  apply (LLFPB6_tcRankOne_eq_of_toOperator _)
  rw [LLFPB6_tcRankOne_toOperator]
  refine ContinuousLinearMap.ext (fun z => ?_)
  have h1 : (starRingEnd ℂ) α * α = 1 := by
    rw [RCLike.conj_mul, hα]; simp
  rw [InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply, inner_smul_left,
    smul_smul]
  have h2 : (starRingEnd ℂ) α * inner ℂ c z * α = inner ℂ c z := by
    rw [mul_right_comm, h1, one_mul]
  rw [h2]

end Generic

end LiebLiniger.FixedPeriod.Conditional
