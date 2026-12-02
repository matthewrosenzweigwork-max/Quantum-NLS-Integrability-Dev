import LiebLiniger.FixedPeriod.Conditional.TraceB

/-!
# TRACEB (M part, steps 6-8): rank-one elements of the trace-class space

SUPPORT-ONLY.  For `x y : H` the canonical element `LLFPB6_tcRankOne x y : LLFPB6_TraceClass H`
(the class of the one-atom presentation of `|x⟩⟨y|`) has operator image `rankOne ℂ x y` and quotient
norm exactly `‖x‖ * ‖y‖`; the rank-one map is jointly continuous for the quotient norm.
-/

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open scoped Classical in
/-- Synthesis of a one-atom coefficient. -/
theorem LLFPCond_aux_TB_synthesis_single (a : LLFPB6_Atom H) (w : ℂ) :
    LLFPB6_synthesis (lp.single 1 a w : LLFPB6_Coefficients H) =
      w • rankOne ℂ (a.1 : H) (a.2 : H) := by
  rw [LLFPB6_synthesis_apply]
  rw [tsum_eq_single a]
  · simp
  · intro b hb
    simp [Pi.single_eq_of_ne hb]

/-- TRACEB-06. -/
theorem LLFPB6_rankOne_coefficients_exists (x y : H) :
    ∃ c : LLFPB6_Coefficients H,
      LLFPB6_synthesis c = rankOne ℂ x y ∧ ‖c‖ ≤ ‖x‖ * ‖y‖ := by
  classical
  by_cases hx : x = 0
  · refine ⟨0, ?_, by rw [norm_zero]; positivity⟩
    simp [hx]
  by_cases hy : y = 0
  · refine ⟨0, ?_, by rw [norm_zero]; positivity⟩
    simp [hy]
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  let x' : LLFPB6_UnitBall H := ⟨((‖x‖⁻¹ : ℝ) : ℂ) • x, by
    rw [norm_smul]; simp [hxn.ne']⟩
  let y' : LLFPB6_UnitBall H := ⟨((‖y‖⁻¹ : ℝ) : ℂ) • y, by
    rw [norm_smul]; simp [hyn.ne']⟩
  refine ⟨lp.single 1 (x', y') (((‖x‖ * ‖y‖ : ℝ)) : ℂ), ?_, ?_⟩
  · rw [LLFPCond_aux_TB_synthesis_single]
    ext z
    simp only [smul_apply, rankOne_apply, x', y']
    rw [inner_smul_left, smul_smul, smul_smul]
    have hxc : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast hxn.ne'
    have hyc : (‖y‖ : ℂ) ≠ 0 := by exact_mod_cast hyn.ne'
    simp only [Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_inv]
    congr 1
    have hcj : (starRingEnd ℂ) (‖y‖ : ℂ)⁻¹ = (‖y‖ : ℂ)⁻¹ := by
      rw [map_inv₀, Complex.conj_ofReal]
    rw [hcj]
    field_simp
  · rw [lp.norm_single (by simp)]
    simp

/-- TRACEB-07 (definition): the chosen one-atom presentation, as an element of the quotient. -/
def LLFPB6_tcRankOne (x y : H) : LLFPB6_TraceClass H :=
  Submodule.Quotient.mk (Classical.choose (LLFPB6_rankOne_coefficients_exists x y))

/-- TRACEB-07. -/
theorem LLFPB6_rankOne_lift (x y : H) :
    LLFPB6_toOperator (LLFPB6_tcRankOne x y) = rankOne ℂ x y ∧
      ‖LLFPB6_tcRankOne x y‖ = ‖x‖ * ‖y‖ := by
  have hspec := Classical.choose_spec (LLFPB6_rankOne_coefficients_exists x y)
  have hJ : LLFPB6_toOperator (LLFPB6_tcRankOne x y) = rankOne ℂ x y := by
    exact (LLFPB6_toOperator_mk _).trans hspec.1
  refine ⟨hJ, le_antisymm ?_ ?_⟩
  · exact (LLFPB6_quotient_norm_mk_le _).trans hspec.2
  · have := (LLFPB6_toOperator (H := H)).le_opNorm (LLFPB6_tcRankOne x y)
    rw [hJ, InnerProductSpace.norm_rankOne] at this
    exact this.trans (mul_le_of_le_one_left (norm_nonneg _) LLFPB6_toOperator_norm_le)

theorem LLFPB6_tcRankOne_toOperator (x y : H) :
    LLFPB6_toOperator (LLFPB6_tcRankOne x y) = rankOne ℂ x y :=
  (LLFPB6_rankOne_lift x y).1

theorem LLFPB6_tcRankOne_norm (x y : H) : ‖LLFPB6_tcRankOne x y‖ = ‖x‖ * ‖y‖ :=
  (LLFPB6_rankOne_lift x y).2

/-- Any quotient element with the same rank-one image is the canonical one. -/
theorem LLFPB6_tcRankOne_eq_of_toOperator {t : LLFPB6_TraceClass H} {x y : H}
    (h : LLFPB6_toOperator t = rankOne ℂ x y) : t = LLFPB6_tcRankOne x y :=
  LLFPB6_toOperator_injective (h.trans (LLFPB6_tcRankOne_toOperator x y).symm)

/-- TRACEB-08, difference estimate. -/
theorem LLFPB6_tcRankOne_sub_le (x y x' y' : H) :
    ‖LLFPB6_tcRankOne x y - LLFPB6_tcRankOne x' y'‖ ≤
      ‖x - x'‖ * ‖y‖ + ‖x'‖ * ‖y - y'‖ := by
  have hid : LLFPB6_tcRankOne x y - LLFPB6_tcRankOne x' y' =
      LLFPB6_tcRankOne (x - x') y + LLFPB6_tcRankOne x' (y - y') := by
    apply LLFPB6_toOperator_injective
    rw [map_sub, map_add, LLFPB6_tcRankOne_toOperator, LLFPB6_tcRankOne_toOperator,
      LLFPB6_tcRankOne_toOperator, LLFPB6_tcRankOne_toOperator]
    ext z
    simp [rankOne_apply, inner_sub_left, sub_smul, smul_sub]
  rw [hid]
  calc ‖LLFPB6_tcRankOne (x - x') y + LLFPB6_tcRankOne x' (y - y')‖
      ≤ ‖LLFPB6_tcRankOne (x - x') y‖ + ‖LLFPB6_tcRankOne x' (y - y')‖ := norm_add_le _ _
    _ = ‖x - x'‖ * ‖y‖ + ‖x'‖ * ‖y - y'‖ := by
        rw [LLFPB6_tcRankOne_norm, LLFPB6_tcRankOne_norm]

/-- TRACEB-08, continuity. -/
theorem LLFPB6_tcRankOne_continuous :
    Continuous (fun p : H × H => LLFPB6_tcRankOne p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _)
    (fun q => LLFPB6_tcRankOne_sub_le q.1 q.2 p.1 p.2) ?_
  have hc : Continuous (fun q : H × H => ‖q.1 - p.1‖ * ‖q.2‖ + ‖p.1‖ * ‖q.2 - p.2‖) := by
    fun_prop
  simpa using hc.tendsto p

/-- Self rank-one difference estimate. -/
theorem LLFPB6_tcRankOne_self_sub_le (x y : H) :
    ‖LLFPB6_tcRankOne x x - LLFPB6_tcRankOne y y‖ ≤ (‖x‖ + ‖y‖) * ‖x - y‖ := by
  have h := LLFPB6_tcRankOne_sub_le x x y y
  have h2 : ‖y‖ ≤ ‖x‖ + ‖y‖ := le_add_of_nonneg_left (norm_nonneg _)
  have h1 : ‖x‖ ≤ ‖x‖ + ‖y‖ := le_add_of_nonneg_right (norm_nonneg _)
  nlinarith [norm_nonneg (x - y), norm_nonneg x, norm_nonneg y]

end LiebLiniger.FixedPeriod.Conditional
