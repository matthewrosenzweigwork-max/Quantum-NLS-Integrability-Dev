import NlsGge.Signed.FourierPartitionBoundSchurFrob

/-! CP7 FP-13 item (2)(b): the own-mode (trace) estimate for `B = DΨ − I`.  For `‖u‖ ≤ R`, `C R³ ≤ |n|`, the real
derivative of `g_n = q_n(u,ū) − u_n` along `c e_n` is `c(a−1) + c̄ b` with `a = ∂_x q_n(e_n,0)`, `b = ∂_y q_n(0,e_{-n})`
(complex partial derivatives of the pair map); hence `Re ℓ_n(e_n) + Im ℓ_n(i e_n) = 2 Re(a − 1)`: the `z̄`-derivative
`b` does not enter the real trace. -/
set_option autoImplicit false
noncomputable section
open NlsGge.Schur NlsGge.Pilot NlsGge.SpectralFoundations
namespace NlsGge.Signed.Periodic

/-- Complex conjugation on `H¹` of a complex multiple of a mode vector. -/
theorem actualH1Conj38_smul_mode (c : ℂ) (n : ℤ) :
    actualH1Conj38 (c • actualH1ModeVector38 n) = (starRingEnd ℂ c) • actualH1ModeVector38 (-n) := by
  apply Subtype.ext
  funext k
  change star (c * (if -k = n then 1 else 0)) = (starRingEnd ℂ c) * (if k = -n then 1 else 0)
  by_cases hk : k = -n
  · have : -k = n := by omega
    simp [hk, this]
  · have : ¬ (-k = n) := by omega
    simp [hk, this]

/-- Monotone package of the Schur estimates with a threshold large enough for the radius `2R`. -/
theorem schur_est_big :
    ∃ C : ℝ, 0 < C ∧ 64 * actualSchurCenterThresholdConstant38 ≤ C ∧
      ∀ R : ℝ, 1 ≤ R → ∀ n : ℤ, C * R ^ 3 ≤ |(n : ℝ)| →
        ∀ u : SchurH1, ‖u‖ ≤ R →
          ‖fderiv ℝ (schurDefect n) u‖ ≤ C * R ^ 3 / |(n : ℝ)| ^ 2 ∧
          ‖fderiv ℂ (actualSchurQnCanonical38 n) (u, actualH1Conj38 u) (actualH1ModeVector38 n, 0) - 1‖ ≤
            C * R ^ 4 / |(n : ℝ)| ^ 2 := by
  obtain ⟨C, hC, hB⟩ := physical_schur_estimates
  obtain ⟨-, -, -, hT0⟩ := actualSchurShiftedRootsConstant38_ge
  set C' : ℝ := max C (64 * actualSchurCenterThresholdConstant38 + 1) with hC'
  refine ⟨C', by positivity, ?_, fun R hR n hn u hu => ?_⟩
  · exact (le_max_right _ _).trans' (by linarith) |>.trans' le_rfl
  · have hCC : C ≤ C' := le_max_left _ _
    have hR3 : 0 ≤ R ^ 3 := by have : 0 ≤ R := by linarith
                               positivity
    have hn' : C * R ^ 3 ≤ |(n : ℝ)| := le_trans (mul_le_mul_of_nonneg_right hCC hR3) hn
    have hNpos : 0 < |(n : ℝ)| := by
      have : 0 < C * R ^ 3 := by have : 0 < R := by linarith
                                 positivity
      exact lt_of_lt_of_le this hn'
    obtain ⟨-, h⟩ := hB R hR n hn'
    obtain ⟨-, -, h1, h2, -⟩ := h u hu
    refine ⟨h1.trans ?_, h2.trans ?_⟩
    · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCC hR3) (by positivity)
    · have hR4 : 0 ≤ R ^ 4 := by positivity
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCC hR4) (by positivity)

/-- `ℓ_n(c e_n) = c(a−1) + c̄ b` with `a = ∂_x q_n(e_n,0)`, `b = ∂_y q_n(0,e_{-n})`, `‖a − 1‖ ≤ C R⁴/n²`. -/
def SchurModeDeriv (C : ℝ) : Prop :=
  ∀ R : ℝ, 1 ≤ R → ∀ n : ℤ, C * R ^ 3 ≤ |(n : ℝ)| → ∀ u : SchurH1, ‖u‖ ≤ R →
      DifferentiableAt ℝ (schurDefect n) u ∧
      ‖fderiv ℝ (schurDefect n) u‖ ≤ C * R ^ 3 / |(n : ℝ)| ^ 2 ∧
      ∃ a b : ℂ, ‖a - 1‖ ≤ C * R ^ 4 / |(n : ℝ)| ^ 2 ∧
        ∀ c : ℂ, fderiv ℝ (schurDefect n) u (c • actualH1ModeVector38 n) = c * (a - 1) + (starRingEnd ℂ c) * b

theorem schur_mode_deriv : ∃ C : ℝ, 0 < C ∧ SchurModeDeriv C := by
  obtain ⟨C, hC, hCT, hE⟩ := schur_est_big
  obtain ⟨-, -, -, hT0⟩ := actualSchurShiftedRootsConstant38_ge
  refine ⟨C, hC, fun R hR n hn u hu => ?_⟩
  obtain ⟨h1, h2⟩ := hE R hR n hn u hu
  set T := actualSchurCenterThresholdConstant38 with hT
  have hR0 : 0 ≤ R := by linarith
  have hR3 : 0 ≤ R ^ 3 := by positivity
  have hR2 : 1 ≤ 2 * R := by linarith
  have hthr2 : T * (2 * R) ^ 3 ≤ |(n : ℝ)| := by
    have : T * (2 * R) ^ 3 = 8 * T * R ^ 3 := by ring
    rw [this]
    refine le_trans ?_ hn
    nlinarith [mul_nonneg hT0 hR3]
  set p : ActualSchurEffectiveH1PairV3_30 := (u, actualH1Conj38 u) with hp
  have hu' : ‖actualH1Conj38 u‖ ≤ R := by rw [actualH1Conj38_norm]; exact hu
  have hopen : IsOpen {q : ActualSchurEffectiveH1PairV3_30 |
      q.1 ∈ Metric.ball (0 : SchurH1) (2 * R) ∧ q.2 ∈ Metric.ball (0 : SchurH1) (2 * R)} :=
    (Metric.isOpen_ball.preimage continuous_fst).inter (Metric.isOpen_ball.preimage continuous_snd)
  have hmem : p ∈ {q : ActualSchurEffectiveH1PairV3_30 |
      q.1 ∈ Metric.ball (0 : SchurH1) (2 * R) ∧ q.2 ∈ Metric.ball (0 : SchurH1) (2 * R)} :=
    ⟨by simpa using (by linarith : ‖u‖ < 2 * R), by simpa using (by linarith : ‖actualH1Conj38 u‖ < 2 * R)⟩
  have heqp : actualSchurQnCanonical38 n =ᶠ[nhds p] actualSchurQn38 (2 * R) n := by
    filter_upwards [hopen.mem_nhds hmem] with q hq
    have h1' : ‖q.1‖ ≤ 2 * R := by have := hq.1; rw [mem_ball_zero_iff] at this; exact this.le
    have h2' : ‖q.2‖ ≤ 2 * R := by have := hq.2; rw [mem_ball_zero_iff] at this; exact this.le
    exact actualSchurQnCanonical38_eq (2 * R) hR2 n hthr2 q h1' h2'
  have hana := actualSchurQn38_analyticAt (2 * R) hR2 n hthr2 p
    (by have := hmem.1; rwa [mem_ball_zero_iff] at this) (by have := hmem.2; rwa [mem_ball_zero_iff] at this)
  have hdiffC : DifferentiableAt ℂ (actualSchurQnCanonical38 n) p :=
    (hana.differentiableAt).congr_of_eventuallyEq heqp
  have hq : HasFDerivAt (actualSchurQnCanonical38 n)
      ((fderiv ℂ (actualSchurQnCanonical38 n) p).restrictScalars ℝ) p :=
    hdiffC.hasFDerivAt.restrictScalars ℝ
  have hcomp := hq.comp u (actualRealTypeEmbedding38.hasFDerivAt)
  have hcoord := (schurCoordCLM n).hasFDerivAt (x := u)
  have hdef : HasFDerivAt (schurDefect n)
      (((fderiv ℂ (actualSchurQnCanonical38 n) p).restrictScalars ℝ).comp actualRealTypeEmbedding38 -
        schurCoordCLM n) u := by
    have h := hcomp.sub hcoord
    convert h using 1
    funext w
    simp [schurDefect, actualRealTypeEmbedding38_apply, schurCoordCLM_apply]
  refine ⟨hdef.differentiableAt, h1, fderiv ℂ (actualSchurQnCanonical38 n) (u, actualH1Conj38 u) (actualH1ModeVector38 n, 0),
    fderiv ℂ (actualSchurQnCanonical38 n) (u, actualH1Conj38 u) (0, actualH1ModeVector38 (-n)), h2, fun c => ?_⟩
  rw [hdef.fderiv]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    actualRealTypeEmbedding38_apply, schurCoordCLM_apply]
  rw [actualH1Conj38_smul_mode]
  have hsplit : ((c • actualH1ModeVector38 n, (starRingEnd ℂ) c • actualH1ModeVector38 (-n)) :
      ActualSchurEffectiveH1PairV3_30) =
      c • ((actualH1ModeVector38 n, 0) : ActualSchurEffectiveH1PairV3_30) +
        (starRingEnd ℂ) c • ((0, actualH1ModeVector38 (-n)) : ActualSchurEffectiveH1PairV3_30) := by
    ext <;> simp
  rw [hsplit, map_add, map_smul, map_smul]
  have hcoef : ((c • actualH1ModeVector38 n : SchurH1) : ℤ → ℂ) n = c := by
    change c * (if n = n then 1 else 0) = c
    simp
  rw [hcoef]
  simp only [smul_eq_mul]
  ring

open scoped Matrix.Norms.Frobenius

/-- The own-mode pair of diagonal entries of the matrix of `B` equals `2 Re(a − 1)`. -/
theorem schurFrob_diag_pair (n : ℤ) (u : SchurH1) (a b : ℂ)
    (hab : ∀ c : ℂ, fderiv ℝ (schurDefect n) u (c • actualH1ModeVector38 n) =
      c * (a - 1) + (starRingEnd ℂ c) * b) :
    Real.sqrt (1 + (n : ℝ) ^ 2) * schurComp false (fderiv ℝ (schurDefect n) u (schurOb n false)) +
      Real.sqrt (1 + (n : ℝ) ^ 2) * schurComp true (fderiv ℝ (schurDefect n) u (schurOb n true)) =
        2 * (a - 1).re := by
  have hpos : 0 < Real.sqrt (1 + (n : ℝ) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  set r : ℝ := (Real.sqrt (1 + (n : ℝ) ^ 2))⁻¹ with hr
  have hrr : Real.sqrt (1 + (n : ℝ) ^ 2) * r = 1 := mul_inv_cancel₀ hpos.ne'
  rw [schurOb_false, schurOb_true, hab, hab]
  simp only [schurComp, if_true, Bool.false_eq_true, if_false, ← hr]
  simp [Complex.mul_re, Complex.mul_im]
  have hne := hpos.ne'
  field_simp
  ring

theorem schurFrob_trace_le (C : ℝ) (hD : SchurModeDeriv C) (N : ℕ) (S : Finset ℤ)
    (hS : S ⊆ Finset.Icc (-(N : ℤ)) (N : ℤ)) :
    ∀ R : ℝ, 1 ≤ R → (∀ n ∈ S, C * R ^ 3 ≤ |(n : ℝ)|) → ∀ v : SchurH1, ‖v‖ ≤ R →
      |(schurFrobMat N S v).trace| ≤ 2 * C * R ^ 4 * ∑ n ∈ S, 1 / (n : ℝ) ^ 2 := by
  intro R hR hS' v hv
  set pairsum : ℤ → ℝ := fun n =>
    Real.sqrt (1 + (n : ℝ) ^ 2) * schurComp false (fderiv ℝ (schurDefect n) v (schurOb n false)) +
      Real.sqrt (1 + (n : ℝ) ^ 2) * schurComp true (fderiv ℝ (schurDefect n) v (schurOb n true)) with hpair
  have hper : ∀ n ∈ S, |pairsum n| ≤ 2 * C * R ^ 4 / (n : ℝ) ^ 2 := by
    intro n hn
    obtain ⟨-, -, a, b, ha, hab⟩ := hD R hR n (hS' n hn) v hv
    have hv2 := schurFrob_diag_pair n v a b hab
    have h1 : |(a - 1).re| ≤ ‖a - 1‖ := Complex.abs_re_le_norm _
    have hn2 : |(n : ℝ)| ^ 2 = (n : ℝ) ^ 2 := sq_abs _
    have : ‖a - 1‖ ≤ C * R ^ 4 / (n : ℝ) ^ 2 := by rw [← hn2]; exact ha
    show |pairsum n| ≤ _
    simp only [hpair]
    rw [hv2, abs_mul, abs_two]
    calc 2 * |(a - 1).re| ≤ 2 * (C * R ^ 4 / (n : ℝ) ^ 2) := by linarith
      _ = 2 * C * R ^ 4 / (n : ℝ) ^ 2 := by ring
  have htr : (schurFrobMat N S v).trace = ∑ n ∈ S, pairsum n := by
    unfold Matrix.trace Matrix.diag
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    have hG : ∀ x : ↥(Finset.Icc (-(N : ℤ)) (N : ℤ)),
        schurFrobMat N S v (x, true) (x, true) + schurFrobMat N S v (x, false) (x, false) =
          if x.1 ∈ S then pairsum x.1 else 0 := by
      intro x
      by_cases hx : x.1 ∈ S
      · simp only [schurFrobMat, hx, if_true, hpair]
        ring
      · simp [schurFrobMat, hx]
    rw [Finset.sum_congr rfl (fun x _ => hG x)]
    rw [Finset.sum_coe_sort (Finset.Icc (-(N : ℤ)) (N : ℤ)) (fun n => if n ∈ S then pairsum n else 0)]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS]
  rw [htr]
  calc |∑ n ∈ S, pairsum n| ≤ ∑ n ∈ S, |pairsum n| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ S, 2 * C * R ^ 4 / (n : ℝ) ^ 2 := Finset.sum_le_sum hper
    _ = 2 * C * R ^ 4 * ∑ n ∈ S, 1 / (n : ℝ) ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ => by ring

/-- **Jacobian determinant bound of the finite Schur map on the `H¹` ball** (in the `H¹`-orthonormal basis of the mode
span; similar to the ordinary Fourier-coordinate Jacobian): `1/2 ≤ det(I + B) ≤ 2` once
`2 (C R³)² ∑ ⟨n⟩²/n⁴ ≤ 1/16` and `2 C R⁴ ∑ 1/n² + 6 (C R³)² ∑ ⟨n⟩²/n⁴ ≤ 1/2`. -/
theorem schurFrob_det_bounds (C : ℝ) (hC : 0 < C) (hD : SchurModeDeriv C) (N : ℕ) (S : Finset ℤ)
    (hS : S ⊆ Finset.Icc (-(N : ℤ)) (N : ℤ)) (R : ℝ) (hR : 1 ≤ R) (hS' : ∀ n ∈ S, C * R ^ 3 ≤ |(n : ℝ)|)
    (v : SchurH1) (hv : ‖v‖ ≤ R)
    (hsm : 2 * ((C * R ^ 3) ^ 2 * ∑ n ∈ S, (1 + (n : ℝ) ^ 2) / (n : ℝ) ^ 4) ≤ 1 / 16)
    (htr : 2 * C * R ^ 4 * ∑ n ∈ S, 1 / (n : ℝ) ^ 2 +
      3 * (2 * ((C * R ^ 3) ^ 2 * ∑ n ∈ S, (1 + (n : ℝ) ^ 2) / (n : ℝ) ^ 4)) ≤ 1 / 2) :
    1 / 2 ≤ (1 + schurFrobMat N S v).det ∧ (1 + schurFrobMat N S v).det ≤ 2 := by
  have hR0 : 0 ≤ R := by linarith
  have hK0 : ∀ n : ℤ, 0 ≤ C * R ^ 3 / (n : ℝ) ^ 2 := fun n => by positivity
  have hF := schurFrob_sq_le N S hS v (fun n => C * R ^ 3 / (n : ℝ) ^ 2) hK0 (fun n hn => by
    have := (hD R hR n (hS' n hn) v hv).2.1
    rwa [sq_abs] at this)
  have hT : 2 * ∑ n ∈ S, (1 + (n : ℝ) ^ 2) * (C * R ^ 3 / (n : ℝ) ^ 2) ^ 2 =
      2 * ((C * R ^ 3) ^ 2 * ∑ n ∈ S, (1 + (n : ℝ) ^ 2) / (n : ℝ) ^ 4) := by
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : (n : ℝ) ≠ 0 := by
      intro h0
      have := hS' n hn
      rw [h0] at this
      simp at this
      have : 0 < C * R ^ 3 := by positivity
      linarith
    field_simp
  rw [hT] at hF
  have hA : ‖schurFrobMat N S v‖ ^ 2 ≤ 1 / 16 := hF.trans hsm
  have hA' : ‖schurFrobMat N S v‖ ≤ 1 / 4 := by
    have : ‖schurFrobMat N S v‖ ^ 2 ≤ (1 / 4) ^ 2 := by simpa [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num] using hA
    exact le_of_sq_le_sq this (by norm_num)
  have htr0 := schurFrob_trace_le C hD N S hS R hR hS' v hv
  refine det_one_add_half_two _ hA' ?_
  have : 3 * ‖schurFrobMat N S v‖ ^ 2 ≤ 3 * (2 * ((C * R ^ 3) ^ 2 * ∑ n ∈ S, (1 + (n : ℝ) ^ 2) / (n : ℝ) ^ 4)) := by
    linarith
  linarith

end NlsGge.Signed.Periodic
