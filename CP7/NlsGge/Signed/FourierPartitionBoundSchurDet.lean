import NlsGge.Analysis.RegularizedDeterminant.MatrixLipschitz
import Mathlib.Analysis.SpecificLimits.Normed

/-! CP7 FP-13 item (2)(b): finite matrix log-determinant bounds for `det(1+A)` in the Frobenius norm,
dimension-free: `exp(tr A − 3‖A‖²) ≤ det(1+A) ≤ exp(tr A + ‖A‖²/2)` for `‖A‖ ≤ 1/4`, `det(1+A) > 0`.
Reuses the project's complex Carleman bound `norm_det_one_add_mul_exp_neg_trace_le` (MatrixCarleman) and
`matrixDet2_cplx`/`norm_cplx`/`frobenius_norm_sq` (MatrixLipschitz). -/
set_option autoImplicit false
noncomputable section
open scoped Matrix.Norms.Frobenius BigOperators
namespace NlsGge.Signed.Periodic
open NlsGge.Analysis.RegularizedDeterminant

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem det_one_add_le (A : Matrix I I ℝ) :
    (1 + A).det ≤ Real.exp (A.trace + (1 / 2) * ‖A‖ ^ 2) := by
  have h1 := norm_det_one_add_mul_exp_neg_trace_le (cplx A)
  have h2 := matrixDet2_cplx A
  have hsum : ∑ i, ∑ j, ‖cplx A i j‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [← norm_cplx A, frobenius_norm_sq]
  rw [← h2, hsum, Complex.norm_real, Real.norm_eq_abs] at h1
  have h3 : matrixDet2 A ≤ Real.exp ((1 / 2) * ‖A‖ ^ 2) := (le_abs_self _).trans h1
  have h4 : (1 + A).det = matrixDet2 A * Real.exp (A.trace) := by
    unfold matrixDet2; rw [mul_assoc, ← Real.exp_add]; simp
  rw [h4, Real.exp_add, mul_comm]
  exact mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le

theorem abs_trace_mul_le (X Y : Matrix I I ℝ) : |(X * Y).trace| ≤ ‖X‖ * ‖Y‖ := by
  have hX : ‖X‖ = Real.sqrt (∑ i, ∑ j, X i j ^ 2) := by
    rw [← frob_eq_norm]; rfl
  have hY : ‖Y‖ = Real.sqrt (∑ i, ∑ j, Y j i ^ 2) := by
    rw [← frob_eq_norm]
    unfold frob
    congr 1
    exact Finset.sum_comm
  rw [hX, hY]
  have : (X * Y).trace = ∑ p : I × I, X p.1 p.2 * Y p.2 p.1 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [Fintype.sum_prod_type]
  rw [this]
  have hsq : ∀ (f : I × I → ℝ), ∑ p : I × I, f p = ∑ i, ∑ j, f (i, j) := fun f => Fintype.sum_prod_type f
  have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (I × I)) (fun p => |X p.1 p.2|) (fun p => |Y p.2 p.1|)
  simp only [sq_abs, hsq] at h
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa [abs_mul, sq_abs, hsq] using h

theorem unit_inv (A : Matrix I I ℝ) (h : ‖A‖ < 1) :
    ∃ M : Matrix I I ℝ, (1 + A) * M = 1 ∧ M * (1 + A) = 1 ∧ ‖M - 1‖ ≤ ‖A‖ / (1 - ‖A‖) := by
  have ht : ‖-A‖ < 1 := by rwa [norm_neg]
  set t : Matrix I I ℝ := -A with htdef
  let u := Units.oneSub t ht
  have e1 : (1 : Matrix I I ℝ) - t = 1 + A := by simp [htdef]
  refine ⟨u.inv, ?_, ?_, ?_⟩
  · have := u.val_inv
    change (1 - t) * u.inv = 1 at this
    rwa [e1] at this
  · have := u.inv_val
    change u.inv * (1 - t) = 1 at this
    rwa [e1] at this
  · have key : u.inv - 1 = ∑' n : ℕ, t ^ (n + 1) := (geom_series_succ t ht).symm
    rw [key]
    have hf : ‖t‖ = ‖A‖ := norm_neg A
    have hs : Summable (fun n : ℕ => ‖t‖ ^ (n + 1)) := by
      simp_rw [pow_succ']
      exact (summable_geometric_of_lt_one (norm_nonneg _) (by rwa [hf])).mul_left _
    have hb : ∀ n : ℕ, ‖t ^ (n + 1)‖ ≤ ‖t‖ ^ (n + 1) := fun n => norm_pow_le' t (Nat.succ_pos n)
    have hsn : Summable (fun n : ℕ => ‖t ^ (n + 1)‖) :=
      Summable.of_nonneg_of_le (fun n => norm_nonneg _) hb hs
    calc ‖∑' n : ℕ, t ^ (n + 1)‖ ≤ ∑' n : ℕ, ‖t ^ (n + 1)‖ := norm_tsum_le_tsum_norm hsn
      _ ≤ ∑' n : ℕ, ‖t‖ ^ (n + 1) := hsn.tsum_le_tsum hb hs
      _ = ‖A‖ / (1 - ‖A‖) := by
        simp_rw [pow_succ']
        rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg _) (by rwa [hf]), hf]
        ring

theorem det_one_add_ne_zero (A : Matrix I I ℝ) (h : ‖A‖ < 1) : (1 + A).det ≠ 0 := by
  obtain ⟨M, hM, -, -⟩ := unit_inv A h
  intro h0
  have := congrArg Matrix.det hM
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
  exact zero_ne_one this

theorem det_one_add_pos (A : Matrix I I ℝ) (h : ‖A‖ < 1) : 0 < (1 + A).det := by
  by_contra hneg
  push_neg at hneg
  set f : ℝ → ℝ := fun t => (1 + t • A).det with hf
  have hcont : Continuous f := by
    refine Continuous.matrix_det ?_
    exact continuous_const.add (continuous_id.smul continuous_const)
  have hf0 : f 0 = 1 := by simp [hf]
  have hf1 : f 1 = (1 + A).det := by simp [hf]
  obtain ⟨t, ht, ht0⟩ : ∃ t ∈ Set.Icc (0 : ℝ) 1, f t = 0 := by
    have := intermediate_value_Icc' (zero_le_one' ℝ) hcont.continuousOn
    exact this ⟨by rw [hf1]; exact hneg, by rw [hf0]; exact zero_le_one⟩
  have hn : ‖t • A‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    calc t * ‖A‖ ≤ 1 * ‖A‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
      _ < 1 := by rwa [one_mul]
  exact det_one_add_ne_zero (t • A) hn ht0

theorem det_one_add_ge (A : Matrix I I ℝ) (h : ‖A‖ ≤ 1 / 4) :
    Real.exp (A.trace - 3 * ‖A‖ ^ 2) ≤ (1 + A).det := by
  set f : ℝ := ‖A‖ with hfdef
  have hf0 : 0 ≤ f := norm_nonneg _
  have hf1 : f < 1 := by linarith
  obtain ⟨M, hM1, hM2, hMn⟩ := unit_inv A hf1
  have hpos := det_one_add_pos A hf1
  have hdet : (1 + A).det * M.det = 1 := by
    rw [← Matrix.det_mul, hM1, Matrix.det_one]
  have hMpos : 0 < M.det := by
    by_contra hh
    push_neg at hh
    nlinarith
  set A' : Matrix I I ℝ := -(A * M) with hA'
  have h1A' : 1 + A' = M := by
    have : A * M = 1 - M := by
      have := hM1
      rw [add_mul, one_mul] at this
      rw [← this]; abel
    rw [hA', this]; abel
  have hc : 0 < 1 - f := by linarith
  have hMm : ‖M - 1‖ ≤ f / (1 - f) := hMn
  have hAM : A * M = A + A * (M - 1) := by rw [mul_sub, mul_one]; abel
  have hnAM : ‖A * M‖ ≤ f / (1 - f) := by
    calc ‖A * M‖ = ‖A + A * (M - 1)‖ := by rw [hAM]
      _ ≤ ‖A‖ + ‖A * (M - 1)‖ := norm_add_le _ _
      _ ≤ f + f * (f / (1 - f)) := by
          gcongr
          exact (Matrix.frobenius_norm_mul A (M - 1)).trans (mul_le_mul_of_nonneg_left hMm hf0)
      _ = f / (1 - f) := by field_simp; ring
  have htr : A'.trace = -A.trace - (A * (M - 1)).trace := by
    rw [hA', Matrix.trace_neg, hAM, Matrix.trace_add]; ring
  have htr2 : |(A * (M - 1)).trace| ≤ f * (f / (1 - f)) :=
    (abs_trace_mul_le A (M - 1)).trans (mul_le_mul_of_nonneg_left hMm hf0)
  have hup := det_one_add_le A'
  rw [h1A'] at hup
  have hnA' : ‖A'‖ ≤ f / (1 - f) := by rw [hA', norm_neg]; exact hnAM
  have hsqA' : ‖A'‖ ^ 2 ≤ (f / (1 - f)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnA' 2
  have hbd : M.det ≤ Real.exp (-A.trace + 3 * f ^ 2) := by
    refine hup.trans (Real.exp_le_exp.mpr ?_)
    have h3 : (A * (M - 1)).trace ≥ -(f * (f / (1 - f))) := by linarith [abs_le.mp htr2]
    have e1 : f * (f / (1 - f)) ≤ (4 / 3) * f ^ 2 := by
      have : f / (1 - f) ≤ (4 / 3) * f := by
        rw [div_le_iff₀ hc]; nlinarith
      nlinarith
    have e2 : (f / (1 - f)) ^ 2 ≤ (16 / 9) * f ^ 2 := by
      have : f / (1 - f) ≤ (4 / 3) * f := by
        rw [div_le_iff₀ hc]; nlinarith
      have h0 : 0 ≤ f / (1 - f) := div_nonneg hf0 hc.le
      calc (f / (1 - f)) ^ 2 ≤ ((4 / 3) * f) ^ 2 := pow_le_pow_left₀ h0 this 2
        _ = (16 / 9) * f ^ 2 := by ring
    rw [htr]
    nlinarith [sq_nonneg f]
  have hinv : (1 + A).det = (M.det)⁻¹ := eq_inv_of_mul_eq_one_left hdet
  rw [hinv]
  calc Real.exp (A.trace - 3 * f ^ 2) = (Real.exp (-A.trace + 3 * f ^ 2))⁻¹ := by
        rw [← Real.exp_neg]; ring_nf
    _ ≤ (M.det)⁻¹ := inv_anti₀ hMpos hbd

theorem det_one_add_half_two (A : Matrix I I ℝ) (h : ‖A‖ ≤ 1 / 4) (htr : |A.trace| + 3 * ‖A‖ ^ 2 ≤ 1 / 2) :
    1 / 2 ≤ (1 + A).det ∧ (1 + A).det ≤ 2 := by
  have he : Real.exp (1 / 2) ≤ 2 := by
    have h1 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    have h2 := Real.exp_one_lt_d9
    nlinarith [Real.exp_pos (1 / 2)]
  have hneg : 1 / 2 ≤ Real.exp (-(1 / 2)) := by
    rw [Real.exp_neg]
    rw [le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    simpa using he
  have hup := det_one_add_le A
  have hlo := det_one_add_ge A h
  have hq : 0 ≤ ‖A‖ ^ 2 := sq_nonneg _
  have hab := abs_le.mp (le_trans (le_add_of_nonneg_right (by positivity)) htr : |A.trace| ≤ 1 / 2)
  refine ⟨hneg.trans (hlo.trans' (Real.exp_le_exp.mpr ?_)), hup.trans ((Real.exp_le_exp.mpr ?_).trans he)⟩
  · have := abs_le.mp (le_trans (le_add_of_nonneg_right (by positivity) : |A.trace| ≤ |A.trace| + 3 * ‖A‖ ^ 2) htr)
    have h3 := le_abs_self (-A.trace)
    have h4 : |(-A.trace)| = |A.trace| := abs_neg _
    nlinarith [neg_abs_le A.trace, abs_nonneg A.trace]
  · nlinarith [le_abs_self A.trace, abs_nonneg A.trace]

end NlsGge.Signed.Periodic
