import NlsGge.Signed.FourierPartitionBoundSchurMap

/-! CP7 FP-13 item (2)(b),(c), part 1: the Hilbert–Schmidt/operator bound for `B = DΨ − I` and `1/4`-Lipschitz
injectivity of the finite Schur map on the closed `H¹` ball.  `‖B w‖² = ∑_{n∈S} ⟨n⟩² |ℓ_n w|²`
with `‖ℓ_n‖ ≤ C R³/n²` (`physical_schur_estimates`), hence `‖B‖² ≤ (C R³)² ∑_{n∈S} ⟨n⟩²/n⁴`. -/
set_option autoImplicit false
noncomputable section
open NlsGge.Schur NlsGge.Pilot NlsGge.SpectralFoundations
namespace NlsGge.Signed.Periodic

theorem sobolevModeWeight_one (n : ℤ) : sobolevModeWeight (1 : ℝ) n = 1 + (n : ℝ) ^ 2 := by
  unfold sobolevModeWeight japaneseBracket
  change (Real.sqrt (1 + (n : ℝ) ^ 2)) ^ ((2 : ℝ) * 1) = _
  rw [show (2 : ℝ) * 1 = 2 by norm_num, Real.rpow_two, Real.sq_sqrt (by positivity)]

theorem schurH1_sum_apply (S : Finset ℤ) (c : ℤ → ℂ) (m : ℤ) :
    ((∑ n ∈ S, c n • actualH1ModeVector38 n : SchurH1) : ℤ → ℂ) m = if m ∈ S then c m else 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => rfl
  | insert a T ha ih =>
    rw [Finset.sum_insert ha, schurH1_add, schurH1_smul, ih, actualH1ModeVector38_apply]
    by_cases hma : m = a
    · subst hma; simp [ha]
    · simp [hma]

theorem norm_sq_sum_modes (S : Finset ℤ) (c : ℤ → ℂ) :
    ‖(∑ n ∈ S, c n • actualH1ModeVector38 n : SchurH1)‖ ^ 2 = ∑ n ∈ S, (1 + (n : ℝ) ^ 2) * ‖c n‖ ^ 2 := by
  classical
  rw [weightedHilbert_norm_sq]
  simp_rw [schurH1_sum_apply]
  rw [tsum_eq_sum (s := S) (fun n hn => by simp [hn])]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [if_pos hn, sobolevModeWeight_one]

/-- The `n`-th replaced-coordinate defect `g_n(u) = q_n(u, ū) − u_n`. -/
def schurDefect (n : ℤ) (u : SchurH1) : ℂ := actualSchurQnCanonical38 n (u, actualH1Conj38 u) - (u : ℤ → ℂ) n

theorem schurMap_sub_id (S : Finset ℤ) (u : SchurH1) :
    schurMap S u - u = ∑ n ∈ S, schurDefect n u • actualH1ModeVector38 n := by
  unfold schurMap schurDefect
  abel

/-- Derivative of the finite Schur map near the ball: `DΨ − I = B`, `‖B‖² ≤ (C R³)² ∑_{n∈S} ⟨n⟩²/n⁴`. -/
theorem schurMap_fderiv :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → ∀ S : Finset ℤ, (∀ n ∈ S, C * R ^ 3 ≤ |(n : ℝ)|) →
      ∀ v : SchurH1, ‖v‖ ≤ R →
        DifferentiableAt ℝ (fun u => schurMap S u - u) v ∧
        ‖fderiv ℝ (fun u => schurMap S u - u) v‖ ≤
          C * R ^ 3 * Real.sqrt (∑ n ∈ S, (1 + (n : ℝ) ^ 2) / (n : ℝ) ^ 4) := by
  classical
  obtain ⟨C, hC, hB⟩ := physical_schur_estimates
  refine ⟨C, hC, fun R hR S hS v hv => ?_⟩
  have hdiff : ∀ n ∈ S, DifferentiableAt ℝ (schurDefect n) v := by
    intro n hn
    obtain ⟨U, hU, hsub, hA⟩ := (hB R hR n (hS n hn)).1
    have h1 : AnalyticAt ℝ (fun u : SchurH1 => actualSchurQnCanonical38 n (u, actualH1Conj38 u)) v :=
      hA v (hsub (by simpa using hv))
    have h2 : AnalyticAt ℝ (fun u : SchurH1 => schurCoordCLM n u) v := (schurCoordCLM n).analyticAt v
    exact (h1.sub h2).differentiableAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => by
      simp [schurDefect, schurCoordCLM_apply])
  have hnorm : ∀ n ∈ S, ‖fderiv ℝ (schurDefect n) v‖ ≤ C * R ^ 3 / |(n : ℝ)| ^ 2 := by
    intro n hn
    have := (hB R hR n (hS n hn)).2 v hv
    exact this.2.2.1
  have hHas : HasFDerivAt (fun u => schurMap S u - u)
      (∑ n ∈ S, (fderiv ℝ (schurDefect n) v).smulRight (actualH1ModeVector38 n)) v := by
    have : (fun u => schurMap S u - u) = fun u => ∑ n ∈ S, schurDefect n u • actualH1ModeVector38 n :=
      funext (schurMap_sub_id S)
    rw [this]
    have h := HasFDerivAt.sum (u := S) (A := fun n u => schurDefect n u • actualH1ModeVector38 n)
      (fun n hn => (hdiff n hn).hasFDerivAt.smul_const (actualH1ModeVector38 n))
    convert h using 1
    funext u
    simp [Finset.sum_apply]
  refine ⟨hHas.differentiableAt, ?_⟩
  rw [hHas.fderiv]
  set K : ℝ := C * R ^ 3 * Real.sqrt (∑ n ∈ S, (1 + (n : ℝ) ^ 2) / (n : ℝ) ^ 4) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hK0 fun w => ?_
  have happ : (∑ n ∈ S, (fderiv ℝ (schurDefect n) v).smulRight (actualH1ModeVector38 n)) w =
      ∑ n ∈ S, (fderiv ℝ (schurDefect n) v w) • actualH1ModeVector38 n := by
    simp [ContinuousLinearMap.sum_apply]
  rw [happ]
  have hsq : ‖(∑ n ∈ S, (fderiv ℝ (schurDefect n) v w) • actualH1ModeVector38 n : SchurH1)‖ ^ 2 ≤
      (K * ‖w‖) ^ 2 := by
    rw [norm_sq_sum_modes, mul_pow, hK, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun n _ => by positivity),
      mul_pow, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun n hn => ?_
    have hn0 : 0 < |(n : ℝ)| := lt_of_lt_of_le (by positivity) (hS n hn)
    have hl : ‖fderiv ℝ (schurDefect n) v w‖ ≤ C * R ^ 3 / |(n : ℝ)| ^ 2 * ‖w‖ :=
      ((fderiv ℝ (schurDefect n) v).le_opNorm w).trans
        (mul_le_mul_of_nonneg_right (hnorm n hn) (norm_nonneg _))
    have hl2 := pow_le_pow_left₀ (norm_nonneg _) hl 2
    have hn4 : (n : ℝ) ^ 4 = (|(n : ℝ)| ^ 2) ^ 2 := by
      rw [sq_abs]; ring
    calc (1 + (n : ℝ) ^ 2) * ‖fderiv ℝ (schurDefect n) v w‖ ^ 2
        ≤ (1 + (n : ℝ) ^ 2) * (C * R ^ 3 / |(n : ℝ)| ^ 2 * ‖w‖) ^ 2 :=
          mul_le_mul_of_nonneg_left hl2 (by positivity)
      _ = (C ^ 2 * (R ^ 3) ^ 2 * ((1 + (n : ℝ) ^ 2) / (n : ℝ) ^ 4)) * ‖w‖ ^ 2 := by
          rw [hn4]; field_simp
  exact le_of_sq_le_sq hsq (by positivity)

/-- `Ψ − I` is `1/4`-Lipschitz on the closed `H¹` ball once `(C R³)² ∑_{n∈S} ⟨n⟩²/n⁴ ≤ 1/16`; hence `Ψ` is injective
there, with `‖Ψx − Ψy‖ ≥ (3/4)‖x − y‖`. -/
theorem schurMap_lipschitz_injective :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → ∀ S : Finset ℤ, (∀ n ∈ S, C * R ^ 3 ≤ |(n : ℝ)|) →
      (C * R ^ 3) ^ 2 * ∑ n ∈ S, (1 + (n : ℝ) ^ 2) / (n : ℝ) ^ 4 ≤ 1 / 16 →
      (∀ x ∈ Metric.closedBall (0 : SchurH1) R, ∀ y ∈ Metric.closedBall (0 : SchurH1) R,
        ‖(schurMap S x - x) - (schurMap S y - y)‖ ≤ (1 / 4) * ‖x - y‖ ∧
        (3 / 4) * ‖x - y‖ ≤ ‖schurMap S x - schurMap S y‖) ∧
      Set.InjOn (schurMap S) (Metric.closedBall (0 : SchurH1) R) := by
  obtain ⟨C, hC, hD⟩ := schurMap_fderiv
  refine ⟨C, hC, fun R hR S hS hT => ?_⟩
  have hK : C * R ^ 3 * Real.sqrt (∑ n ∈ S, (1 + (n : ℝ) ^ 2) / (n : ℝ) ^ 4) ≤ 1 / 4 := by
    have h0 : 0 ≤ ∑ n ∈ S, (1 + (n : ℝ) ^ 2) / (n : ℝ) ^ 4 := Finset.sum_nonneg fun n _ => by positivity
    have : C * R ^ 3 * Real.sqrt (∑ n ∈ S, (1 + (n : ℝ) ^ 2) / (n : ℝ) ^ 4) =
        Real.sqrt ((C * R ^ 3) ^ 2 * ∑ n ∈ S, (1 + (n : ℝ) ^ 2) / (n : ℝ) ^ 4) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    rw [this]
    calc _ ≤ Real.sqrt (1 / 16) := Real.sqrt_le_sqrt hT
      _ = 1 / 4 := by
        rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hLip : ∀ x ∈ Metric.closedBall (0 : SchurH1) R, ∀ y ∈ Metric.closedBall (0 : SchurH1) R,
      ‖(schurMap S x - x) - (schurMap S y - y)‖ ≤ (1 / 4) * ‖x - y‖ := by
    intro x hx y hy
    exact (convex_closedBall (0 : SchurH1) R).norm_image_sub_le_of_norm_fderiv_le
      (f := fun u => schurMap S u - u) (C := 1 / 4)
      (fun u hu => (hD R hR S hS u (by simpa using hu)).1)
      (fun u hu => ((hD R hR S hS u (by simpa using hu)).2).trans hK) hy hx |>.trans_eq (by ring_nf)
  have hlow : ∀ x ∈ Metric.closedBall (0 : SchurH1) R, ∀ y ∈ Metric.closedBall (0 : SchurH1) R,
      (3 / 4) * ‖x - y‖ ≤ ‖schurMap S x - schurMap S y‖ := by
    intro x hx y hy
    have h := hLip x hx y hy
    have e : x - y = (schurMap S x - schurMap S y) - ((schurMap S x - x) - (schurMap S y - y)) := by abel
    have : ‖x - y‖ ≤ ‖schurMap S x - schurMap S y‖ + ‖(schurMap S x - x) - (schurMap S y - y)‖ := by
      calc ‖x - y‖ = ‖(schurMap S x - schurMap S y) - ((schurMap S x - x) - (schurMap S y - y))‖ := by rw [← e]
        _ ≤ _ := norm_sub_le _ _
    linarith
  refine ⟨fun x hx y hy => ⟨hLip x hx y hy, hlow x hx y hy⟩, fun x hx y hy hxy => ?_⟩
  have := hlow x hx y hy
  rw [hxy, sub_self, norm_zero] at this
  have : ‖x - y‖ = 0 := by linarith [norm_nonneg (x - y)]
  exact sub_eq_zero.mp (norm_eq_zero.mp this)

end NlsGge.Signed.Periodic
