import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_002SectorCore

/-! LLFP-A-002, sector theorems.  For one total-momentum sector `M` (so `K = 2πM/L`):

* `sector_converse`: an `H²(0,L)` relative profile with matching endpoint values, the
  contact condition `2β'(0+) − iKβ(0) = εβ(0)` and bosonic symmetry has sector coefficients
  satisfying the delta-interaction mode equation `w_n c_n + (2ε/L) Σ_m c_m = (free Laplacian)_n`;
* `sector_forward`: conversely a square summable solution of the mode equation is the coefficient
  family of an `H²(0,L)` profile satisfying the contact condition, with the free Laplacian
  acting off contact.  The proof builds the profile by two explicit primitives of the
  Riesz–Fischer function `h`; no elliptic regularity is used. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set intervalIntegral
open scoped Real

namespace LiebLiniger.FixedPeriod.A002

variable {L : ℝ}

/-- The Fourier multiplier of `-(∂₁²+∂₂²)` at the mode `(M-n, n)`: `(K-k_n)² + k_n²`. -/
def wt (L : ℝ) (M n : ℤ) : ℝ := (freq L M - freq L n) ^ 2 + (freq L n) ^ 2

/-- Fourier coefficients of the second-derivative representative implied by the mode equation. -/
def hhat (L : ℝ) (M : ℤ) (c fh : ℤ → ℂ) (n : ℤ) : ℂ :=
  (-(fh n) + (((freq L M) ^ 2 - 2 * freq L M * freq L n : ℝ) : ℂ) * c n) / 2

theorem norm_sq_add_le' (x y : ℂ) : ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have := norm_add_le x y
  nlinarith [sq_nonneg (‖x‖ - ‖y‖), norm_nonneg x, norm_nonneg y, norm_nonneg (x + y)]

theorem norm_sq_I_mul (a : ℝ) (z : ℂ) : ‖Complex.I * (a : ℂ) * z‖ ^ 2 = a ^ 2 * ‖z‖ ^ 2 := by
  rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
  rw [mul_pow, mul_pow, sq_abs]; ring

theorem norm_sq_real_mul (a : ℝ) (z : ℂ) : ‖(a : ℂ) * z‖ ^ 2 = a ^ 2 * ‖z‖ ^ 2 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

theorem sector_converse (hL : 0 < L) (ε : ℝ) {M : ℤ} {β s h : ℝ → ℂ} (H : IsH2Rep L β s h)
    (hb : β L = β 0) (hsym : ∀ n, sc L β (M - n) = sc L β n)
    (hcontact : 2 * s 0 - Complex.I * (freq L M : ℂ) * β 0 = (ε : ℂ) * β 0) :
    Summable (fun n => ‖sc L β n‖) ∧ β 0 = ∑' n, sc L β n ∧
      ∀ n, sc L (lap L M β s h) n =
        (wt L M n : ℂ) * sc L β n + (2 * ε / L : ℂ) * ∑' m, sc L β m := by
  have hL0 : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hPs := sc_hasSum_sq hL (memLp_two_of_continuousOn hL (H.s_cont hL))
  have hsum1 : Summable fun n => (freq L n) ^ 2 * ‖sc L β n‖ ^ 2 := by
    refine hPs.summable.congr fun n => ?_
    rw [sc_s hL H hb, norm_sq_I_mul]
  have habs : Summable fun n => ‖sc L β n‖ := summable_norm_of_freq hL hsum1
  have hβ0 : β 0 = ∑' n, sc L β n := by
    have := sc_pointwise hL (H.β_cont hL) hb.symm habs (x := 0) ⟨le_rfl, hL.le⟩
    simp only [emode_at_zero, mul_one] at this
    exact this.tsum_eq.symm
  have hsym' := sym_endpoint hL H hb hsym
  have hJ : s L - s 0 = -(ε : ℂ) * β 0 := by linear_combination hsym' - hcontact
  refine ⟨habs, hβ0, fun n => ?_⟩
  rw [sc_lap hL H hb, hJ, ← hβ0]
  unfold wt
  push_cast
  field_simp
  ring

theorem sector_forward (hL : 0 < L) (ε : ℝ) (M : ℤ) {c fh : ℤ → ℂ}
    (hsym : ∀ n, c (M - n) = c n)
    (hc1 : Summable fun n => (freq L n) ^ 2 * ‖c n‖ ^ 2)
    (hc0 : Summable fun n => ‖c n‖ ^ 2)
    (hf : Summable fun n => ‖fh n‖ ^ 2)
    (heq : ∀ n, (wt L M n : ℂ) * c n + (2 * ε / L : ℂ) * ∑' m, c m = fh n) :
    ∃ β s h : ℝ → ℂ, IsH2Rep L β s h ∧ β L = β 0 ∧ (∀ n, sc L β n = c n) ∧
      2 * s 0 - Complex.I * (freq L M : ℂ) * β 0 = (ε : ℂ) * β 0 ∧
      (∀ n, sc L (lap L M β s h) n = fh n) ∧
      HasSum (fun n => ‖c n‖ ^ 2) (L⁻¹ * ∫ x in (0 : ℝ)..L, ‖β x‖ ^ 2) ∧
      HasSum (fun n => (freq L n) ^ 2 * ‖c n‖ ^ 2) (L⁻¹ * ∫ x in (0 : ℝ)..L, ‖s x‖ ^ 2) ∧
      HasSum (fun n => ‖hhat L M c fh n‖ ^ 2) (L⁻¹ * ∫ x in (0 : ℝ)..L, ‖h x‖ ^ 2) := by
  have hL0 : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have habs : Summable fun n => ‖c n‖ := summable_norm_of_freq hL hc1
  set S : ℂ := ∑' m, c m with hS
  have hh_eq : ∀ n, hhat L M c fh n = -((freq L n : ℂ) ^ 2) * c n - ((ε : ℂ) / L) * S := by
    intro n
    unfold hhat
    rw [← heq n]
    unfold wt
    push_cast
    field_simp
    ring
  have hh2 : Summable fun n => ‖hhat L M c fh n‖ ^ 2 := by
    have hb : Summable fun n => (1 / 2 : ℝ) * ‖fh n‖ ^ 2 + (freq L M) ^ 4 * ‖c n‖ ^ 2 +
        4 * (freq L M) ^ 2 * ((freq L n) ^ 2 * ‖c n‖ ^ 2) :=
      ((hf.mul_left _).add (hc0.mul_left _)).add (hc1.mul_left _)
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hb
    have e : ‖hhat L M c fh n‖ ^ 2 =
        ‖-(fh n) + (((freq L M) ^ 2 - 2 * freq L M * freq L n : ℝ) : ℂ) * c n‖ ^ 2 / 4 := by
      unfold hhat; rw [norm_div, div_pow]; norm_num
    rw [e]
    have h1 := norm_sq_add_le' (-(fh n))
      ((((freq L M) ^ 2 - 2 * freq L M * freq L n : ℝ) : ℂ) * c n)
    rw [norm_neg, norm_sq_real_mul] at h1
    have h3 : ((freq L M) ^ 2 - 2 * freq L M * freq L n) ^ 2 ≤
        2 * (freq L M) ^ 4 + 8 * (freq L M) ^ 2 * (freq L n) ^ 2 := by
      nlinarith [sq_nonneg ((freq L M) ^ 2 + 2 * freq L M * freq L n)]
    have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖c n‖)
    nlinarith [h1, h4, sq_nonneg ‖fh n‖]
  obtain ⟨h, hhmem, hhsc⟩ := exists_sc_eq hL hh2
  have hhint : IntervalIntegrable h volume 0 L := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le]
    exact hhmem.integrable (by norm_num)
  have hhI : IntegrableOn h (uIcc 0 L) := by
    rw [uIcc_of_le hL.le]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).mp hhint
  -- first primitive
  set P : ℝ → ℂ := fun x => ∫ t in (0 : ℝ)..x, h t with hP
  have hPc : ContinuousOn P (Icc 0 L) := by
    have := continuousOn_primitive_interval hhI
    rwa [uIcc_of_le hL.le] at this
  have hPi : IntervalIntegrable P volume 0 L := hPc.intervalIntegrable_of_Icc hL.le
  set s0 : ℂ := -(1 / (L : ℂ)) * ∫ x in (0 : ℝ)..L, P x with hs0
  set s : ℝ → ℂ := fun x => s0 + P x with hs
  have hs_prim : ∀ x ∈ Icc (0 : ℝ) L, s x = s 0 + ∫ t in (0 : ℝ)..x, h t := by
    intro x _
    simp [hs, hP]
  have hs_c : ContinuousOn s (Icc 0 L) := continuousOn_const.add hPc
  have hs_i : IntervalIntegrable s volume 0 L := hs_c.intervalIntegrable_of_Icc hL.le
  -- second primitive
  set Q : ℝ → ℂ := fun x => ∫ t in (0 : ℝ)..x, s t with hQ
  have hsI : IntegrableOn s (uIcc 0 L) := by
    rw [uIcc_of_le hL.le]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).mp hs_i
  have hQc : ContinuousOn Q (Icc 0 L) := by
    have := continuousOn_primitive_interval hsI
    rwa [uIcc_of_le hL.le] at this
  have hQi : IntervalIntegrable Q volume 0 L := hQc.intervalIntegrable_of_Icc hL.le
  set β0 : ℂ := c 0 - (1 / (L : ℂ)) * ∫ x in (0 : ℝ)..L, Q x with hβ0
  set β : ℝ → ℂ := fun x => β0 + Q x with hβ
  have hβ_prim : ∀ x ∈ Icc (0 : ℝ) L, β x = β 0 + ∫ t in (0 : ℝ)..x, s t := by
    intro x _
    simp [hβ, hQ]
  have H : IsH2Rep L β s h := ⟨hβ_prim, hs_prim, hhmem⟩
  -- ∫ s = 0
  have hQL : Q L = 0 := by
    show ∫ t in (0 : ℝ)..L, s t = 0
    have : ∫ t in (0 : ℝ)..L, s t = ∫ t in (0 : ℝ)..L, (s0 + P t) := rfl
    rw [this, intervalIntegral.integral_add intervalIntegrable_const hPi]
    simp only [intervalIntegral.integral_const, sub_zero, Complex.real_smul, smul_eq_mul]
    rw [hs0]
    field_simp
    ring
  have hb : β L = β 0 := by
    simp [hβ, hQ] at hQL ⊢
    simpa using hQL
  have hsc0 : sc L β 0 = c 0 := by
    unfold sc
    have e1 : ∀ r, emode L (-(0 : ℤ)) r * β r = β r := by
      intro r; simp [emode_zero_index]
    simp only [e1]
    have e2 : ∫ r in (0 : ℝ)..L, β r = L * β0 + ∫ r in (0 : ℝ)..L, Q r := by
      have : ∫ r in (0 : ℝ)..L, β r = ∫ r in (0 : ℝ)..L, (β0 + Q r) := rfl
      rw [this, intervalIntegral.integral_add intervalIntegrable_const hQi]
      simp only [intervalIntegral.integral_const, sub_zero, Complex.real_smul]
    rw [e2, hβ0]
    field_simp
    ring
  have hsch := sc_h hL H hb
  have hJ0 : (s L - s 0) / L = -((ε : ℂ) / L) * S := by
    have := hsch 0
    rw [hhsc 0, hh_eq 0] at this
    simp only [freq_zero, Complex.ofReal_zero] at this
    linear_combination -this
  have hscβ : ∀ n, sc L β n = c n := by
    intro n
    by_cases hn : n = 0
    · subst hn; exact hsc0
    · have h1 := hsch n
      rw [hhsc n, hh_eq n, hJ0] at h1
      have hk : (freq L n : ℂ) ^ 2 ≠ 0 := by
        have : freq L n ≠ 0 := by
          unfold freq
          have : (n : ℝ) ≠ 0 := by exact_mod_cast hn
          positivity
        exact pow_ne_zero 2 (by exact_mod_cast this)
      have h2 : (freq L n : ℂ) ^ 2 * (sc L β n - c n) = 0 := by linear_combination h1
      rcases mul_eq_zero.mp h2 with h | h
      · exact absurd h hk
      · exact sub_eq_zero.mp h
  have hβS : β 0 = S := by
    have habs' : Summable fun n => ‖sc L β n‖ := by
      have : (fun n => ‖sc L β n‖) = fun n => ‖c n‖ := funext fun n => by rw [hscβ]
      rw [this]; exact habs
    have := sc_pointwise hL (H.β_cont hL) hb.symm habs' (x := 0) ⟨le_rfl, hL.le⟩
    simp only [emode_at_zero, mul_one, hscβ] at this
    rw [hS]
    exact this.tsum_eq.symm
  have hJ : s L - s 0 = -(ε : ℂ) * β 0 := by
    calc s L - s 0 = ((s L - s 0) / L) * L := by field_simp
      _ = (-((ε : ℂ) / L) * S) * L := by rw [hJ0]
      _ = -(ε : ℂ) * β 0 := by rw [hβS]; field_simp
  have hsymβ : ∀ n, sc L β (M - n) = sc L β n := by
    intro n; rw [hscβ, hscβ]; exact hsym n
  have hsE := sym_endpoint hL H hb hsymβ
  refine ⟨β, s, h, H, hb, hscβ, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination hsE - hJ
  · intro n
    rw [sc_lap hL H hb, hJ, hscβ n, hβS, ← heq n]
    unfold wt
    push_cast
    field_simp
    ring
  · have := sc_hasSum_sq hL (memLp_two_of_continuousOn hL (H.β_cont hL))
    simpa only [hscβ] using this
  · have := sc_hasSum_sq hL (memLp_two_of_continuousOn hL (H.s_cont hL))
    simpa only [sc_s hL H hb, hscβ, norm_sq_I_mul] using this
  · have := sc_hasSum_sq hL hhmem
    simpa only [hhsc] using this

end LiebLiniger.FixedPeriod.A002
