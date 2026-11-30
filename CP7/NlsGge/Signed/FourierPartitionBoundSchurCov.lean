import NlsGge.Signed.FourierPartitionBoundSchurJac

/-! CP7 FP-13 item (2): the tail set of replaced modes `S_{M,N} = {M < |n| ≤ N}`, the explicit conditions
`M ≥ C' R⁶` for the smallness hypotheses, and the change of variables for the coordinate Schur map on the
`H¹`-ball `{‖u‖ < R}`: `∫_{ball} G(ψ) ≤ 2 ∫_{ψ(ball)} G`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory NlsGge.Schur NlsGge.Pilot NlsGge.SpectralFoundations
open scoped ENNReal
namespace NlsGge.Signed.Periodic

/-- Replaced modes `{M < |n| ≤ N}`. -/
def tailSet (M N : ℕ) : Finset ℤ :=
  (Finset.Ioc M N).image (fun k : ℕ => (k : ℤ)) ∪ (Finset.Ioc M N).image (fun k : ℕ => -(k : ℤ))

theorem tailSet_subset (M N : ℕ) : tailSet M N ⊆ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
  intro n hn
  simp only [tailSet, Finset.mem_union, Finset.mem_image, Finset.mem_Ioc] at hn
  simp only [Finset.mem_Icc]
  rcases hn with ⟨k, ⟨hk1, hk2⟩, rfl⟩ | ⟨k, ⟨hk1, hk2⟩, rfl⟩ <;> omega

theorem tailSet_abs_gt (M N : ℕ) (n : ℤ) (hn : n ∈ tailSet M N) : (M : ℝ) < |(n : ℝ)| := by
  simp only [tailSet, Finset.mem_union, Finset.mem_image, Finset.mem_Ioc] at hn
  rcases hn with ⟨k, ⟨hk1, hk2⟩, rfl⟩ | ⟨k, ⟨hk1, hk2⟩, rfl⟩
  · simp only [Int.cast_natCast, Nat.abs_cast]
    exact_mod_cast hk1
  · simp only [Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast]
    exact_mod_cast hk1

theorem sum_tail_telescope (M : ℕ) (hM : 1 ≤ M) (N : ℕ) :
    ∑ k ∈ Finset.Ioc M N, 1 / (k : ℝ) ^ 2 ≤ 1 / (M : ℝ) := by
  by_cases hN : M ≤ N
  · have : ∀ N, M ≤ N → ∑ k ∈ Finset.Ioc M N, 1 / (k : ℝ) ^ 2 ≤ 1 / (M : ℝ) - 1 / (N : ℝ) := by
      intro N hN
      induction N, hN using Nat.le_induction with
      | base => simp
      | succ N hN ih =>
        rw [Finset.sum_Ioc_succ_top hN]
        have hN0 : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le hM hN)
        have : 1 / ((N + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (N : ℝ) - 1 / ((N + 1 : ℕ) : ℝ) := by
          push_cast
          rw [div_sub_div _ _ hN0.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        linarith
    have h := this N hN
    have hN0 : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    linarith
  · rw [Finset.Ioc_eq_empty (by omega)]
    simp only [Finset.sum_empty]
    positivity

theorem tail_sum_inv_sq (M N : ℕ) (hM : 1 ≤ M) :
    ∑ n ∈ tailSet M N, 1 / (n : ℝ) ^ 2 ≤ 2 / (M : ℝ) := by
  have hdisj : Disjoint ((Finset.Ioc M N).image (fun k : ℕ => (k : ℤ)))
      ((Finset.Ioc M N).image (fun k : ℕ => -(k : ℤ))) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [Finset.mem_image, Finset.mem_Ioc] at h1 h2
    obtain ⟨k, ⟨hk1, -⟩, rfl⟩ := h1
    obtain ⟨l, ⟨hl1, -⟩, hl⟩ := h2
    omega
  unfold tailSet
  rw [Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h => by exact_mod_cast h),
    Finset.sum_image (fun a _ b _ h => by omega)]
  have : ∀ k : ℕ, 1 / (((-(k : ℤ) : ℤ) : ℝ)) ^ 2 = 1 / (k : ℝ) ^ 2 := fun k => by simp
  simp only [this, Int.cast_natCast]
  have h := sum_tail_telescope M hM N
  have : (2 : ℝ) / M = 1 / M + 1 / M := by ring
  linarith

theorem tail_sum_frob (M N : ℕ) (hM : 1 ≤ M) :
    ∑ n ∈ tailSet M N, (1 + (n : ℝ) ^ 2) / (n : ℝ) ^ 4 ≤ 4 / (M : ℝ) := by
  have hle : ∀ n ∈ tailSet M N, (1 + (n : ℝ) ^ 2) / (n : ℝ) ^ 4 ≤ 2 * (1 / (n : ℝ) ^ 2) := by
    intro n hn
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
      have := tailSet_abs_gt M N n hn
      have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
      linarith
    have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
      rw [← sq_abs]; nlinarith
    have hpos : (0 : ℝ) < (n : ℝ) ^ 2 := by linarith
    rw [show (n : ℝ) ^ 4 = ((n : ℝ) ^ 2) ^ 2 by ring, div_le_iff₀ (by positivity)]
    field_simp
    nlinarith
  calc ∑ n ∈ tailSet M N, (1 + (n : ℝ) ^ 2) / (n : ℝ) ^ 4 ≤ ∑ n ∈ tailSet M N, 2 * (1 / (n : ℝ) ^ 2) :=
        Finset.sum_le_sum hle
    _ = 2 * ∑ n ∈ tailSet M N, 1 / (n : ℝ) ^ 2 := by rw [Finset.mul_sum]
    _ ≤ 2 * (2 / (M : ℝ)) := mul_le_mul_of_nonneg_left (tail_sum_inv_sq M N hM) (by norm_num)
    _ = 4 / (M : ℝ) := by ring

theorem SchurModeDeriv.mono {C C' : ℝ} (h : SchurModeDeriv C) (hCC : C ≤ C') : SchurModeDeriv C' := by
  intro R hR n hn u hu
  have hR0 : (0 : ℝ) ≤ R := by linarith
  have hR3 : 0 ≤ R ^ 3 := by positivity
  have hR4 : 0 ≤ R ^ 4 := by positivity
  have hn' : C * R ^ 3 ≤ |(n : ℝ)| := le_trans (mul_le_mul_of_nonneg_right hCC hR3) hn
  obtain ⟨hd, h1, a, b, ha, hab⟩ := h R hR n hn' u hu
  refine ⟨hd, h1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCC hR3) (by positivity)),
    a, b, ha.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCC hR4) (by positivity)), hab⟩

/-- The explicit `M ≥ C' R⁶` smallness conditions for the tail set. -/
theorem schur_conditions (C : ℝ) (hC : 0 < C) (R : ℝ) (hR : 1 ≤ R) (M N : ℕ) (hM : 1 ≤ M)
    (hMC : (176 * C ^ 2 + 9 * C) * R ^ 6 ≤ (M : ℝ)) :
    (∀ n ∈ tailSet M N, C * R ^ 3 ≤ |(n : ℝ)|) ∧
    2 * ((C * R ^ 3) ^ 2 * ∑ n ∈ tailSet M N, (1 + (n : ℝ) ^ 2) / (n : ℝ) ^ 4) ≤ 1 / 16 ∧
    2 * C * R ^ 4 * ∑ n ∈ tailSet M N, 1 / (n : ℝ) ^ 2 +
      3 * (2 * ((C * R ^ 3) ^ 2 * ∑ n ∈ tailSet M N, (1 + (n : ℝ) ^ 2) / (n : ℝ) ^ 4)) ≤ 1 / 2 := by
  have hR0 : (0 : ℝ) ≤ R := by linarith
  have hR3 : 0 ≤ R ^ 3 := by positivity
  have hR3' : R ^ 3 ≤ R ^ 6 := pow_le_pow_right₀ hR (by norm_num)
  have hR4' : R ^ 4 ≤ R ^ 6 := pow_le_pow_right₀ hR (by norm_num)
  have hR6 : 0 ≤ R ^ 6 := by positivity
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hT1 := tail_sum_inv_sq M N hM
  have hT2 := tail_sum_frob M N hM
  have hT1' : 0 ≤ ∑ n ∈ tailSet M N, 1 / (n : ℝ) ^ 2 := Finset.sum_nonneg fun n _ => by positivity
  have hT2' : 0 ≤ ∑ n ∈ tailSet M N, (1 + (n : ℝ) ^ 2) / (n : ℝ) ^ 4 := Finset.sum_nonneg fun n _ => by positivity
  refine ⟨fun n hn => ?_, ?_, ?_⟩
  · have := tailSet_abs_gt M N n hn
    have h1 : C * R ^ 3 ≤ (176 * C ^ 2 + 9 * C) * R ^ 6 := by
      nlinarith [mul_nonneg hC.le hR3, mul_nonneg (sq_nonneg C) hR6, mul_le_mul_of_nonneg_left hR3' hC.le]
    linarith
  · have h2 : 2 * ((C * R ^ 3) ^ 2 * ∑ n ∈ tailSet M N, (1 + (n : ℝ) ^ 2) / (n : ℝ) ^ 4) ≤
        2 * ((C * R ^ 3) ^ 2 * (4 / (M : ℝ))) := by
      gcongr
    refine h2.trans ?_
    have : 2 * ((C * R ^ 3) ^ 2 * (4 / (M : ℝ))) = 8 * (C ^ 2 * R ^ 6) / M := by
      field_simp; ring
    rw [this, div_le_iff₀ hMpos]
    nlinarith [mul_nonneg (sq_nonneg C) hR6, mul_nonneg hC.le hR6]
  · have h2 : 2 * C * R ^ 4 * ∑ n ∈ tailSet M N, 1 / (n : ℝ) ^ 2 +
        3 * (2 * ((C * R ^ 3) ^ 2 * ∑ n ∈ tailSet M N, (1 + (n : ℝ) ^ 2) / (n : ℝ) ^ 4)) ≤
        2 * C * R ^ 4 * (2 / (M : ℝ)) + 3 * (2 * ((C * R ^ 3) ^ 2 * (4 / (M : ℝ)))) := by
      gcongr
    refine h2.trans ?_
    have : 2 * C * R ^ 4 * (2 / (M : ℝ)) + 3 * (2 * ((C * R ^ 3) ^ 2 * (4 / (M : ℝ)))) =
        (4 * C * R ^ 4 + 24 * C ^ 2 * R ^ 6) / M := by
      field_simp; ring
    rw [this, div_le_iff₀ hMpos]
    nlinarith [mul_nonneg (sq_nonneg C) hR6, mul_nonneg hC.le hR6, mul_le_mul_of_nonneg_left hR4' hC.le]

/-- **Change of variables for the coordinate Schur map on the `H¹` ball.**  For `M ≥ C' R⁶`,
`∫_{‖u‖_{H¹}<R} G(ψ(u)) du ≤ 2 ∫_{ψ(ball)} G`, `ψ = ψ_N` the coordinate map replacing the modes `M < |n| ≤ N` by the
Schur coordinates `q_n` (injective on the ball, Jacobian determinant in `[1/2, 2]`). -/
theorem schur_change_of_variables :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → ∀ M N : ℕ, 1 ≤ M → (176 * C ^ 2 + 9 * C) * R ^ 6 ≤ (M : ℝ) →
      ∀ G : (ModeIdx N → ℝ) → ℝ≥0∞,
        ∫⁻ y in {y : ModeIdx N → ℝ | ‖embE N y‖ < R}, G (psiE N (tailSet M N) y) ≤
          2 * ∫⁻ z in psiE N (tailSet M N) '' {y : ModeIdx N → ℝ | ‖embE N y‖ < R}, G z := by
  obtain ⟨C1, hC1, hInj⟩ := schurMap_lipschitz_injective
  obtain ⟨C2, hC2, hD2⟩ := schur_mode_deriv
  set C : ℝ := max C1 C2 with hCdef
  have hC : 0 < C := lt_max_of_lt_left hC1
  have hD : SchurModeDeriv C := hD2.mono (le_max_right _ _)
  refine ⟨C, hC, fun R hR M N hM hMC G => ?_⟩
  obtain ⟨hS', hsm, htr⟩ := schur_conditions C hC R hR M N hM hMC
  set S := tailSet M N with hSdef
  have hS : S ⊆ Finset.Icc (-(N : ℤ)) (N : ℤ) := tailSet_subset M N
  set s : Set (ModeIdx N → ℝ) := {y | ‖embE N y‖ < R} with hs
  have hmeas : MeasurableSet s :=
    measurableSet_lt (continuous_norm.comp (embE N).continuous).measurable measurable_const
  set f' : (ModeIdx N → ℝ) → (ModeIdx N → ℝ) →L[ℝ] (ModeIdx N → ℝ) := fun y =>
    LinearMap.toContinuousLinearMap (Matrix.toLin' (1 + schurJacM N S (embE N y))) with hf'
  have hHas : ∀ y ∈ s, HasFDerivWithinAt (psiE N S) (f' y) s y := fun y hy =>
    (psiE_hasFDerivAt C hD R hR N S hS' y (le_of_lt hy)).hasFDerivWithinAt
  have hT2' : 0 ≤ ∑ n ∈ S, (1 + (n : ℝ) ^ 2) / (n : ℝ) ^ 4 := Finset.sum_nonneg fun n _ => by positivity
  have hR0 : (0 : ℝ) ≤ R := by linarith
  have hC1C : C1 ≤ C := le_max_left _ _
  -- injectivity
  have hinj : Set.InjOn (psiE N S) s := by
    have hsm' : (C1 * R ^ 3) ^ 2 * ∑ n ∈ S, (1 + (n : ℝ) ^ 2) / (n : ℝ) ^ 4 ≤ 1 / 16 := by
      have h1 : (C1 * R ^ 3) ^ 2 ≤ (C * R ^ 3) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hC1C (by positivity)) 2
      have h2 : (C1 * R ^ 3) ^ 2 * ∑ n ∈ S, (1 + (n : ℝ) ^ 2) / (n : ℝ) ^ 4 ≤
          (C * R ^ 3) ^ 2 * ∑ n ∈ S, (1 + (n : ℝ) ^ 2) / (n : ℝ) ^ 4 := mul_le_mul_of_nonneg_right h1 hT2'
      nlinarith [mul_nonneg (sq_nonneg (C * R ^ 3)) hT2']
    have hinj' := (hInj R hR S (fun n hn => (mul_le_mul_of_nonneg_right hC1C (by positivity)).trans (hS' n hn))
      hsm').2
    intro y hy y' hy' hyy
    have h1 : schurMap S (embE N y) = schurMap S (embE N y') := by
      rw [schurMap_embE N S hS, schurMap_embE N S hS, hyy]
    have h2 : embE N y = embE N y' := hinj' (by simpa [hs] using (le_of_lt hy)) (by simpa [hs] using (le_of_lt hy')) h1
    exact embE_injective N h2
  -- determinant lower bound
  have hdet : ∀ y ∈ s, (1 : ℝ) / 2 ≤ |(f' y).det| := by
    intro y hy
    have hb := schurFrob_det_bounds C hC hD N S hS R hR hS' (embE N y) (le_of_lt hy) hsm htr
    have heq : (f' y).det = (1 + schurJacM N S (embE N y)).det := by
      have h0 : (f' y).det = LinearMap.det (Matrix.toLin' (1 + schurJacM N S (embE N y))) := rfl
      rw [h0, LinearMap.det_toLin']
    rw [heq, ← det_one_add_frob_eq, abs_of_pos (by linarith [hb.1])]
    exact hb.1
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hmeas hHas hinj G]
  calc ∫⁻ y in s, G (psiE N S y) ≤ ∫⁻ y in s, 2 * (ENNReal.ofReal |(f' y).det| * G (psiE N S y)) := by
        refine setLIntegral_mono' hmeas fun y hy => ?_
        have h : (1 : ℝ≥0∞) ≤ 2 * ENNReal.ofReal |(f' y).det| := by
          have : ENNReal.ofReal (1 / 2) ≤ ENNReal.ofReal |(f' y).det| := ENNReal.ofReal_le_ofReal (hdet y hy)
          calc (1 : ℝ≥0∞) = 2 * ENNReal.ofReal (1 / 2) := by
                rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
            _ ≤ 2 * ENNReal.ofReal |(f' y).det| := by gcongr
        calc G (psiE N S y) = 1 * G (psiE N S y) := (one_mul _).symm
          _ ≤ (2 * ENNReal.ofReal |(f' y).det|) * G (psiE N S y) := by gcongr
          _ = 2 * (ENNReal.ofReal |(f' y).det| * G (psiE N S y)) := by rw [mul_assoc]
    _ = 2 * ∫⁻ y in s, ENNReal.ofReal |(f' y).det| * G (psiE N S y) := by
        rw [lintegral_const_mul' _ _ (by simp)]

theorem schurH1_coeff_sq_le (x : SchurH1) (k : ℤ) : (1 + (k : ℝ) ^ 2) * ‖(x : ℤ → ℂ) k‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [weightedHilbert_norm_sq]
  have hs := (weightedHilbert_hasSum (sobolevModeWeight (1 : ℝ)) x).summable
  have h := hs.le_tsum k (fun n _ => mul_nonneg ((sobolevModeWeightPositive 1).out n).le (sq_nonneg _))
  rwa [sobolevModeWeight_one] at h

/-- Low disks × high planes: the image of the ball keeps the low-mode coordinates `|z_n| < R`. -/
def lowBox (N M : ℕ) (R : ℝ) : Set (ModeIdx N → ℝ) :=
  {z | ∀ n : ↥(Finset.Icc (-(N : ℤ)) (N : ℤ)), |(n.1 : ℝ)| ≤ M → z (n, false) ^ 2 + z (n, true) ^ 2 < R ^ 2}

theorem psiE_image_subset_lowBox (M N : ℕ) (R : ℝ) :
    psiE N (tailSet M N) '' {y : ModeIdx N → ℝ | ‖embE N y‖ < R} ⊆ lowBox N M R := by
  rintro z ⟨y, hy, rfl⟩ n hn
  have hnS : n.1 ∉ tailSet M N := fun h => by
    have := tailSet_abs_gt M N n.1 h
    linarith
  have hco : ∀ a : Bool, psiE N (tailSet M N) y (n, a) = y (n, a) := by
    intro a
    unfold psiE
    rw [coordsE_apply]
    simp only
    rw [schurMap_apply, if_neg hnS, embE_coeff, dif_pos n.2]
    cases a <;> simp [schurComp]
  rw [hco, hco]
  have hk := schurH1_coeff_sq_le (embE N y) n.1
  rw [embE_coeff, dif_pos n.2] at hk
  have hn2 : ‖(y (n, false) : ℂ) + Complex.I * (y (n, true) : ℂ)‖ ^ 2 = y (n, false) ^ 2 + y (n, true) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  rw [hn2] at hk
  have h1 : (1 : ℝ) ≤ 1 + (n.1 : ℝ) ^ 2 := by nlinarith [sq_nonneg (n.1 : ℝ)]
  have hnn : 0 ≤ y (n, false) ^ 2 + y (n, true) ^ 2 := by positivity
  have hlt : ‖embE N y‖ ^ 2 < R ^ 2 := pow_lt_pow_left₀ hy (norm_nonneg _) (by norm_num)
  nlinarith

/-- The reduction of the ball integral to the low-disk × high-plane region. -/
theorem schur_ball_to_lowBox :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → ∀ M N : ℕ, 1 ≤ M → (176 * C ^ 2 + 9 * C) * R ^ 6 ≤ (M : ℝ) →
      ∀ G : (ModeIdx N → ℝ) → ℝ≥0∞,
        ∫⁻ y in {y : ModeIdx N → ℝ | ‖embE N y‖ < R}, G (psiE N (tailSet M N) y) ≤
          2 * ∫⁻ z in lowBox N M R, G z := by
  obtain ⟨C, hC, h⟩ := schur_change_of_variables
  refine ⟨C, hC, fun R hR M N hM hMC G => (h R hR M N hM hMC G).trans ?_⟩
  gcongr
  exact psiE_image_subset_lowBox M N R

end NlsGge.Signed.Periodic
