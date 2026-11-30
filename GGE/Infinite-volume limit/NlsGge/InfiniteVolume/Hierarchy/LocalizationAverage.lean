import NlsGge.InfiniteVolume.Hierarchy.LocalizationBridge

/-! CP7 HI-14 (static): the `θ`-averaged linearization `L_{q,r} = ∫₀¹ D𝓗(r+θ(q−r)) dθ` inherits the pairing bound of
`hiOperator_pairing_bound_y` from the uniform-in-`θ` coefficient bound. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set MvPolynomial
open scoped ContDiff ComplexConjugate
namespace NlsGge.InfiniteVolume.Hierarchy
open CP7HI14Probe

/-- Fubini on `ℝ × [0,1]` for a jointly continuous integrand vanishing outside a compact `x`-set. -/
theorem fubini_unit (Φ : ℝ → ℝ → ℝ) (hΦ : Continuous (fun p : ℝ × ℝ => Φ p.1 p.2)) (S : Set ℝ)
    (hS : IsCompact S) (hsupp : ∀ θ x, x ∉ S → Φ θ x = 0) :
    ∫ x, ∫ θ in (0 : ℝ)..1, Φ θ x = ∫ θ in (0 : ℝ)..1, ∫ x, Φ θ x := by
  set ρ : ℝ → ℝ := fun θ => max 0 (min 1 (min (θ + 1) (2 - θ))) with hρ
  have hρc : Continuous ρ := by
    simp only [hρ]; fun_prop
  have hρ1 : ∀ θ ∈ Icc (0 : ℝ) 1, ρ θ = 1 := by
    intro θ hθ
    simp only [hρ]
    rw [min_eq_left (by rw [le_min_iff]; constructor <;> linarith [hθ.1, hθ.2]), max_eq_right (by norm_num)]
  have hρ0 : ∀ θ, θ ∉ Icc (-1 : ℝ) 2 → ρ θ = 0 := by
    intro θ hθ
    simp only [hρ]
    simp only [mem_Icc, not_and_or, not_le] at hθ
    rcases hθ with h | h
    · exact max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans (by linarith)))
    · exact max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans (by linarith)))
  set f2 : ℝ → ℝ → ℝ := fun x θ => ρ θ * Φ θ x with hf2
  have hcont : Continuous (Function.uncurry f2) := by
    have : Function.uncurry f2 = fun p : ℝ × ℝ => ρ p.2 * Φ p.2 p.1 := by
      funext p; rfl
    rw [this]
    exact (hρc.comp continuous_snd).mul (hΦ.comp (continuous_snd.prodMk continuous_fst))
  have hK : IsCompact (S ×ˢ Icc (-1 : ℝ) 2) := hS.prod isCompact_Icc
  have hcs : HasCompactSupport (Function.uncurry f2) := by
    refine HasCompactSupport.intro hK fun p hp => ?_
    simp only [mem_prod, not_and_or] at hp
    simp only [Function.uncurry, hf2]
    rcases hp with h | h
    · rw [hsupp p.2 p.1 h, mul_zero]
    · rw [hρ0 p.2 h, zero_mul]
  have hswap := integral_integral_swap_of_hasCompactSupport (μ := volume)
    (ν := volume.restrict (Ioc (0 : ℝ) 1)) hcont hcs
  have e1 : ∀ x, ∫ θ in (0 : ℝ)..1, Φ θ x = ∫ θ in Ioc (0 : ℝ) 1, f2 x θ := by
    intro x
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun θ hθ => ?_
    simp only [hf2, hρ1 θ (Ioc_subset_Icc_self hθ), one_mul]
  have e2 : ∀ θ ∈ Ioc (0 : ℝ) 1, ∫ x, f2 x θ = ∫ x, Φ θ x := by
    intro θ hθ
    simp only [hf2, hρ1 θ (Ioc_subset_Icc_self hθ), one_mul]
  simp_rw [e1]
  rw [hswap, intervalIntegral.integral_of_le zero_le_one]
  exact setIntegral_congr_fun measurableSet_Ioc e2

#print axioms fubini_unit

/-- the canonical nonlinear part `N_j` of the generator formula, fixed once (`Nj j`, from `principal_part`) -/
abbrev Ncanon (j : ℕ) : MvPolynomial (ℕ × Bool) ℂ := Nj j

theorem Ncanon_spec (j : ℕ) :
    NonlinSupport j (Ncanon j) ∧ PjFormula j (Ncanon j) ∧
      (∀ u : ℝ → ℂ, ContDiff ℝ ∞ u → ∀ ν, ContDiff ℝ ∞ (linCoef (Ncanon j) u ν)) ∧
      ∀ u g : ℝ → ℂ, ContDiff ℝ ∞ u → ContDiff ℝ ∞ g → ∀ x : ℝ,
        linearizedGenerator j u g x = hiOperator j (linCoef (Ncanon j) u) g x := by
  obtain ⟨hN, hP⟩ := Nj_spec j
  exact ⟨hN, hP, linearizedGenerator_eq_hiOperator_of j (Nj j) hN hP⟩

/-- the segment `r + θ (q − r)` -/
def baseθ (q r : ℝ → ℂ) (θ : ℝ) : ℝ → ℂ := fun y => r y + (θ : ℂ) * (q y - r y)

theorem baseθ_eq_v2 (q r : ℝ → ℂ) (θ : ℝ) :
    baseθ q r θ = v2 r (fun y => q y - r y) (fun _ => 0) (θ, 0) := by
  funext y; simp [baseθ, v2]

theorem baseθ_smooth {q r : ℝ → ℂ} (hq : ContDiff ℝ ∞ q) (hr : ContDiff ℝ ∞ r) (θ : ℝ) :
    ContDiff ℝ ∞ (baseθ q r θ) :=
  hr.add (contDiff_const.mul (hq.sub hr))

theorem continuous_eval_baseθ {q r : ℝ → ℂ} (hq : ContDiff ℝ ∞ q) (hr : ContDiff ℝ ∞ r) (P : JetPoly) :
    Continuous (fun p : ℝ × ℝ => eval (jets (baseθ q r p.1) (cf (baseθ q r p.1)) p.2) P) := by
  have h0 : ContDiff ℝ ∞ (fun _ : ℝ => (0 : ℂ)) := contDiff_const
  have h := (contDiff_eval_v2 hr (hq.sub hr) h0 P).continuous
  have hm : Continuous (fun p : ℝ × ℝ => (((p.1, (0 : ℝ))), p.2)) :=
    (continuous_fst.prodMk continuous_const).prodMk continuous_snd
  have h2 := h.comp hm
  refine h2.congr fun p => ?_
  simp only [Function.comp, baseθ_eq_v2]

theorem continuous_hiOperator_baseθ (j : ℕ) (N : MvPolynomial (ℕ × Bool) ℂ) {q r f : ℝ → ℂ}
    (hq : ContDiff ℝ ∞ q) (hr : ContDiff ℝ ∞ r) (hf : ContDiff ℝ ∞ f) :
    Continuous (fun p : ℝ × ℝ => hiOperator j (linCoef N (baseθ q r p.1)) f p.2) := by
  unfold hiOperator principalOp remainderOp linCoef
  simp only [coefCLM_apply]
  refine Continuous.add ?_ (continuous_finset_sum _ fun ν _ => ?_)
  · exact continuous_const.mul ((iteratedDeriv_smooth hf _).continuous.comp continuous_snd)
  · have hfν : Continuous (fun p : ℝ × ℝ => iteratedDeriv ν f p.2) :=
      (iteratedDeriv_smooth hf ν).continuous.comp continuous_snd
    exact ((continuous_const.mul (continuous_eval_baseθ hq hr _)).mul hfν).add
      ((continuous_const.mul (continuous_eval_baseθ hq hr _)).mul (Complex.continuous_conj.comp hfν))

/-- **`|⟨(L_{q,r} + M) f, F⟩| ≤ C K^j √y ‖F‖_{H^j}`** for the `θ`-averaged linearization, from the uniform-in-`θ ∈ [0,1]`
coefficient bound `K` (derivatives through order `j−1`), `K ≥ 1`, `M ≤ 1 + C'K^j`, `c ‖f‖²_{H^j} ≤ y`. -/
theorem avg_pairing_bound_y (j : ℕ) (hj : 1 ≤ j) :
    ∃ Cj : ℝ, 0 < Cj ∧
      ∀ c C' : ℝ, 0 < c → 0 ≤ C' → ∀ K : ℝ, 1 ≤ K → ∀ M : ℝ, 0 ≤ M → M ≤ 1 + C' * K ^ j →
      ∀ q r : ℝ → ℂ, ContDiff ℝ ∞ q → ContDiff ℝ ∞ r →
      (∀ θ : ℝ, θ ∈ Icc (0 : ℝ) 1 → ∀ ν, ν + 2 ≤ 2 * j → ∀ b, b ≤ j - 1 → ∀ x,
        ‖iteratedDeriv b (linCoef (Ncanon j) (baseθ q r θ) ν) x‖ ≤ K) →
      ∀ F f : ℝ → ℂ, ContDiff ℝ ∞ F → HasCompactSupport F → ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ y : ℝ, c * lineSobolevNormSq j f ≤ y →
        |∫ x, (starRingEnd ℂ (F x) * (avgLinearization j q r f x + (M : ℂ) * f x)).re| ≤
          (Cj + 2 + C') / Real.sqrt c * K ^ j * Real.sqrt y * Real.sqrt (lineSobolevNormSq j F) := by
  obtain ⟨Cj, hCj, hB⟩ := hiOperator_pairing_bound_y j hj
  obtain ⟨hN, -, hsm, hbr⟩ := Ncanon_spec j
  set N := Ncanon j with hNdef
  refine ⟨Cj, hCj, fun c C' hc hC' K hK M hM hMb q r hq hr hKb F f hF hFc hf hfc y hy => ?_⟩
  set Φ : ℝ → ℝ → ℝ := fun θ x =>
    (starRingEnd ℂ (F x) * (hiOperator j (linCoef N (baseθ q r θ)) f x + (M : ℂ) * f x)).re with hΦ
  have hΦc : Continuous (fun p : ℝ × ℝ => Φ p.1 p.2) := by
    refine Complex.continuous_re.comp ((Complex.continuous_conj.comp (hF.continuous.comp continuous_snd)).mul
      ((continuous_hiOperator_baseθ j N hq hr hf).add (continuous_const.mul (hf.continuous.comp continuous_snd))))
  have hsupp : ∀ θ x, x ∉ tsupport F → Φ θ x = 0 := by
    intro θ x hx
    have : F x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp [hΦ, this]
  -- pointwise identity: pairing with the average is the θ-integral of the pairings
  have hid : ∀ x, (starRingEnd ℂ (F x) * (avgLinearization j q r f x + (M : ℂ) * f x)).re =
      ∫ θ in (0 : ℝ)..1, Φ θ x := by
    intro x
    have hAc : Continuous (fun θ : ℝ => hiOperator j (linCoef N (baseθ q r θ)) f x) :=
      (continuous_hiOperator_baseθ j N hq hr hf).comp (continuous_id.prodMk continuous_const)
    have hav : avgLinearization j q r f x = ∫ θ in (0 : ℝ)..1, hiOperator j (linCoef N (baseθ q r θ)) f x := by
      unfold avgLinearization
      refine intervalIntegral.integral_congr fun θ _ => ?_
      exact hbr (baseθ q r θ) f (baseθ_smooth hq hr θ) hf x
    set T : ℂ →L[ℝ] ℝ := Complex.reCLM.comp ((ContinuousLinearMap.mul ℝ ℂ) (starRingEnd ℂ (F x))) with hT
    have hTapply : ∀ z, T z = (starRingEnd ℂ (F x) * z).re := fun z => rfl
    have hint : IntervalIntegrable (fun θ : ℝ => hiOperator j (linCoef N (baseθ q r θ)) f x + (M : ℂ) * f x)
        MeasureTheory.volume 0 1 := (hAc.add continuous_const).intervalIntegrable 0 1
    have h1 := ContinuousLinearMap.intervalIntegral_comp_comm T hint
    simp only [hTapply] at h1
    have h2 : ∫ θ in (0 : ℝ)..1, (hiOperator j (linCoef N (baseθ q r θ)) f x + (M : ℂ) * f x) =
        avgLinearization j q r f x + (M : ℂ) * f x := by
      rw [intervalIntegral.integral_add (hAc.intervalIntegrable 0 1) (intervalIntegrable_const), hav]
      simp
    rw [h2] at h1
    exact h1.symm
  have hunif : ∀ θ ∈ Icc (0 : ℝ) 1, |∫ x, Φ θ x| ≤
      (Cj + 2 + C') / Real.sqrt c * K ^ j * Real.sqrt y * Real.sqrt (lineSobolevNormSq j F) := by
    intro θ hθ
    exact hB c C' hc hC' K hK M hM hMb (linCoef N (baseθ q r θ)) (hsm _ (baseθ_smooth hq hr θ))
      (hKb θ hθ) F f hF hFc hf hfc y hy
  simp_rw [hid]
  rw [fubini_unit Φ hΦc (tsupport F) hFc hsupp]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun θ => ∫ x, Φ θ x) (C := (Cj + 2 + C') / Real.sqrt c * K ^ j * Real.sqrt y *
      Real.sqrt (lineSobolevNormSq j F)) (fun θ hθ => by
        rw [Real.norm_eq_abs]
        exact hunif θ (by simpa [Set.uIoc_of_le zero_le_one] using Ioc_subset_Icc_self hθ))
  simpa using this

#print axioms avg_pairing_bound_y

end NlsGge.InfiniteVolume.Hierarchy
