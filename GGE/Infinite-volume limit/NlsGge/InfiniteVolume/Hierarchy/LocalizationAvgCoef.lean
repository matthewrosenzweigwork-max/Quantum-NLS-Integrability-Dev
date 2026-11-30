import NlsGge.InfiniteVolume.Hierarchy.LocalizationAverage

/-! CP7 HI-14 (static): `∫₀¹ F(x,θ) dθ` is `C^n` in `x` with `∂_x^b ∫ = ∫ ∂_x^b` when `F` is jointly `C^n` (induction using
`hasFDerivAt_param_integral` with parameter `x`).  Consequence: the `θ`-averaged coefficients
`C̄_ν(x) = ∫₀¹ C_ν^θ(x) dθ` of `L_{q,r}` are smooth with `‖∂^b C̄_ν‖ ≤ sup_θ ‖∂^b C_ν^θ‖`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace NlsGge.InfiniteVolume.Hierarchy

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

/-- `∂_x F(x,θ)` -/
def partX (F : ℝ → ℝ → G) (x θ : ℝ) : G := fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2) (x, θ) (1, 0)

theorem hasDerivAt_int_param (F : ℝ → ℝ → G) (hF : ContDiff ℝ 1 (fun p : ℝ × ℝ => F p.1 p.2)) (x : ℝ) :
    HasDerivAt (fun y => ∫ θ in (0 : ℝ)..1, F y θ) (∫ θ in (0 : ℝ)..1, partX F x θ) x := by
  have h := (hasFDerivAt_param_integral F hF 0 1 x).hasDerivAt
  have e : (∫ θ in (0 : ℝ)..1, paramDeriv F x θ) 1 = ∫ θ in (0 : ℝ)..1, partX F x θ := by
    rw [ContinuousLinearMap.intervalIntegral_apply ((continuous_paramDeriv F hF x).intervalIntegrable 0 1)]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp [paramDeriv, partX]
  rw [e] at h
  exact h

theorem contDiff_partX (F : ℝ → ℝ → G) (n : ℕ) (hF : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (fun p : ℝ × ℝ => F p.1 p.2)) :
    ContDiff ℝ (n : WithTop ℕ∞) (fun p : ℝ × ℝ => partX F p.1 p.2) := by
  have h1 : ContDiff ℝ (n : WithTop ℕ∞) (fun p : ℝ × ℝ => fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2) p) :=
    hF.fderiv_right (by simp)
  exact (ContinuousLinearMap.apply ℝ G ((1, 0) : ℝ × ℝ)).contDiff.comp h1

theorem contDiff_int_param : ∀ (n : ℕ) (F : ℝ → ℝ → G), ContDiff ℝ (n : WithTop ℕ∞) (fun p : ℝ × ℝ => F p.1 p.2) →
    ContDiff ℝ (n : WithTop ℕ∞) (fun y => ∫ θ in (0 : ℝ)..1, F y θ) := by
  intro n
  induction n with
  | zero =>
    intro F hF
    have : Continuous (fun p : ℝ × ℝ => F p.1 p.2) := by simpa using hF.continuous
    simpa using intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' this 0 1
  | succ n ih =>
    intro F hF
    have h1 : ContDiff ℝ 1 (fun p : ℝ × ℝ => F p.1 p.2) := hF.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
    have hd : ∀ y, HasDerivAt (fun y => ∫ θ in (0 : ℝ)..1, F y θ) (∫ θ in (0 : ℝ)..1, partX F y θ) y :=
      hasDerivAt_int_param F h1
    have hder := ih (partX F) (contDiff_partX F n hF)
    rw [show (((n + 1 : ℕ)) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by push_cast; rfl, contDiff_succ_iff_deriv]
    refine ⟨fun y => (hd y).differentiableAt, by simp, ?_⟩
    have : deriv (fun y => ∫ θ in (0 : ℝ)..1, F y θ) = fun y => ∫ θ in (0 : ℝ)..1, partX F y θ :=
      funext fun y => (hd y).deriv
    rw [this]; exact hder

#print axioms contDiff_int_param

theorem partX_eq_deriv (F : ℝ → ℝ → G) (hF : ContDiff ℝ 1 (fun p : ℝ × ℝ => F p.1 p.2)) (x θ : ℝ) :
    partX F x θ = deriv (fun y => F y θ) x := by
  have hd : DifferentiableAt ℝ (fun p : ℝ × ℝ => F p.1 p.2) (x, θ) := (hF.differentiable (by simp)) _
  have hline : HasDerivAt (fun y : ℝ => ((y, θ) : ℝ × ℝ)) ((1, 0) : ℝ × ℝ) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x θ)
  have h1 : HasDerivAt ((fun p : ℝ × ℝ => F p.1 p.2) ∘ fun y : ℝ => ((y, θ) : ℝ × ℝ))
      (fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2) (x, θ) (1, 0)) x :=
    hd.hasFDerivAt.comp_hasDerivAt (f := fun y : ℝ => ((y, θ) : ℝ × ℝ)) x hline
  exact h1.deriv.symm

theorem contDiff_partX_infty (F : ℝ → ℝ → G) (hF : ContDiff ℝ ∞ (fun p : ℝ × ℝ => F p.1 p.2)) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => partX F p.1 p.2) := by
  have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2) p) :=
    hF.fderiv_right (by simp)
  exact (ContinuousLinearMap.apply ℝ G ((1, 0) : ℝ × ℝ)).contDiff.comp h1

theorem iteratedDeriv_int_param : ∀ (n : ℕ) (F : ℝ → ℝ → G), ContDiff ℝ ∞ (fun p : ℝ × ℝ => F p.1 p.2) → ∀ y : ℝ,
    iteratedDeriv n (fun z => ∫ θ in (0 : ℝ)..1, F z θ) y = ∫ θ in (0 : ℝ)..1, iteratedDeriv n (fun z => F z θ) y := by
  intro n
  induction n with
  | zero => intro F hF y; simp
  | succ n ih =>
    intro F hF y
    have h1 : ContDiff ℝ 1 (fun p : ℝ × ℝ => F p.1 p.2) := hF.of_le (by simp)
    have hd : deriv (fun z => ∫ θ in (0 : ℝ)..1, F z θ) = fun z => ∫ θ in (0 : ℝ)..1, partX F z θ :=
      funext fun z => (hasDerivAt_int_param F h1 z).deriv
    rw [iteratedDeriv_succ', hd, ih (partX F) (contDiff_partX_infty F hF) y]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [iteratedDeriv_succ']
    congr 1
    funext z
    exact partX_eq_deriv F h1 z θ

theorem contDiff_int_param_infty (F : ℝ → ℝ → G) (hF : ContDiff ℝ ∞ (fun p : ℝ × ℝ => F p.1 p.2)) :
    ContDiff ℝ ∞ (fun y => ∫ θ in (0 : ℝ)..1, F y θ) := by
  rw [contDiff_infty]
  intro n
  exact contDiff_int_param n F (hF.of_le (by exact_mod_cast le_top))

#print axioms iteratedDeriv_int_param

section Cbar
open MvPolynomial ComplexConjugate

theorem contDiff_eval_baseθ_xθ {q r : ℝ → ℂ} (hq : ContDiff ℝ ∞ q) (hr : ContDiff ℝ ∞ r) (P : JetPoly) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => eval (jets (baseθ q r p.2) (cf (baseθ q r p.2)) p.1) P) := by
  have h0 : ContDiff ℝ ∞ (fun _ : ℝ => (0 : ℂ)) := contDiff_const
  have h := contDiff_eval_v2 hr (hq.sub hr) h0 P
  have hm : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (((p.2, (0 : ℝ))), p.1)) :=
    (contDiff_snd.prodMk contDiff_const).prodMk contDiff_fst
  have e : (fun p : ℝ × ℝ => eval (jets (baseθ q r p.2) (cf (baseθ q r p.2)) p.1) P) =
      (fun s : (ℝ × ℝ) × ℝ => eval (jets (v2 r (fun y => q y - r y) (fun _ => 0) s.1)
        (cf (v2 r (fun y => q y - r y) (fun _ => 0) s.1)) s.2) P) ∘ (fun p : ℝ × ℝ => (((p.2, (0 : ℝ))), p.1)) := by
    funext p; simp only [Function.comp, baseθ_eq_v2]
  rw [e]
  exact h.comp hm

theorem contDiff_linCoef_xθ (N : MvPolynomial (ℕ × Bool) ℂ) {q r : ℝ → ℂ} (hq : ContDiff ℝ ∞ q)
    (hr : ContDiff ℝ ∞ r) (ν : ℕ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => linCoef N (baseθ q r p.2) ν p.1) := by
  obtain ⟨Λ, hΛ⟩ := coefCLM_contDiff
  have e : (fun p : ℝ × ℝ => linCoef N (baseθ q r p.2) ν p.1) = fun p =>
      Λ (Complex.I * eval (jets (baseθ q r p.2) (cf (baseθ q r p.2)) p.1) (pderiv (ν, false) N),
        Complex.I * eval (jets (baseθ q r p.2) (cf (baseθ q r p.2)) p.1) (pderiv (ν, true) N)) := by
    funext p; simp only [linCoef, hΛ]
  rw [e]
  exact Λ.contDiff.comp ((contDiff_const.mul (contDiff_eval_baseθ_xθ hq hr _)).prodMk
    (contDiff_const.mul (contDiff_eval_baseθ_xθ hq hr _)))

/-- the `θ`-averaged coefficient `C̄_ν(x) = ∫₀¹ C_ν^θ(x) dθ` -/
def Cbar (N : MvPolynomial (ℕ × Bool) ℂ) (q r : ℝ → ℂ) (ν : ℕ) (x : ℝ) : ℂ →L[ℝ] ℂ :=
  ∫ θ in (0 : ℝ)..1, linCoef N (baseθ q r θ) ν x

theorem Cbar_smooth (N : MvPolynomial (ℕ × Bool) ℂ) {q r : ℝ → ℂ} (hq : ContDiff ℝ ∞ q) (hr : ContDiff ℝ ∞ r)
    (ν : ℕ) : ContDiff ℝ ∞ (Cbar N q r ν) :=
  contDiff_int_param_infty (fun x θ => linCoef N (baseθ q r θ) ν x)
    (by simpa using (contDiff_linCoef_xθ N hq hr ν))

theorem Cbar_iteratedDeriv (N : MvPolynomial (ℕ × Bool) ℂ) {q r : ℝ → ℂ} (hq : ContDiff ℝ ∞ q) (hr : ContDiff ℝ ∞ r)
    (ν b : ℕ) (x : ℝ) :
    iteratedDeriv b (Cbar N q r ν) x = ∫ θ in (0 : ℝ)..1, iteratedDeriv b (fun z => linCoef N (baseθ q r θ) ν z) x :=
  iteratedDeriv_int_param b (fun x θ => linCoef N (baseθ q r θ) ν x) (by simpa using (contDiff_linCoef_xθ N hq hr ν)) x

/-- **uniform bounds pass to the average**: `‖∂^b C̄_ν‖ ≤ K` if `‖∂^b C_ν^θ‖ ≤ K` for `θ ∈ [0,1]` -/
theorem Cbar_deriv_bound (N : MvPolynomial (ℕ × Bool) ℂ) {q r : ℝ → ℂ} (hq : ContDiff ℝ ∞ q) (hr : ContDiff ℝ ∞ r)
    (ν b : ℕ) (K : ℝ) (hK : ∀ θ : ℝ, θ ∈ Set.Icc (0 : ℝ) 1 → ∀ x, ‖iteratedDeriv b (linCoef N (baseθ q r θ) ν) x‖ ≤ K)
    (x : ℝ) : ‖iteratedDeriv b (Cbar N q r ν) x‖ ≤ K := by
  rw [Cbar_iteratedDeriv N hq hr ν b x]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun θ => iteratedDeriv b (fun z => linCoef N (baseθ q r θ) ν z) x) (C := K) (fun θ hθ =>
      hK θ (by simpa [Set.uIoc_of_le zero_le_one] using Set.Ioc_subset_Icc_self hθ) x)
  simpa using this

theorem continuous_linCoef_θ (N : MvPolynomial (ℕ × Bool) ℂ) {q r : ℝ → ℂ} (hq : ContDiff ℝ ∞ q) (hr : ContDiff ℝ ∞ r)
    (ν : ℕ) (x : ℝ) : Continuous (fun θ : ℝ => linCoef N (baseθ q r θ) ν x) := by
  have h := (contDiff_linCoef_xθ N hq hr ν).continuous
  have hm : Continuous (fun θ : ℝ => ((x, θ) : ℝ × ℝ)) := continuous_const.prodMk continuous_id
  have h2 := h.comp hm
  exact h2

end Cbar

#print axioms Cbar_deriv_bound

/-- **`L_{q,r} = hiOperator j C̄`**: the `θ`-averaged linearization is the order-`2j` operator with the averaged coefficients -/
theorem avgLinearization_eq_hiOperator_Cbar (j : ℕ) {q r h : ℝ → ℂ} (hq : ContDiff ℝ ∞ q) (hr : ContDiff ℝ ∞ r)
    (hh : ContDiff ℝ ∞ h) (x : ℝ) :
    avgLinearization j q r h x = hiOperator j (Cbar (Ncanon j) q r) h x := by
  obtain ⟨-, -, -, hbr⟩ := Ncanon_spec j
  set N := Ncanon j with hN
  have h1 : avgLinearization j q r h x =
      ∫ θ in (0 : ℝ)..1, hiOperator j (linCoef N (baseθ q r θ)) h x := by
    unfold avgLinearization
    refine intervalIntegral.integral_congr fun θ _ => ?_
    exact hbr (baseθ q r θ) h (baseθ_smooth hq hr θ) hh x
  rw [h1]
  unfold hiOperator principalOp remainderOp
  have hc : ∀ ν, Continuous (fun θ : ℝ => (linCoef N (baseθ q r θ) ν x) (iteratedDeriv ν h x)) := fun ν =>
    (ContinuousLinearMap.apply ℝ ℂ (iteratedDeriv ν h x)).continuous.comp (continuous_linCoef_θ N hq hr ν x)
  rw [intervalIntegral.integral_add intervalIntegrable_const
    ((continuous_finset_sum _ fun ν _ => hc ν).intervalIntegrable 0 1),
    intervalIntegral.integral_finset_sum (fun ν _ => (hc ν).intervalIntegrable 0 1)]
  simp only [intervalIntegral.integral_const]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun ν _ => ?_
    unfold Cbar
    rw [ContinuousLinearMap.intervalIntegral_apply
      ((continuous_linCoef_θ N hq hr ν x).intervalIntegrable 0 1)]

#print axioms avgLinearization_eq_hiOperator_Cbar

end NlsGge.InfiniteVolume.Hierarchy
