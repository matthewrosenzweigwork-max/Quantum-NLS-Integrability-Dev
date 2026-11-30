import NlsGge.InfiniteVolume.Hierarchy.LocalizationEvalBound
import NlsGge.InfiniteVolume.Hierarchy.LocalizationBounds

/-! CP7 HI-14 (static): order-`j` versions (`b ≤ j`, jets of order `≤ 3j−2`) of `linCoef_deriv_bound` and `KL_subpoly`,
needed for the `H^j` norm of the commutators (derivatives of the coefficients through order `j`). -/
set_option autoImplicit false
noncomputable section
open MvPolynomial
open scoped ContDiff ComplexConjugate
namespace NlsGge.InfiniteVolume.Hierarchy

/-- **Derivative bound for the linearization coefficients**: order-`j` version: `C_ν^{(b)} = O(R^d)` for `b ≤ j` when all jets of order `≤ 3j−3` of
`u` are bounded by `R ≥ 1` (`ν ≤ 2j−2`, `b ≤ j−1`).  `C, d` depend only on `j` (through `N`). -/
theorem linCoef_deriv_bound_j (j : ℕ) {N : MvPolynomial (ℕ × Bool) ℂ} (hN : NonlinSupport j N) :
    ∃ C : ℝ, ∃ d : ℕ, 0 ≤ C ∧ ∀ (u : ℝ → ℂ), ContDiff ℝ ∞ u → ∀ R : ℝ, 1 ≤ R →
      (∀ x, ∀ v : ℕ × Bool, v.1 ≤ 3 * j - 2 → ‖jets u (cf u) x v‖ ≤ R) →
      ∀ ν, ν + 2 ≤ 2 * j → ∀ b, b ≤ j → ∀ x, ‖iteratedDeriv b (linCoef N u ν) x‖ ≤ C * R ^ d := by
  classical
  have hex : ∀ i : ℕ × ℕ × Bool, ∃ C : ℝ, ∃ d : ℕ, 0 ≤ C ∧
      (i.1 + 2 ≤ 2 * j → i.2.1 ≤ j → ∀ (val : ℕ × Bool → ℂ) (R : ℝ), 1 ≤ R →
        (∀ v : ℕ × Bool, v.1 ≤ 3 * j - 2 → ‖val v‖ ≤ R) →
        ‖eval val (jetDer^[i.2.1] (pderiv (i.1, i.2.2) N))‖ ≤ C * R ^ d) := by
    intro i
    by_cases h : i.1 + 2 ≤ 2 * j ∧ i.2.1 ≤ j
    · have hv0 : ∀ w ∈ (pderiv (i.1, i.2.2) N).vars, w.1 ≤ 2 * j - 2 := fun w hw => by
        have := pderiv_vars_order hN (i.1, i.2.2) hw
        simp only at this
        omega
      have hv := jetDer_iter_vars_order hv0 i.2.1
      obtain ⟨C, d, hC, hb⟩ := eval_bound_order (jetDer^[i.2.1] (pderiv (i.1, i.2.2) N)) (3 * j - 2)
        (fun w hw => (hv w hw).trans (by omega))
      exact ⟨C, d, hC, fun _ _ => hb⟩
    · exact ⟨0, 0, le_rfl, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose C d hC hbd using hex
  set T : Finset (ℕ × ℕ × Bool) := Finset.range (2 * j - 1) ×ˢ Finset.range (j + 1) ×ˢ Finset.univ with hT
  set Ct : ℝ := ∑ i ∈ T, C i with hCt
  set dt : ℕ := T.sup d with hdt
  have hCt0 : 0 ≤ Ct := Finset.sum_nonneg fun i _ => hC i
  refine ⟨2 * Ct, dt, by positivity, fun u hu R hR hjets ν hν b hb x => ?_⟩
  have hpoly : ∀ fl : Bool, ‖eval (jets u (cf u) x) (jetDer^[b] (pderiv (ν, fl) N))‖ ≤ Ct * R ^ dt := by
    intro fl
    have hi : (ν, b, fl) ∈ T := by
      simp only [hT, Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true]
      omega
    have h1 := hbd (ν, b, fl) hν hb (jets u (cf u) x) R hR (fun v hv => hjets x v hv)
    have h2 : C (ν, b, fl) ≤ Ct := Finset.single_le_sum (f := C) (fun i _ => hC i) hi
    have h3 : R ^ d (ν, b, fl) ≤ R ^ dt := pow_le_pow_right₀ hR (Finset.le_sup hi)
    calc _ ≤ C (ν, b, fl) * R ^ d (ν, b, fl) := h1
      _ ≤ Ct * R ^ dt := mul_le_mul h2 h3 (by positivity) hCt0
  have hsm : ∀ fl : Bool, ContDiff ℝ ∞ (fun y => eval (jets u (cf u) y) (pderiv (ν, fl) N)) :=
    fun fl => contDiff_eval_jets hu _
  have hcoef : linCoef N u ν = fun y =>
      (Complex.I * eval (jets u (cf u) y) (pderiv (ν, false) N)) • coefCLM 1 0 +
      (Complex.I * eval (jets u (cf u) y) (pderiv (ν, true) N)) • coefCLM 0 1 := by
    funext y; rw [linCoef, coefCLM_eq]
  have hA : ContDiff ℝ ∞ (fun y => Complex.I * eval (jets u (cf u) y) (pderiv (ν, false) N)) :=
    contDiff_const.mul (hsm false)
  have hB : ContDiff ℝ ∞ (fun y => Complex.I * eval (jets u (cf u) y) (pderiv (ν, true) N)) :=
    contDiff_const.mul (hsm true)
  have hdA : iteratedDeriv b (fun y => Complex.I * eval (jets u (cf u) y) (pderiv (ν, false) N)) x =
      Complex.I * eval (jets u (cf u) x) (jetDer^[b] (pderiv (ν, false) N)) := by
    rw [iteratedDeriv_const_mul _ ((hsm false).contDiffAt.of_le (by exact_mod_cast le_top)),
      iteratedDeriv_eval_jets hu]
  have hdB : iteratedDeriv b (fun y => Complex.I * eval (jets u (cf u) y) (pderiv (ν, true) N)) x =
      Complex.I * eval (jets u (cf u) x) (jetDer^[b] (pderiv (ν, true) N)) := by
    rw [iteratedDeriv_const_mul _ ((hsm true).contDiffAt.of_le (by exact_mod_cast le_top)),
      iteratedDeriv_eval_jets hu]
  rw [hcoef]
  have hsplit : iteratedDeriv b (fun y =>
      (Complex.I * eval (jets u (cf u) y) (pderiv (ν, false) N)) • coefCLM 1 0 +
      (Complex.I * eval (jets u (cf u) y) (pderiv (ν, true) N)) • coefCLM 0 1) x =
      (iteratedDeriv b (fun y => Complex.I * eval (jets u (cf u) y) (pderiv (ν, false) N)) x) • coefCLM 1 0 +
      (iteratedDeriv b (fun y => Complex.I * eval (jets u (cf u) y) (pderiv (ν, true) N)) x) • coefCLM 0 1 := by
    rw [show (fun y => (Complex.I * eval (jets u (cf u) y) (pderiv (ν, false) N)) • coefCLM 1 0 +
        (Complex.I * eval (jets u (cf u) y) (pderiv (ν, true) N)) • coefCLM 0 1) =
        (fun y => (Complex.I * eval (jets u (cf u) y) (pderiv (ν, false) N)) • coefCLM 1 0) +
        (fun y => (Complex.I * eval (jets u (cf u) y) (pderiv (ν, true) N)) • coefCLM 0 1) from rfl]
    rw [iteratedDeriv_add
      ((hA.smul_const (coefCLM 1 0)).contDiffAt.of_le (by exact_mod_cast le_top))
      ((hB.smul_const (coefCLM 0 1)).contDiffAt.of_le (by exact_mod_cast le_top))]
    rw [iteratedDeriv_smul_const (hA.contDiffAt.of_le (by exact_mod_cast le_top)),
      iteratedDeriv_smul_const (hB.contDiffAt.of_le (by exact_mod_cast le_top))]
  rw [hsplit, hdA, hdB]
  obtain ⟨n1, n2⟩ := norm_coefCLM_unit
  have e1 : ‖(Complex.I * eval (jets u (cf u) x) (jetDer^[b] (pderiv (ν, false) N))) • coefCLM 1 0‖ ≤ Ct * R ^ dt := by
    calc _ ≤ ‖Complex.I * eval (jets u (cf u) x) (jetDer^[b] (pderiv (ν, false) N))‖ * ‖coefCLM 1 0‖ :=
          norm_smul_le _ _
      _ ≤ ‖eval (jets u (cf u) x) (jetDer^[b] (pderiv (ν, false) N))‖ * 1 := by
          rw [norm_mul, Complex.norm_I, one_mul]
          exact mul_le_mul_of_nonneg_left n1 (norm_nonneg _)
      _ ≤ Ct * R ^ dt := by rw [mul_one]; exact hpoly false
  have e2 : ‖(Complex.I * eval (jets u (cf u) x) (jetDer^[b] (pderiv (ν, true) N))) • coefCLM 0 1‖ ≤ Ct * R ^ dt := by
    calc _ ≤ ‖Complex.I * eval (jets u (cf u) x) (jetDer^[b] (pderiv (ν, true) N))‖ * ‖coefCLM 0 1‖ :=
          norm_smul_le _ _
      _ ≤ ‖eval (jets u (cf u) x) (jetDer^[b] (pderiv (ν, true) N))‖ * 1 := by
          rw [norm_mul, Complex.norm_I, one_mul]
          exact mul_le_mul_of_nonneg_left n2 (norm_nonneg _)
      _ ≤ Ct * R ^ dt := by rw [mul_one]; exact hpoly true
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ 2 * Ct * R ^ dt := by linarith

#print axioms linCoef_deriv_bound_j

/-- **`K_L` is subpolynomial** (order-`j` version, spatial part): coefficients of `R_L = L_{ϑ_L u, ϑ_L v} − (−1)^j∂^{2j}` and their `x`-derivatives
through order `j` are `≤ C_ε L^ε`, uniformly in `t ∈ [a,b]`, `θ ∈ [0,1]`, `x ∈ ℝ`, given that `u(t), v(t)` and their
spatial derivatives through order `3j−2` are subpolynomial on `J`. -/
theorem KL_subpoly_j (j : ℕ) (hj : 1 ≤ j) (ϑ : ℝ → ℝ) (hϑ : ContDiff ℝ ∞ ϑ) (hϑs : tsupport ϑ ⊆ Set.Icc (-4 : ℝ) 4)
    (a b : ℝ) (u v : ℝ → ℝ → ℂ)
    (hsm : ∀ t ∈ Set.Icc a b, ContDiff ℝ ∞ (u t) ∧ ContDiff ℝ ∞ (v t))
    (hsub : ∀ m, m ≤ 3 * j - 2 → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ t ∈ Set.Icc a b, ∀ x : ℝ,
      ‖iteratedDeriv m (u t) x‖ ≤ C * (1 + x ^ 2) ^ (ε / 2) ∧ ‖iteratedDeriv m (v t) x‖ ≤ C * (1 + x ^ 2) ^ (ε / 2)) :
    ∀ N : MvPolynomial (ℕ × Bool) ℂ, NonlinSupport j N → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
      ∀ L : ℝ, 1 ≤ L → ∀ t ∈ Set.Icc a b, ∀ θ : ℝ, θ ∈ Set.Icc (0 : ℝ) 1 → ∀ ν, ν + 2 ≤ 2 * j →
        ∀ b', b' ≤ j → ∀ x : ℝ,
          ‖iteratedDeriv b' (linCoef N (baseθ (truncL ϑ L (u t)) (truncL ϑ L (v t)) θ) ν) x‖ ≤ C * L ^ ε := by
  classical
  intro N hN ε hε
  obtain ⟨C0, d, hC0, hbound⟩ := linCoef_deriv_bound_j j hN
  obtain ⟨Ct, hCt, htr⟩ := jets_trunc_bound ϑ hϑ hϑs (3 * j - 2)
  set e : ℝ := ε / (d + 1) with he
  have he0 : 0 < e := by positivity
  have hed : e * d ≤ ε := by
    rw [he, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d), hε]
  have hex : ∀ m : ℕ, ∃ Cm : ℝ, 0 ≤ Cm ∧ (m ≤ 3 * j - 2 → ∀ t ∈ Set.Icc a b, ∀ x : ℝ,
      ‖iteratedDeriv m (u t) x‖ ≤ Cm * (1 + x ^ 2) ^ (e / 2) ∧ ‖iteratedDeriv m (v t) x‖ ≤ Cm * (1 + x ^ 2) ^ (e / 2)) := by
    intro m
    by_cases hm : m ≤ 3 * j - 2
    · obtain ⟨C, hC⟩ := hsub m hm e he0
      refine ⟨max C 0, le_max_right _ _, fun _ t ht x => ?_⟩
      have hp : 0 ≤ (1 + x ^ 2) ^ (e / 2) := by positivity
      exact ⟨(hC t ht x).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp),
        (hC t ht x).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp)⟩
    · exact ⟨0, le_rfl, fun h => absurd h hm⟩
  choose Cm hCm hCmb using hex
  set Cs : ℝ := ∑ m ∈ Finset.range (3 * j - 2 + 1), Cm m with hCs
  have hCs0 : 0 ≤ Cs := Finset.sum_nonneg fun m _ => hCm m
  set K' : ℝ := 1 + 3 * Ct * Cs * (17 : ℝ) ^ (e / 2) with hK'
  have hK'0 : 0 ≤ K' := by positivity
  refine ⟨C0 * K' ^ d, by positivity, fun L hL t ht θ hθ ν hν b' hb' x => ?_⟩
  have hL0 : 0 < L := by linarith
  have hLe : 1 ≤ L ^ e := Real.one_le_rpow hL he0.le
  obtain ⟨hut, hvt⟩ := hsm t ht
  set Bv : ℝ := Cs * ((17 : ℝ) ^ (e / 2) * L ^ e) with hBv
  have hBv0 : 0 ≤ Bv := by positivity
  have hbound_of : ∀ (g : ℝ → ℂ) (i : ℕ), i ≤ 3 * j - 2 →
      (∀ x : ℝ, ‖iteratedDeriv i g x‖ ≤ Cm i * (1 + x ^ 2) ^ (e / 2)) →
      ∀ x : ℝ, |x| ≤ 4 * L → ‖iteratedDeriv i g x‖ ≤ Bv := by
    intro g i hi hg x hx
    have h1 := hg x
    have h2 := rpow_bound_L e he0 L x hL hx
    have h3 : Cm i ≤ Cs :=
      Finset.single_le_sum (f := Cm) (fun m _ => hCm m) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    calc _ ≤ Cm i * (1 + x ^ 2) ^ (e / 2) := h1
      _ ≤ Cm i * ((17 : ℝ) ^ (e / 2) * L ^ e) := mul_le_mul_of_nonneg_left h2 (hCm i)
      _ ≤ Cs * ((17 : ℝ) ^ (e / 2) * L ^ e) := mul_le_mul_of_nonneg_right h3 (by positivity)
  have hju := htr L hL (u t) hut Bv hBv0 (fun i hi x hx => hbound_of (u t) i hi
    (fun y => ((hCmb i hi t ht y).1)) x hx)
  have hjv := htr L hL (v t) hvt Bv hBv0 (fun i hi x hx => hbound_of (v t) i hi
    (fun y => ((hCmb i hi t ht y).2)) x hx)
  have hsu := truncL_smooth hϑ L hut
  have hsv := truncL_smooth hϑ L hvt
  have hjb : ∀ x : ℝ, ∀ w : ℕ × Bool, w.1 ≤ 3 * j - 2 →
      ‖jets (baseθ (truncL ϑ L (u t)) (truncL ϑ L (v t)) θ) (cf (baseθ (truncL ϑ L (u t)) (truncL ϑ L (v t)) θ)) x w‖
        ≤ 3 * (Ct * Bv) := fun x w hw =>
    jets_baseθ_bound hsu hsv hθ x w (hju x w hw) (hjv x w hw)
  set R : ℝ := max 1 (3 * (Ct * Bv)) with hR
  have hR1 : 1 ≤ R := le_max_left _ _
  have hmain := hbound (baseθ (truncL ϑ L (u t)) (truncL ϑ L (v t)) θ) (baseθ_smooth hsu hsv θ) R hR1
    (fun x w hw => (hjb x w hw).trans (le_max_right _ _)) ν hν b' hb' x
  have hRK : R ≤ K' * L ^ e := by
    refine max_le ?_ ?_
    · rw [hK']; nlinarith [mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) hCt) hCs0)
        (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 17) (e / 2))]
    · rw [hK', hBv]
      have : 0 ≤ 3 * Ct * Cs * (17 : ℝ) ^ (e / 2) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hLe this]
  have hRd : R ^ d ≤ K' ^ d * L ^ ε := by
    calc R ^ d ≤ (K' * L ^ e) ^ d := pow_le_pow_left₀ (by linarith) hRK d
      _ = K' ^ d * (L ^ e) ^ d := mul_pow _ _ _
      _ = K' ^ d * L ^ (e * d) := by rw [← Real.rpow_mul_natCast hL0.le]
      _ ≤ K' ^ d * L ^ ε := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL hed) (by positivity)
  calc _ ≤ C0 * R ^ d := hmain
    _ ≤ C0 * (K' ^ d * L ^ ε) := mul_le_mul_of_nonneg_left hRd hC0
    _ = C0 * K' ^ d * L ^ ε := by ring

#print axioms KL_subpoly_j

end NlsGge.InfiniteVolume.Hierarchy
