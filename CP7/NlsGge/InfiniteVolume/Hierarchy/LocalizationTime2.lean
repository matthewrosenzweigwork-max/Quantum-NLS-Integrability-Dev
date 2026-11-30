import NlsGge.InfiniteVolume.Hierarchy.LocalizationBounds
import NlsGge.InfiniteVolume.Hierarchy.LocalizationTime

/-! CP7 HI-14 (static): the time-derivative component of `K_L`: the jets of `ϑ_L P_j(u(t))` (the time derivative of the truncated
background) through order `3j−3` are `O(L^ε)`, given subpolynomial spatial derivatives of `u` through order `5j−3`
(`= 2j + (3j−3)`, exactly the HI-14 hypothesis). -/
set_option autoImplicit false
noncomputable section
open MvPolynomial
open scoped ContDiff ComplexConjugate
namespace NlsGge.InfiniteVolume.Hierarchy

theorem hiGenerator_smooth {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (j : ℕ) : ContDiff ℝ ∞ (hiGenerator j u) := by
  have h : hiGenerator j u =
      fun x => -((2 : ℂ) ^ (2 * j)) * eval (jets u (cf u) x) (pABC (2 * j + 1)).2.1 :=
    funext (hiGenerator_eq_eval hu j)
  rw [h]
  exact contDiff_const.mul (contDiff_eval_jets hu _)

theorem jets_norm_le {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (x : ℝ) (v : ℕ × Bool) :
    ‖jets u (cf u) x v‖ = ‖iteratedDeriv v.1 u x‖ := by
  rcases v with ⟨k, b⟩
  cases b
  · simp [jets]
  · simp only [jets, cf, ↓reduceIte]
    rw [congrFun (iteratedDeriv_conj u hu k) x, Complex.norm_conj]

/-- **Time-derivative component of `K_L`**: `‖∂^m(ϑ_L P_j(u(t)))‖ ≤ C_ε L^ε`, `m ≤ 3j−3`. -/
theorem Pj_trunc_subpoly (j : ℕ) (N : MvPolynomial (ℕ × Bool) ℂ) (hN : NonlinSupport j N) (hP : PjFormula j N)
    (ϑ : ℝ → ℝ) (hϑ : ContDiff ℝ ∞ ϑ) (hϑs : tsupport ϑ ⊆ Set.Icc (-4 : ℝ) 4)
    (a b : ℝ) (u : ℝ → ℝ → ℂ) (hsm : ∀ t ∈ Set.Icc a b, ContDiff ℝ ∞ (u t))
    (hsub : ∀ m, m ≤ 5 * j - 3 → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ t ∈ Set.Icc a b, ∀ x : ℝ,
      ‖iteratedDeriv m (u t) x‖ ≤ C * (1 + x ^ 2) ^ (ε / 2)) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L → ∀ t ∈ Set.Icc a b, ∀ x : ℝ, ∀ m, m ≤ 3 * j - 3 →
      ‖iteratedDeriv m (truncL ϑ L (hiGenerator j (u t))) x‖ ≤ C * L ^ ε := by
  classical
  intro ε hε
  obtain ⟨C0, d, hC0, hbd⟩ := hiGenerator_deriv_bound j (3 * j - 3) N hN hP
  obtain ⟨Ct, hCt, htr⟩ := jets_trunc_bound ϑ hϑ hϑs (3 * j - 3)
  set e : ℝ := ε / (d + 1) with he
  have he0 : 0 < e := by positivity
  have hed : e * d ≤ ε := by
    rw [he, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d), hε]
  have hex : ∀ m : ℕ, ∃ Cm : ℝ, 0 ≤ Cm ∧ (m ≤ 5 * j - 3 → ∀ t ∈ Set.Icc a b, ∀ x : ℝ,
      ‖iteratedDeriv m (u t) x‖ ≤ Cm * (1 + x ^ 2) ^ (e / 2)) := by
    intro m
    by_cases hm : m ≤ 5 * j - 3
    · obtain ⟨C, hC⟩ := hsub m hm e he0
      refine ⟨max C 0, le_max_right _ _, fun _ t ht x => ?_⟩
      exact (hC t ht x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · exact ⟨0, le_rfl, fun h => absurd h hm⟩
  choose Cm hCm hCmb using hex
  set Cs : ℝ := ∑ m ∈ Finset.range (5 * j - 3 + 1), Cm m with hCs
  have hCs0 : 0 ≤ Cs := Finset.sum_nonneg fun m _ => hCm m
  set K' : ℝ := 1 + Cs * (17 : ℝ) ^ (e / 2) with hK'
  have hK'0 : 0 ≤ K' := by positivity
  refine ⟨Ct * (C0 * K' ^ d), by positivity, fun L hL t ht x m hm => ?_⟩
  have hL0 : 0 < L := by linarith
  have hLe : 1 ≤ L ^ e := Real.one_le_rpow hL he0.le
  have hut := hsm t ht
  set B : ℝ := C0 * K' ^ d * L ^ ε with hB
  have hB0 : 0 ≤ B := by positivity
  have hgood : ∀ i, i ≤ 3 * j - 3 → ∀ y : ℝ, |y| ≤ 4 * L → ‖iteratedDeriv i (hiGenerator j (u t)) y‖ ≤ B := by
    intro i hi y hy
    set R : ℝ := max 1 (Cs * ((17 : ℝ) ^ (e / 2) * L ^ e)) with hR
    have hR1 : 1 ≤ R := le_max_left _ _
    have hjets : ∀ v : ℕ × Bool, v.1 ≤ 2 * j + (3 * j - 3) → ‖jets (u t) (cf (u t)) y v‖ ≤ R := by
      intro v hv
      rw [jets_norm_le hut]
      have h1 := hCmb v.1 (by omega) t ht y
      have h2 := rpow_bound_L e he0 L y hL hy
      have h3 : Cm v.1 ≤ Cs :=
        Finset.single_le_sum (f := Cm) (fun m _ => hCm m) (Finset.mem_range.mpr (by omega))
      calc _ ≤ Cm v.1 * (1 + y ^ 2) ^ (e / 2) := h1
        _ ≤ Cm v.1 * ((17 : ℝ) ^ (e / 2) * L ^ e) := mul_le_mul_of_nonneg_left h2 (hCm _)
        _ ≤ Cs * ((17 : ℝ) ^ (e / 2) * L ^ e) := mul_le_mul_of_nonneg_right h3 (by positivity)
        _ ≤ R := le_max_right _ _
    have hmain := hbd (u t) hut R hR1 y hjets i hi
    have hRK : R ≤ K' * L ^ e := by
      refine max_le ?_ ?_
      · rw [hK']; nlinarith [mul_nonneg hCs0 (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 17) (e / 2))]
      · rw [hK']
        have : 0 ≤ Cs * (17 : ℝ) ^ (e / 2) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hLe this]
    have hRd : R ^ d ≤ K' ^ d * L ^ ε := by
      calc R ^ d ≤ (K' * L ^ e) ^ d := pow_le_pow_left₀ (by linarith) hRK d
        _ = K' ^ d * (L ^ e) ^ d := mul_pow _ _ _
        _ = K' ^ d * L ^ (e * d) := by rw [← Real.rpow_mul_natCast hL0.le]
        _ ≤ K' ^ d * L ^ ε := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL hed) (by positivity)
    calc _ ≤ C0 * R ^ d := hmain
      _ ≤ C0 * (K' ^ d * L ^ ε) := mul_le_mul_of_nonneg_left hRd hC0
      _ = B := by rw [hB]; ring
  have h := htr L hL (hiGenerator j (u t)) (hiGenerator_smooth hut j) B hB0 hgood x (m, false) hm
  rw [jets_norm_le (truncL_smooth hϑ L (hiGenerator_smooth hut j))] at h
  calc _ ≤ Ct * B := h
    _ = Ct * (C0 * K' ^ d) * L ^ ε := by rw [hB]; ring

#print axioms Pj_trunc_subpoly

end NlsGge.InfiniteVolume.Hierarchy
