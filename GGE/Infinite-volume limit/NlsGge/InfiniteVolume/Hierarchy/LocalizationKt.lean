import NlsGge.InfiniteVolume.Hierarchy.LocalizationTime2
import NlsGge.InfiniteVolume.Hierarchy.LocalizationTimeDeriv

/-! CP7 HI-14 (static): the time-derivative component of `K_L`.  The directional coefficients `dirCoef N base ḃ ν`
(`= ∂_t C_ν`, `time_deriv_eval_base`) along `ḃ = base_θ(ϑ_L P_j(u), ϑ_L P_j(v))` have `x`-derivatives through order `j−1`
that are `O(L^ε)` uniformly in `t ∈ J`, `θ ∈ [0,1]`, `x`, given subpolynomial spatial derivatives through order `5j−3`. -/
set_option autoImplicit false
noncomputable section
open MvPolynomial
open scoped ContDiff ComplexConjugate
namespace NlsGge.InfiniteVolume.Hierarchy

/-- jets of the truncated segment backgrounds are `O(L^ε)` -/
theorem jets_base_subpoly (ϑ : ℝ → ℝ) (hϑ : ContDiff ℝ ∞ ϑ) (hϑs : tsupport ϑ ⊆ Set.Icc (-4 : ℝ) 4)
    (K0 : ℕ) (a b : ℝ) (u v : ℝ → ℝ → ℂ)
    (hsm : ∀ t ∈ Set.Icc a b, ContDiff ℝ ∞ (u t) ∧ ContDiff ℝ ∞ (v t))
    (hsub : ∀ m, m ≤ K0 → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ t ∈ Set.Icc a b, ∀ x : ℝ,
      ‖iteratedDeriv m (u t) x‖ ≤ C * (1 + x ^ 2) ^ (ε / 2) ∧ ‖iteratedDeriv m (v t) x‖ ≤ C * (1 + x ^ 2) ^ (ε / 2)) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L → ∀ t ∈ Set.Icc a b, ∀ θ : ℝ, θ ∈ Set.Icc (0 : ℝ) 1 →
      ∀ x : ℝ, ∀ w : ℕ × Bool, w.1 ≤ K0 →
        ‖jets (baseθ (truncL ϑ L (u t)) (truncL ϑ L (v t)) θ) (cf (baseθ (truncL ϑ L (u t)) (truncL ϑ L (v t)) θ)) x w‖
          ≤ C * L ^ ε := by
  classical
  intro ε hε
  obtain ⟨Ct, hCt, htr⟩ := jets_trunc_bound ϑ hϑ hϑs K0
  have hex : ∀ m : ℕ, ∃ Cm : ℝ, 0 ≤ Cm ∧ (m ≤ K0 → ∀ t ∈ Set.Icc a b, ∀ x : ℝ,
      ‖iteratedDeriv m (u t) x‖ ≤ Cm * (1 + x ^ 2) ^ (ε / 2) ∧ ‖iteratedDeriv m (v t) x‖ ≤ Cm * (1 + x ^ 2) ^ (ε / 2)) := by
    intro m
    by_cases hm : m ≤ K0
    · obtain ⟨C, hC⟩ := hsub m hm ε hε
      refine ⟨max C 0, le_max_right _ _, fun _ t ht x => ?_⟩
      have hp : 0 ≤ (1 + x ^ 2) ^ (ε / 2) := by positivity
      exact ⟨(hC t ht x).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp),
        (hC t ht x).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp)⟩
    · exact ⟨0, le_rfl, fun h => absurd h hm⟩
  choose Cm hCm hCmb using hex
  set Cs : ℝ := ∑ m ∈ Finset.range (K0 + 1), Cm m with hCs
  have hCs0 : 0 ≤ Cs := Finset.sum_nonneg fun m _ => hCm m
  refine ⟨3 * Ct * (Cs * (17 : ℝ) ^ (ε / 2)), by positivity, fun L hL t ht θ hθ x w hw => ?_⟩
  obtain ⟨hut, hvt⟩ := hsm t ht
  set Bv : ℝ := Cs * ((17 : ℝ) ^ (ε / 2) * L ^ ε) with hBv
  have hL0 : 0 ≤ L := by linarith
  have hBv0 : 0 ≤ Bv := by positivity
  have hbound_of : ∀ (g : ℝ → ℂ) (i : ℕ), i ≤ K0 →
      (∀ x : ℝ, ‖iteratedDeriv i g x‖ ≤ Cm i * (1 + x ^ 2) ^ (ε / 2)) →
      ∀ x : ℝ, |x| ≤ 4 * L → ‖iteratedDeriv i g x‖ ≤ Bv := by
    intro g i hi hg y hy
    have h2 := rpow_bound_L ε hε L y hL hy
    have h3 : Cm i ≤ Cs :=
      Finset.single_le_sum (f := Cm) (fun m _ => hCm m) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    calc _ ≤ Cm i * (1 + y ^ 2) ^ (ε / 2) := hg y
      _ ≤ Cm i * ((17 : ℝ) ^ (ε / 2) * L ^ ε) := mul_le_mul_of_nonneg_left h2 (hCm i)
      _ ≤ Cs * ((17 : ℝ) ^ (ε / 2) * L ^ ε) := mul_le_mul_of_nonneg_right h3 (by positivity)
  have hju := htr L hL (u t) hut Bv hBv0 (fun i hi y hy => hbound_of (u t) i hi
    (fun z => (hCmb i hi t ht z).1) y hy)
  have hjv := htr L hL (v t) hvt Bv hBv0 (fun i hi y hy => hbound_of (v t) i hi
    (fun z => (hCmb i hi t ht z).2) y hy)
  have := jets_baseθ_bound (truncL_smooth hϑ L hut) (truncL_smooth hϑ L hvt) hθ x w (hju x w hw) (hjv x w hw)
  calc _ ≤ 3 * (Ct * Bv) := this
    _ = 3 * Ct * (Cs * (17 : ℝ) ^ (ε / 2)) * L ^ ε := by rw [hBv]; ring

#print axioms jets_base_subpoly

/-- **`K_L`, time-derivative component**: `‖∂_x^{b'} (∂_tC_ν)‖ ≤ C_ε L^ε` (the coefficient `∂_tC_ν` is
`dirCoef N base_θ(t) ḃ ν` by `time_deriv_eval_base`), uniformly in `t ∈ J`, `θ ∈ [0,1]`, `x ∈ ℝ`, `ν ≤ 2j−2`, `b' ≤ j−1`,
given subpolynomial spatial derivatives of `u(t), v(t)` through order `5j−3`. -/
theorem Kt_subpoly (j : ℕ) (N : MvPolynomial (ℕ × Bool) ℂ) (hN : NonlinSupport j N) (hP : PjFormula j N)
    (ϑ : ℝ → ℝ) (hϑ : ContDiff ℝ ∞ ϑ) (hϑs : tsupport ϑ ⊆ Set.Icc (-4 : ℝ) 4)
    (a b : ℝ) (u v : ℝ → ℝ → ℂ)
    (hsm : ∀ t ∈ Set.Icc a b, ContDiff ℝ ∞ (u t) ∧ ContDiff ℝ ∞ (v t))
    (hsub : ∀ m, m ≤ 5 * j - 3 → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ t ∈ Set.Icc a b, ∀ x : ℝ,
      ‖iteratedDeriv m (u t) x‖ ≤ C * (1 + x ^ 2) ^ (ε / 2) ∧ ‖iteratedDeriv m (v t) x‖ ≤ C * (1 + x ^ 2) ^ (ε / 2)) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L → ∀ t ∈ Set.Icc a b, ∀ θ : ℝ, θ ∈ Set.Icc (0 : ℝ) 1 →
      ∀ ν, ν + 2 ≤ 2 * j → ∀ b', b' ≤ j - 1 → ∀ x : ℝ,
        ‖iteratedDeriv b' (dirCoef N (baseθ (truncL ϑ L (u t)) (truncL ϑ L (v t)) θ)
          (baseθ (truncL ϑ L (hiGenerator j (u t))) (truncL ϑ L (hiGenerator j (v t))) θ) ν) x‖ ≤ C * L ^ ε := by
  classical
  intro ε hε
  obtain ⟨C0, d, hC0, hbound⟩ := dirCoef_deriv_bound j hN
  set e : ℝ := ε / (d + 1) with he
  have he0 : 0 < e := by positivity
  have hed : e * d ≤ ε := by
    rw [he, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d), hε]
  obtain ⟨C1, hC1, hj1⟩ := jets_base_subpoly ϑ hϑ hϑs (3 * j - 3) a b u v hsm
    (fun m hm => hsub m (by omega)) e he0
  obtain ⟨C2, hC2, hu2⟩ := Pj_trunc_subpoly j N hN hP ϑ hϑ hϑs a b u (fun t ht => (hsm t ht).1)
    (fun m hm ε' hε' => by
      obtain ⟨C, hC⟩ := hsub m hm ε' hε'
      exact ⟨C, fun t ht x => (hC t ht x).1⟩) e he0
  obtain ⟨C3, hC3, hv3⟩ := Pj_trunc_subpoly j N hN hP ϑ hϑ hϑs a b v (fun t ht => (hsm t ht).2)
    (fun m hm ε' hε' => by
      obtain ⟨C, hC⟩ := hsub m hm ε' hε'
      exact ⟨C, fun t ht x => (hC t ht x).2⟩) e he0
  set K' : ℝ := 1 + C1 + 3 * (C2 + C3) with hK'
  have hK'0 : 0 ≤ K' := by positivity
  refine ⟨C0 * K' ^ d, by positivity, fun L hL t ht θ hθ ν hν b' hb' x => ?_⟩
  have hL0 : 0 < L := by linarith
  have hLe : 1 ≤ L ^ e := Real.one_le_rpow hL he0.le
  obtain ⟨hut, hvt⟩ := hsm t ht
  set R : ℝ := max 1 (max (C1 * L ^ e) (3 * ((C2 + C3) * L ^ e))) with hR
  have hR1 : 1 ≤ R := le_max_left _ _
  have hq := baseθ_smooth (truncL_smooth hϑ L hut) (truncL_smooth hϑ L hvt) θ
  have hw := baseθ_smooth (truncL_smooth hϑ L (hiGenerator_smooth hut j))
    (truncL_smooth hϑ L (hiGenerator_smooth hvt j)) θ
  have hjets : ∀ y : ℝ, ∀ w : ℕ × Bool, w.1 ≤ 3 * j - 3 →
      ‖jets (baseθ (truncL ϑ L (u t)) (truncL ϑ L (v t)) θ) (cf (baseθ (truncL ϑ L (u t)) (truncL ϑ L (v t)) θ)) y w‖ ≤ R ∧
      ‖jets (baseθ (truncL ϑ L (hiGenerator j (u t))) (truncL ϑ L (hiGenerator j (v t))) θ)
        (cf (baseθ (truncL ϑ L (hiGenerator j (u t))) (truncL ϑ L (hiGenerator j (v t))) θ)) y w‖ ≤ R := by
    intro y w hw3
    refine ⟨(hj1 L hL t ht θ hθ y w hw3).trans ((le_max_left _ _).trans (le_max_right _ _)), ?_⟩
    have hu' : ‖jets (truncL ϑ L (hiGenerator j (u t))) (cf (truncL ϑ L (hiGenerator j (u t)))) y w‖ ≤ (C2 + C3) * L ^ e := by
      rw [jets_norm_le (truncL_smooth hϑ L (hiGenerator_smooth hut j))]
      have := hu2 L hL t ht y w.1 hw3
      nlinarith [mul_nonneg hC3 (by positivity : (0 : ℝ) ≤ L ^ e)]
    have hv' : ‖jets (truncL ϑ L (hiGenerator j (v t))) (cf (truncL ϑ L (hiGenerator j (v t)))) y w‖ ≤ (C2 + C3) * L ^ e := by
      rw [jets_norm_le (truncL_smooth hϑ L (hiGenerator_smooth hvt j))]
      have := hv3 L hL t ht y w.1 hw3
      nlinarith [mul_nonneg hC2 (by positivity : (0 : ℝ) ≤ L ^ e)]
    exact (jets_baseθ_bound (truncL_smooth hϑ L (hiGenerator_smooth hut j))
      (truncL_smooth hϑ L (hiGenerator_smooth hvt j)) hθ y w hu' hv').trans
      ((le_max_right _ _).trans (le_max_right _ _))
  have hmain := hbound _ _ hq hw R hR1 hjets ν hν b' hb' x
  have hRK : R ≤ K' * L ^ e := by
    have hK1 : 1 ≤ K' := by rw [hK']; nlinarith [hC1, hC2, hC3]
    have hLe0 : 0 ≤ L ^ e := by positivity
    refine max_le (one_le_mul_of_one_le_of_one_le hK1 hLe) (max_le ?_ ?_)
    · exact mul_le_mul_of_nonneg_right (by rw [hK']; nlinarith [hC2, hC3]) hLe0
    · have : 3 * ((C2 + C3) * L ^ e) = (3 * (C2 + C3)) * L ^ e := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (by rw [hK']; nlinarith [hC1]) hLe0
  have hRd : R ^ d ≤ K' ^ d * L ^ ε := by
    calc R ^ d ≤ (K' * L ^ e) ^ d := pow_le_pow_left₀ (by linarith) hRK d
      _ = K' ^ d * (L ^ e) ^ d := mul_pow _ _ _
      _ = K' ^ d * L ^ (e * d) := by rw [← Real.rpow_mul_natCast hL0.le]
      _ ≤ K' ^ d * L ^ ε := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL hed) (by positivity)
  calc _ ≤ C0 * R ^ d := hmain
    _ ≤ C0 * (K' ^ d * L ^ ε) := mul_le_mul_of_nonneg_left hRd hC0
    _ = C0 * K' ^ d * L ^ ε := by ring

#print axioms Kt_subpoly

end NlsGge.InfiniteVolume.Hierarchy
