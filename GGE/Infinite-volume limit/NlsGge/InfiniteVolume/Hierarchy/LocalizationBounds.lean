import NlsGge.InfiniteVolume.Hierarchy.LocalizationTruncation
import NlsGge.InfiniteVolume.Hierarchy.LocalizationEvalBound
import NlsGge.InfiniteVolume.Hierarchy.LocalizationAverage

/-! CP7 HI-14 (static): `K_L` and `W_L` are subpolynomial in `L`.  Under the subpolynomial hypothesis on spatial
derivatives (orders `≤ 3j−3` for `K_L`, `≤ 3j−1 ≤ 5j−3` for `W_L`), the truncated backgrounds `ϑ(x/L) u(t)`, `ϑ(x/L) v(t)` have
jets bounded by `C_ε L^ε`, hence (`linCoef_deriv_bound`, polynomial growth) the coefficients of `R_L` and their `x`-derivatives
through order `j−1` are `O(L^ε)`, uniformly in `t ∈ J`, `θ ∈ [0,1]`, `x ∈ ℝ`. -/
set_option autoImplicit false
noncomputable section
open scoped ContDiff ComplexConjugate
namespace NlsGge.InfiniteVolume.Hierarchy

theorem rpow_bound_L (ε : ℝ) (hε : 0 < ε) (L x : ℝ) (hL : 1 ≤ L) (hx : |x| ≤ 4 * L) :
    (1 + x ^ 2) ^ (ε / 2) ≤ (17 : ℝ) ^ (ε / 2) * L ^ ε := by
  have h1 : 1 + x ^ 2 ≤ 17 * L ^ 2 := by
    have : x ^ 2 ≤ 16 * L ^ 2 := by
      have := sq_le_sq' (by linarith [abs_nonneg x, neg_abs_le x] : -(4 * L) ≤ x) (by linarith [le_abs_self x] : x ≤ 4 * L)
      nlinarith
    nlinarith
  have hL0 : 0 ≤ L := by linarith
  calc (1 + x ^ 2) ^ (ε / 2) ≤ (17 * L ^ 2) ^ (ε / 2) :=
        Real.rpow_le_rpow (by positivity) h1 (by positivity)
    _ = (17 : ℝ) ^ (ε / 2) * (L ^ 2) ^ (ε / 2) := Real.mul_rpow (by norm_num) (by positivity)
    _ = (17 : ℝ) ^ (ε / 2) * L ^ ε := by
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul hL0]
        congr 1; push_cast; ring

theorem jets_sub {q r : ℝ → ℂ} (hq : ContDiff ℝ ∞ q) (hr : ContDiff ℝ ∞ r) (x : ℝ) (v : ℕ × Bool) :
    jets (fun y => q y - r y) (cf (fun y => q y - r y)) x v = jets q (cf q) x v - jets r (cf r) x v := by
  rcases v with ⟨k, b⟩
  have h1 : iteratedDeriv k (fun y => q y - r y) x = iteratedDeriv k q x - iteratedDeriv k r x := by
    have := iteratedDeriv_sub (n := k) (x := x) (contDiffAt_nat hq k x) (contDiffAt_nat hr k x)
    exact this
  cases b
  · simpa [jets] using h1
  · have hw : ContDiff ℝ ∞ (fun y => q y - r y) := hq.sub hr
    simp only [jets, cf, ↓reduceIte]
    rw [congrFun (iteratedDeriv_conj _ hw k) x, congrFun (iteratedDeriv_conj _ hq k) x,
      congrFun (iteratedDeriv_conj _ hr k) x, h1, map_sub]

theorem jets_baseθ {q r : ℝ → ℂ} (hq : ContDiff ℝ ∞ q) (hr : ContDiff ℝ ∞ r) (θ x : ℝ) (v : ℕ × Bool) :
    jets (baseθ q r θ) (cf (baseθ q r θ)) x v =
      jets r (cf r) x v + (θ : ℂ) * (jets q (cf q) x v - jets r (cf r) x v) := by
  have hw : ContDiff ℝ ∞ (fun y => q y - r y) := hq.sub hr
  have h0 : ContDiff ℝ ∞ (fun _ : ℝ => (0 : ℂ)) := contDiff_const
  rw [baseθ_eq_v2, jets_v2 hr hw h0, jets_sub hq hr]
  have : jets (fun _ : ℝ => (0 : ℂ)) (cf fun _ : ℝ => (0 : ℂ)) x v = 0 := by
    rcases v with ⟨k, b⟩
    cases b <;> simp [jets, cf, iteratedDeriv_const]
    all_goals (split_ifs <;> simp)
  simp [this]

theorem jets_baseθ_bound {q r : ℝ → ℂ} (hq : ContDiff ℝ ∞ q) (hr : ContDiff ℝ ∞ r) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (x : ℝ) (v : ℕ × Bool) {B : ℝ} (hqB : ‖jets q (cf q) x v‖ ≤ B) (hrB : ‖jets r (cf r) x v‖ ≤ B) :
    ‖jets (baseθ q r θ) (cf (baseθ q r θ)) x v‖ ≤ 3 * B := by
  rw [jets_baseθ hq hr θ x v]
  have hB : 0 ≤ B := (norm_nonneg _).trans hqB
  calc _ ≤ ‖jets r (cf r) x v‖ + ‖(θ : ℂ) * (jets q (cf q) x v - jets r (cf r) x v)‖ := norm_add_le _ _
    _ ≤ B + θ * (B + B) := by
        refine add_le_add hrB ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hθ.1]
        exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hqB hrB)) hθ.1
    _ ≤ 3 * B := by nlinarith [hθ.2]

#print axioms jets_baseθ_bound

/-- the truncated background `ϑ(y/L) g(y)` -/
def truncL (ϑ : ℝ → ℝ) (L : ℝ) (g : ℝ → ℂ) : ℝ → ℂ := fun y => ((ϑ (y / L) : ℝ) : ℂ) * g y

theorem truncL_smooth {ϑ : ℝ → ℝ} (hϑ : ContDiff ℝ ∞ ϑ) (L : ℝ) {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (truncL ϑ L g) :=
  (Complex.ofRealCLM.contDiff.comp (hϑ.comp (contDiff_id.div_const L))).mul hg

theorem jets_trunc_bound (ϑ : ℝ → ℝ) (hϑ : ContDiff ℝ ∞ ϑ) (hs : tsupport ϑ ⊆ Set.Icc (-4 : ℝ) 4) (K0 : ℕ) :
    ∃ Ct : ℝ, 0 ≤ Ct ∧ ∀ L : ℝ, 1 ≤ L → ∀ g : ℝ → ℂ, ContDiff ℝ ∞ g → ∀ B : ℝ, 0 ≤ B →
      (∀ i, i ≤ K0 → ∀ x, |x| ≤ 4 * L → ‖iteratedDeriv i g x‖ ≤ B) →
      ∀ x, ∀ v : ℕ × Bool, v.1 ≤ K0 → ‖jets (truncL ϑ L g) (cf (truncL ϑ L g)) x v‖ ≤ Ct * B := by
  classical
  have hex := fun m : ℕ => trunc_deriv_bound ϑ hϑ hs m
  choose C hC hCb using hex
  have hCt : 0 ≤ ∑ m ∈ Finset.range (K0 + 1), C m := Finset.sum_nonneg fun m _ => hC m
  refine ⟨∑ m ∈ Finset.range (K0 + 1), C m, hCt, fun L hL g hg B hB hbd x v hv => ?_⟩
  have hts := truncL_smooth hϑ L hg
  have hle : ‖iteratedDeriv v.1 (truncL ϑ L g) x‖ ≤ (∑ m ∈ Finset.range (K0 + 1), C m) * B := by
    have h1 := hCb v.1 L hL g hg B hB (fun i hi => hbd i (hi.trans hv)) x
    have h2 : C v.1 ≤ ∑ m ∈ Finset.range (K0 + 1), C m :=
      Finset.single_le_sum (f := C) (fun m _ => hC m) (Finset.mem_range.mpr (Nat.lt_succ_of_le hv))
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hB)
  rcases v with ⟨k, b⟩
  cases b
  · simpa [jets] using hle
  · simp only [jets, cf, ↓reduceIte]
    rw [congrFun (iteratedDeriv_conj _ hts k) x, Complex.norm_conj]
    exact hle

/-- **`K_L` is subpolynomial** (spatial part): coefficients of `R_L = L_{ϑ_L u, ϑ_L v} − (−1)^j∂^{2j}` and their `x`-derivatives
through order `j−1` are `≤ C_ε L^ε`, uniformly in `t ∈ [a,b]`, `θ ∈ [0,1]`, `x ∈ ℝ`, given that `u(t), v(t)` and their
spatial derivatives through order `3j−3` are subpolynomial on `J`. -/
theorem KL_subpoly (j : ℕ) (hj : 1 ≤ j) (ϑ : ℝ → ℝ) (hϑ : ContDiff ℝ ∞ ϑ) (hϑs : tsupport ϑ ⊆ Set.Icc (-4 : ℝ) 4)
    (a b : ℝ) (u v : ℝ → ℝ → ℂ)
    (hsm : ∀ t ∈ Set.Icc a b, ContDiff ℝ ∞ (u t) ∧ ContDiff ℝ ∞ (v t))
    (hsub : ∀ m, m ≤ 3 * j - 3 → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ t ∈ Set.Icc a b, ∀ x : ℝ,
      ‖iteratedDeriv m (u t) x‖ ≤ C * (1 + x ^ 2) ^ (ε / 2) ∧ ‖iteratedDeriv m (v t) x‖ ≤ C * (1 + x ^ 2) ^ (ε / 2)) :
    ∀ N : MvPolynomial (ℕ × Bool) ℂ, NonlinSupport j N → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
      ∀ L : ℝ, 1 ≤ L → ∀ t ∈ Set.Icc a b, ∀ θ : ℝ, θ ∈ Set.Icc (0 : ℝ) 1 → ∀ ν, ν + 2 ≤ 2 * j →
        ∀ b', b' ≤ j - 1 → ∀ x : ℝ,
          ‖iteratedDeriv b' (linCoef N (baseθ (truncL ϑ L (u t)) (truncL ϑ L (v t)) θ) ν) x‖ ≤ C * L ^ ε := by
  classical
  intro N hN ε hε
  obtain ⟨C0, d, hC0, hbound⟩ := linCoef_deriv_bound j hN
  obtain ⟨Ct, hCt, htr⟩ := jets_trunc_bound ϑ hϑ hϑs (3 * j - 3)
  set e : ℝ := ε / (d + 1) with he
  have he0 : 0 < e := by positivity
  have hed : e * d ≤ ε := by
    rw [he, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d), hε]
  have hex : ∀ m : ℕ, ∃ Cm : ℝ, 0 ≤ Cm ∧ (m ≤ 3 * j - 3 → ∀ t ∈ Set.Icc a b, ∀ x : ℝ,
      ‖iteratedDeriv m (u t) x‖ ≤ Cm * (1 + x ^ 2) ^ (e / 2) ∧ ‖iteratedDeriv m (v t) x‖ ≤ Cm * (1 + x ^ 2) ^ (e / 2)) := by
    intro m
    by_cases hm : m ≤ 3 * j - 3
    · obtain ⟨C, hC⟩ := hsub m hm e he0
      refine ⟨max C 0, le_max_right _ _, fun _ t ht x => ?_⟩
      have hp : 0 ≤ (1 + x ^ 2) ^ (e / 2) := by positivity
      exact ⟨(hC t ht x).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp),
        (hC t ht x).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp)⟩
    · exact ⟨0, le_rfl, fun h => absurd h hm⟩
  choose Cm hCm hCmb using hex
  set Cs : ℝ := ∑ m ∈ Finset.range (3 * j - 3 + 1), Cm m with hCs
  have hCs0 : 0 ≤ Cs := Finset.sum_nonneg fun m _ => hCm m
  set K' : ℝ := 1 + 3 * Ct * Cs * (17 : ℝ) ^ (e / 2) with hK'
  have hK'0 : 0 ≤ K' := by positivity
  refine ⟨C0 * K' ^ d, by positivity, fun L hL t ht θ hθ ν hν b' hb' x => ?_⟩
  have hL0 : 0 < L := by linarith
  have hLe : 1 ≤ L ^ e := Real.one_le_rpow hL he0.le
  obtain ⟨hut, hvt⟩ := hsm t ht
  set Bv : ℝ := Cs * ((17 : ℝ) ^ (e / 2) * L ^ e) with hBv
  have hBv0 : 0 ≤ Bv := by positivity
  have hbound_of : ∀ (g : ℝ → ℂ) (i : ℕ), i ≤ 3 * j - 3 →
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
  have hjb : ∀ x : ℝ, ∀ w : ℕ × Bool, w.1 ≤ 3 * j - 3 →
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

#print axioms KL_subpoly

/-- **`W_L` is subpolynomial**: the derivatives of `w = u − v` through order `3j−1` on `J × [−2L, 2L]` are `≤ C_ε L^ε`. -/
theorem WL_subpoly (j : ℕ) (a b : ℝ) (u v : ℝ → ℝ → ℂ)
    (hsm : ∀ t ∈ Set.Icc a b, ContDiff ℝ ∞ (u t) ∧ ContDiff ℝ ∞ (v t))
    (hsub : ∀ m, m ≤ 3 * j - 1 → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ t ∈ Set.Icc a b, ∀ x : ℝ,
      ‖iteratedDeriv m (u t) x‖ ≤ C * (1 + x ^ 2) ^ (ε / 2) ∧ ‖iteratedDeriv m (v t) x‖ ≤ C * (1 + x ^ 2) ^ (ε / 2)) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L → ∀ t ∈ Set.Icc a b, ∀ x : ℝ, |x| ≤ 2 * L →
      ∀ m, m ≤ 3 * j - 1 → ‖iteratedDeriv m (fun y => u t y - v t y) x‖ ≤ C * L ^ ε := by
  classical
  intro ε hε
  have hex : ∀ m : ℕ, ∃ Cm : ℝ, 0 ≤ Cm ∧ (m ≤ 3 * j - 1 → ∀ t ∈ Set.Icc a b, ∀ x : ℝ,
      ‖iteratedDeriv m (u t) x‖ ≤ Cm * (1 + x ^ 2) ^ (ε / 2) ∧ ‖iteratedDeriv m (v t) x‖ ≤ Cm * (1 + x ^ 2) ^ (ε / 2)) := by
    intro m
    by_cases hm : m ≤ 3 * j - 1
    · obtain ⟨C, hC⟩ := hsub m hm ε hε
      refine ⟨max C 0, le_max_right _ _, fun _ t ht x => ?_⟩
      have hp : 0 ≤ (1 + x ^ 2) ^ (ε / 2) := by positivity
      exact ⟨(hC t ht x).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp),
        (hC t ht x).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp)⟩
    · exact ⟨0, le_rfl, fun h => absurd h hm⟩
  choose Cm hCm hCmb using hex
  set Cs : ℝ := ∑ m ∈ Finset.range (3 * j - 1 + 1), Cm m with hCs
  have hCs0 : 0 ≤ Cs := Finset.sum_nonneg fun m _ => hCm m
  refine ⟨2 * Cs * (17 : ℝ) ^ (ε / 2), by positivity, fun L hL t ht x hx m hm => ?_⟩
  obtain ⟨hut, hvt⟩ := hsm t ht
  have hsub' : iteratedDeriv m (fun y => u t y - v t y) x = iteratedDeriv m (u t) x - iteratedDeriv m (v t) x := by
    have := iteratedDeriv_sub (n := m) (x := x) (contDiffAt_nat hut m x) (contDiffAt_nat hvt m x)
    exact this
  rw [hsub']
  have h4 : |x| ≤ 4 * L := by linarith [abs_nonneg x]
  have h2 := rpow_bound_L ε hε L x hL h4
  have h3 : Cm m ≤ Cs :=
    Finset.single_le_sum (f := Cm) (fun m _ => hCm m) (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
  have hb := hCmb m hm t ht x
  have hbd : ∀ z : ℝ, z ≤ Cm m * (1 + x ^ 2) ^ (ε / 2) → z ≤ Cs * ((17 : ℝ) ^ (ε / 2) * L ^ ε) := fun z hz =>
    hz.trans ((mul_le_mul_of_nonneg_left h2 (hCm m)).trans (mul_le_mul_of_nonneg_right h3 (by positivity)))
  calc _ ≤ ‖iteratedDeriv m (u t) x‖ + ‖iteratedDeriv m (v t) x‖ := norm_sub_le _ _
    _ ≤ Cs * ((17 : ℝ) ^ (ε / 2) * L ^ ε) + Cs * ((17 : ℝ) ^ (ε / 2) * L ^ ε) :=
        add_le_add (hbd _ hb.1) (hbd _ hb.2)
    _ = 2 * Cs * (17 : ℝ) ^ (ε / 2) * L ^ ε := by ring

#print axioms WL_subpoly

end NlsGge.InfiniteVolume.Hierarchy
