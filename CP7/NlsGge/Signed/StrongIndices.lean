import NlsGge.Signed.SymbolEstimates

/-!
# IN-STRONG-INDICES: strong coefficients in square-root windows

Target `NlsGge.Signed.strong_coefficients_in_sqrt_windows` (`thm:IN-STRONG-INDICES`), proved at the end
of this file.  Only direct dependency: `NlsGge/Signed/SymbolEstimates.lean` (IN-SYMBOL-ESTIMATES).
Route (report): the strong-coefficient set carries Poisson-weight mass `≥ κ₀ Z/(2B)`
(fixed polynomials are `o(F)`), Chebyshev leaves `≥ κ₀ Z/(4B)` in `|k-t| ≤ D₀√t`, every atom is
`≤ C t^{-1/2} Z`, and the windows come from `t_± = j ± 2D₀√j`.  No `sorry`.
-/
set_option autoImplicit false

noncomputable section

namespace NlsGge.Signed

open NlsGge.Weights Filter Topology Asymptotics


lemma weighted_le_si {w P g : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hg : ∀ j, 0 ≤ g j) (hw0 : ∀ j, 0 ≤ w j)
    (hwP : ∀ j, w j ≤ M * P j) (hs : Summable (fun j => g j * P j)) :
    Summable (fun j => g j * w j) ∧ ∑' j, g j * w j ≤ M * ∑' j, g j * P j := by
  have hle : ∀ j, g j * w j ≤ M * (g j * P j) := fun j => by
    calc g j * w j ≤ g j * (M * P j) := mul_le_mul_of_nonneg_left (hwP j) (hg j)
      _ = _ := by ring
  have hsm : Summable (fun j => g j * w j) :=
    Summable.of_nonneg_of_le (fun j => mul_nonneg (hg j) (hw0 j)) hle (hs.mul_left M)
  refine ⟨hsm, ?_⟩
  have := Summable.tsum_le_tsum hle hsm (hs.mul_left M)
  rwa [tsum_mul_left] at this

/-- mass of strong coefficients in the central window, at the level of Poisson weights -/
lemma central_strong_mass {p : ℝ} (hp : 1 ≤ p) {B κ₀ : ℝ} (hB : 0 < B) (hκ₀ : 0 < κ₀) :
    ∃ D₀ ε₀ : ℝ, 0 < D₀ ∧ 0 < ε₀ ∧ ∀ t : ℝ, 4 ≤ t → ∀ c : ℕ → ℝ,
      (∀ k, 0 ≤ c k ∧ c k ≤ B) → κ₀ * poissonPowSum p t ≤ ∑' k, c k * poissonTerm t k ^ p →
      ∃ T : Finset ℕ, (∀ k ∈ T, κ₀ / 2 ≤ c k ∧ |(k : ℝ) - t| ≤ D₀ * Real.sqrt t) ∧
        ε₀ * Real.sqrt t ≤ (T.card : ℝ) := by
  obtain ⟨K, hK, hKsup⟩ := poissonTerm_rpow_le_sup hp
  obtain ⟨cl, hcl, hlow⟩ := poissonPowSum_lower hp
  obtain ⟨C0, hC0, hsup⟩ := poisson_uniform_upper
  set D₀ : ℝ := Real.sqrt (4 * B * K / (cl * κ₀)) with hD₀
  have hD₀pos : 0 < D₀ := Real.sqrt_pos.2 (by positivity)
  have hD₀sq : D₀ ^ 2 = 4 * B * K / (cl * κ₀) := Real.sq_sqrt (by positivity)
  refine ⟨D₀, κ₀ * cl / (4 * B * C0 ^ p), hD₀pos, by positivity, fun t ht c hc hcw => ?_⟩
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have hsq : 0 < Real.sqrt t := Real.sqrt_pos.2 ht0
  have hsqsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0.le
  set s : ℝ := (p - 1) / 2 with hs
  set w : ℕ → ℝ := fun k => poissonTerm t k ^ p with hw
  have hw0 : ∀ k, 0 ≤ w k := fun k => Real.rpow_nonneg (poissonTerm_nonneg t ht0.le k) p
  have hwS : Summable w := poissonPow_summable hp ht0.le
  set Z := poissonPowSum p t with hZ
  have hZeq : ∑' k, w k = Z := rfl
  have hZpos : 0 < Z := lt_of_lt_of_le (Real.exp_pos _) (poissonPowSum_ge_exp hp ht0.le)
  have hZge : cl * t ^ (-s) ≤ Z := hlow t ht
  set M : ℝ := K * t ^ (-s) with hM
  have hM0 : 0 ≤ M := by positivity
  have hMZ : M ≤ K / cl * Z := by
    have : t ^ (-s) ≤ Z / cl := by rw [le_div_iff₀ hcl]; linarith
    calc M = K * t ^ (-s) := rfl
      _ ≤ K * (Z / cl) := mul_le_mul_of_nonneg_left this hK.le
      _ = K / cl * Z := by ring
  have hwP : ∀ k, w k ≤ M * poissonTerm t k := fun k => hKsup t ht1 k
  -- Chebyshev ingredient
  have h2 := poissonTerm_centeredSecondMoment_hasSum t ht0.le
  obtain ⟨hS2s, hS2⟩ := weighted_le_si (g := fun j : ℕ => ((j : ℝ) - t) ^ 2) hM0
    (fun j => sq_nonneg _) hw0 hwP h2.summable
  rw [h2.tsum_eq] at hS2
  -- the finite set
  set N : ℕ := ⌈t + D₀ * Real.sqrt t⌉₊ + 1 with hN
  set T : Finset ℕ := (Finset.range N).filter
    (fun k => κ₀ / 2 ≤ c k ∧ |(k : ℝ) - t| ≤ D₀ * Real.sqrt t) with hT
  have hTmem : ∀ k ∈ T, κ₀ / 2 ≤ c k ∧ |(k : ℝ) - t| ≤ D₀ * Real.sqrt t := fun k hk =>
    (Finset.mem_filter.1 hk).2
  refine ⟨T, hTmem, ?_⟩
  -- pointwise inequalities
  have hB0 : 0 ≤ B := hB.le
  set a : ℕ → ℝ := fun k => if κ₀ / 2 ≤ c k then 1 else 0 with ha
  have hcle : ∀ k, c k * w k ≤ B * (a k * w k) + (κ₀ / 2) * w k := by
    intro k
    by_cases hk : κ₀ / 2 ≤ c k
    · simp only [ha, if_pos hk, one_mul]
      have := mul_le_mul_of_nonneg_right (hc k).2 (hw0 k)
      have : 0 ≤ (κ₀ / 2) * w k := mul_nonneg (by positivity) (hw0 k)
      nlinarith [mul_le_mul_of_nonneg_right (hc k).2 (hw0 k)]
    · simp only [ha, if_neg hk, zero_mul, mul_zero, zero_add]
      exact mul_le_mul_of_nonneg_right (not_le.1 hk).le (hw0 k)
  have hD₀t : 0 < D₀ ^ 2 * t := by positivity
  have hale : ∀ k, a k * w k ≤ (if k ∈ T then w k else 0) +
      (1 / (D₀ ^ 2 * t)) * (((k : ℝ) - t) ^ 2 * w k) := by
    intro k
    have hcheb : 0 ≤ (1 / (D₀ ^ 2 * t)) * (((k : ℝ) - t) ^ 2 * w k) := by
      have := hw0 k; positivity
    by_cases hk : κ₀ / 2 ≤ c k
    · simp only [ha, if_pos hk, one_mul]
      by_cases hkT : k ∈ T
      · rw [if_pos hkT]; linarith
      · rw [if_neg hkT, zero_add]
        -- k is far from t
        have hfar : D₀ * Real.sqrt t < |(k : ℝ) - t| := by
          by_contra hnear
          rw [not_lt] at hnear
          apply hkT
          rw [hT, Finset.mem_filter, Finset.mem_range]
          refine ⟨?_, hk, hnear⟩
          have h1 : (k : ℝ) ≤ t + D₀ * Real.sqrt t := by
            have := (abs_le.1 hnear).2; linarith
          have h2 : t + D₀ * Real.sqrt t ≤ (⌈t + D₀ * Real.sqrt t⌉₊ : ℝ) := Nat.le_ceil _
          have : (k : ℝ) < (N : ℝ) := by rw [hN]; push_cast; linarith
          exact_mod_cast this
        have hsq2 : D₀ ^ 2 * t ≤ ((k : ℝ) - t) ^ 2 := by
          have : (D₀ * Real.sqrt t) ^ 2 ≤ |(k : ℝ) - t| ^ 2 :=
            pow_le_pow_left₀ (by positivity) hfar.le 2
          rw [sq_abs, mul_pow, Real.sq_sqrt ht0.le] at this
          exact this
        calc w k = (1 / (D₀ ^ 2 * t)) * ((D₀ ^ 2 * t) * w k) := by field_simp
          _ ≤ (1 / (D₀ ^ 2 * t)) * (((k : ℝ) - t) ^ 2 * w k) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq2 (hw0 k)) (by positivity)
    · simp only [ha, if_neg hk, zero_mul]
      have : 0 ≤ (if k ∈ T then w k else 0) := by split_ifs; exact hw0 k; exact le_rfl
      linarith
  -- summations
  have hcw_s : Summable (fun k => c k * w k) := by
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (hc k).1 (hw0 k))
      (fun k => mul_le_mul_of_nonneg_right (hc k).2 (hw0 k)) (hwS.mul_left B)
  have haw_s : Summable (fun k => a k * w k) := by
    refine Summable.of_nonneg_of_le
      (fun k => mul_nonneg (by simp only [ha]; split_ifs <;> norm_num) (hw0 k))
      (fun k => ?_) hwS
    simp only [ha]; split_ifs
    · rw [one_mul]
    · rw [zero_mul]; exact hw0 k
  have hTs : Summable (fun k : ℕ => if k ∈ T then w k else 0) :=
    summable_of_ne_finset_zero (s := T) fun k hk => by simp [hk]
  have hTsum : ∑' k : ℕ, (if k ∈ T then w k else 0) = ∑ k ∈ T, w k := by
    rw [tsum_eq_sum (s := T) (fun k hk => by simp [hk])]
    exact Finset.sum_congr rfl fun k hk => by simp [hk]
  have hcheb_s : Summable (fun k : ℕ => (1 / (D₀ ^ 2 * t)) * (((k : ℝ) - t) ^ 2 * w k)) :=
    hS2s.mul_left _
  -- (i) B Σ a w ≥ κ₀ Z / 2
  have hAmass : κ₀ / 2 * Z ≤ B * ∑' k, a k * w k := by
    have h1 := Summable.tsum_le_tsum hcle hcw_s (((haw_s.mul_left B).add (hwS.mul_left (κ₀ / 2))))
    rw [Summable.tsum_add (haw_s.mul_left B) (hwS.mul_left (κ₀ / 2)), tsum_mul_left, tsum_mul_left,
      hZeq] at h1
    have := hcw
    simp only [hw] at h1 ⊢
    nlinarith
  -- (ii) Σ a w ≤ Σ_T w + (1/(D₀² t)) Σ (k-t)² w
  have hAle : ∑' k, a k * w k ≤ ∑ k ∈ T, w k + (1 / (D₀ ^ 2 * t)) * ∑' k : ℕ, ((k : ℝ) - t) ^ 2 * w k := by
    have h1 := Summable.tsum_le_tsum hale haw_s (hTs.add hcheb_s)
    rw [Summable.tsum_add hTs hcheb_s, hTsum, tsum_mul_left] at h1
    exact h1
  have hcheb_val : (1 / (D₀ ^ 2 * t)) * ∑' k : ℕ, ((k : ℝ) - t) ^ 2 * w k ≤ κ₀ / (4 * B) * Z := by
    have h1 : (1 / (D₀ ^ 2 * t)) * ∑' k : ℕ, ((k : ℝ) - t) ^ 2 * w k ≤ (1 / (D₀ ^ 2 * t)) * (M * t) :=
      mul_le_mul_of_nonneg_left hS2 (by positivity)
    have h2 : (1 / (D₀ ^ 2 * t)) * (M * t) = M / D₀ ^ 2 := by field_simp
    have h3 : M / D₀ ^ 2 ≤ (K / cl * Z) / D₀ ^ 2 :=
      div_le_div_of_nonneg_right hMZ (by positivity)
    have h4 : (K / cl * Z) / D₀ ^ 2 = κ₀ / (4 * B) * Z := by
      rw [hD₀sq]; field_simp
    linarith
  have hTmass : κ₀ / (4 * B) * Z ≤ ∑ k ∈ T, w k := by
    have h1 : κ₀ / 2 * Z / B ≤ ∑' k, a k * w k := by
      rw [div_le_iff₀ hB]; linarith
    have h2 : κ₀ / (4 * B) * Z + κ₀ / (4 * B) * Z = κ₀ / 2 * Z / B := by field_simp; ring
    linarith
  -- atoms
  have hatom : ∀ k, w k ≤ (C0 ^ p / cl) * (t ^ (-(1 / 2 : ℝ))) * Z := by
    intro k
    have hP : poissonTerm t k ≤ C0 * t ^ (-1 / 2 : ℝ) := hsup t ht1 k
    have hP0 := poissonTerm_nonneg t ht0.le k
    have h1 : poissonTerm t k ^ p ≤ (C0 * t ^ (-1 / 2 : ℝ)) ^ p :=
      Real.rpow_le_rpow hP0 hP (by linarith)
    have h2 : (C0 * t ^ (-1 / 2 : ℝ)) ^ p = C0 ^ p * (t ^ (-(1 / 2 : ℝ)) * t ^ (-s)) := by
      rw [Real.mul_rpow hC0.le (Real.rpow_nonneg ht0.le _), ← Real.rpow_mul ht0.le]
      congr 2
      rw [← Real.rpow_add ht0]; congr 1; rw [hs]; ring
    have h3 : t ^ (-s) ≤ Z / cl := by rw [le_div_iff₀ hcl]; linarith
    calc w k = poissonTerm t k ^ p := rfl
      _ ≤ C0 ^ p * (t ^ (-(1 / 2 : ℝ)) * t ^ (-s)) := h1.trans h2.le
      _ ≤ C0 ^ p * (t ^ (-(1 / 2 : ℝ)) * (Z / cl)) := by gcongr
      _ = (C0 ^ p / cl) * (t ^ (-(1 / 2 : ℝ))) * Z := by ring
  have hTle : ∑ k ∈ T, w k ≤ (T.card : ℝ) * ((C0 ^ p / cl) * (t ^ (-(1 / 2 : ℝ))) * Z) := by
    calc ∑ k ∈ T, w k ≤ ∑ _k ∈ T, ((C0 ^ p / cl) * (t ^ (-(1 / 2 : ℝ))) * Z) :=
          Finset.sum_le_sum fun k _ => hatom k
      _ = _ := by simp
  have hsqinv : t ^ (-(1 / 2 : ℝ)) = (Real.sqrt t)⁻¹ := by
    rw [Real.rpow_neg ht0.le, Real.sqrt_eq_rpow]
  rw [hsqinv] at hTle
  have hC0p : 0 < C0 ^ p := Real.rpow_pos_of_pos hC0 _
  -- conclude
  have hfin : κ₀ / (4 * B) * Z ≤ (T.card : ℝ) * ((C0 ^ p / cl) * (Real.sqrt t)⁻¹ * Z) :=
    hTmass.trans hTle
  rw [show (T.card : ℝ) * ((C0 ^ p / cl) * (Real.sqrt t)⁻¹ * Z) =
      ((T.card : ℝ) * (C0 ^ p / cl) / Real.sqrt t) * Z by ring] at hfin
  have hfin2 := le_of_mul_le_mul_right hfin hZpos
  rw [le_div_iff₀ hsq] at hfin2
  have : κ₀ * cl / (4 * B * C0 ^ p) * Real.sqrt t ≤ (T.card : ℝ) := by
    have h5 : κ₀ / (4 * B) * Real.sqrt t ≤ (T.card : ℝ) * (C0 ^ p / cl) := hfin2
    have h6 : κ₀ * cl / (4 * B * C0 ^ p) * Real.sqrt t =
        (κ₀ / (4 * B) * Real.sqrt t) / (C0 ^ p / cl) := by field_simp
    rw [h6, div_le_iff₀ (by positivity)]
    exact h5
  exact this



lemma evenSeries_eq_exp_mul_si {p b : ℝ} (hp : 0 < p) (hb : 0 < b) (c : ℕ → ℝ) {u : ℝ}
    (hu : 0 ≤ u) :
    evenSeries (fun j => c j * factorialWeight p b j) u =
      Real.exp (p * (b * u) ^ (2 / p)) *
        ∑' j : ℕ, c j * poissonTerm ((b * u) ^ (2 / p)) j ^ p := by
  unfold evenSeries
  rw [← tsum_mul_left]
  refine tsum_congr fun j => ?_
  have hid := factorialWeight_mul_pow_eq hp hb u j
  rw [abs_of_nonneg hu] at hid
  calc c j * factorialWeight p b j * u ^ (2 * j) = c j * (factorialWeight p b j * u ^ (2 * j)) := by ring
    _ = _ := by rw [hid]; ring

/-- the tail-weight lower bound at the level of Poisson weights -/
lemma tail_weight_lower {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {β : ℕ → ℝ} {B κ R : ℝ}
    (hbound : ∀ j, |β j| ≤ B * factorialWeight p b j) (hκ : 0 < κ)
    (hlow : ∀ r : ℝ, R ≤ |r| → κ * factorialSymbol p b r ≤ evenSeries β r) (J : ℕ) :
    ∃ T1 : ℝ, ∀ t : ℝ, T1 ≤ t →
      (κ / 2) * poissonPowSum p t ≤
        ∑' k : ℕ, (if J ≤ k then |β k| / factorialWeight p b k else 0) * poissonTerm t k ^ p := by
  have hp0 : 0 < p := by linarith
  have hωpos : ∀ j, 0 < factorialWeight p b j := fun j => factorialWeight_pos hb j
  set Q : Polynomial ℝ := ∑ k ∈ Finset.range J, Polynomial.C (β k) * Polynomial.X ^ (2 * k) with hQ
  have hQeval : ∀ r : ℝ, Q.eval r = ∑ k ∈ Finset.range J, β k * r ^ (2 * k) := by
    intro r; simp [hQ, Polynomial.eval_finset_sum]
  have hlittle := polynomial_isLittleO_factorialSymbol hp hb Q
  have hev := (hlittle.def (half_pos hκ)).filter_mono atTop_le_cocompact
  obtain ⟨R3, hR3⟩ := eventually_atTop.1 hev
  set R4 : ℝ := max (max R R3) 0 with hR4
  have hR40 : 0 ≤ R4 := le_max_right _ _
  refine ⟨(b * R4) ^ (2 / p), fun t ht => ?_⟩
  have ht0 : 0 ≤ t := (Real.rpow_nonneg (by positivity) _).trans ht
  set u : ℝ := t ^ (p / 2) / b with hu
  have hbu : b * u = t ^ (p / 2) := by rw [hu]; field_simp
  have hu0 : 0 ≤ u := by positivity
  have htu : (b * u) ^ (2 / p) = t := by
    rw [hbu, ← Real.rpow_mul ht0, show p / 2 * (2 / p) = 1 by field_simp, Real.rpow_one]
  have huR4 : R4 ≤ u := by
    have h1 : ((b * R4) ^ (2 / p)) ^ (p / 2) ≤ t ^ (p / 2) :=
      Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) ht (by positivity)
    rw [← Real.rpow_mul (by positivity), show 2 / p * (p / 2) = 1 by field_simp, Real.rpow_one] at h1
    rw [hu, le_div_iff₀ hb]; linarith
  have huR : R ≤ |u| := by
    rw [abs_of_nonneg hu0]; exact ((le_max_left _ _).trans (le_max_left _ _)).trans huR4
  have huR3 : R3 ≤ u := ((le_max_right _ _).trans (le_max_left _ _)).trans huR4
  have hF := hlow u huR
  have hQle := hR3 u huR3
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hQeval] at hQle
  have hFnn : 0 ≤ factorialSymbol p b u := by
    have := Real.exp_pos (p * (b * u) ^ (2 / p))
    rw [factorialSymbol_eq_exp_mul_tsum hp0 hb u, abs_of_nonneg hu0]
    exact mul_nonneg this.le (tsum_nonneg fun j => Real.rpow_nonneg (poissonTerm_nonneg _ (Real.rpow_nonneg (by positivity) _) j) p)
  -- W(u) ≤ Q(u) + Σ c̃ ω u^{2k}
  have hB0 : 0 ≤ B := by
    have := (abs_nonneg (β 0)).trans (hbound 0)
    rw [factorialWeight_zero, mul_one] at this; exact this
  set ct : ℕ → ℝ := fun k => if J ≤ k then |β k| / factorialWeight p b k else 0 with hct
  have hct0 : ∀ k, 0 ≤ ct k := fun k => by
    simp only [hct]; split_ifs
    · exact div_nonneg (abs_nonneg _) (hωpos k).le
    · exact le_rfl
  have hctB : ∀ k, ct k ≤ B := fun k => by
    simp only [hct]; split_ifs
    · rw [div_le_iff₀ (hωpos k)]; exact hbound k
    · exact hB0
  have hctJ : ∀ k, k < J → ct k = 0 := fun k hk => by
    simp only [hct]; rw [if_neg (by omega)]
  have hctω : ∀ k, J ≤ k → ct k * factorialWeight p b k = |β k| := fun k hk => by
    simp only [hct]; rw [if_pos hk]; exact div_mul_cancel₀ _ (hωpos k).ne'
  set f : ℕ → ℝ := fun k => β k * u ^ (2 * k) with hf
  set g : ℕ → ℝ := fun k => ct k * factorialWeight p b k * u ^ (2 * k) with hg
  have hu2 : ∀ k, 0 ≤ u ^ (2 * k) := fun k => pow_nonneg hu0 _
  have hg0 : ∀ k, 0 ≤ g k := fun k => by
    have := hct0 k; have := (hωpos k).le; have := hu2 k; positivity
  have hfS : Summable f := evenSeries_summable_of_bound hp0 hbound u
  have hgS : Summable g := by
    refine ((factorialSymbol_summable hp0 b u).mul_left B).of_nonneg_of_le hg0 fun k => ?_
    simp only [hg]
    calc ct k * factorialWeight p b k * u ^ (2 * k) ≤ B * factorialWeight p b k * u ^ (2 * k) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hctB k) (hωpos k).le) (hu2 k)
      _ = _ := by ring
  have hW : evenSeries β u = ∑ k ∈ Finset.range J, f k + ∑' i, f (i + J) :=
    (hfS.sum_add_tsum_nat_add J).symm
  have hG : ∑' k, g k = ∑' i, g (i + J) := by
    have := hgS.sum_add_tsum_nat_add J
    have h0 : ∑ k ∈ Finset.range J, g k = 0 :=
      Finset.sum_eq_zero fun k hk => by
        have := hctJ k (Finset.mem_range.1 hk)
        simp [hg, this]
    rw [h0, zero_add] at this
    exact this.symm
  have htail : ∑' i, f (i + J) ≤ ∑' i, g (i + J) := by
    refine Summable.tsum_le_tsum (fun i => ?_) ((summable_nat_add_iff J).2 hfS)
      ((summable_nat_add_iff J).2 hgS)
    have hJ : J ≤ i + J := by omega
    simp only [hf, hg]
    rw [hctω _ hJ]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (hu2 _)
  have hGeq : ∑' k, g k = Real.exp (p * t) * ∑' k : ℕ, ct k * poissonTerm t k ^ p := by
    have := evenSeries_eq_exp_mul_si hp0 hb ct hu0
    rw [htu] at this
    exact this
  have hFeq : factorialSymbol p b u = Real.exp (p * t) * poissonPowSum p t := by
    have := factorialSymbol_eq_exp_mul_tsum hp0 hb u
    rw [abs_of_nonneg hu0, htu] at this
    exact this
  have hQu : |∑ k ∈ Finset.range J, β k * u ^ (2 * k)| ≤ κ / 2 * factorialSymbol p b u := by
    rw [abs_of_nonneg hFnn] at hQle
    exact hQle
  have hmain : κ / 2 * factorialSymbol p b u ≤ ∑' k, g k := by
    have h1 : κ * factorialSymbol p b u ≤ ∑ k ∈ Finset.range J, f k + ∑' i, g (i + J) := by
      calc κ * factorialSymbol p b u ≤ evenSeries β u := hF
        _ = ∑ k ∈ Finset.range J, f k + ∑' i, f (i + J) := hW
        _ ≤ _ := by gcongr
    have h2 : ∑ k ∈ Finset.range J, f k ≤ κ / 2 * factorialSymbol p b u :=
      (le_abs_self _).trans hQu
    rw [hG]; linarith
  rw [hFeq, hGeq] at hmain
  have hE := Real.exp_pos (p * t)
  have : Real.exp (p * t) * (κ / 2 * poissonPowSum p t) ≤
      Real.exp (p * t) * ∑' k : ℕ, ct k * poissonTerm t k ^ p := by
    calc _ = κ / 2 * (Real.exp (p * t) * poissonPowSum p t) := by ring
      _ ≤ _ := hmain
  exact le_of_mul_le_mul_left this hE


/-- membership facts for a strong index -/
lemma strong_index_facts {p b : ℝ} (hb : 0 < b) {β : ℕ → ℝ} {κ : ℝ} (hκ : 0 < κ) (J k : ℕ)
    (hk : κ / 2 / 2 ≤ (if J ≤ k then |β k| / factorialWeight p b k else 0)) :
    J ≤ k ∧ κ / 4 ≤ |β k| / factorialWeight p b k := by
  by_cases hJ : J ≤ k
  · rw [if_pos hJ] at hk
    exact ⟨hJ, by linarith⟩
  · rw [if_neg hJ] at hk
    exfalso
    linarith

/-- `thm:IN-STRONG-INDICES`. -/
theorem strong_coefficients_in_sqrt_windows {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    {β : ℕ → ℝ} (hβ : IsAdmissible p b β) (J : ℕ) :
    ∃ D δ₀ δ ε : ℝ, 0 < D ∧ 0 < δ₀ ∧ 0 < δ ∧ 0 < ε ∧ ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j →
      -- lower window [j - D√j, j - δ₀√j]
      (∃ T : Finset ℕ,
        (∀ k ∈ T, J ≤ k ∧ δ ≤ |β k| / factorialWeight p b k ∧
          (j : ℝ) - D * Real.sqrt j ≤ k ∧ (k : ℝ) ≤ (j : ℝ) - δ₀ * Real.sqrt j) ∧
        ε * Real.sqrt j ≤ (T.card : ℝ)) ∧
      -- upper window [j + δ₀√j, j + D√j]
      (∃ T : Finset ℕ,
        (∀ k ∈ T, J ≤ k ∧ δ ≤ |β k| / factorialWeight p b k ∧
          (j : ℝ) + δ₀ * Real.sqrt j ≤ k ∧ (k : ℝ) ≤ (j : ℝ) + D * Real.sqrt j) ∧
        ε * Real.sqrt j ≤ (T.card : ℝ)) := by
  obtain ⟨B, κ, R, hB, hκ, hR, hbound, hlow⟩ := hβ
  have hp1 : 1 ≤ p := by linarith
  have hωpos : ∀ j, 0 < factorialWeight p b j := fun j => factorialWeight_pos hb j
  have hB0 : 0 ≤ B := hB.le
  have hcB : ∀ k, 0 ≤ (if J ≤ k then |β k| / factorialWeight p b k else 0) ∧
      (if J ≤ k then |β k| / factorialWeight p b k else 0) ≤ B := by
    intro k
    by_cases hk : J ≤ k
    · rw [if_pos hk]
      exact ⟨div_nonneg (abs_nonneg _) (hωpos k).le,
        by rw [div_le_iff₀ (hωpos k)]; exact hbound k⟩
    · rw [if_neg hk]; exact ⟨le_rfl, hB0⟩
  obtain ⟨D₀, ε₀, hD₀, hε₀, hcen⟩ := central_strong_mass hp1 hB (half_pos hκ)
  obtain ⟨T1, hT1⟩ := tail_weight_lower hp hb hbound hκ hlow J
  refine ⟨4 * D₀, D₀ / 2, κ / 4, ε₀ / 2, by positivity, by positivity, by positivity,
    by positivity, ⌈max (16 * D₀ ^ 2) (max (2 * max T1 4) ((8 * D₀ / 5) ^ 2))⌉₊, fun j hj => ?_⟩
  have hjr : max (16 * D₀ ^ 2) (max (2 * max T1 4) ((8 * D₀ / 5) ^ 2)) ≤ (j : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hj)
  have h16 : 16 * D₀ ^ 2 ≤ (j : ℝ) := (le_max_left _ _).trans hjr
  have h2T : 2 * max T1 4 ≤ (j : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hjr
  have h85 : (8 * D₀ / 5) ^ 2 ≤ (j : ℝ) := ((le_max_right _ _).trans (le_max_right _ _)).trans hjr
  have hj8 : (8 : ℝ) ≤ j := by
    have : (4 : ℝ) ≤ max T1 4 := le_max_right _ _
    linarith
  have hj0 : (0 : ℝ) < j := by linarith
  set x : ℝ := Real.sqrt (j : ℝ) with hx
  have hx0 : 0 < x := Real.sqrt_pos.2 hj0
  have hxx : x * x = (j : ℝ) := Real.mul_self_sqrt hj0.le
  have hx4 : 4 * D₀ ≤ x := by
    rw [hx]; exact (Real.le_sqrt' (by positivity)).2 (by nlinarith)
  have hx85 : 8 * D₀ / 5 ≤ x := by
    rw [hx]; exact (Real.le_sqrt' (by positivity)).2 (by simpa using h85)
  have hDx : 0 ≤ D₀ * x := by positivity
  have hmaxT : max T1 4 ≤ (j : ℝ) / 2 := by linarith
  have hT1j : T1 ≤ (j : ℝ) / 2 := (le_max_left _ _).trans hmaxT
  have h4j : (4 : ℝ) ≤ (j : ℝ) / 2 := (le_max_right _ _).trans hmaxT
  refine ⟨?_, ?_⟩
  · -- lower window
    set tm : ℝ := (j : ℝ) - 2 * D₀ * x with htm
    have htm_ge : (j : ℝ) / 2 ≤ tm := by
      rw [htm]; nlinarith
    obtain ⟨T, hTm, hcard⟩ := hcen tm (by linarith) _ hcB (hT1 tm (by linarith))
    refine ⟨T, fun k hk => ?_, ?_⟩
    · obtain ⟨hkc, habs⟩ := hTm k hk
      obtain ⟨hJk, hδ⟩ := strong_index_facts hb hκ J k hkc
      have hsqm : Real.sqrt tm ≤ x := Real.sqrt_le_sqrt (by rw [htm]; nlinarith)
      have h1 : |(k : ℝ) - tm| ≤ D₀ * x :=
        habs.trans (mul_le_mul_of_nonneg_left hsqm hD₀.le)
      obtain ⟨h2, h3⟩ := abs_le.1 h1
      refine ⟨hJk, hδ, ?_, ?_⟩
      · rw [htm] at h2; nlinarith
      · rw [htm] at h3; nlinarith
    · have hs : x / 2 ≤ Real.sqrt tm := by
        exact (Real.le_sqrt' (by positivity)).2 (by nlinarith)
      calc ε₀ / 2 * x = ε₀ * (x / 2) := by ring
        _ ≤ ε₀ * Real.sqrt tm := mul_le_mul_of_nonneg_left hs hε₀.le
        _ ≤ _ := hcard
  · -- upper window
    set tp : ℝ := (j : ℝ) + 2 * D₀ * x with htp
    have htp_ge : (j : ℝ) ≤ tp := by rw [htp]; linarith [hDx]
    obtain ⟨T, hTm, hcard⟩ := hcen tp (by linarith) _ hcB (hT1 tp (by linarith))
    have hsqp : Real.sqrt tp ≤ 3 * x / 2 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      rw [htp]
      have h := mul_le_mul_of_nonneg_left hx85 hx0.le
      have h9 : (3 * x / 2) ^ 2 = 9 / 4 * (x * x) := by ring
      rw [h9]
      linarith [hxx]
    refine ⟨T, fun k hk => ?_, ?_⟩
    · obtain ⟨hkc, habs⟩ := hTm k hk
      obtain ⟨hJk, hδ⟩ := strong_index_facts hb hκ J k hkc
      have h1 : |(k : ℝ) - tp| ≤ D₀ * (3 * x / 2) :=
        habs.trans (mul_le_mul_of_nonneg_left hsqp hD₀.le)
      obtain ⟨h2, h3⟩ := abs_le.1 h1
      refine ⟨hJk, hδ, ?_, ?_⟩
      · rw [htp] at h2; linarith
      · rw [htp] at h3; linarith
    · have hs : x ≤ Real.sqrt tp := by
        rw [hx]; exact Real.sqrt_le_sqrt htp_ge
      have hεx := mul_pos hε₀ hx0
      calc ε₀ / 2 * x ≤ ε₀ * x := by linarith
        _ ≤ ε₀ * Real.sqrt tp := mul_le_mul_of_nonneg_left hs hε₀.le
        _ ≤ _ := hcard

end NlsGge.Signed
