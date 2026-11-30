import Mathlib

/-!
# HI-01 generic helper (hard-chain, round 49): the exponent arithmetic `∫_J λ_L = o(H)` of `proof:HI-01`


`0 < κ < 1`, `X_L ≥ 1` on `J`, `∫_J X_L ≤ K L^q` (`1 ≤ q < 2`), and `C_L` subpolynomial,
`λ_L = C_L[1 + √X_L/S((1+log X_L)^{2d} + H^{2d}) + L^{-1}e^{-(1−κ)H}]` satisfies `(1/H)∫_J λ_L → 0`.

Steps as in the source: `√X(1+log X)^{2d} ≤ C X^a` for `X ≥ 1`, `1/2 < a < 1/q`; the moments `∫_J X^a`,
`∫_J √X` are controlled through `∫_J X` — here by the weighted AM–GM inequality
`x^p ≤ τ^p(p x/τ + 1 − p)` (the source uses Hölder/concavity of `s^a` and Cauchy–Schwarz; same estimate
`O(L^{qa})`, `O(L^{q/2})`, recorded for review); then the three exponents
`−γ, qa − 1, q/2 − 1 + 2dγ` (and `−1 − γ`) are negative and absorb `C_L ≤ C_ε L^ε`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set

namespace NlsGge.InfiniteVolume.Hierarchy.UniquenessGeneric

/-- `(1 + log X)^{2d} ≤ C X^η` for `X ≥ 1` -/
theorem one_add_log_pow_le (d : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℝ, 1 ≤ X → (1 + Real.log X) ^ (2 * d) ≤ C * X ^ η := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · refine ⟨1, zero_le_one, fun X hX => ?_⟩
    subst hd
    simp only [mul_zero, pow_zero, one_mul]
    exact Real.one_le_rpow hX hη.le
  set η' : ℝ := η / (2 * d) with hη'
  have hd' : (0 : ℝ) < 2 * d := by positivity
  have hη'0 : 0 < η' := div_pos hη hd'
  refine ⟨(1 + 1 / η') ^ (2 * d), by positivity, fun X hX => ?_⟩
  have hX0 : 0 ≤ X := le_trans zero_le_one hX
  have hlog := Real.log_le_rpow_div hX0 hη'0
  have h1 : 1 ≤ X ^ η' := Real.one_le_rpow hX hη'0.le
  have hb : 1 + Real.log X ≤ (1 + 1 / η') * X ^ η' := by
    have : X ^ η' / η' = 1 / η' * X ^ η' := by ring
    nlinarith [one_div_pos.mpr hη'0]
  have hl0 : 0 ≤ 1 + Real.log X := by linarith [Real.log_nonneg hX]
  calc (1 + Real.log X) ^ (2 * d) ≤ ((1 + 1 / η') * X ^ η') ^ (2 * d) :=
        pow_le_pow_left₀ hl0 hb _
    _ = (1 + 1 / η') ^ (2 * d) * X ^ η := by
        rw [mul_pow, ← Real.rpow_mul_natCast hX0]
        congr 2
        rw [hη']; push_cast; field_simp

/-- weighted AM–GM: `x^p ≤ τ^p (p x/τ + 1 − p)` -/
theorem rpow_le_affine {x τ p : ℝ} (hx : 0 ≤ x) (hτ : 0 < τ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    x ^ p ≤ τ ^ p * (p * (x / τ) + (1 - p)) := by
  have h := Real.geom_mean_le_arith_mean2_weighted hp0 (sub_nonneg.mpr hp1) (div_nonneg hx hτ.le)
    zero_le_one (by ring)
  rw [Real.one_rpow, mul_one, mul_one] at h
  calc x ^ p = τ ^ p * (x / τ) ^ p := by
        rw [Real.div_rpow hx hτ.le, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hτ p).ne']
    _ ≤ τ ^ p * (p * (x / τ) + (1 - p)) :=
        mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hτ.le p)

theorem tendsto_natCast_rpow_neg {e : ℝ} (he : e < 0) :
    Tendsto (fun L : ℕ => (L : ℝ) ^ e) atTop (𝓝 0) := by
  have := (tendsto_rpow_neg_atTop (y := -e) (by linarith)).comp tendsto_natCast_atTop_atTop
  simpa [Function.comp_def] using this

/-- the coefficient of the regularized Grönwall inequality is `o(H)` -/
theorem lambda_integral_div_tendsto {q : ℝ} (hq1 : 1 ≤ q) (hq2 : q < 2) {d : ℕ} {γ κ a b K : ℝ}
    (hγ : 0 < γ) (hγq : γ < (2 - q) / (4 * d)) (hκ : κ < 1) (hab : a < b) (hK : 0 < K)
    (X : ℕ → ℝ → ℝ) (hX1 : ∀ L t, t ∈ Icc a b → 1 ≤ X L t) (hXi : ∀ L, IntegrableOn (X L) (Icc a b))
    (L0 : ℕ) (hXb : ∀ L, L0 ≤ L → ∫ t in Icc a b, X L t ≤ K * (L : ℝ) ^ q)
    (C : ℕ → ℝ) (hC0 : ∀ L, 0 ≤ C L)
    (hCsub : ∀ ε : ℝ, 0 < ε → ∃ Kε : ℝ, ∀ L : ℕ, 1 ≤ L → C L ≤ Kε * (L : ℝ) ^ ε) :
    Tendsto (fun L : ℕ => (∫ t in Icc a b, C L * (1 + Real.sqrt (X L t) / (L : ℝ) ^ (1 - γ) *
        ((1 + Real.log (X L t)) ^ (2 * d) + ((L : ℝ) ^ γ) ^ (2 * d)) +
        (L : ℝ)⁻¹ * Real.exp (-(1 - κ) * (L : ℝ) ^ γ))) / (L : ℝ) ^ γ) atTop (𝓝 0) := by
  -- exponents
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; simp at hγq; linarith
    · exact h
  have hd' : (0 : ℝ) < 4 * d := by positivity
  have h4 : 4 * d * γ < 2 - q := by rw [lt_div_iff₀ hd'] at hγq; linarith
  set p : ℝ := (1 / 2 + 1 / q) / 2 with hp
  have hq0 : 0 < q := by linarith
  have hiq : 1 / 2 < 1 / q := by rw [one_div_lt_one_div (by norm_num) hq0]; linarith
  have hiq1 : 1 / q ≤ 1 := by rw [div_le_one hq0]; exact hq1
  have hp1 : 1 / 2 < p := by rw [hp]; linarith
  have hp2 : p < 1 / q := by rw [hp]; linarith
  have hpq : q * p < 1 := by
    have := mul_lt_mul_of_pos_left hp2 hq0
    rwa [mul_one_div_cancel hq0.ne'] at this
  have hp0 : 0 ≤ p := by linarith
  have hpone : p ≤ 1 := by linarith
  obtain ⟨Cη, hCη0, hCη⟩ := one_add_log_pow_le d (η := p - 1 / 2) (by linarith)
  set e1 : ℝ := -γ
  set e2 : ℝ := -1 + q * p
  set e3 : ℝ := -1 + 2 * d * γ + q / 2
  set e4 : ℝ := -1 + -γ
  have he1 : e1 < 0 := by simp only [e1]; linarith
  have he2 : e2 < 0 := by simp only [e2]; linarith
  have he3 : e3 < 0 := by simp only [e3]; linarith
  have he4 : e4 < 0 := by simp only [e4]; linarith
  set ε : ℝ := -(max (max e1 e2) (max e3 e4)) / 2 with hε
  have hmax : max (max e1 e2) (max e3 e4) < 0 := max_lt (max_lt he1 he2) (max_lt he3 he4)
  have hε0 : 0 < ε := by rw [hε]; linarith
  have hε1 : e1 + ε < 0 := by
    have : e1 ≤ max (max e1 e2) (max e3 e4) := le_trans (le_max_left _ _) (le_max_left _ _)
    rw [hε]; linarith
  have hε2 : e2 + ε < 0 := by
    have : e2 ≤ max (max e1 e2) (max e3 e4) := le_trans (le_max_right _ _) (le_max_left _ _)
    rw [hε]; linarith
  have hε3 : e3 + ε < 0 := by
    have : e3 ≤ max (max e1 e2) (max e3 e4) := le_trans (le_max_left _ _) (le_max_right _ _)
    rw [hε]; linarith
  have hε4 : e4 + ε < 0 := by
    have : e4 ≤ max (max e1 e2) (max e3 e4) := le_trans (le_max_right _ _) (le_max_right _ _)
    rw [hε]; linarith
  obtain ⟨Kε, hKε⟩ := hCsub ε hε0
  set m : ℝ := b - a with hm
  have hm0 : 0 < m := by rw [hm]; linarith
  -- the explicit majorant
  set c2 : ℝ := Cη * K ^ p * (p + (1 - p) * m)
  set c3 : ℝ := K ^ (1 / 2 : ℝ) * (1 / 2 + 1 / 2 * m)
  set B : ℕ → ℝ := fun L => Kε * (m * (L : ℝ) ^ (e1 + ε) + c2 * (L : ℝ) ^ (e2 + ε) +
      c3 * (L : ℝ) ^ (e3 + ε) + m * (L : ℝ) ^ (e4 + ε)) with hB
  have hBt : Tendsto B atTop (𝓝 0) := by
    have := (((((tendsto_natCast_rpow_neg hε1).const_mul m).add
      ((tendsto_natCast_rpow_neg hε2).const_mul c2)).add
      ((tendsto_natCast_rpow_neg hε3).const_mul c3)).add
      ((tendsto_natCast_rpow_neg hε4).const_mul m)).const_mul Kε
    simpa [hB] using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hBt ?_ ?_
  · -- nonnegativity
    filter_upwards with L
    refine div_nonneg (setIntegral_nonneg measurableSet_Icc fun t ht => ?_) (by positivity)
    have hX := hX1 L t ht
    refine mul_nonneg (hC0 L) ?_
    have : 0 ≤ 1 + Real.log (X L t) := by linarith [Real.log_nonneg hX]
    positivity
  · filter_upwards [eventually_ge_atTop (max L0 1)] with L hL
    have hL1 : 1 ≤ L := le_trans (le_max_right _ _) hL
    have hL0 : L0 ≤ L := le_trans (le_max_left _ _) hL
    set ℓ : ℝ := (L : ℝ) with hℓ
    have hℓ1 : (1 : ℝ) ≤ ℓ := by rw [hℓ]; exact_mod_cast hL1
    have hℓ0 : 0 < ℓ := by linarith
    set τ : ℝ := K * ℓ ^ q with hτ
    have hτ0 : 0 < τ := by positivity
    -- the affine majorant `α + β X`
    set α : ℝ := C L * (ℓ ^ e1 + Cη * ℓ⁻¹ * (τ ^ p * (1 - p)) +
      ℓ⁻¹ * ℓ ^ (2 * d * γ) * (τ ^ (1 / 2 : ℝ) * (1 / 2)) + ℓ⁻¹ * ℓ ^ e1) with hα
    set β : ℝ := C L * (Cη * ℓ⁻¹ * (τ ^ p * (p / τ)) +
      ℓ⁻¹ * ℓ ^ (2 * d * γ) * (τ ^ (1 / 2 : ℝ) * ((1 / 2) / τ))) with hβ
    have hSH : ℓ ^ (1 - γ) * ℓ ^ γ = ℓ := by
      rw [← Real.rpow_add hℓ0]; simp
    have hH : (ℓ ^ γ) ^ (2 * d) = ℓ ^ (2 * d * γ) := by
      rw [← Real.rpow_mul_natCast hℓ0.le]; congr 1; push_cast; ring
    have hHinv : (ℓ ^ γ)⁻¹ = ℓ ^ e1 := by rw [Real.rpow_neg hℓ0.le]
    have hpt : ∀ t ∈ Icc a b, C L * (1 + Real.sqrt (X L t) / ℓ ^ (1 - γ) *
        ((1 + Real.log (X L t)) ^ (2 * d) + (ℓ ^ γ) ^ (2 * d)) +
        ℓ⁻¹ * Real.exp (-(1 - κ) * ℓ ^ γ)) / ℓ ^ γ ≤ α + β * X L t := by
      intro t ht
      set x := X L t with hx
      have hx1 : 1 ≤ x := hX1 L t ht
      have hx0 : 0 ≤ x := by linarith
      have hsq : Real.sqrt x = x ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow x
      have hlogb := hCη x hx1
      have hA : Real.sqrt x * (1 + Real.log x) ^ (2 * d) ≤ Cη * x ^ p := by
        calc Real.sqrt x * (1 + Real.log x) ^ (2 * d) ≤ x ^ (1 / 2 : ℝ) * (Cη * x ^ (p - 1 / 2)) := by
              rw [hsq]; exact mul_le_mul_of_nonneg_left hlogb (Real.rpow_nonneg hx0 _)
          _ = Cη * x ^ p := by
              rw [mul_left_comm, ← Real.rpow_add (by linarith)]; congr 2; ring
      have hY1 := rpow_le_affine hx0 hτ0 hp0 hpone
      have hY2 := rpow_le_affine hx0 hτ0 (p := 1 / 2) (by norm_num) (by norm_num)
      have hE : Real.exp (-(1 - κ) * ℓ ^ γ) ≤ 1 := by
        apply Real.exp_le_one_iff.mpr
        have : 0 < (1 - κ) * ℓ ^ γ := mul_pos (by linarith) (Real.rpow_pos_of_pos hℓ0 _)
        linarith
      have hH0 : 0 < ℓ ^ γ := Real.rpow_pos_of_pos hℓ0 _
      have hS0 : 0 < ℓ ^ (1 - γ) := Real.rpow_pos_of_pos hℓ0 _
      -- rewrite the left side
      have hL : C L * (1 + Real.sqrt x / ℓ ^ (1 - γ) * ((1 + Real.log x) ^ (2 * d) + (ℓ ^ γ) ^ (2 * d)) +
          ℓ⁻¹ * Real.exp (-(1 - κ) * ℓ ^ γ)) / ℓ ^ γ =
          C L * (ℓ ^ e1 + ℓ⁻¹ * (Real.sqrt x * (1 + Real.log x) ^ (2 * d)) +
            ℓ⁻¹ * ℓ ^ (2 * d * γ) * x ^ (1 / 2 : ℝ) + ℓ⁻¹ * Real.exp (-(1 - κ) * ℓ ^ γ) * ℓ ^ e1) := by
        have hS1 : ℓ ^ (1 - γ) = ℓ * ℓ ^ e1 := by
          rw [sub_eq_add_neg, Real.rpow_add hℓ0, Real.rpow_one]
        have hSinv : (ℓ ^ (1 - γ))⁻¹ = ℓ⁻¹ * ℓ ^ γ := by
          rw [hS1, mul_inv, ← hHinv, inv_inv]
        have hγe : ℓ ^ γ * ℓ ^ e1 = 1 := by rw [← hHinv, mul_inv_cancel₀ hH0.ne']
        rw [div_eq_mul_inv _ (ℓ ^ γ), div_eq_mul_inv (Real.sqrt x), hSinv, hHinv, hH, hsq]
        linear_combination (C L * x ^ (1 / 2 : ℝ) * ℓ⁻¹ * ((1 + Real.log x) ^ (2 * d) + ℓ ^ (2 * d * γ))) * hγe
      rw [hL, hα, hβ]
      have hCL := hC0 L
      have hli : 0 ≤ ℓ⁻¹ := by positivity
      have he1p : 0 ≤ ℓ ^ e1 := Real.rpow_nonneg hℓ0.le _
      have h2d : 0 ≤ ℓ ^ (2 * d * γ) := Real.rpow_nonneg hℓ0.le _
      have k1 : ℓ⁻¹ * (Real.sqrt x * (1 + Real.log x) ^ (2 * d)) ≤
          Cη * ℓ⁻¹ * (τ ^ p * (p * (x / τ) + (1 - p))) := by
        calc ℓ⁻¹ * (Real.sqrt x * (1 + Real.log x) ^ (2 * d)) ≤ ℓ⁻¹ * (Cη * x ^ p) :=
              mul_le_mul_of_nonneg_left hA hli
          _ ≤ ℓ⁻¹ * (Cη * (τ ^ p * (p * (x / τ) + (1 - p)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hY1 hCη0) hli
          _ = _ := by ring
      have k2 : ℓ⁻¹ * ℓ ^ (2 * d * γ) * x ^ (1 / 2 : ℝ) ≤
          ℓ⁻¹ * ℓ ^ (2 * d * γ) * (τ ^ (1 / 2 : ℝ) * (1 / 2 * (x / τ) + (1 - 1 / 2))) :=
        mul_le_mul_of_nonneg_left hY2 (mul_nonneg hli h2d)
      have k3 : ℓ⁻¹ * Real.exp (-(1 - κ) * ℓ ^ γ) * ℓ ^ e1 ≤ ℓ⁻¹ * ℓ ^ e1 := by
        calc ℓ⁻¹ * Real.exp (-(1 - κ) * ℓ ^ γ) * ℓ ^ e1 ≤ ℓ⁻¹ * 1 * ℓ ^ e1 := by gcongr
          _ = ℓ⁻¹ * ℓ ^ e1 := by ring
      have := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add (le_refl (ℓ ^ e1)) k1) k2) k3) hCL
      refine this.trans (le_of_eq ?_)
      ring
    -- integrate
    have hint : IntegrableOn (fun t => α + β * X L t) (Icc a b) :=
      (integrableOn_const measure_Icc_lt_top.ne).add ((hXi L).const_mul β)
    have hdiv : (∫ t in Icc a b, C L * (1 + Real.sqrt (X L t) / ℓ ^ (1 - γ) *
        ((1 + Real.log (X L t)) ^ (2 * d) + (ℓ ^ γ) ^ (2 * d)) +
        ℓ⁻¹ * Real.exp (-(1 - κ) * ℓ ^ γ))) / ℓ ^ γ ≤ ∫ t in Icc a b, (α + β * X L t) := by
      rw [← integral_div]
      refine integral_mono_of_nonneg ?_ hint ?_
      · rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
        refine Eventually.of_forall fun t ht => ?_
        have hX := hX1 L t ht
        have : 0 ≤ 1 + Real.log (X L t) := by linarith [Real.log_nonneg hX]
        show (0 : ℝ) ≤ _
        refine div_nonneg (mul_nonneg (hC0 L) ?_) (Real.rpow_nonneg hℓ0.le _)
        positivity
      · rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
        exact Eventually.of_forall hpt
    have hβ0 : 0 ≤ β := by rw [hβ]; have := hC0 L; positivity
    have hval : ∫ t in Icc a b, (α + β * X L t) ≤ α * m + β * τ := by
      have hcα : IntegrableOn (fun _ => α) (Icc a b) := integrableOn_const measure_Icc_lt_top.ne
      rw [integral_add hcα ((hXi L).const_mul β), setIntegral_const,
        integral_const_mul, smul_eq_mul, Real.volume_real_Icc_of_le hab.le]
      have h1 : β * ∫ t in Icc a b, X L t ≤ β * τ := by
        rw [hτ, hℓ]; exact mul_le_mul_of_nonneg_left (hXb L hL0) hβ0
      have h2 : (b - a) * α = α * m := by rw [hm]; ring
      rw [h2]
      linarith
    refine hdiv.trans (hval.trans ?_)
    -- compare with `B L`
    have hKεL := hKε L hL1
    have hτp : τ ^ p = K ^ p * ℓ ^ (q * p) := by
      rw [hτ, Real.mul_rpow hK.le (Real.rpow_nonneg hℓ0.le _), ← Real.rpow_mul hℓ0.le]
    have hτh : τ ^ (1 / 2 : ℝ) = K ^ (1 / 2 : ℝ) * ℓ ^ (q / 2) := by
      rw [hτ, Real.mul_rpow hK.le (Real.rpow_nonneg hℓ0.le _), ← Real.rpow_mul hℓ0.le]; ring_nf
    have hinv : ℓ⁻¹ = ℓ ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]
    have r2 : ℓ⁻¹ * ℓ ^ (q * p) = ℓ ^ e2 := by rw [hinv, ← Real.rpow_add hℓ0]
    have r3 : ℓ⁻¹ * ℓ ^ (2 * d * γ) * ℓ ^ (q / 2) = ℓ ^ e3 := by
      rw [hinv, ← Real.rpow_add hℓ0, ← Real.rpow_add hℓ0]
    have r4 : ℓ⁻¹ * ℓ ^ e1 = ℓ ^ e4 := by rw [hinv, ← Real.rpow_add hℓ0]
    have hexp : α * m + β * τ = C L * (m * ℓ ^ e1 + c2 * ℓ ^ e2 + c3 * ℓ ^ e3 + m * ℓ ^ e4) := by
      rw [hα, hβ, ← r2, ← r3, ← r4, hτp, hτh]
      field_simp
      ring
    have hbr : 0 ≤ m * ℓ ^ e1 + c2 * ℓ ^ e2 + c3 * ℓ ^ e3 + m * ℓ ^ e4 := by
      have : 0 ≤ c2 := by positivity
      have : 0 ≤ c3 := by positivity
      positivity
    rw [hexp]
    calc C L * (m * ℓ ^ e1 + c2 * ℓ ^ e2 + c3 * ℓ ^ e3 + m * ℓ ^ e4)
        ≤ Kε * ℓ ^ ε * (m * ℓ ^ e1 + c2 * ℓ ^ e2 + c3 * ℓ ^ e3 + m * ℓ ^ e4) :=
          mul_le_mul_of_nonneg_right hKεL hbr
      _ = B L := by
          show _ = Kε * (m * ℓ ^ (e1 + ε) + c2 * ℓ ^ (e2 + ε) + c3 * ℓ ^ (e3 + ε) + m * ℓ ^ (e4 + ε))
          rw [Real.rpow_add hℓ0 e1 ε, Real.rpow_add hℓ0 e2 ε, Real.rpow_add hℓ0 e3 ε,
            Real.rpow_add hℓ0 e4 ε]
          ring

end NlsGge.InfiniteVolume.Hierarchy.UniquenessGeneric
