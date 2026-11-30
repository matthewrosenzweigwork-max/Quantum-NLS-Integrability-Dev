import NlsGge.Signed.WeightedBirkhoffAux
import NlsGge.Signed.CovarianceConvolutionWeights
import NlsGge.InfiniteVolume.Fields.Weighted

/-!
# IN-WEIGHTED-BIRKHOFF, M1: two-sided bounds and the ratio estimate for a convex reference

For `S = evenSeries sc`, `IsConvexReference p b sc`, `2 < p`, `0 < b`, with
`q = stretchQ p b`, `g = stretchG p b`:

* `convex_inv_bounds`: `K₁ q(|x|) ≤ S(x)⁻¹ ≤ K₂ q(|x|)`;
* `convex_ratio_le`: for `|z| ≤ |x| + |y|` and `|y| ≤ |x|`,
  `S z ≤ (K₂²/K₁) g(|y|) (S x S y)`   (cancellation allowed);
* `profile_le`: `(1+b|2πn|)^α e^{-κ (b|2πn|)^ρ} ≤ (1+2πb) ⟨n⟩ e^{-κ(2πb)^ρ|n|^ρ}`.
-/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Signed.WeightedAux

open NlsGge.Composition NlsGge.Signed NlsGge.Signed.CovarianceAux Set

theorem convex_inv_bounds {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {sc : ℕ → ℝ}
    (hS : IsConvexReference p b sc) :
    ∃ K₁ K₂ : ℝ, 0 < K₁ ∧ 0 < K₂ ∧ ∀ x : ℝ,
      K₁ * stretchQ p b |x| ≤ (evenSeries sc x)⁻¹ ∧ (evenSeries sc x)⁻¹ ≤ K₂ * stretchQ p b |x| := by
  have hp0 : 0 < p := by linarith
  obtain ⟨B, η, hW⟩ := hS
  obtain ⟨hB, hη, hbd, -, -⟩ := id hW
  obtain ⟨c, C, hc, hC, hF⟩ := factorialSymbol_bounds hp hb
  refine ⟨(B * C)⁻¹, (η * c)⁻¹, by positivity, by positivity, fun x => ?_⟩
  exact evenSeries_inv_bounds hp hb hB hη hc hC hF hbd
    (fun r => IsConvexReferenceWith.le_evenSeries hp0 hW r) x

theorem convex_ratio_le {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {sc : ℕ → ℝ}
    (hS : IsConvexReference p b sc) :
    ∃ M : ℝ, 0 < M ∧ ∀ x y z : ℝ, |z| ≤ |x| + |y| → |y| ≤ |x| →
      evenSeries sc z ≤ M * stretchG p b |y| * (evenSeries sc x * evenSeries sc y) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨K₁, K₂, hK₁, hK₂, hK⟩ := convex_inv_bounds hp hb hS
  refine ⟨K₂ ^ 2 / K₁, by positivity, fun x y z hz hyx => ?_⟩
  have Spos : ∀ t : ℝ, 0 < evenSeries sc t := fun t => IsConvexReference.evenSeries_pos hp0 hS t
  have qpos : ∀ t : ℝ, 0 < stretchQ p b |t| := fun t => stretchQ_pos hb (abs_nonneg t)
  have gpos : 0 < stretchG p b |y| := by
    unfold stretchG
    have : 0 < 1 + b * |y| := by nlinarith [mul_nonneg hb.le (abs_nonneg y)]
    positivity
  -- q(|x|) q(|y|) ≤ g(|y|) q(|z|)
  have hq1 : stretchQ p b |x| * stretchQ p b |y| / stretchQ p b (|x| + |y|) ≤ stretchG p b |y| := by
    have := stretchQ_div_le_min hp hb (abs_nonneg x) (abs_nonneg y)
    rwa [min_eq_right hyx] at this
  have hq2 : stretchQ p b (|x| + |y|) ≤ stretchQ p b |z| :=
    stretchQ_antitone hp hb (abs_nonneg z) (add_nonneg (abs_nonneg x) (abs_nonneg y)) hz
  have hqxy : stretchQ p b (|x| + |y|) > 0 := stretchQ_pos hb (add_nonneg (abs_nonneg x) (abs_nonneg y))
  have key : stretchQ p b |x| * stretchQ p b |y| ≤ stretchG p b |y| * stretchQ p b |z| := by
    have := (div_le_iff₀ hqxy).1 hq1
    calc _ ≤ stretchG p b |y| * stretchQ p b (|x| + |y|) := this
      _ ≤ _ := mul_le_mul_of_nonneg_left hq2 gpos.le
  -- S z ≤ (K₁ q_z)⁻¹
  have h1 : evenSeries sc z ≤ (K₁ * stretchQ p b |z|)⁻¹ := by
    have := inv_anti₀ (mul_pos hK₁ (qpos z)) (hK z).1
    simpa [inv_inv] using this
  have h2 : (K₂ * stretchQ p b |x|)⁻¹ ≤ evenSeries sc x := by
    have := inv_anti₀ (inv_pos.2 (Spos x)) (hK x).2
    simpa [inv_inv] using this
  have h3 : (K₂ * stretchQ p b |y|)⁻¹ ≤ evenSeries sc y := by
    have := inv_anti₀ (inv_pos.2 (Spos y)) (hK y).2
    simpa [inv_inv] using this
  have h4 : (K₁ * stretchQ p b |z|)⁻¹ ≤
      K₂ ^ 2 / K₁ * stretchG p b |y| * ((K₂ * stretchQ p b |x|)⁻¹ * (K₂ * stretchQ p b |y|)⁻¹) := by
    have e : K₂ ^ 2 / K₁ * stretchG p b |y| * ((K₂ * stretchQ p b |x|)⁻¹ * (K₂ * stretchQ p b |y|)⁻¹)
        = stretchG p b |y| / (K₁ * (stretchQ p b |x| * stretchQ p b |y|)) := by
      field_simp
    rw [e, inv_eq_one_div, div_le_div_iff₀ (mul_pos hK₁ (qpos z))
      (mul_pos hK₁ (mul_pos (qpos x) (qpos y)))]
    nlinarith [key, hK₁]
  calc evenSeries sc z ≤ _ := h1
    _ ≤ _ := h4
    _ ≤ K₂ ^ 2 / K₁ * stretchG p b |y| * (evenSeries sc x * evenSeries sc y) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) gpos.le)
        exact mul_le_mul h2 h3 (inv_pos.2 (mul_pos hK₂ (qpos y))).le (Spos x).le

theorem profile_le {b α κ ρ : ℝ} (hb : 0 < b) (hα1 : α ≤ 1) (n : ℤ) :
    (1 + b * |2 * Real.pi * (n : ℝ)|) ^ α * Real.exp (-(κ * (b * |2 * Real.pi * (n : ℝ)|) ^ ρ)) ≤
      (1 + 2 * Real.pi * b) * jbr (n : ℝ) * Real.exp (-(κ * ((2 * Real.pi * b) ^ ρ * |(n : ℝ)| ^ ρ))) := by
  have hpi := Real.pi_pos
  have habs : |2 * Real.pi * (n : ℝ)| = 2 * Real.pi * |(n : ℝ)| := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  have hbase : b * |2 * Real.pi * (n : ℝ)| = (2 * Real.pi * b) * |(n : ℝ)| := by rw [habs]; ring
  have hexp : (b * |2 * Real.pi * (n : ℝ)|) ^ ρ = (2 * Real.pi * b) ^ ρ * |(n : ℝ)| ^ ρ := by
    rw [hbase]; exact Real.mul_rpow (by positivity) (abs_nonneg _)
  rw [hexp]
  have h1 : 1 ≤ 1 + b * |2 * Real.pi * (n : ℝ)| := by nlinarith [mul_nonneg hb.le (abs_nonneg (2 * Real.pi * (n : ℝ)))]
  have h2 : (1 + b * |2 * Real.pi * (n : ℝ)|) ^ α ≤ (1 + 2 * Real.pi * b) * jbr (n : ℝ) := by
    calc (1 + b * |2 * Real.pi * (n : ℝ)|) ^ α ≤ (1 + b * |2 * Real.pi * (n : ℝ)|) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h1 hα1
      _ = 1 + (2 * Real.pi * b) * |(n : ℝ)| := by rw [Real.rpow_one, hbase]
      _ ≤ (1 + 2 * Real.pi * b) * jbr (n : ℝ) := by
          have j1 := one_le_jbr (n : ℝ)
          have j2 : |(n : ℝ)| ≤ jbr (n : ℝ) := by
            unfold jbr
            apply Real.le_sqrt_of_sq_le
            nlinarith [sq_abs (n : ℝ)]
          nlinarith [mul_le_mul_of_nonneg_left j2 (by positivity : (0 : ℝ) ≤ 2 * Real.pi * b)]
  exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le

end NlsGge.Signed.WeightedAux
