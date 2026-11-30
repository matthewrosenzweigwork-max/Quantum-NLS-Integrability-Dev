import NlsGge.InfiniteVolume.Fields.LocalizationEnvelopes

/-! Concrete commutator estimates for `proof:ST-07`. The gain is exactly `1 - 2/p`.
The mean-value estimate is applied to the same symbol and its proved derivative bound;
no multiplier estimate is assumed as a hypothesis. -/

set_option autoImplicit false
open MeasureTheory Set
noncomputable section
namespace NlsGge.Thermodynamic.GaussianLocalization
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.Analysis
  NlsGge.InfiniteVolume.PositiveEnergy NlsGge.Signed

/-- Put the original-radius symbol ratio into a monotone displacement envelope. -/
theorem convex_reference_displacement_bound {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc) :
    ∃ C a B : ℝ, 0 < C ∧ 0 ≤ a ∧ 0 ≤ B ∧ ∀ x y : ℝ,
      evenSeries sc x / evenSeries sc y ≤
        C * (1 + |x - y|) ^ a * Real.exp (B * |x - y| ^ (2 / p)) := by
  have hp0 : 0 < p := by linarith
  have ha : 0 ≤ (p - 1) / p := div_nonneg (by linarith) hp0.le
  obtain ⟨C, hC, hratio⟩ := convex_reference_ratio_bound hp hb hsc
  refine ⟨C * (max 1 b) ^ ((p - 1) / p), (p - 1) / p, p * b ^ (2 / p),
    by positivity, ha, by positivity, fun x y => ?_⟩
  have hpoly : (1 + b * |x - y|) ^ ((p - 1) / p) ≤
      (max 1 b) ^ ((p - 1) / p) * (1 + |x - y|) ^ ((p - 1) / p) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    apply Real.rpow_le_rpow (by positivity) _ ha
    nlinarith [le_max_left (1 : ℝ) b,
      mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) b) (abs_nonneg (x - y))]
  calc
    _ ≤ C * (1 + b * |x - y|) ^ ((p - 1) / p) *
        Real.exp (p * (b * |x - y|) ^ (2 / p)) := hratio x y
    _ ≤ C * ((max 1 b) ^ ((p - 1) / p) * (1 + |x - y|) ^ ((p - 1) / p)) *
        Real.exp (p * (b * |x - y|) ^ (2 / p)) := by gcongr
    _ = _ := by rw [Real.mul_rpow hb.le (abs_nonneg _)]; ring

/-- Transport the logarithmic derivative decay to the output frequency.
All constants precede both frequencies. -/
theorem convex_reference_relative_derivative_bound {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc) :
    ∃ C a B : ℝ, 0 < C ∧ 0 ≤ a ∧ 0 ≤ B ∧ ∀ x z : ℝ,
      (1 + x ^ 2) ^ ((1 - 2 / p) / 2) * |deriv (evenSeries sc) z| /
        evenSeries sc x ≤
        C * (1 + |x - z|) ^ a * Real.exp (B * |x - z| ^ (2 / p)) := by
  have hp0 : 0 < p := by linarith
  let d : ℝ := 1 - 2 / p
  have hd : 0 < d := sub_pos.mpr ((div_lt_one hp0).2 hp)
  obtain ⟨D, hD, hder⟩ := convex_reference_log_derivative_bound hp hb hsc
  obtain ⟨C, a, B, hC, ha, hB, hratio⟩ := convex_reference_displacement_bound hp hb hsc
  refine ⟨D * C * 2 ^ (d / 2), a + d, B, by positivity, by positivity, hB,
    fun x z => ?_⟩
  change (1 + x ^ 2) ^ (d / 2) * |deriv (evenSeries sc) z| / evenSeries sc x ≤ _
  have hSz : 0 < evenSeries sc z := hsc.evenSeries_pos hp0 z
  have hSx : 0 < evenSeries sc x := hsc.evenSeries_pos hp0 x
  have hder' : |deriv (evenSeries sc) z| / evenSeries sc z ≤
      D * (1 + z ^ 2) ^ (-(d / 2)) := by
    simpa only [← Real.rpow_div_two_eq_sqrt (-d) (by positivity : 0 ≤ 1 + z ^ 2),
      neg_div, d] using hder z
  have hbr : ((1 + x ^ 2) / (1 + z ^ 2)) ^ (d / 2) ≤
      2 ^ (d / 2) * (1 + |x - z|) ^ d := by
    simpa only [abs_of_nonneg (show 0 ≤ d / 2 by positivity),
      show 2 * (d / 2) = d by ring] using bracket_rpow_ratio_le x z (d / 2)
  calc
    _ = ((|deriv (evenSeries sc) z| / evenSeries sc z) *
        (evenSeries sc z / evenSeries sc x)) * (1 + x ^ 2) ^ (d / 2) := by
      field_simp
    _ ≤ ((D * (1 + z ^ 2) ^ (-(d / 2))) *
        (C * (1 + |z - x|) ^ a * Real.exp (B * |z - x| ^ (2 / p)))) *
        (1 + x ^ 2) ^ (d / 2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul hder' (hratio z x) (div_nonneg hSz.le hSx.le) (by positivity)
    _ = (D * C * (1 + |x - z|) ^ a * Real.exp (B * |x - z| ^ (2 / p))) *
        ((1 + x ^ 2) / (1 + z ^ 2)) ^ (d / 2) := by
      rw [Real.div_rpow (by positivity) (by positivity),
        Real.rpow_neg (by positivity : 0 ≤ 1 + z ^ 2), abs_sub_comm z x]
      ring
    _ ≤ (D * C * (1 + |x - z|) ^ a * Real.exp (B * |x - z| ^ (2 / p))) *
        (2 ^ (d / 2) * (1 + |x - z|) ^ d) :=
      mul_le_mul_of_nonneg_left hbr (by positivity)
    _ = _ := by rw [Real.rpow_add (by positivity : 0 < 1 + |x - z|)]; ring

/-- The exact output-frequency gain for the normalized precision commutator.
The harmless polynomial exponent is retained explicitly for Fourier absorption. -/
theorem convex_reference_commutator_symbol_bound {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc) :
    ∃ C a B : ℝ, 0 < C ∧ 0 ≤ a ∧ 0 ≤ B ∧ ∀ x y : ℝ,
      (1 + x ^ 2) ^ ((1 - 2 / p) / 2) * |evenSeries sc x - evenSeries sc y| /
        evenSeries sc x ≤
        C * (1 + |x - y|) ^ a * Real.exp (B * |x - y| ^ (2 / p)) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨η, U, hη, hU, hsmooth, _⟩ := convex_reference_comparable hp0 hsc
  obtain ⟨C, a, B, hC, ha, hB, hder⟩ := convex_reference_relative_derivative_bound hp hb hsc
  have hρ : 0 ≤ 2 / p := by positivity
  refine ⟨C, a + 1, B, hC, by positivity, hB, fun x y => ?_⟩
  let K : ℝ := (1 + x ^ 2) ^ ((1 - 2 / p) / 2) / evenSeries sc x
  have hSx : 0 < evenSeries sc x := hsc.evenSeries_pos hp0 x
  have hK : 0 ≤ K := div_nonneg (by positivity) hSx.le
  let g : ℝ → ℝ := fun z => K * evenSeries sc z
  have hdiff (z : ℝ) : HasDerivAt g (K * deriv (evenSeries sc) z) z :=
    ((hsmooth.differentiable (by simp)) z).hasDerivAt.const_mul K
  have hbound (z : ℝ) (hz : z ∈ uIcc y x) :
      ‖deriv g z‖ ≤ C * (1 + |x - y|) ^ a * Real.exp (B * |x - y| ^ (2 / p)) := by
    rw [(hdiff z).deriv, Real.norm_eq_abs, abs_mul, abs_of_nonneg hK]
    have hz' : |x - z| ≤ |x - y| := abs_sub_right_of_mem_uIcc hz
    calc
      _ = (1 + x ^ 2) ^ ((1 - 2 / p) / 2) * |deriv (evenSeries sc) z| /
          evenSeries sc x := by dsimp only [K]; ring
      _ ≤ C * (1 + |x - z|) ^ a * Real.exp (B * |x - z| ^ (2 / p)) := hder x z
      _ ≤ _ := by gcongr
  have hm := (convex_uIcc y x).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => (hdiff z).differentiableAt) hbound
    (left_mem_uIcc : y ∈ uIcc y x) (right_mem_uIcc : x ∈ uIcc y x)
  have hm' : (1 + x ^ 2) ^ ((1 - 2 / p) / 2) *
      |evenSeries sc x - evenSeries sc y| / evenSeries sc x ≤
      (C * (1 + |x - y|) ^ a * Real.exp (B * |x - y| ^ (2 / p))) * |x - y| := by
    have heq : g x - g y = K * (evenSeries sc x - evenSeries sc y) := by
      dsimp only [g]; ring
    rw [heq, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hK] at hm
    simpa only [K, div_mul_eq_mul_div] using hm
  calc
    _ ≤ (C * (1 + |x - y|) ^ a * Real.exp (B * |x - y| ^ (2 / p))) * |x - y| := hm'
    _ ≤ (C * (1 + |x - y|) ^ a * Real.exp (B * |x - y| ^ (2 / p))) *
        (1 + |x - y|) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by
      rw [Real.rpow_add (by positivity : 0 < 1 + |x - y|), Real.rpow_one]
      ring

end NlsGge.Thermodynamic.GaussianLocalization
