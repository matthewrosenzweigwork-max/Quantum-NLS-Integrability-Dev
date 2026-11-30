import NlsGge.InfiniteVolume.PositiveEnergy.MultiplierDecay
import NlsGge.InfiniteVolume.Fields.LocalizationSymbols
import NlsGge.InfiniteVolume.Fields.TranslatedLattice
import NlsGge.InfiniteVolume.Fields.Weighted

/-! Fourier envelopes in the multiplication and commutator arguments of `proof:ST-07`.
The physical Fourier transform is the literal integral `PositiveEnergy.multiplierFT`.
The Gevrey order and the original symbol radius are unchanged. -/

set_option autoImplicit false
open MeasureTheory Set
noncomputable section
namespace NlsGge.Thermodynamic.GaussianLocalization
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.Analysis
  NlsGge.InfiniteVolume.PositiveEnergy NlsGge.Signed

/-- Polynomial growth is bounded by an exponential with any positive power.
This elementary bound includes the origin. -/
theorem one_add_rpow_le_exp_rpow {a ρ : ℝ} (ha : 0 ≤ a) (hρ : 0 < ρ)
    {t : ℝ} (ht : 0 ≤ t) :
    (1 + t) ^ a ≤ 2 ^ a * Real.exp ((a / ρ) * t ^ ρ) := by
  by_cases ht1 : t ≤ 1
  · calc
      _ ≤ (2 : ℝ) ^ a := Real.rpow_le_rpow (by positivity) (by linarith) ha
      _ ≤ _ := le_mul_of_one_le_right (by positivity)
        (Real.one_le_exp (by positivity))
  · have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one (le_of_not_ge ht1)
    have hpoly : t ^ a ≤ Real.exp ((a / ρ) * t ^ ρ) := by
      rw [Real.rpow_def_of_pos ht0]
      apply Real.exp_le_exp.2
      have hlog := mul_le_mul_of_nonneg_right (Real.log_le_rpow_div ht hρ) ha
      calc
        Real.log t * a ≤ (t ^ ρ / ρ) * a := hlog
        _ = _ := by ring
    calc
      _ ≤ (2 * t) ^ a := Real.rpow_le_rpow (by positivity) (by linarith) ha
      _ = 2 ^ a * t ^ a := Real.mul_rpow (by norm_num) ht
      _ ≤ _ := mul_le_mul_of_nonneg_left hpoly (by positivity)

/-- A compact Gevrey cutoff has physical stretched-exponential Fourier decay.
No containing-circle radius is assumed or changed. -/
theorem compact_gevrey_fourier_decay {σ : ℝ} (hσ : 0 < σ) {χ : ℝ → ℝ}
    (hχ : IsGevrey σ χ) (hc : HasCompactSupport χ) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ q : ℝ,
      ‖multiplierFT χ q‖ ≤ K * Real.exp (-c * |q| ^ (1 / σ)) := by
  obtain ⟨R, hR, hb⟩ := hc.isBounded.exists_pos_norm_le
  obtain ⟨C, hC, hG⟩ := hχ.2
  apply multiplierFT_decay hσ hC hR.le hχ.1 _ hG
  intro x hx
  exact abs_le.mp (by simpa only [Real.norm_eq_abs] using hb x hx)

/-- The source's lower-power exponential symbol growth and every polynomial can
be absorbed into the Gevrey decay, retaining a positive decay constant. -/
theorem compact_gevrey_fourier_envelope {σ ρ a B : ℝ}
    (hσ : 0 < σ) (hρ : 0 < ρ) (hρσ : ρ < 1 / σ)
    (ha : 0 ≤ a) (hB : 0 ≤ B) {χ : ℝ → ℝ}
    (hχ : IsGevrey σ χ) (hc : HasCompactSupport χ) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ q : ℝ,
      ‖multiplierFT χ q‖ * (1 + |q|) ^ a * Real.exp (B * |q| ^ ρ) ≤
        K * Real.exp (-c * |q| ^ (1 / σ)) := by
  obtain ⟨K, c, hK, hc0, hdec⟩ := compact_gevrey_fourier_decay hσ hχ hc
  obtain ⟨D, hD0, hD⟩ := exp_rpow_absorb hρ hρσ hc0
    (show 0 ≤ a / ρ + B by positivity)
  refine ⟨K * 2 ^ a * Real.exp D, c / 2, by positivity, by positivity, fun q => ?_⟩
  have hpow := one_add_rpow_le_exp_rpow ha hρ (abs_nonneg q)
  have hexp : Real.exp (-c * |q| ^ (1 / σ)) *
      Real.exp ((a / ρ) * |q| ^ ρ) * Real.exp (B * |q| ^ ρ) ≤
      Real.exp D * Real.exp (-(c / 2) * |q| ^ (1 / σ)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.2
    linarith [hD |q| (abs_nonneg q)]
  calc
    _ ≤ (K * Real.exp (-c * |q| ^ (1 / σ))) *
        (2 ^ a * Real.exp ((a / ρ) * |q| ^ ρ)) * Real.exp (B * |q| ^ ρ) := by
      gcongr
      exact hdec q
    _ = (K * 2 ^ a) * (Real.exp (-c * |q| ^ (1 / σ)) *
        Real.exp ((a / ρ) * |q| ^ ρ) * Real.exp (B * |q| ^ ρ)) := by ring
    _ ≤ (K * 2 ^ a) * (Real.exp D * Real.exp (-(c / 2) * |q| ^ (1 / σ))) :=
      mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = _ := by ring

/-- The same Fourier envelope is summable at every translated physical lattice,
with one bound before all periods at least one and all frequency translations. -/
theorem compact_gevrey_translated_lattice_uniform {σ ρ a B : ℝ}
    (hσ : 0 < σ) (hρ : 0 < ρ) (hρσ : ρ < 1 / σ)
    (ha : 0 ≤ a) (hB : 0 ≤ B) {χ : ℝ → ℝ}
    (hχ : IsGevrey σ χ) (hc : HasCompactSupport χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L → ∀ x : ℝ,
      Summable (fun n : ℤ =>
        ‖multiplierFT χ (x - 2 * Real.pi * n / L)‖ *
          (1 + |x - 2 * Real.pi * n / L|) ^ a *
          Real.exp (B * |x - 2 * Real.pi * n / L| ^ ρ)) ∧
      L⁻¹ * (∑' n : ℤ,
        ‖multiplierFT χ (x - 2 * Real.pi * n / L)‖ *
          (1 + |x - 2 * Real.pi * n / L|) ^ a *
          Real.exp (B * |x - 2 * Real.pi * n / L| ^ ρ)) ≤ C := by
  obtain ⟨K, c, hK, hc0, henv⟩ := compact_gevrey_fourier_envelope hσ hρ hρσ ha hB hχ hc
  obtain ⟨C, hC, hlat⟩ := physical_stretched_exponential_lattice_uniform hc0
    (show 0 < 1 / σ by positivity)
  refine ⟨K * C, mul_nonneg hK.le hC, fun L hL x => ?_⟩
  obtain ⟨hs, hbound⟩ := hlat L hL x
  have hmajor := hs.mul_left K
  have hs' := hmajor.of_nonneg_of_le (fun n => by positivity)
    (fun n : ℤ => henv (x - 2 * Real.pi * n / L))
  refine ⟨hs', ?_⟩
  calc
    _ ≤ L⁻¹ * (∑' n : ℤ, K * Real.exp (-c * |x - 2 * Real.pi * n / L| ^ (1 / σ))) :=
      mul_le_mul_of_nonneg_left (hs'.tsum_le_tsum (fun n => henv _) hmajor)
        (inv_nonneg.mpr (by linarith))
    _ = K * (L⁻¹ * (∑' n : ℤ, Real.exp (-c * |x - 2 * Real.pi * n / L| ^ (1 / σ)))) := by
      rw [tsum_mul_left]; ring
    _ ≤ K * C := mul_le_mul_of_nonneg_left hbound hK.le

/-- An elementary Peetre bound for the squared brackets. -/
theorem bracket_square_ratio_le (x y : ℝ) :
    (1 + x ^ 2) / (1 + y ^ 2) ≤ 2 * (1 + |x - y|) ^ 2 := by
  apply (div_le_iff₀ (by positivity : 0 < 1 + y ^ 2)).2
  have habs := sq_abs (x - y)
  have hcross : 0 ≤ y ^ 2 * |x - y| := mul_nonneg (sq_nonneg y) (abs_nonneg _)
  have hcross' : 0 ≤ y ^ 2 * |x - y| ^ 2 := mul_nonneg (sq_nonneg y) (sq_nonneg _)
  nlinarith [sq_nonneg (x - 2 * y), abs_nonneg (x - y)]

/-- Both directions of the bracket ratio control every real Sobolev exponent. -/
theorem bracket_rpow_ratio_le (x y t : ℝ) :
    ((1 + x ^ 2) / (1 + y ^ 2)) ^ t ≤
      2 ^ |t| * (1 + |x - y|) ^ (2 * |t|) := by
  have hbase : 0 ≤ (1 + x ^ 2) / (1 + y ^ 2) := by positivity
  have hbound : ((1 + x ^ 2) / (1 + y ^ 2)) ^ t ≤
      (2 * (1 + |x - y|) ^ 2) ^ |t| := by
    by_cases ht : 0 ≤ t
    · rw [abs_of_nonneg ht]
      exact Real.rpow_le_rpow hbase (bracket_square_ratio_le x y) ht
    · have ht : t ≤ 0 := le_of_not_ge ht
      rw [abs_of_nonpos ht]
      calc
        _ = ((1 + y ^ 2) / (1 + x ^ 2)) ^ (-t) := by
          rw [Real.rpow_neg (by positivity : 0 ≤ (1 + y ^ 2) / (1 + x ^ 2)),
            Real.div_rpow (by positivity) (by positivity),
            Real.div_rpow (by positivity) (by positivity), inv_div]
        _ ≤ (2 * (1 + |x - y|) ^ 2) ^ (-t) := by
          apply Real.rpow_le_rpow (by positivity) _ (neg_nonneg.mpr ht)
          simpa only [abs_sub_comm y x] using bracket_square_ratio_le y x
  calc
    _ ≤ (2 * (1 + |x - y|) ^ 2) ^ |t| := hbound
    _ = _ := by
      rw [Real.mul_rpow (by norm_num) (by positivity),
        ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num

/-- A displacement envelope for the actual square root Fourier weights, at the
original radius `b`. Constants may depend on the fixed Sobolev exponent. -/
theorem convex_sqrt_weight_ratio_bound {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc) (t : ℝ) :
    ∃ C a B : ℝ, 0 < C ∧ 0 ≤ a ∧ 0 ≤ B ∧ ∀ x y : ℝ,
      Real.sqrt ((convexSobolevWeight (lt_trans (by norm_num) hp) hsc t).toFun x) /
        Real.sqrt ((convexSobolevWeight (lt_trans (by norm_num) hp) hsc t).toFun y) ≤
          C * (1 + |x - y|) ^ a * Real.exp (B * |x - y| ^ (2 / p)) := by
  have hp0 : 0 < p := by linarith
  have ha : 0 ≤ (p - 1) / p := div_nonneg (by linarith) hp0.le
  obtain ⟨C, hC, hratio⟩ := convex_reference_ratio_bound hp hb hsc
  let D : ℝ := C * (max 1 b) ^ ((p - 1) / p) * 2 ^ |t|
  let a : ℝ := (p - 1) / p + 2 * |t|
  let B : ℝ := p * b ^ (2 / p)
  have hD : 0 < D := by dsimp [D]; positivity
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨1 + D, a, B, by positivity, ha0, hB, fun x y => ?_⟩
  let G : ℝ := (1 + |x - y|) ^ a * Real.exp (B * |x - y| ^ (2 / p))
  have hG : 1 ≤ G := one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow (by linarith [abs_nonneg (x - y)]) ha0)
    (Real.one_le_exp (by positivity))
  have hpoly : (1 + b * |x - y|) ^ ((p - 1) / p) ≤
      (max 1 b) ^ ((p - 1) / p) * (1 + |x - y|) ^ ((p - 1) / p) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    apply Real.rpow_le_rpow (by positivity) _ ha
    nlinarith [le_max_left (1 : ℝ) b, le_max_right (1 : ℝ) b,
      mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) b) (abs_nonneg (x - y))]
  have hr : ((convexSobolevWeight hp0 hsc t).toFun x) /
      ((convexSobolevWeight hp0 hsc t).toFun y) ≤ D * G := by
    change (evenSeries sc x * (1 + x ^ 2) ^ (-t)) /
      (evenSeries sc y * (1 + y ^ 2) ^ (-t)) ≤ _
    rw [mul_div_mul_comm, ← Real.div_rpow (by positivity) (by positivity)]
    calc
      _ ≤ (C * (1 + b * |x - y|) ^ ((p - 1) / p) *
          Real.exp (p * (b * |x - y|) ^ (2 / p))) *
          (2 ^ |-t| * (1 + |x - y|) ^ (2 * |-t|)) :=
        mul_le_mul (hratio x y) (bracket_rpow_ratio_le x y (-t)) (by positivity) (by positivity)
      _ ≤ (C * ((max 1 b) ^ ((p - 1) / p) * (1 + |x - y|) ^ ((p - 1) / p)) *
          Real.exp (p * (b * |x - y|) ^ (2 / p))) *
          (2 ^ |-t| * (1 + |x - y|) ^ (2 * |-t|)) := by gcongr
      _ = D * G := by
        dsimp only [D, G, a, B]
        rw [abs_neg, Real.mul_rpow hb.le (abs_nonneg _),
          Real.rpow_add (by positivity : 0 < 1 + |x - y|)]
        ring
  have hwx : 0 < (convexSobolevWeight hp0 hsc t).toFun x :=
    (convexSobolevWeight hp0 hsc t).pos x
  have hwy : 0 < (convexSobolevWeight hp0 hsc t).toFun y :=
    (convexSobolevWeight hp0 hsc t).pos y
  rw [← Real.sqrt_div hwx.le]
  have hsq : Real.sqrt ((convexSobolevWeight hp0 hsc t).toFun x /
      (convexSobolevWeight hp0 hsc t).toFun y) ≤
      1 + (convexSobolevWeight hp0 hsc t).toFun x /
        (convexSobolevWeight hp0 hsc t).toFun y := by
    apply (Real.sqrt_le_iff).2
    have hn : 0 ≤ (convexSobolevWeight hp0 hsc t).toFun x /
        (convexSobolevWeight hp0 hsc t).toFun y := div_nonneg hwx.le hwy.le
    exact ⟨by positivity, by nlinarith [sq_nonneg ((convexSobolevWeight hp0 hsc t).toFun x /
      (convexSobolevWeight hp0 hsc t).toFun y)]⟩
  calc
    _ ≤ 1 + (convexSobolevWeight hp0 hsc t).toFun x /
        (convexSobolevWeight hp0 hsc t).toFun y := hsq
    _ ≤ 1 + D * G := add_le_add (le_refl 1) hr
    _ ≤ (1 + D) * G := by linarith
    _ = _ := by dsimp only [G]; ring

/-- Concrete weighted multiplication Fourier envelope, before choosing either circle. -/
theorem convex_multiplication_fourier_envelope {p b σ : ℝ} (hp : 2 < p) (hb : 0 < b)
    {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc)
    (hσ : 0 < σ) (hσp : σ < p / 2) {χ : ℝ → ℝ}
    (hχ : IsGevrey σ χ) (hc : HasCompactSupport χ) (t : ℝ) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ x y : ℝ,
      (Real.sqrt ((convexSobolevWeight (lt_trans (by norm_num) hp) hsc t).toFun x) /
        Real.sqrt ((convexSobolevWeight (lt_trans (by norm_num) hp) hsc t).toFun y)) *
        ‖multiplierFT χ (x - y)‖ ≤ K * Real.exp (-c * |x - y| ^ (1 / σ)) := by
  obtain ⟨C, a, B, hC, ha, hB, hratio⟩ := convex_sqrt_weight_ratio_bound hp hb hsc t
  have hρ : 0 < 2 / p := div_pos (by norm_num) (by linarith)
  have hρσ : 2 / p < 1 / σ := by
    apply (div_lt_div_iff₀ (lt_trans (by norm_num) hp) hσ).2
    linarith
  obtain ⟨K, c, hK, hc0, henv⟩ := compact_gevrey_fourier_envelope hσ hρ hρσ ha hB hχ hc
  refine ⟨C * K, c, mul_pos hC hK, hc0, fun x y => ?_⟩
  calc
    _ ≤ (C * (1 + |x - y|) ^ a * Real.exp (B * |x - y| ^ (2 / p))) *
        ‖multiplierFT χ (x - y)‖ := mul_le_mul_of_nonneg_right (hratio x y) (norm_nonneg _)
    _ = C * (‖multiplierFT χ (x - y)‖ * (1 + |x - y|) ^ a *
        Real.exp (B * |x - y| ^ (2 / p))) := by ring
    _ ≤ C * (K * Real.exp (-c * |x - y| ^ (1 / σ))) :=
      mul_le_mul_of_nonneg_left (henv (x - y)) hC.le
    _ = _ := by ring

end NlsGge.Thermodynamic.GaussianLocalization
