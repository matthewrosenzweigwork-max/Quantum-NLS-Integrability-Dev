import NlsGge.InfiniteVolume.Hierarchy.UniquenessChain

/-!
# HI-01 conditional skeleton, part B1 (hard-chain, round 57) — NOT a root

`adaptive_localized_bound`: at one time, at the adaptive radius `h = r X^{−1/(2d)}` (`0 < r ≤ 1`, `X ≥ 1`),
if every unit cell energy of `U` and of `V` at radius `r` is at most `X`, the jets of order `< d` are bounded by
`M` on the cells, and `h B ≤ 1` with `B = A₀(1+M)^{D₀} + 1`, then

combined with the cutoff estimate).  Composition of `cell_norm_bound` (certified HI-07),
`strip_norm_bound` and `localized_norm_bound`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped NNReal ContDiff

namespace NlsGge.InfiniteVolume.Hierarchy.UniquenessGeneric

open NlsGge.InfiniteVolume.Hierarchy

theorem adaptive_radius_pos_le {r X : ℝ} (hr : 0 < r) (hX : 1 ≤ X) (d : ℕ) :
    0 < r * X ^ (-(1 / (2 * (d : ℝ)))) ∧ r * X ^ (-(1 / (2 * (d : ℝ)))) ≤ r := by
  have hX0 : 0 < X := by linarith
  refine ⟨mul_pos hr (Real.rpow_pos_of_pos hX0 _), ?_⟩
  have : X ^ (-(1 / (2 * (d : ℝ)))) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hX (by
      have : (0 : ℝ) ≤ 1 / (2 * (d : ℝ)) := by positivity
      linarith)
  nlinarith

theorem adaptive_localized_bound (d : ℕ) (hd : 1 ≤ d) {aH : ℝ} (haH : 2 < aH) (cmin cmax : ℝ≥0)
    (hcmin : 0 < cmin) (hcmax : cmin ≤ cmax) {χ : ℝ → ℝ}
    (hχ : NlsGge.InfiniteVolume.Analysis.IsGevrey (3 / 2) χ) (hχs : tsupport χ ⊆ Icc (-2) 2) :
    ∃ A₀ : ℝ, 0 ≤ A₀ ∧ ∃ D₀ : ℕ, ∃ KQ : ℝ, 0 < KQ ∧
      ∀ (c : ℕ → ℝ≥0), (∀ k, cmin ≤ c k ∧ c k ≤ cmax) →
      ∀ (U V : SmoothLocal) (r X S : ℝ) (L : ℕ), 0 < r → r ≤ 1 → 1 ≤ X → 1 ≤ S → 1 ≤ L →
      ∀ M : ℝ, 0 ≤ M →
      (∀ i < 4 * L, ∀ m < d, ∀ x ∈ cell L i,
        ‖iteratedDeriv m U.toFun x‖ ≤ M ∧ ‖iteratedDeriv m V.toFun x‖ ≤ M) →
      (∀ i < 4 * L, ∫⁻ x in cell L i, positiveEnergy c aH r U.toFun x ≤ ENNReal.ofReal X ∧
        ∫⁻ x in cell L i, positiveEnergy c aH r V.toFun x ≤ ENNReal.ofReal X) →
      r * X ^ (-(1 / (2 * (d : ℝ)))) * (A₀ * (1 + M) ^ D₀ + 1) ≤ 1 →
      ∑' k, NlsGge.InfiniteVolume.PositiveEnergy.weight 4 aH (r * X ^ (-(1 / (2 * (d : ℝ))))) k *
          ∫⁻ x, ENNReal.ofReal (‖iteratedDeriv k
            (fun x => ((weightS S x : ℝ) : ℂ) * ((χ (x / (L : ℝ)) : ℝ) : ℂ) * (U.toFun x - V.toFun x)) x‖ ^ 2) ≤
        ENNReal.ofReal (KQ * L * (A₀ * (1 + M) ^ D₀ + 1)) := by
  obtain ⟨A₀, hA₀, D₀, C, hC, hcell⟩ := cell_norm_bound d haH cmin cmax hcmin hcmax
  obtain ⟨CT, hCT, hloc⟩ := localized_norm_bound hχ hχs (aH := aH) (by linarith)
  refine ⟨A₀, hA₀, D₀, 64 * CT * C * Real.exp C + 1, by positivity,
    fun c hc U V r X S L hr hr1 hX hS hL M hM hjet hE hhB => ?_⟩
  set h := r * X ^ (-(1 / (2 * (d : ℝ)))) with hhdef
  obtain ⟨hh0, hhr⟩ := adaptive_radius_pos_le hr hX d
  have hh1 : h ≤ 1 := hhr.trans hr1
  set B := A₀ * (1 + M) ^ D₀ + 1 with hB
  have hB0 : 0 ≤ B := by positivity
  have hX0 : 0 < X := by linarith
  -- the cell condition `(h/r)^{2d} E_r ≤ 1`
  have hpow : (h / r) ^ (2 * d) = X⁻¹ := adaptive_radius_pow hr hX0 hd
  have hcellE : ∀ (W : SmoothLocal) (i : ℕ), ∫⁻ x in cell L i, positiveEnergy c aH r W.toFun x ≤
      ENNReal.ofReal X → ENNReal.ofReal ((h / r) ^ (2 * d)) *
        ∫⁻ x in cell L i, positiveEnergy c aH r W.toFun x ≤ 1 := by
    intro W i hW
    rw [hpow]
    calc ENNReal.ofReal X⁻¹ * ∫⁻ x in cell L i, positiveEnergy c aH r W.toFun x
        ≤ ENNReal.ofReal X⁻¹ * ENNReal.ofReal X := mul_le_mul_of_nonneg_left hW zero_le
      _ = 1 := by rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hX0.ne', ENNReal.ofReal_one]
  have hQ0 : 0 ≤ 4 * C * Real.exp C * B := by positivity
  have hstrip : ∀ W : SmoothLocal, (∀ i < 4 * L, ∀ m < d, ∀ x ∈ cell L i, ‖iteratedDeriv m W.toFun x‖ ≤ M) →
      (∀ i < 4 * L, ∫⁻ x in cell L i, positiveEnergy c aH r W.toFun x ≤ ENNReal.ofReal X) →
      factorialNormSq aH h (Icc (-2 * (L : ℝ)) (2 * (L : ℝ))) W ≤
        ENNReal.ofReal (4 * L * (4 * C * Real.exp C * B)) := by
    intro W hW hWE
    refine strip_norm_bound hL W hQ0 fun i hi => ?_
    exact hcell c hc h r hh0 hh1 hhr W L i M hM (hW i hi) (hcellE W i (hWE i hi)) hhB
  have hU := hstrip U (fun i hi m hm x hx => (hjet i hi m hm x hx).1) (fun i hi => (hE i hi).1)
  have hV := hstrip V (fun i hi m hm x hx => (hjet i hi m hm x hx).2) (fun i hi => (hE i hi).2)
  refine (hloc U V S h L hS hL hh0.le hh1 _ _ (by positivity) (by positivity) hU hV).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have : CT * (2 * (4 * L * (4 * C * Real.exp C * B)) + 2 * (4 * L * (4 * C * Real.exp C * B))) =
      64 * CT * C * Real.exp C * L * B := by ring
  rw [this]
  have : 0 ≤ L * B := by positivity
  nlinarith

end NlsGge.InfiniteVolume.Hierarchy.UniquenessGeneric
