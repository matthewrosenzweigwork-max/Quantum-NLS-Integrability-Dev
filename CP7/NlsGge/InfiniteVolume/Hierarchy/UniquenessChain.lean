import NlsGge.InfiniteVolume.Hierarchy.UniquenessWiring
import NlsGge.InfiniteVolume.Hierarchy.UniquenessLowOrder

/-!
# HI-01 per-time chain, part A (hard-chain, round 55): `N²_{h,ℝ}(f) ≤ C L B`


* `cell_energy_bound`: on a unit cell, with the jets of order `< d` bounded by `M` there and
  `(h/r)^{2d} E_r(cell) ≤ 1`, the cell energy at radius `h` is at most `B = A(1+M)^D + 1`;
* `cell_norm_bound`: certified HI-07 on the cell (`h B ≤ 1`): `N²_{h,cell} ≤ 4Ce^C B`;
* `strip_norm_bound`: summing the `4L` cells, `N²_{h,[−2L,2L]} ≤ 16 L C e^C B`;
* `localized_norm_bound`: weak triangle + cutoff transfer:
  `N²_{h,ℝ}(a_S χ(·/L)(u − v)) ≤ C_T · 2 · (strip bounds of u and v)`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped NNReal ContDiff

namespace NlsGge.InfiniteVolume.Hierarchy.UniquenessGeneric

open NlsGge.InfiniteVolume.Hierarchy

theorem cell_energy_bound (d : ℕ) {aH : ℝ} (haH : 0 ≤ aH) (cmax : ℝ≥0) :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ D : ℕ, ∀ (c : ℕ → ℝ≥0), (∀ k, c k ≤ cmax) → ∀ h r : ℝ, 0 < h → h ≤ 1 → h ≤ r →
      ∀ (u : ℝ → ℂ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u → ∀ (I : Set ℝ), volume I ≤ 1 →
      ∀ M : ℝ, 0 ≤ M → (∀ m < d, ∀ x ∈ I, ‖iteratedDeriv m u x‖ ≤ M) →
      ENNReal.ofReal ((h / r) ^ (2 * d)) * ∫⁻ x in I, positiveEnergy c aH r u x ≤ 1 →
        ∫⁻ x in I, positiveEnergy c aH h u x ≤ ENNReal.ofReal (A * (1 + M) ^ D + 1) := by
  obtain ⟨A, hA, D, hlow⟩ := lowOrder_le d haH cmax
  refine ⟨A, hA, D, fun c hc h r hh hh1 hhr u hu I hI M hM hjet hE => ?_⟩
  have hsplit := lintegral_positiveEnergy_adaptive c aH hh hhr d hu I hE
  have hlowI : ∫⁻ x in I, ∑ k ∈ Finset.range d,
      ENNReal.ofReal (energyCoeff c aH h k * NlsGge.Hierarchy.Positive.density k u x) ≤
      ENNReal.ofReal (A * (1 + M) ^ D) := by
    calc ∫⁻ x in I, ∑ k ∈ Finset.range d,
          ENNReal.ofReal (energyCoeff c aH h k * NlsGge.Hierarchy.Positive.density k u x)
        ≤ ∫⁻ x in I, ENNReal.ofReal (A * (1 + M) ^ D) := by
          refine setLIntegral_mono_ae ?_ ?_
          · exact measurable_const.aemeasurable
          · refine Filter.Eventually.of_forall fun x hx => ?_
            have hnn : ∀ k ∈ Finset.range d, 0 ≤ energyCoeff c aH h k *
                NlsGge.Hierarchy.Positive.density k u x := fun k _ => by
              have := NlsGge.Hierarchy.Positive.density_nonneg k u x
              have : 0 ≤ energyCoeff c aH h k := by unfold energyCoeff; have := (c k).2; positivity
              positivity
            rw [← ENNReal.ofReal_sum_of_nonneg hnn]
            exact ENNReal.ofReal_le_ofReal (hlow c hc h hh hh1 u hu x M hM fun m hm => hjet m hm x hx)
      _ = ENNReal.ofReal (A * (1 + M) ^ D) * volume I := by rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal (A * (1 + M) ^ D) * 1 := mul_le_mul_of_nonneg_left hI zero_le
      _ = _ := mul_one _
  calc ∫⁻ x in I, positiveEnergy c aH h u x ≤ ENNReal.ofReal (A * (1 + M) ^ D) + 1 :=
        hsplit.trans (add_le_add hlowI le_rfl)
    _ = ENNReal.ofReal (A * (1 + M) ^ D + 1) := by
        rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_one]

theorem cell_norm_bound (d : ℕ) {aH : ℝ} (haH : 2 < aH) (cmin cmax : ℝ≥0) (hcmin : 0 < cmin)
    (hcmax : cmin ≤ cmax) :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ D : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (c : ℕ → ℝ≥0), (∀ k, cmin ≤ c k ∧ c k ≤ cmax) →
      ∀ h r : ℝ, 0 < h → h ≤ 1 → h ≤ r → ∀ (u : SmoothLocal) (L i : ℕ),
      ∀ M : ℝ, 0 ≤ M → (∀ m < d, ∀ x ∈ cell L i, ‖iteratedDeriv m u.toFun x‖ ≤ M) →
      ENNReal.ofReal ((h / r) ^ (2 * d)) * ∫⁻ x in cell L i, positiveEnergy c aH r u.toFun x ≤ 1 →
      h * (A * (1 + M) ^ D + 1) ≤ 1 →
        factorialNormSq aH h (cell L i) u ≤ ENNReal.ofReal (4 * C * Real.exp C * (A * (1 + M) ^ D + 1)) := by
  obtain ⟨A, hA, D, hE⟩ := cell_energy_bound d (by linarith) cmax
  obtain ⟨C, hC, hN⟩ := factorialNormSq_le_of_energy_le aH haH cmin cmax hcmin hcmax
  refine ⟨A, hA, D, C, hC, fun c hc h r hh hh1 hhr u L i M hM hjet hEr hhB => ?_⟩
  have hvol : volume (cell L i) = 1 := volume_cell L i
  have hEh := hE c (fun k => (hc k).2) h r hh hh1 hhr u.toFun (contDiff_smoothLocal u) (cell L i)
    hvol.le M hM hjet hEr
  exact hN c hc h hh hh1 (cell L i) (cell_ordConnected L i) hvol.ge u _ (by positivity) hhB hEh

theorem strip_norm_bound {aH h Q : ℝ} {L : ℕ} (hL : 1 ≤ L) (u : SmoothLocal) (hQ : 0 ≤ Q)
    (hcell : ∀ i < 4 * L, factorialNormSq aH h (cell L i) u ≤ ENNReal.ofReal Q) :
    factorialNormSq aH h (Icc (-2 * (L : ℝ)) (2 * (L : ℝ))) u ≤ ENNReal.ofReal (4 * L * Q) :=
  factorialNormSq_Icc_le_cells aH h hL u hQ hcell

/-- weak triangle + cutoff transfer at one time -/
theorem localized_norm_bound {χ : ℝ → ℝ} (hχ : NlsGge.InfiniteVolume.Analysis.IsGevrey (3 / 2) χ)
    (hχs : tsupport χ ⊆ Icc (-2) 2) {aH : ℝ} (haH : 0 ≤ aH) :
    ∃ CT : ℝ, 0 ≤ CT ∧ ∀ (u v : SmoothLocal) (S h : ℝ) (L : ℕ), 1 ≤ S → 1 ≤ L → 0 ≤ h → h ≤ 1 →
      ∀ Qu Qv : ℝ, 0 ≤ Qu → 0 ≤ Qv →
      factorialNormSq aH h (Icc (-2 * (L : ℝ)) (2 * (L : ℝ))) u ≤ ENNReal.ofReal Qu →
      factorialNormSq aH h (Icc (-2 * (L : ℝ)) (2 * (L : ℝ))) v ≤ ENNReal.ofReal Qv →
      ∑' k, NlsGge.InfiniteVolume.PositiveEnergy.weight 4 aH h k *
          ∫⁻ x, ENNReal.ofReal (‖iteratedDeriv k
            (fun x => ((weightS S x : ℝ) : ℂ) * ((χ (x / (L : ℝ)) : ℝ) : ℂ) * (u.toFun x - v.toFun x)) x‖ ^ 2) ≤
        ENNReal.ofReal (CT * (2 * Qu + 2 * Qv)) := by
  obtain ⟨CT, hCT, hT⟩ := localized_norm_transfer hχ hχs haH
  refine ⟨CT, hCT, fun u v S h L hS hL hh0 hh1 Qu Qv hQu hQv hu hv => ?_⟩
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hT' := hT u.toFun v.toFun (contDiff_smoothLocal u) (contDiff_smoothLocal v) S L h hS hL1 hh0 hh1
  have hw : ContDiff ℝ ∞ (fun x => u.toFun x - v.toFun x) :=
    (contDiff_smoothLocal u).sub (contDiff_smoothLocal v)
  have htri := factorialNormSq_sub_le aH h (Icc (-2 * (L : ℝ)) (2 * (L : ℝ))) u v
    (SmoothField.ofContDiff _ hw) rfl
  have hsum : factorialNormSq aH h (Icc (-2 * (L : ℝ)) (2 * (L : ℝ))) (SmoothField.ofContDiff _ hw) ≤
      ENNReal.ofReal (2 * Qu + 2 * Qv) := by
    refine htri.trans ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    exact add_le_add (mul_le_mul_of_nonneg_left hu zero_le) (mul_le_mul_of_nonneg_left hv zero_le)
  refine hT'.trans ?_
  rw [ENNReal.ofReal_mul hCT]
  exact mul_le_mul_of_nonneg_left hsum zero_le

end NlsGge.InfiniteVolume.Hierarchy.UniquenessGeneric
