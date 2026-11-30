import NlsGge.InfiniteVolume.PositiveEnergy.RiccatiInverse
import NlsGge.Signed.SymbolDefinitions

/-!
# MO-06 helpers (signed worker): Riccati inverse step, partial sums, absolute tail

Pure real-analysis helpers for `proof:MO-06`; the Gaussian input (MO-17) enters only through the
explicit hypothesis `Tendsto (partial sums) atTop atTop` of `tsum_eq_top_of_tendsto_partial`.

* `weight_zero_eq`: the undamped energy weight is `ofReal (factorialWeight p b j)`.
* `energy_eq_top_of_derivSum_eq_top`: from `riccati_inverse_bound` (IN-POSITIVE-INVERSE).
* `tsum_eq_top_of_tendsto_partial`: divergent partial sums give the extended sum `⊤`.
* `absoluteEnergy_eq_top_of_energy_eq_top`: the eventual coefficient lower bound transfers `⊤`
  from the completed energy to every absolute tail `J₀`.
-/

set_option autoImplicit false

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace NlsGge.InfiniteVolume.PositiveEnergy

open RiccatiInverse

/-- The undamped energy weight is the extended image of the real factorial weight. -/
theorem weight_zero_eq (p b : ℝ) (j : ℕ) :
    weight p 0 b j = ENNReal.ofReal (NlsGge.Signed.factorialWeight p b j) := by
  simp [weight, NlsGge.Signed.factorialWeight, Real.rpow_zero]

theorem factorialWeight_nonneg {p b : ℝ} (hb : 0 < b) (j : ℕ) :
    0 ≤ NlsGge.Signed.factorialWeight p b j := by
  unfold NlsGge.Signed.factorialWeight
  have : 0 ≤ b ^ (2 * j) := pow_nonneg hb.le _
  positivity

/-- Riccati-inverse step: an infinite weighted derivative square sum forces infinite energy. -/
theorem energy_eq_top_of_derivSum_eq_top {p a b : ℝ} (hp : 2 < p) (ha : 0 ≤ a) (hb : 0 < b)
    (v : SmoothLocal) (x : ℝ)
    (hsum : (∑' j : ℕ, weight p a b j * ENNReal.ofReal (‖iteratedDeriv j v.toFun x‖ ^ 2)) = ⊤) :
    energy p a b v x = ⊤ := by
  by_contra hne
  have hlt : energy p a b v x < ⊤ := lt_top_iff_ne_top.mpr hne
  have hR2 : riccatiNormSq p a b 1 v x < ⊤ := lt_of_le_of_lt (riccatiNormSq_one_le_energy v x) hlt
  have hR : riccatiNorm p a b 1 v x < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg (by norm_num) hR2.ne
  have := (riccati_inverse_bound hp ha hb).2.2.1 v x hR
  rw [hsum] at this
  exact lt_irrefl _ this

/-- Divergent real partial sums give the extended sum `⊤`. -/
theorem tsum_eq_top_of_tendsto_partial {p b : ℝ} (hb : 0 < b) (y : ℕ → ℝ)
    (hY : Tendsto (fun J : ℕ => ∑ j ∈ Finset.range (J + 1),
      NlsGge.Signed.factorialWeight p b j * y j) atTop atTop) (hy : ∀ j, 0 ≤ y j) :
    (∑' j : ℕ, weight p 0 b j * ENNReal.ofReal (y j)) = ⊤ := by
  by_contra hne
  set T := ∑' j : ℕ, weight p 0 b j * ENNReal.ofReal (y j) with hT
  have hle : ∀ J : ℕ, ∑ j ∈ Finset.range (J + 1),
      NlsGge.Signed.factorialWeight p b j * y j ≤ T.toReal := by
    intro J
    have h1 : ENNReal.ofReal (∑ j ∈ Finset.range (J + 1),
        NlsGge.Signed.factorialWeight p b j * y j) ≤ T := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (factorialWeight_nonneg hb j) (hy j))]
      refine le_trans (Finset.sum_le_sum fun j _ => ?_) (ENNReal.sum_le_tsum _)
      rw [weight_zero_eq, ENNReal.ofReal_mul (factorialWeight_nonneg hb j)]
    exact (ENNReal.ofReal_le_iff_le_toReal hne).mp h1
  obtain ⟨J, hJ⟩ := (hY.eventually_gt_atTop T.toReal).exists
  exact absurd (hle J) (not_le.mpr hJ)

/-- Eventual coefficientwise lower bound: infinite completed energy gives infinite absolute tail. -/
theorem absoluteEnergy_eq_top_of_energy_eq_top {p b : ℝ} (β : ℕ → ℝ)
    {c : ℝ} (hc : 0 < c) {J₁ : ℕ}
    (hβ : ∀ j : ℕ, J₁ ≤ j → c * NlsGge.Signed.factorialWeight p b j ≤ |β j|)
    (J₀ : ℕ) (v : SmoothLocal) (x : ℝ) (he : energy p 0 b v x = ⊤) :
    absoluteEnergy β 0 J₀ v x = ⊤ := by
  set d : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal (NlsGge.Hierarchy.Positive.density k v.toFun x)
    with hd
  set A : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal (|β k|) * d k with hA
  have hAE : absoluteEnergy β 0 J₀ v x = ∑' j : ℕ, A (j + J₀) := by
    unfold absoluteEnergy
    refine tsum_congr fun j => ?_
    simp [hA, hd, Real.rpow_zero]
  rw [hAE]
  set g : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal c * (weight p 0 b k * d k) with hg
  have hgtop : (∑' k, g k) = ⊤ := by
    simp only [hg]
    rw [ENNReal.tsum_mul_left]
    have : (∑' k, weight p 0 b k * d k) = ⊤ := he
    rw [this]
    exact ENNReal.mul_top (by simpa using hc)
  set J₂ := max J₀ J₁ with hJ₂
  have hgA : ∀ k, J₁ ≤ k → g k ≤ A k := by
    intro k hk
    have hw : ENNReal.ofReal c * weight p 0 b k ≤ ENNReal.ofReal (|β k|) := by
      rw [weight_zero_eq, ← ENNReal.ofReal_mul hc.le]
      exact ENNReal.ofReal_le_ofReal (hβ k hk)
    show ENNReal.ofReal c * (weight p 0 b k * d k) ≤ ENNReal.ofReal (|β k|) * d k
    rw [← mul_assoc]
    exact mul_le_mul_left hw _
  have gfin : ∀ k, g k ≠ ⊤ := by
    intro k
    simp only [hg, hd]
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top (by rw [weight]; exact ENNReal.ofReal_lt_top)
          ENNReal.ofReal_lt_top)).ne
  clear_value g d A
  -- tail of g is infinite
  have hgtail : (∑' j, g (j + J₂)) = ⊤ := by
    by_contra hne
    have hs := (Summable.sum_add_tsum_nat_add' (f := g) (k := J₂) ENNReal.summable)
    have h3 : (∑ i ∈ Finset.range J₂, g i) ≠ ⊤ := (ENNReal.sum_lt_top.mpr fun k _ => (gfin k).lt_top).ne
    have h4 : (∑' k, g k) ≠ ⊤ := by
      rw [← hs]; exact ENNReal.add_ne_top.mpr ⟨h3, hne⟩
    exact h4 hgtop
  have h1 : (∑' j, g (j + J₂)) ≤ ∑' j, A (j + J₂) :=
    ENNReal.tsum_le_tsum fun j => hgA _ (le_trans (le_max_right _ _) (Nat.le_add_left _ _))
  have h2 : (∑' j, A (j + J₂)) ≤ ∑' j, A (j + J₀) := by
    obtain ⟨m, hm⟩ : ∃ m, J₂ = J₀ + m := ⟨J₂ - J₀, by omega⟩
    have hinj : Function.Injective (fun j : ℕ => j + m) := fun a b h => by simpa using h
    have := ENNReal.tsum_comp_le_tsum_of_injective hinj (fun j => A (j + J₀))
    refine le_trans (le_of_eq (tsum_congr fun j => ?_)) this
    simp only [hm]
    congr 1; omega
  exact top_le_iff.mp (hgtail ▸ h1.trans h2)

end NlsGge.InfiniteVolume.PositiveEnergy
