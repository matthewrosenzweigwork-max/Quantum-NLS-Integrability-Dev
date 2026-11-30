import NlsGge.InfiniteVolume.PositiveEnergy.MO15Analytic.Convolution
import NlsGge.InfiniteVolume.PositiveEnergy.MultiplierDecay
import NlsGge.InfiniteVolume.Fields.Weighted

set_option autoImplicit false

/-!
# MO-15, block W4 (lattice sums)

Source: `proof:MO-15`, "The physical lattice sums and the multiplier":
`∑_n e^{−2c|2πn/L|^ρ} ≤ C L` (decreasing-profile comparison, static's `tsum_latticeProfile_le`), and for
each unselected slot `∑_n e^{−c|ξ_n|^ρ} b_i(n) ≲ √L ‖b_i‖`.  LOCAL ROUTE (log.md): AM–GM
`2eb ≤ e²/√L + √L b²` instead of Cauchy–Schwarz, giving `√L (C₁ + M²)/2`.
-/

noncomputable section
open Finset MeasureTheory
open scoped ENNReal Real

namespace NlsGge.InfiniteVolume.PositiveEnergy.MO15Analytic

open NlsGge.InfiniteVolume

/-- `∑_{n∈ℤ} e^{−c|ξ_{n,L}|^ρ} ≤ C₁ L` uniformly in `L ≥ 1` (ENNReal form). -/
theorem lattice_exp_sum {c ρ : ℝ} (hc : 0 < c) (hρ : 0 < ρ) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ L : ℝ, 1 ≤ L →
      ∑' n : ℤ, ENNReal.ofReal (Real.exp (-c * |freq L n| ^ ρ)) ≤ ENNReal.ofReal (C₁ * L) := by
  set I : ℝ := ∫ x in Set.Ioi (0 : ℝ), expProfile c ρ x with hI
  have hI0 : 0 ≤ I := setIntegral_nonneg measurableSet_Ioi fun x _ => (expProfile_pos _ _ _).le
  refine ⟨1 + I / π, by positivity, fun L hL => ?_⟩
  have hL0 : 0 < L := by linarith
  set h : ℝ := 2 * π / L with hh
  have hh0 : 0 < h := by positivity
  have he : ∀ n : ℤ, Real.exp (-c * |freq L n| ^ ρ) = latticeProfile c ρ h n := by
    intro n
    simp only [latticeProfile, expProfile, freq, hh]
    congr 3
    ring
  simp_rw [he]
  rw [← ENNReal.ofReal_tsum_of_nonneg (f := latticeProfile c ρ h) (fun n => (expProfile_pos _ _ _).le)
    (summable_latticeProfile hc hρ hh0)]
  refine ENNReal.ofReal_le_ofReal ((tsum_latticeProfile_le hc hρ hh0).trans ?_)
  have h5 : 2 * (I / h) = L * (I / π) := by
    rw [hh]; field_simp
  rw [h5]
  have : I / π ≤ L * (I / π) := le_mul_of_one_le_left (by positivity) hL
  nlinarith

/-- One unselected slot: `∑ e b ≤ √L (C₁ + M²)/2` from `∑ e² ≤ C₁ L`, `∑ b² ≤ M²`. -/
theorem unselected_sum {L C₁ M : ℝ} (hL : 0 < L) (e b : ℤ → ℝ) (he : ∀ n, 0 ≤ e n)
    (hb : ∀ n, 0 ≤ b n)
    (hE : ∑' n : ℤ, ENNReal.ofReal (e n ^ 2) ≤ ENNReal.ofReal (C₁ * L))
    (hB : ∑' n : ℤ, ENNReal.ofReal (b n ^ 2) ≤ ENNReal.ofReal (M ^ 2)) (hC₁ : 0 ≤ C₁) :
    ∑' n : ℤ, ENNReal.ofReal (e n * b n) ≤
      ENNReal.ofReal (Real.sqrt L * ((C₁ + M ^ 2) / 2)) := by
  set t : ℝ := Real.sqrt L with ht
  have ht0 : 0 < t := Real.sqrt_pos.2 hL
  have htt : t * t = L := Real.mul_self_sqrt hL.le
  have hpt : ∀ n, ENNReal.ofReal (e n * b n) ≤
      ENNReal.ofReal (t⁻¹ / 2) * ENNReal.ofReal (e n ^ 2) +
        ENNReal.ofReal (t / 2) * ENNReal.ofReal (b n ^ 2) := by
    intro n
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 0 ≤ (e n - t * b n) ^ 2 := sq_nonneg _
    have h2 : t⁻¹ / 2 * e n ^ 2 + t / 2 * b n ^ 2 - e n * b n = (e n - t * b n) ^ 2 / (2 * t) := by
      field_simp; ring
    have h3 : 0 ≤ (e n - t * b n) ^ 2 / (2 * t) := by positivity
    linarith
  calc ∑' n : ℤ, ENNReal.ofReal (e n * b n)
      ≤ ∑' n : ℤ, (ENNReal.ofReal (t⁻¹ / 2) * ENNReal.ofReal (e n ^ 2) +
          ENNReal.ofReal (t / 2) * ENNReal.ofReal (b n ^ 2)) := ENNReal.tsum_le_tsum hpt
    _ = ENNReal.ofReal (t⁻¹ / 2) * ∑' n : ℤ, ENNReal.ofReal (e n ^ 2) +
          ENNReal.ofReal (t / 2) * ∑' n : ℤ, ENNReal.ofReal (b n ^ 2) := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    _ ≤ ENNReal.ofReal (t⁻¹ / 2) * ENNReal.ofReal (C₁ * L) +
          ENNReal.ofReal (t / 2) * ENNReal.ofReal (M ^ 2) := by gcongr
    _ = ENNReal.ofReal (t * ((C₁ + M ^ 2) / 2)) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        rw [← htt]; field_simp

/-- The pair-selected slot family: decaying factor on the unselected slots only. -/
def pairSlot {N : ℕ} (i₁ i₂ : Fin N) (e : ℤ → ℝ) (b : Fin N → ℤ → ℝ) (i : Fin N) (n : ℤ) : ℝ :=
  if i = i₁ ∨ i = i₂ then b i n else e n * b i n

/-- **Lattice bound for one selected pair**: with all slots in the radius-`M` ball and the decaying
factor `e` (`∑ e² ≤ C₁ L`) on the `2k` unselected slots,
`∑_{n : Σ n_i = x} ∏_i F_i(n_i) ≤ M² (√L (C₁+M²)/2)^{2k}`. -/
theorem pair_lattice_bound {k : ℕ} {L C₁ M : ℝ} (hL : 0 < L) (hC₁ : 0 ≤ C₁) (e : ℤ → ℝ)
    (he : ∀ n, 0 ≤ e n) (hE : ∑' n : ℤ, ENNReal.ofReal (e n ^ 2) ≤ ENNReal.ofReal (C₁ * L))
    (b : Fin (2 * k + 2) → ℤ → ℝ) (hb : ∀ i n, 0 ≤ b i n)
    (hB : ∀ i, ∑' n : ℤ, ENNReal.ofReal (b i n ^ 2) ≤ ENNReal.ofReal (M ^ 2))
    {i₁ i₂ : Fin (2 * k + 2)} (hne : i₁ ≠ i₂) (x : ℤ) :
    ∑' n : Fin (2 * k + 2) → ℤ,
        (if ∑ i, n i = x then ∏ i, ENNReal.ofReal (pairSlot i₁ i₂ e b i (n i)) else 0) ≤
      ENNReal.ofReal (M ^ 2) * ENNReal.ofReal (Real.sqrt L * ((C₁ + M ^ 2) / 2)) ^ (2 * k) := by
  have hF0 : ∀ i n, 0 ≤ pairSlot i₁ i₂ e b i n := by
    intro i n; unfold pairSlot; split_ifs
    · exact hb i n
    · exact mul_nonneg (he n) (hb i n)
  exact pair_conv_bound (2 * k) (pairSlot i₁ i₂ e b) hF0 hne _ _
    (by simpa [pairSlot] using hB i₁) (by simpa [pairSlot] using hB i₂)
    (fun i h1 h2 => by
      simpa [pairSlot, h1, h2] using unselected_sum hL e (b i) he (hb i) hE (hB i) hC₁) x

end NlsGge.InfiniteVolume.PositiveEnergy.MO15Analytic
