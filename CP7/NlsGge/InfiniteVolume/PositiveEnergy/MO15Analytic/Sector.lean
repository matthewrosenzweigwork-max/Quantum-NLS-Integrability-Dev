import NlsGge.InfiniteVolume.PositiveEnergy.MO15Analytic.KernelNormalized
import NlsGge.InfiniteVolume.PositiveEnergy.MO15Analytic.Lattice

set_option autoImplicit false

/-!
# MO-15, block W4: momentum-constrained sector sums at a fixed multiplier mode

Source: `proof:MO-15`, "The physical lattice sums and the multiplier".  For a multiplier mode `m`
(frequency `q = ξ_m`) and `2k+2` polarized inputs `β_i ≥ 0` with `∑_n W(ξ_n) β_i(n)² ≤ M²`
(`W = S⟨ξ⟩^{−2s}` the DEF-WEIGHTED weight), the momentum-constrained sum
`∑_{n : m + Σ n_i = 0} K_{J,k}(H) ∏_i β_i(n_i)` is bounded via the normalized kernel
(`normalized_kernel`), the partition by the selected pair (cost `(2k+2)²`) and `pair_lattice_bound`.
-/

noncomputable section
open Finset NlsGge.Signed
open scoped ENNReal

namespace NlsGge.InfiniteVolume.PositiveEnergy.MO15Analytic

open NlsGge.InfiniteVolume

/-- `H(m,n) = (|ξ_m| + Σ_i |ξ_{n_i}|)/2`. -/
def Hfreq (L : ℝ) {N : ℕ} (m : ℤ) (n : Fin N → ℤ) : ℝ :=
  (|freq L m| + ∑ i, |freq L (n i)|) / 2

/-- The momentum-constrained, hierarchy-summed sector sum at mode `m`. -/
def kernelSector (a : ℕ → ℝ) (J k : ℕ) (L : ℝ) (m : ℤ) (β : Fin (2 * k + 2) → ℤ → ℝ) : ℝ≥0∞ :=
  ∑' n : Fin (2 * k + 2) → ℤ, if ∑ i, n i = -m then
    ENNReal.ofReal (hierKernel a J k (Hfreq L m n)) * ∏ i, ENNReal.ofReal (β i (n i)) else 0

theorem freq_balanced {L : ℝ} {N : ℕ} (m : ℤ) (n : Fin N → ℤ) (h : ∑ i, n i = -m) :
    freq L m + ∑ i, freq L (n i) = 0 := by
  have hc : (m : ℝ) + ∑ i, (n i : ℝ) = 0 := by
    have : ((m + ∑ i, n i : ℤ) : ℝ) = 0 := by rw [h]; simp
    push_cast at this; exact this
  simp only [freq]
  rw [← sum_div, ← mul_sum, ← add_div, ← mul_add, hc]
  simp

/-- Sum over the selected pairs (partition by the chosen pair, enlarged to the full lattice). -/
theorem tsum_le_pairs {N : ℕ} (T : (Fin N → ℤ) → ℝ≥0∞)
    (Fp : Fin N → Fin N → (Fin N → ℤ) → ℝ≥0∞) (Y : ℝ≥0∞)
    (hT : ∀ n, T n ≤ ∑ i₁, ∑ i₂, if i₁ ≠ i₂ then Fp i₁ i₂ n else 0)
    (hF : ∀ i₁ i₂, i₁ ≠ i₂ → ∑' n, Fp i₁ i₂ n ≤ Y) :
    ∑' n, T n ≤ (N : ℝ≥0∞) ^ 2 * Y := by
  calc ∑' n, T n ≤ ∑' n, ∑ i₁, ∑ i₂, (if i₁ ≠ i₂ then Fp i₁ i₂ n else 0) := ENNReal.tsum_le_tsum hT
    _ = ∑ i₁, ∑ i₂, ∑' n, (if i₁ ≠ i₂ then Fp i₁ i₂ n else 0) := by
        rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
        refine sum_congr rfl fun i₁ _ => ?_
        rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    _ ≤ ∑ _i₁ : Fin N, ∑ _i₂ : Fin N, Y := by
        refine sum_le_sum fun i₁ _ => sum_le_sum fun i₂ _ => ?_
        by_cases h : i₁ ≠ i₂
        · simp_rw [if_pos h]; exact hF i₁ i₂ h
        · simp_rw [if_neg h, tsum_zero]; exact zero_le
    _ = (N : ℝ≥0∞) ^ 2 * Y := by simp [sq, mul_assoc]

/-- `∏_i pairSlot = (∏_{i ≠ i₁,i₂} e) · ∏_i b`. -/
theorem prod_pairSlot {N : ℕ} {i₁ i₂ : Fin N} (hne : i₁ ≠ i₂) (e : ℤ → ℝ) (b : Fin N → ℤ → ℝ)
    (n : Fin N → ℤ) :
    ∏ i, pairSlot i₁ i₂ e b i (n i) =
      (∏ i ∈ (univ.erase i₁).erase i₂, e (n i)) * ∏ i, b i (n i) := by
  rw [prod_split_two (fun i => pairSlot i₁ i₂ e b i (n i)) hne,
    prod_split_two (fun i => b i (n i)) hne]
  have hU : ∏ i ∈ (univ.erase i₁).erase i₂, pairSlot i₁ i₂ e b i (n i) =
      ∏ i ∈ (univ.erase i₁).erase i₂, (e (n i) * b i (n i)) := by
    refine prod_congr rfl fun i hi => ?_
    have h2 : i ≠ i₂ := (mem_erase.1 hi).1
    have h1 : i ≠ i₁ := (mem_erase.1 (mem_erase.1 hi).2).1
    simp [pairSlot, h1, h2]
  rw [hU, prod_mul_distrib]
  simp only [pairSlot, true_or, or_true, if_true]
  ring

/-- Pointwise normalized bound for one constrained tuple, enlarged to the sum over pairs.
`G` is any upper bound of the gain factor on the tuples considered. -/
theorem pointwise_pairs {p b : ℝ} (hp : 2 < p) {sc : ℕ → ℝ} (hS : IsConvexReference p b sc)
    {s : ℝ} {Cs c : ℝ} {a : ℕ → ℝ} (ha0 : ∀ j, 0 ≤ a j) {J k : ℕ} {L : ℝ}
    (hker : ∀ (q : ℝ) (r : Fin (2 * k + 2) → ℝ), q + ∑ i, r i = 0 →
        ∃ i₁ i₂ : Fin (2 * k + 2), i₁ ≠ i₂ ∧
          hierKernel a J k ((|q| + ∑ i, |r i|) / 2) *
              ∏ i, (Real.sqrt ((convexSobolevWeight (by linarith) hS s).toFun (r i)))⁻¹ ≤
            Cs ^ (k + 1) / (k.factorial : ℝ) *
              (if 1 ≤ (|q| + ∑ i, |r i|) / 2 then
                ((|q| + ∑ i, |r i|) / 2) ^ (-((k : ℝ) * (2 - 2 / p) - 2 * s)) else 1) *
              Real.exp (p * b ^ (2 / p) / 2 * |q| ^ (2 / p)) *
              ∏ i ∈ (univ.erase i₁).erase i₂, Real.exp (-c * |r i| ^ (2 / p)))
    (hCs : 0 ≤ Cs) (G : ℝ) (m : ℤ) (n : Fin (2 * k + 2) → ℤ) (hmom : ∑ i, n i = -m)
    (hG : (if 1 ≤ Hfreq L m n then Hfreq L m n ^ (-((k : ℝ) * (2 - 2 / p) - 2 * s)) else 1) ≤ G)
    (β bb : Fin (2 * k + 2) → ℤ → ℝ) (hbb : ∀ i t, 0 ≤ bb i t)
    (hβ : ∀ i t, β i t =
      (Real.sqrt ((convexSobolevWeight (by linarith) hS s).toFun (freq L t)))⁻¹ * bb i t) :
    ENNReal.ofReal (hierKernel a J k (Hfreq L m n)) * ∏ i, ENNReal.ofReal (β i (n i)) ≤
      ∑ i₁, ∑ i₂, if i₁ ≠ i₂ then
        ENNReal.ofReal (Cs ^ (k + 1) / (k.factorial : ℝ) * G *
          Real.exp (p * b ^ (2 / p) / 2 * |freq L m| ^ (2 / p))) *
        ∏ i, ENNReal.ofReal (pairSlot i₁ i₂ (fun t => Real.exp (-c * |freq L t| ^ (2 / p))) bb i
          (n i)) else 0 := by
  set W : ℝ → ℝ := (convexSobolevWeight (by linarith) hS s).toFun with hW
  obtain ⟨i₁, i₂, hne, hK⟩ := hker (freq L m) (fun i => freq L (n i)) (freq_balanced m n hmom)
  have hk0 : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  set e : ℤ → ℝ := fun t => Real.exp (-c * |freq L t| ^ (2 / p)) with he
  set X : ℝ := Cs ^ (k + 1) / (k.factorial : ℝ) with hX
  have hX0 : 0 ≤ X := by positivity
  have hG0 : 0 ≤ G := le_trans (by split_ifs <;> positivity) hG
  have hb0 : 0 ≤ ∏ i, bb i (n i) := prod_nonneg fun i _ => hbb i _
  have hH0 : 0 ≤ Hfreq L m n := by unfold Hfreq; positivity
  have hpw : ∀ i, 0 ≤ (Real.sqrt (W (freq L (n i))))⁻¹ := fun i => by positivity
  -- real inequality
  have hreal : hierKernel a J k (Hfreq L m n) * ∏ i, β i (n i) ≤
      X * G * Real.exp (p * b ^ (2 / p) / 2 * |freq L m| ^ (2 / p)) *
        ∏ i, pairSlot i₁ i₂ e bb i (n i) := by
    have hprodβ : ∏ i, β i (n i) =
        (∏ i, (Real.sqrt (W (freq L (n i))))⁻¹) * ∏ i, bb i (n i) := by
      rw [← prod_mul_distrib]; exact prod_congr rfl fun i _ => hβ i (n i)
    rw [hprodβ, prod_pairSlot hne, ← mul_assoc]
    have hK' : hierKernel a J k (Hfreq L m n) * ∏ i, (Real.sqrt (W (freq L (n i))))⁻¹ ≤
        X * G * Real.exp (p * b ^ (2 / p) / 2 * |freq L m| ^ (2 / p)) *
          ∏ i ∈ (univ.erase i₁).erase i₂, e (n i) := by
      refine hK.trans ?_
      have hE0 : 0 ≤ Real.exp (p * b ^ (2 / p) / 2 * |freq L m| ^ (2 / p)) *
          ∏ i ∈ (univ.erase i₁).erase i₂, Real.exp (-c * |freq L (n i)| ^ (2 / p)) :=
        mul_nonneg (Real.exp_pos _).le (prod_nonneg fun i _ => (Real.exp_pos _).le)
      have := mul_le_mul_of_nonneg_left hG hX0
      calc X * (if 1 ≤ Hfreq L m n then Hfreq L m n ^ (-((k : ℝ) * (2 - 2 / p) - 2 * s)) else 1) *
            Real.exp (p * b ^ (2 / p) / 2 * |freq L m| ^ (2 / p)) *
            ∏ i ∈ (univ.erase i₁).erase i₂, Real.exp (-c * |freq L (n i)| ^ (2 / p))
          = (X * (if 1 ≤ Hfreq L m n then
              Hfreq L m n ^ (-((k : ℝ) * (2 - 2 / p) - 2 * s)) else 1)) *
            (Real.exp (p * b ^ (2 / p) / 2 * |freq L m| ^ (2 / p)) *
            ∏ i ∈ (univ.erase i₁).erase i₂, Real.exp (-c * |freq L (n i)| ^ (2 / p))) := by ring
        _ ≤ (X * G) * (Real.exp (p * b ^ (2 / p) / 2 * |freq L m| ^ (2 / p)) *
            ∏ i ∈ (univ.erase i₁).erase i₂, Real.exp (-c * |freq L (n i)| ^ (2 / p))) :=
            mul_le_mul_of_nonneg_right this hE0
        _ = _ := by ring
    calc hierKernel a J k (Hfreq L m n) * (∏ i, (Real.sqrt (W (freq L (n i))))⁻¹) *
          ∏ i, bb i (n i)
        ≤ (X * G * Real.exp (p * b ^ (2 / p) / 2 * |freq L m| ^ (2 / p)) *
          ∏ i ∈ (univ.erase i₁).erase i₂, e (n i)) * ∏ i, bb i (n i) :=
          mul_le_mul_of_nonneg_right hK' hb0
      _ = _ := by ring
  -- to ENNReal and the pair sum
  have hβ0 : ∀ i, 0 ≤ β i (n i) := fun i => by rw [hβ]; exact mul_nonneg (hpw i) (hbb i _)
  have hps0 : ∀ i, 0 ≤ pairSlot i₁ i₂ e bb i (n i) := by
    intro i; unfold pairSlot; split_ifs
    · exact hbb i _
    · exact mul_nonneg (Real.exp_pos _).le (hbb i _)
  have hkey : ENNReal.ofReal (hierKernel a J k (Hfreq L m n)) * ∏ i, ENNReal.ofReal (β i (n i)) ≤
      ENNReal.ofReal (X * G * Real.exp (p * b ^ (2 / p) / 2 * |freq L m| ^ (2 / p))) *
        ∏ i, ENNReal.ofReal (pairSlot i₁ i₂ e bb i (n i)) := by
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => hβ0 i),
      ← ENNReal.ofReal_prod_of_nonneg (fun i _ => hps0 i),
      ← ENNReal.ofReal_mul (hierKernel_nonneg ha0 J k hH0), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hreal
  refine hkey.trans ?_
  have hsingle := Finset.single_le_sum (f := fun i₂' => if i₁ ≠ i₂' then
      ENNReal.ofReal (X * G * Real.exp (p * b ^ (2 / p) / 2 * |freq L m| ^ (2 / p))) *
        ∏ i, ENNReal.ofReal (pairSlot i₁ i₂' e bb i (n i)) else 0)
    (fun _ _ => zero_le) (mem_univ i₂)
  have hsingle2 := Finset.single_le_sum (f := fun i₁' => ∑ i₂', if i₁' ≠ i₂' then
      ENNReal.ofReal (X * G * Real.exp (p * b ^ (2 / p) / 2 * |freq L m| ^ (2 / p))) *
        ∏ i, ENNReal.ofReal (pairSlot i₁' i₂' e bb i (n i)) else 0)
    (fun _ _ => zero_le) (mem_univ i₁)
  simp only [hne, ne_eq, not_false_eq_true, if_true] at hsingle
  exact hsingle.trans hsingle2

end NlsGge.InfiniteVolume.PositiveEnergy.MO15Analytic
