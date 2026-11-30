import NlsGge.InfiniteVolume.PositiveEnergy.TupleBound
import NlsGge.InfiniteVolume.PositiveEnergy.MO15Analytic.Tail

/-!
# MO-15 (adapter G1, part 3): the finite-plane bound in the hard-chain `sectorT` form
-/

set_option autoImplicit false
open scoped ENNReal ComplexConjugate

namespace NlsGge.InfiniteVolume.PositiveEnergy

open NlsGge.Hierarchy.Positive NlsGge.Hierarchy.Positive.FourierWords
open NlsGge.Hierarchy.Positive.WordSymbol NlsGge.InfiniteVolume

noncomputable section

theorem offB_sum_le' {L : ℝ} (hL : 0 < L) (cc : ℤ → ℂ) {S : Finset ℤ} (β : ℤ → ℝ)
    (hβ : ∀ n, ‖cc n‖ ≤ β n) (hβe : ∀ n, β (-n) = β n) (j : ℕ) (m' : ℤ) (w : ℝ) (hw : 0 ≤ w) :
    ENNReal.ofReal (∑ n0 : S,
        offB L (planeCoeff L cc (S := S)) (planeFreq L) (freq L m') w j n0) ≤
      ∑ k ∈ Finset.Icc 1 j, ENNReal.ofReal ((L⁻¹) ^ k * w) *
        ∑ p : Paths k, MO15Analytic.sectorT j k L m' (fun _ => β) := by
  have hβ0 : ∀ n, 0 ≤ β n := fun n => (norm_nonneg _).trans (hβ n)
  have hoff : ∀ n0 : S, offB L (planeCoeff L cc (S := S)) (planeFreq L) (freq L m') w j n0 =
      ∑ k ∈ Finset.Icc 1 j, ∑ p : Paths k, ∑ lab : Fin (2 * k) → S,
        sectorTerm L (planeCoeff L cc (S := S)) (freq L m') w j k p n0 lab := by
    intro n0
    unfold offB; unfold offBound
    beta_reduce
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw, sectorTerm]
  simp_rw [hoff]
  rw [Finset.sum_comm]
  have hnn : ∀ k, ∀ p : Paths k, 0 ≤ ∑ n0 : S, ∑ lab : Fin (2 * k) → S,
      sectorTerm L (planeCoeff L cc (S := S)) (freq L m') w j k p n0 lab :=
    fun k p => Finset.sum_nonneg fun n0 _ => Finset.sum_nonneg fun lab _ =>
      sectorTerm_nonneg hL _ _ _ hw j k p n0 lab
  have hk : ∀ k ∈ Finset.Icc 1 j, ∑ n0 : S, ∑ p : Paths k, ∑ lab : Fin (2 * k) → S,
        sectorTerm L (planeCoeff L cc (S := S)) (freq L m') w j k p n0 lab = ∑ p : Paths k,
          ∑ n0 : S, ∑ lab : Fin (2 * k) → S,
        sectorTerm L (planeCoeff L cc (S := S)) (freq L m') w j k p n0 lab :=
    fun k _ => Finset.sum_comm
  rw [Finset.sum_congr rfl hk]
  rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => Finset.sum_nonneg fun p _ => hnn k p)]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun p _ => hnn k p)]
  have hts : ∑' n, tupleTerm L j k m' β n ≤ MO15Analytic.sectorT j k L m' (fun _ => β) := by
    unfold MO15Analytic.sectorT
    refine ENNReal.tsum_le_tsum fun n => ?_
    unfold tupleTerm
    split_ifs
    · refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
      have hH := tupleH_nonneg L m' n
      unfold MO15Analytic.hierCoeff
      show _ ≤ (16:ℝ) ^ k * ((2 * j - k).choose k : ℝ) * (MO15Analytic.Hfreq L m' n) ^ (2 * j - 2 * k)
      have : MO15Analytic.Hfreq L m' n = tupleH L m' n := rfl
      rw [this]
      have h4 : (4 : ℝ) ^ k ≤ 16 ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
      have h0 : 0 ≤ ((2 * j - k).choose k : ℝ) * tupleH L m' n ^ (2 * j - 2 * k) := by positivity
      calc (4 : ℝ) ^ k * ((2 * j - k).choose k : ℝ) * tupleH L m' n ^ (2 * j - 2 * k)
          = 4 ^ k * (((2 * j - k).choose k : ℝ) * tupleH L m' n ^ (2 * j - 2 * k)) := by ring
        _ ≤ 16 ^ k * (((2 * j - k).choose k : ℝ) * tupleH L m' n ^ (2 * j - 2 * k)) := by gcongr
        _ = _ := by ring
    · exact le_rfl
  calc ∑ p : Paths k, ENNReal.ofReal (∑ n0 : S, ∑ lab : Fin (2 * k) → S,
        sectorTerm L (planeCoeff L cc (S := S)) (freq L m') w j k p n0 lab)
      ≤ ∑ p : Paths k, ENNReal.ofReal ((L⁻¹) ^ k * w) *
          MO15Analytic.sectorT j k L m' (fun _ => β) :=
        Finset.sum_le_sum fun p _ => (sector_le hL cc β hβ hβe j k p m' w hw).trans
          (mul_le_mul' le_rfl hts)
    _ = _ := by rw [Finset.mul_sum]

end

end NlsGge.InfiniteVolume.PositiveEnergy
