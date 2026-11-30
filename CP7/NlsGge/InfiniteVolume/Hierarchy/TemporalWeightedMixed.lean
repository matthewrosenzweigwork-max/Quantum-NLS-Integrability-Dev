import NlsGge.InfiniteVolume.Hierarchy.TemporalEnergyEstimates
import NlsGge.InfiniteVolume.Hierarchy.TemporalEnergyWeights

/-!
# The weighted mixed-derivative assembly in HI-10

Source: proof:HI-10, D06-weighted-time-derivatives. This is an implication
from the exact HI-09 mixed-estimate contract. That input remains unproved;
it is not a premise of the approved HI-10 target. The weight/reindexing
step below is proved for every finite cutoff and then for the extended sum.
-/
set_option autoImplicit false
noncomputable section
open scoped BigOperators ContDiff NNReal

namespace NlsGge.InfiniteVolume.Hierarchy.TimeBoxSupport
open CP7HI09Probe

/-- The full mixed estimate of HI-09 implies the actual weighted derivative
bound, uniformly in the coefficient family and every finite density cutoff. -/
theorem finite_weighted_mixed_of_estimate
    (hMixed : mixedTemporalEstimateStatement)
    (S : Finset ℕ) (α : S → ℕ) (aH cminus cplus : ℝ)
    (haH : 0 ≤ aH) (hcminus : 0 < cminus) (hcc : cminus ≤ cplus) :
    ∃ A M : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ c : ℕ → ℝ≥0, (∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) →
      ∀ u : (S → ℝ) → ℝ → ℂ, IsJointSolution S u →
      ∀ (N : ℕ) (t : S → ℝ) (x : ℝ),
        (∑ k ∈ Finset.range N, ENNReal.ofReal
          (((c k : ℝ) * (1 / 2 : ℝ) ^ (2 * k) /
            ((k.factorial : ℝ) ^ 4 * ((k : ℝ) + 1) ^ aH)) *
            ∑ m ∈ Finset.Icc 1 (k + 1),
              ‖mixedTimeDerivative α (fun s => coefficient k (m : ℤ) (u s) x) t‖ ^ 2)) ≤
          ENNReal.ofReal
            (C * (1 + ∑ a ∈ Finset.range (A + 1), ‖iteratedDeriv a (u t) x‖) ^ M) *
              positiveEnergy c aH 1 (u t) x := by
  obtain ⟨A, M, K, hK, hMixed⟩ := hMixed S α
  obtain ⟨D, hD, hshift⟩ := finite_shifted_densities_le_energy
    (∑ j : S, 2 * (j : ℕ) * α j) (2 * ∑ j : S, α j)
    aH cminus cplus haH hcminus hcc
  refine ⟨A, M, (K + 1) * D, mul_pos (by linarith) hD,
    fun c hc u hu N t x => ?_⟩
  let R : ℝ := (1 + ∑ a ∈ Finset.range (A + 1), ‖iteratedDeriv a (u t) x‖) ^ M
  let w : ℕ → ℝ := fun k => (c k : ℝ) * (1 / 2 : ℝ) ^ (2 * k) /
    ((k.factorial : ℝ) ^ 4 * ((k : ℝ) + 1) ^ aH)
  let d : ℕ := 2 * ∑ j : S, α j
  let J : ℕ := ∑ j : S, 2 * (j : ℕ) * α j
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hw (k : ℕ) : 0 ≤ w k := by dsimp [w]; positivity
  calc
    _ ≤ ∑ k ∈ Finset.range N, ENNReal.ofReal ((K + 1) * R) *
        ENNReal.ofReal ((w k * ((k : ℝ) + 1) ^ d) *
          ∑ ℓ ∈ Finset.range (J + 1), NlsGge.Hierarchy.Positive.density (k + ℓ) (u t) x) := by
      apply Finset.sum_le_sum
      intro k hk
      rw [← ENNReal.ofReal_mul (mul_nonneg (by linarith) hR)]
      apply ENNReal.ofReal_le_ofReal
      have hbase := mul_le_mul_of_nonneg_left (hMixed u hu k t x) (hw k)
      have hρ : 0 ≤ ∑ ℓ ∈ Finset.range (J + 1),
          NlsGge.Hierarchy.Positive.density (k + ℓ) (u t) x :=
        Finset.sum_nonneg (fun ℓ _ => NlsGge.Hierarchy.Positive.density_nonneg _ _ _)
      have hKR : K * R ≤ (K + 1) * R := mul_le_mul_of_nonneg_right (by linarith) hR
      calc
        _ ≤ w k * (K * R * ((k : ℝ) + 1) ^ d *
            ∑ ℓ ∈ Finset.range (J + 1), NlsGge.Hierarchy.Positive.density (k + ℓ) (u t) x) := hbase
        _ ≤ w k * ((K + 1) * R * ((k : ℝ) + 1) ^ d *
            ∑ ℓ ∈ Finset.range (J + 1), NlsGge.Hierarchy.Positive.density (k + ℓ) (u t) x) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKR (by positivity)) hρ) (hw k)
        _ = _ := by ring
    _ = ENNReal.ofReal ((K + 1) * R) * ∑ k ∈ Finset.range N,
        ENNReal.ofReal ((w k * ((k : ℝ) + 1) ^ d) *
          ∑ ℓ ∈ Finset.range (J + 1), NlsGge.Hierarchy.Positive.density (k + ℓ) (u t) x) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ ENNReal.ofReal ((K + 1) * R) *
        (ENNReal.ofReal D * positiveEnergy c aH 1 (u t) x) :=
      mul_le_mul' le_rfl (hshift c hc N (u t) x)
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg (by linarith) hR)]
      congr 2
      dsimp [R]
      ring

/-- The extended nonnegative derivative sum follows from the finite estimates,
without assuming finiteness, summability or continuity of the infinite energy. -/
theorem weighted_mixed_of_estimate
    (hMixed : mixedTemporalEstimateStatement)
    (S : Finset ℕ) (α : S → ℕ) (aH cminus cplus : ℝ)
    (haH : 0 ≤ aH) (hcminus : 0 < cminus) (hcc : cminus ≤ cplus) :
    ∃ A M : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ c : ℕ → ℝ≥0, (∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) →
      ∀ u : (S → ℝ) → ℝ → ℂ, IsJointSolution S u →
      ∀ (t : S → ℝ) (x : ℝ),
        (∑' k : ℕ, ENNReal.ofReal
          (((c k : ℝ) * (1 / 2 : ℝ) ^ (2 * k) /
            ((k.factorial : ℝ) ^ 4 * ((k : ℝ) + 1) ^ aH)) *
            ∑ m ∈ Finset.Icc 1 (k + 1),
              ‖mixedTimeDerivative α (fun s => coefficient k (m : ℤ) (u s) x) t‖ ^ 2)) ≤
          ENNReal.ofReal
            (C * (1 + ∑ a ∈ Finset.range (A + 1), ‖iteratedDeriv a (u t) x‖) ^ M) *
              positiveEnergy c aH 1 (u t) x := by
  obtain ⟨A, M, C, hC, hfinite⟩ :=
    finite_weighted_mixed_of_estimate hMixed S α aH cminus cplus haH hcminus hcc
  refine ⟨A, M, C, hC, fun c hc u hu t x => ?_⟩
  rw [ENNReal.tsum_eq_iSup_nat]
  exact iSup_le (fun N => hfinite c hc u hu N t x)

end NlsGge.InfiniteVolume.Hierarchy.TimeBoxSupport
