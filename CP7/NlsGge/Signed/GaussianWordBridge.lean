import NlsGge.Signed.GaussianWordDefinitions
import NlsGge.InfiniteVolume.Fields.GaussianWordSectorsCharacterization

/-!
# DEF-GAUSSIAN-WORD-SECTORS: bridge theorems (preview, pending independent review)


104-165: the characterization of the word-sector coefficients via `chargePoly`.
-/

open MeasureTheory
open scoped ENNReal Topology

noncomputable section
namespace NlsGge.Signed.Periodic

/-! ### Round 14: characterization steps (a)-(d) (proved in the GaussianWordSectors* modules) -/

theorem chargePoly_exists (S : ℝ → ℝ) (L : ℝ) (N n : ℕ) (hL : 0 < L)
    (hS : ∀ m : ℤ, 0 < S (physicalFrequency L m)) :
    ∃ P : Polynomial ℝ, (∀ ε : ℝ, expectedScaledCharge S L N n ε = P.eval ε) ∧
      P.natDegree ≤ 2 * n + 2 ∧ P.coeff 0 = 0 ∧ P.coeff 1 = 0 ∧
      (∀ k : ℕ, P.coeff (2 * k + 1) = 0) ∧
      (∀ k : ℕ, wordSectorCoefficient S L N n k = P.coeff (2 * k + 2)) ∧
      (∑ k ∈ Finset.range (n + 1), P.coeff (2 * k + 2) = P.eval 1) ∧
      P.coeff 2 = L⁻¹ * ∑ m ∈ NlsGge.Pilot.symmetricModes N,
        physicalFrequency L m ^ (2 * n) / S (physicalFrequency L m) := by
  obtain ⟨R, -, hR⟩ := NlsGge.Hierarchy.Positive.positive_density_charge_identity.1 n
  have hEq : ∀ ε : ℝ, expectedScaledCharge S L N n ε =
      (chargePoly (fun m => S (physicalFrequency L m)) L N R).eval ε :=
    fun ε => expected_eq_chargePoly_eval _ L N R hR ε
  refine ⟨chargePoly (fun m => S (physicalFrequency L m)) L N R, hEq,
    chargePoly_natDegree_le _ L N R, chargePoly_coeff_zero_one _ L N R hR 0 (by norm_num),
    chargePoly_coeff_zero_one _ L N R hR 1 (by norm_num), chargePoly_odd_coeff _ L N R hR, ?_,
    chargePoly_sum_identity _ L N R hR, chargePoly_coeff_two (fun m => S (physicalFrequency L m))
      hS L hL N R hR⟩
  intro k
  unfold wordSectorCoefficient
  rw [show expectedScaledCharge S L N n =
      fun ε => (chargePoly (fun m => S (physicalFrequency L m)) L N R).eval ε from funext hEq,
    taylorCoefficient_polynomial]

/-- (d) sum identity: `∑_{k ≤ n} T_{n,k} = L⁻¹ 𝔼 Q_{2n,L}(U_{L,N})`. -/
theorem wordSector_sum_identity (S : ℝ → ℝ) (L : ℝ) (N n : ℕ) (hL : 0 < L)
    (hS : ∀ m : ℤ, 0 < S (physicalFrequency L m)) :
    ∑ k ∈ Finset.range (n + 1), wordSectorCoefficient S L N n k
      = expectedScaledCharge S L N n 1 := by
  obtain ⟨P, hP, -, -, -, -, hW, hsum, -⟩ := chargePoly_exists S L N n hL hS
  rw [Finset.sum_congr rfl (fun k _ => hW k), hsum, hP 1]

/-- (c)/(even part): `T_{n,0} = ∫ ξ^{2n} dσ_{L,N}` in the covariance-measure form. -/
theorem integral_covarianceMeasure_pow (S : ℝ → ℝ) (L : ℝ) (N n : ℕ) (hL : 0 < L)
    (hS : ∀ m : ℤ, 0 < S (physicalFrequency L m)) :
    ∫ x : ℝ, x ^ (2 * n) ∂(covarianceMeasure S L N)
      = ∑ m ∈ NlsGge.Pilot.symmetricModes N,
          1 / (L * S (physicalFrequency L m)) * physicalFrequency L m ^ (2 * n) := by
  unfold covarianceMeasure
  rw [integral_finsetSum_measure]
  · apply Finset.sum_congr rfl
    intro m _
    rw [integral_smul_measure, integral_dirac, smul_eq_mul,
      ENNReal.toReal_ofReal (by have := hS m; positivity)]
  · intro m _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- (c): `T_{n,0} = ∫ ξ^{2n} dσ_{L,N}`, the zero-order word-sector coefficient. -/
theorem wordSector_zero_eq_integral (S : ℝ → ℝ) (L : ℝ) (N n : ℕ) (hL : 0 < L)
    (hS : ∀ m : ℤ, 0 < S (physicalFrequency L m)) :
    wordSectorCoefficient S L N n 0 = ∫ x : ℝ, x ^ (2 * n) ∂(covarianceMeasure S L N) := by
  obtain ⟨P, -, -, -, -, -, hW, -, h2⟩ := chargePoly_exists S L N n hL hS
  have h0 := hW 0
  norm_num at h0
  rw [h0, h2, integral_covarianceMeasure_pow S L N n hL hS, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  ring

end NlsGge.Signed.Periodic
