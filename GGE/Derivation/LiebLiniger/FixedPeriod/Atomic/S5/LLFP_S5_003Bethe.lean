import LiebLiniger.FixedPeriod.Atomic.F0.LLFP_F0_004
import LiebLiniger.FixedPeriod.Spectral.FreePartition
import LiebLiniger.FixedPeriod.Spectral.ConvexBetheComparison
import LiebLiniger.FixedPeriod.Quantum.BetheOccupationConfigurations

/-!
LLFP-S5-003, layer 2: the complete Bethe basis versus finitely supported occupation configurations, and the
termwise Boltzmann comparison `exp(-λ(I)) ≤ exp(-ε ∑ₐ W(p_a))` of the interacting Bethe weight with the free
occupation weight (convexity of `W`, `LLFP_S5_001`). The sum over the index set `Σ N, AdmissibleLabels N` of
the Fock Bethe basis is reindexed to a sum over `ℤ →₀ ℕ` (`LLFP_F0_002`), under which `p_a` are the sorted free
frequencies `2π m_a / L`, so the free weight is `freeOccupationBoltzmann` (`LLFP_S5_002`).
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped BigOperators ENNReal
namespace LiebLiniger.FixedPeriod.S5003
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Spectral LiebLiniger.FixedPeriod.A008
  NlsGge NlsGge.Weights

/-- The complete set of Fock Bethe labels `Σ N, I` is in bijection with the finitely supported occupation
configurations on `ℤ` (`LLFP_F0_002`), sector by sector. -/
def labelConfigEquiv : (Σ N : ℕ, LLFPB4_B5_AdmissibleLabels N) ≃ (ℤ →₀ ℕ) :=
  (allOccupationBetheIndicesEquiv.symm).trans allOccupationConfigsEquiv

/-- The Bethe label of an occupation configuration `n`: particle number `configurationSize n` and the label
`I_a = m_a + a + 1 - (N+1)/2` of the sorted modes. -/
def configLabel (n : ℤ →₀ ℕ) : Σ N : ℕ, LLFPB4_B5_AdmissibleLabels N :=
  ⟨configurationSize n, occupationBetheIndexEquiv (configurationSize n) ⟨n, rfl⟩⟩

theorem labelConfigEquiv_symm (n : ℤ →₀ ℕ) : labelConfigEquiv.symm n = configLabel n := rfl

/-- Reindexing a nonnegative extended sum over all Bethe labels to a sum over occupation configurations. -/
theorem tsum_labels_eq (f : (Σ N : ℕ, LLFPB4_B5_AdmissibleLabels N) → ℝ≥0∞) :
    ∑' i, f i = ∑' n : ℤ →₀ ℕ, f (configLabel n) := by
  rw [← labelConfigEquiv.symm.tsum_eq f]
  rfl

/-- The real label tuple of the label of `n` (an `N = configurationSize n` tuple). -/
def configLabelVal (n : ℤ →₀ ℕ) : Fin (configurationSize n) → ℝ :=
  (occupationBetheIndexEquiv (configurationSize n) ⟨n, rfl⟩).val

/-- The sorted free frequencies of the label of `n` are `2π m / L` along the sorted modes. -/
theorem frequency_configLabel (L : ℝ) (n : ℤ →₀ ℕ) (a : Fin (configurationSize n)) :
    betheOccupationFrequency L (configLabelVal n) a =
      2 * Real.pi * ((configurationMode n a : ℤ) : ℝ) / L := by
  have h : configLabelVal n = betheQuantumOfIntegerLabels
      (fixedConfigurationModes (⟨n, rfl⟩ : FixedOccupationConfig (configurationSize n))).val := rfl
  rw [h, betheOccupationFrequency_quantumOfIntegerLabels]
  rfl

/-- The free weight `ε ∑ₐ W(p_a)` of the label of `n` is the exponent of `freeOccupationBoltzmann`. -/
theorem free_exponent_configLabel (c : ℕ → ℝ) (L ε : ℝ) (n : ℤ →₀ ℕ) :
    ε * ∑ a, weight c (betheOccupationFrequency L (configLabelVal n) a) =
      ε * ∑ m ∈ n.support, weight c (2 * Real.pi * (m : ℝ) / L) * (n m : ℝ) := by
  congr 1
  simp_rw [frequency_configLabel]
  rw [configuration_sum n (fun m : ℤ => weight c (2 * Real.pi * (m : ℝ) / L))]
  exact Finset.sum_congr rfl fun m _ => mul_comm _ _

theorem freeOccupationBoltzmann_eq_label (c : ℕ → ℝ) (L ε : ℝ) (n : ℤ →₀ ℕ) :
    freeOccupationBoltzmann c L ε n =
      ENNReal.ofReal (Real.exp (-(ε * ∑ a, weight c (betheOccupationFrequency L (configLabelVal n) a)))) := by
  rw [free_exponent_configLabel, freeOccupationBoltzmann]
  congr 2
  ring

section Compare
variable (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε) {c : ℕ → ℝ}

/-- Convexity (S5-001): `λ(I) = ε ∑ₐ W(k_a) ≥ ε ∑ₐ W(p_a)` for every admissible Bethe label. -/
theorem free_le_kEigenvalue (hc : CoefficientBounds c) {N : ℕ} (I : LLFPB4_B5_AdmissibleLabels N) :
    ε * ∑ a, weight c (betheOccupationFrequency L I.val a) ≤ kEigenvalue L ε hε c I := by
  have hL : 0 < L := Fact.out
  have h := auxiliaryRoots_weight_comparison hc L ε hL hε (betheOccupationFrequency L I.val)
    (LLFPB5_aux_G_freq_monotone L hL I.val I.property.1 I.property.2)
  have h2 := mul_le_mul_of_nonneg_left (sub_nonneg.mpr (sub_nonneg.mp (by
    simpa only [Finset.sum_sub_distrib] using h))) hε.le
  unfold kEigenvalue LLFPB5_G_canonicalRoots
  linarith

/-- Termwise Boltzmann comparison with the free occupation weight. -/
theorem boltzmann_le_free (hc : CoefficientBounds c) (n : ℤ →₀ ℕ) :
    ENNReal.ofReal (Real.exp (-kEigenvalue L ε hε c (configLabel n).2)) ≤
      freeOccupationBoltzmann c L ε n := by
  rw [freeOccupationBoltzmann_eq_label]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  exact neg_le_neg (free_le_kEigenvalue L ε hε hc _)

end Compare

end LiebLiniger.FixedPeriod.S5003
