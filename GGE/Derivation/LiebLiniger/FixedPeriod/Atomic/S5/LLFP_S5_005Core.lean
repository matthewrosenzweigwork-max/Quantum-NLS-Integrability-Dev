import LiebLiniger.FixedPeriod.Atomic.S5.LLFP_S5_003
import LiebLiniger.FixedPeriod.Atomic.S5.LLFP_S5_005Free

/-!
LLFP-S5-005, layer 2: the exact Bethe weight of an occupation configuration factors as the free Boltzmann
weight times `exp(-R_ε)`, where `R_ε = ε ∑ₐ (W(k_a) - W(p_a))` is the exact quantum remainder
(`configurationRemainder`, `LLFP_S4_017`), and `R_ε ≥ 0` (convexity, `LLFP_S5_001`).
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal
namespace LiebLiniger.FixedPeriod.S5005
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Spectral LiebLiniger.FixedPeriod.A008
  LiebLiniger.FixedPeriod.EXT LiebLiniger.FixedPeriod.S5003 NlsGge NlsGge.Weights

theorem auxiliaryRoots_congr {N : ℕ} (L ε : ℝ) (hL hL' : 0 < L) (hε hε' : 0 < ε) (l l' : Fin N → ℝ)
    (hl : l = l') (hp : Monotone l) (hp' : Monotone l') :
    auxiliaryRoots L ε hL hε l hp = auxiliaryRoots L ε hL' hε' l' hp' := by
  subst hl
  rfl

section Key
variable (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε) (c : ℕ → ℝ)

theorem canonicalRoots_configLabel (n : ℤ →₀ ℕ) :
    LLFPB5_G_canonicalRoots L ε hε (configLabel n).2 =
      auxiliaryRoots L ε (Fact.out : 0 < L) hε (configurationLabels L n)
        (configurationLabels_monotone L (Fact.out : 0 < L) n) := by
  unfold LLFPB5_G_canonicalRoots
  exact auxiliaryRoots_congr L ε _ _ hε hε _ _
    (funext fun a => frequency_configLabel L n a) _ _

/-- The exact Bethe exponent of the label of `n` is the free exponent plus the exact quantum remainder. -/
theorem kEigenvalue_configLabel (n : ℤ →₀ ℕ) :
    kEigenvalue L ε hε c (configLabel n).2 =
      ε * ∑ m ∈ n.support, weight c (2 * Real.pi * (m : ℝ) / L) * (n m : ℝ) +
        configurationRemainder c L ε (Fact.out : 0 < L) hε n := by
  set kk : Fin (configurationSize n) → ℝ := auxiliaryRoots L ε (Fact.out : 0 < L) hε (configurationLabels L n)
    (configurationLabels_monotone L (Fact.out : 0 < L) n) with hkk
  have h1 : kEigenvalue L ε hε c (configLabel n).2 = ε * ∑ a, weight c (kk a) := by
    unfold kEigenvalue
    rw [canonicalRoots_configLabel]
    rfl
  have h2 : configurationRemainder c L ε (Fact.out : 0 < L) hε n =
      ε * (∑ a, weight c (kk a) -
        ∑ m ∈ n.support, weight c (2 * Real.pi * (m : ℝ) / L) * (n m : ℝ)) := by
    unfold configurationRemainder configurationLabelRemainder
    rw [← Finset.mul_sum]
    congr 1
    calc ∑ m ∈ n.support, ∑ a ∈ Finset.univ.filter (fun a : Fin (configurationSize n) => configurationMode n a = m),
          (weight c (kk a) - weight c (2 * Real.pi * (m : ℝ) / L))
        = ∑ m ∈ n.support, ∑ a ∈ Finset.univ.filter (fun a : Fin (configurationSize n) => configurationMode n a = m),
          (weight c (kk a) - weight c (2 * Real.pi * ((configurationMode n a : ℤ) : ℝ) / L)) :=
          Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun a ha => by
            rw [(Finset.mem_filter.mp ha).2]
      _ = ∑ a : Fin (configurationSize n),
          (weight c (kk a) - weight c (2 * Real.pi * ((configurationMode n a : ℤ) : ℝ) / L)) :=
          Finset.sum_fiberwise_of_maps_to (fun a _ => configurationMode_mem_support n a) _
      _ = _ := by
          rw [Finset.sum_sub_distrib,
            configuration_sum n (fun m : ℤ => weight c (2 * Real.pi * (m : ℝ) / L))]
          congr 1
          exact Finset.sum_congr rfl fun m _ => mul_comm _ _
  rw [h1, h2]
  ring

theorem lam_configLabel (n : ℤ →₀ ℕ) :
    lam L ε hε c (configLabel n) =
      ε * ∑ m ∈ n.support, weight c (2 * Real.pi * (m : ℝ) / L) * (n m : ℝ) +
        configurationRemainder c L ε (Fact.out : 0 < L) hε n :=
  kEigenvalue_configLabel L ε hε c n

variable {c}

theorem configurationRemainder_nonneg (hc : CoefficientBounds c) (n : ℤ →₀ ℕ) :
    0 ≤ configurationRemainder c L ε (Fact.out : 0 < L) hε n := by
  have h := free_le_kEigenvalue L ε hε hc (configLabel n).2
  have h2 := free_exponent_configLabel c L ε n
  have h3 := kEigenvalue_configLabel L ε hε c n
  have h4 : ε * ∑ a, weight c (betheOccupationFrequency L (configLabel n).2.val a) =
      ε * ∑ a, weight c (betheOccupationFrequency L (configLabelVal n) a) := rfl
  linarith

/-- Termwise factorization of the exact Bethe weight: `exp(-λ(n)) = exp(-ε∑W(p)) · exp(-R(n))`. -/
theorem boltzmann_configLabel (n : ℤ →₀ ℕ) :
    ENNReal.ofReal (Real.exp (-lam L ε hε c (configLabel n))) =
      freeOccupationBoltzmann c L ε n *
        ENNReal.ofReal (Real.exp (-configurationRemainder c L ε (Fact.out : 0 < L) hε n)) := by
  unfold freeOccupationBoltzmann
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, lam_configLabel]
  congr 2
  ring

end Key

end LiebLiniger.FixedPeriod.S5005
