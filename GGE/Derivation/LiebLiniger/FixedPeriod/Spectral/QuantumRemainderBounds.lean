import LiebLiniger.FixedPeriod.Spectral.WeightedRootEstimates
import LiebLiniger.FixedPeriod.Spectral.RemainderBounds

/-! S4-012: the original per-label quantum remainder has a common summable
majorant, uniformly over every positive ε. The proof uses the actual sorted
floor configuration and its exact label multiplicities. -/
set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Spectral

open NlsGge NlsGge.Weights
open scoped BigOperators

variable {c : ℕ → ℝ}

/-- Finite triangle inequality with the exact multiplicity of a label block.
The particle bound is a local finite-sum input; the theorem below supplies it
from the checked full-weight estimate for actual canonical Bethe roots. -/
lemma configurationLabelRemainder_le_of_particle_bound (L ε : ℝ)
    (hL : 0 < L) (hε : 0 < ε) (n : ℤ →₀ ℕ) (m : ℤ) (B : ℝ)
    (hbound : ∀ a : Fin (configurationSize n), configurationMode n a = m →
      |weight c (auxiliaryRoots L ε hL hε (configurationLabels L n)
        (configurationLabels_monotone L hL n) a) -
          weight c (2 * Real.pi * (m : ℝ) / L)| ≤ B) :
    |configurationLabelRemainder c L ε hL hε n m| ≤ ε * (n m : ℝ) * B := by
  let s := Finset.univ.filter (fun a : Fin (configurationSize n) => configurationMode n a = m)
  let f := fun a : Fin (configurationSize n) =>
    weight c (auxiliaryRoots L ε hL hε (configurationLabels L n)
      (configurationLabels_monotone L hL n) a) - weight c (2 * Real.pi * (m : ℝ) / L)
  change |ε * ∑ a ∈ s, f a| ≤ _
  rw [abs_mul, abs_of_pos hε]
  calc
    ε * |∑ a ∈ s, f a| ≤ ε * ∑ a ∈ s, |f a| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs f s) hε.le
    _ ≤ ε * ∑ _a ∈ s, B := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun a ha => hbound a (Finset.mem_filter.mp ha).2)) hε.le
    _ = ε * (n m : ℝ) * B := by
      rw [Finset.sum_const, nsmul_eq_mul]
      change ε * ((s.card : ℝ) * B) = _
      have hcard : s.card = n m := configurationMode_count n m
      rw [hcard]
      ring

/-- S4-012 with the unchanged source envelope. Both positive constants are
chosen before the admissible action sequence, ε, and the label m. The two
inequalities respectively use the exact block multiplicity and the literal
floor bound. No root-limit or classical remainder input is involved. -/
theorem quantum_label_remainder_bound (b : CoefficientBounds c) (L : ℝ) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∃ κ : ℝ, 0 < κ ∧
      ∀ (E : ℤ → ℝ), E ∈ admissibleActionSet c L → ∀ (ε : ℝ) (hε : 0 < ε) (m : ℤ),
        let M := ∑' k : ℤ, E k
        let H := ∑' k : ℤ, (2 * Real.pi * (k : ℝ) / L) ^ 2 * E k
        let A := C * Real.exp (κ * M ^ (1 / 4 : ℝ)) * (1 + M + Real.sqrt H)
        |quantumLabelRemainderExtended b L ε hL hε m E| ≤
          A * weight c (2 * Real.pi * (m : ℝ) / L) * ε * (occupation ε E m : ℝ) /
            (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ) ∧
        A * weight c (2 * Real.pi * (m : ℝ) / L) * ε * (occupation ε E m : ℝ) /
            (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ) ≤
          A * weight c (2 * Real.pi * (m : ℝ) / L) * E m /
            (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ) := by
  obtain ⟨C, hC, κ, hκ, hroot⟩ := coupled_root_weight_bound b L hL
  refine ⟨C, hC, κ, hκ, ?_⟩
  intro E hE ε hε m
  dsimp only
  have hS := (fullWeightActionSum_ne_top_iff b L E hE.1).1 hE.2.ne
  let hs := (admissible_mass_energy_summable b L hL E hE.1 hS).1
  let n := occupationConfiguration E hE.1 hs ε
  let A := C * Real.exp (κ * (∑' k : ℤ, E k) ^ (1 / 4 : ℝ)) *
    (1 + (∑' k : ℤ, E k) +
      Real.sqrt (∑' k : ℤ, (2 * Real.pi * (k : ℝ) / L) ^ 2 * E k))
  have hM : 0 ≤ ∑' k : ℤ, E k := tsum_nonneg hE.1
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg hC.le (Real.exp_pos _).le)
    (by positivity)
  have hw : 0 ≤ weight c (2 * Real.pi * (m : ℝ) / L) :=
    (weight_pos b.lower b.upper c b.lower_pos b.lower_le b.le_upper _).le
  have hden : 0 ≤ (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ) :=
    Real.rpow_nonneg (Real.sqrt_nonneg _) _
  have hparticle (a : Fin (configurationSize n)) (ha : configurationMode n a = m) :
      |weight c (auxiliaryRoots L ε hL hε (configurationLabels L n)
        (configurationLabels_monotone L hL n) a) -
          weight c (2 * Real.pi * (m : ℝ) / L)| ≤
        A * weight c (2 * Real.pi * (m : ℝ) / L) /
          (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ) := by
    have hr : |weight c (auxiliaryRoots L ε hL hε (configurationLabels L n)
        (configurationLabels_monotone L hL n) a) - weight c (configurationLabels L n a)| ≤
        A * weight c (configurationLabels L n a) /
          (Real.sqrt (1 + (configurationMode n a : ℝ) ^ 2)) ^ (3 / 2 : ℝ) :=
      hroot E hE.1 hS ε hε a
    have hlabel : configurationLabels L n a = 2 * Real.pi * (m : ℝ) / L := by
      dsimp only [configurationLabels]
      rw [ha]
    simpa only [hlabel, ha] using hr
  have hblock : |configurationLabelRemainder c L ε hL hε n m| ≤
      A * weight c (2 * Real.pi * (m : ℝ) / L) * ε * (n m : ℝ) /
        (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ) := by
    calc
      _ ≤ ε * (n m : ℝ) *
          (A * weight c (2 * Real.pi * (m : ℝ) / L) /
            (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ)) :=
        configurationLabelRemainder_le_of_particle_bound L ε hL hε n m _ hparticle
      _ = _ := by ring
  have hcfg : admissibleOccupationConfiguration b L hL ε E = n := by
    simp only [admissibleOccupationConfiguration, dif_pos hE]
    rfl
  have hrem : quantumLabelRemainderExtended b L ε hL hε m E =
      configurationLabelRemainder c L ε hL hε n m := by
    rw [quantumLabelRemainderExtended, hcfg]
  have hnm : (n m : ℝ) = (occupation ε E m : ℝ) := rfl
  constructor
  · simpa only [hrem, hnm] using hblock
  · have hfloor := (scaled_floor_bounds (hE.1 m) hε).2.1
    have hcoeff : 0 ≤ A * weight c (2 * Real.pi * (m : ℝ) / L) /
        (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ) :=
      div_nonneg (mul_nonneg hA hw) hden
    calc
      _ = (A * weight c (2 * Real.pi * (m : ℝ) / L) /
          (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ)) * (ε * (occupation ε E m : ℝ)) := by ring
      _ ≤ (A * weight c (2 * Real.pi * (m : ℝ) / L) /
          (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ)) * E m :=
        mul_le_mul_of_nonneg_left hfloor hcoeff
      _ = _ := by ring

end LiebLiniger.FixedPeriod.Spectral
