import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Topology.Algebra.Ring.Real
import LiebLiniger.FixedPeriod.Occupations

 


set_option autoImplicit false
open Filter Set
open scoped Topology BigOperators

namespace LiebLiniger.FixedPeriod

/-- Full finite-product identity, including `n < k`; the polynomial then has
its zero factor at index `n`. No eventual sector restriction is needed. -/
theorem scaled_descFactorial_eq_prod (epsilon : ℝ) (n k : ℕ) :
    epsilon ^ k * (n.descFactorial k : ℝ) =
      ∏ j ∈ Finset.range k, (epsilon * (n : ℝ) - epsilon * (j : ℝ)) := by
  rw [← descPochhammer_eval_eq_descFactorial ℝ n k,
    descPochhammer_eval_eq_prod_range]
  calc
    epsilon ^ k * (∏ j ∈ Finset.range k, ((n : ℝ) - (j : ℝ))) =
        (∏ _j ∈ Finset.range k, epsilon) *
          (∏ j ∈ Finset.range k, ((n : ℝ) - (j : ℝ))) := by
      simp only [Finset.prod_const, Finset.card_range]
    _ = ∏ j ∈ Finset.range k, epsilon * ((n : ℝ) - (j : ℝ)) :=
      Finset.prod_mul_distrib.symm
    _ = ∏ j ∈ Finset.range k,
        (epsilon * (n : ℝ) - epsilon * (j : ℝ)) := by
      apply Finset.prod_congr rfl
      intro j _
      exact mul_sub epsilon (n : ℝ) (j : ℝ)

/-- Arbitrary-filter version of the scaled falling-factorial limit. The proof
also covers `k = 0` and `M = 0`; it never assumes `N` tends to infinity. -/
theorem scaled_descFactorial_tendsto {ι : Type*} {l : Filter ι}
    (epsilon : ι → ℝ) (N : ι → ℕ) (M : ℝ) (k : ℕ)
    (hepsilon : Tendsto epsilon l (𝓝 0))
    (hmass : Tendsto (fun i => epsilon i * (N i : ℝ)) l (𝓝 M)) :
    Tendsto (fun i => epsilon i ^ k * ((N i).descFactorial k : ℝ)) l (𝓝 (M ^ k)) := by
  have hprod : ∀ r : ℕ,
      Tendsto (fun i => ∏ j ∈ Finset.range r,
        (epsilon i * (N i : ℝ) - epsilon i * (j : ℝ))) l (𝓝 (M ^ r)) := by
    intro r
    induction r with
    | zero => simpa only [Finset.range_zero, Finset.prod_empty, pow_zero] using
        (tendsto_const_nhds : Tendsto (fun _ : ι => (1 : ℝ)) l (𝓝 1))
    | succ r ih =>
        have hfactor := hmass.sub (hepsilon.mul_const (r : ℝ))
        simpa only [Finset.prod_range_succ, zero_mul, sub_zero, pow_succ] using
          ih.mul hfactor
  exact Filter.Tendsto.congr
    (fun i => (scaled_descFactorial_eq_prod (epsilon i) (N i) k).symm) (hprod k)

/-- The full positive-epsilon family, without passage to a subsequence. -/
theorem scaled_fallingFactorial_tendsto (N : ℝ → ℕ) (M : ℝ) (k : ℕ)
    (hmass : Tendsto (fun epsilon => epsilon * (N epsilon : ℝ))
      (𝓝[>] (0 : ℝ)) (𝓝 M)) :
    Tendsto (fun epsilon => epsilon ^ k * ((N epsilon).descFactorial k : ℝ))
      (𝓝[>] (0 : ℝ)) (𝓝 (M ^ k)) := by
  exact scaled_descFactorial_tendsto (fun epsilon => epsilon) N M k
    (tendsto_id.mono_left nhdsWithin_le_nhds) hmass

/-- The source's complete nonnegative upper-bound chain. Natural falling
factorials are zero automatically when `n < k`; this includes zero mass. -/
theorem scaled_fallingFactorial_bounds (epsilon M : ℝ) (n k : ℕ)
    (hepsilon : 0 ≤ epsilon) (hmass : epsilon * (n : ℝ) ≤ M) :
    0 ≤ epsilon ^ k * (n.descFactorial k : ℝ) ∧
      epsilon ^ k * (n.descFactorial k : ℝ) ≤ (epsilon * (n : ℝ)) ^ k ∧
      (epsilon * (n : ℝ)) ^ k ≤ M ^ k := by
  have hfalling : (n.descFactorial k : ℝ) ≤ (n : ℝ) ^ k := by
    have hcast : (n.descFactorial k : ℝ) ≤ ((n ^ k : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.descFactorial_le_pow n k)
    simpa only [Nat.cast_pow] using hcast
  refine ⟨mul_nonneg (pow_nonneg hepsilon k) (Nat.cast_nonneg _), ?_,
    pow_le_pow_left₀ (mul_nonneg hepsilon (Nat.cast_nonneg n)) hmass k⟩
  calc
    epsilon ^ k * (n.descFactorial k : ℝ) ≤ epsilon ^ k * (n : ℝ) ^ k :=
      mul_le_mul_of_nonneg_left hfalling (pow_nonneg hepsilon k)
    _ = (epsilon * (n : ℝ)) ^ k := (mul_pow epsilon (n : ℝ) k).symm

/-- Whole Q6-008 for the actual floor occupations, with no assumed mass
limit or finite-number cutoff. The occupation provider has already earned
finite support, particleNumber, its full mass limit and the upper mass bound.
Every natural k is retained, including k=0; zero mass and unavailable sectors
are included by the actual natural falling factorial. -/
theorem occupation_scaled_fallingFactorial_tendsto_and_bounds
    (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m) (hs : Summable E) (k : ℕ) :
    Tendsto (fun epsilon : ℝ => epsilon ^ k *
      ((particleNumber E hE hs epsilon).descFactorial k : ℝ))
      (𝓝[>] (0 : ℝ)) (𝓝 ((∑' m : ℤ, E m) ^ k)) ∧
    ∀ epsilon : ℝ, 0 < epsilon →
      0 ≤ epsilon ^ k * ((particleNumber E hE hs epsilon).descFactorial k : ℝ) ∧
      epsilon ^ k * ((particleNumber E hE hs epsilon).descFactorial k : ℝ) ≤
        (occupationMass E hE hs epsilon) ^ k ∧
      (occupationMass E hE hs epsilon) ^ k ≤ (∑' m : ℤ, E m) ^ k := by
  refine ⟨scaled_fallingFactorial_tendsto (particleNumber E hE hs)
    (∑' m : ℤ, E m) k (occupationMass_tendsto E hE hs), ?_⟩
  intro epsilon hepsilon
  exact scaled_fallingFactorial_bounds epsilon (∑' m : ℤ, E m)
    (particleNumber E hE hs epsilon) k hepsilon.le
    (occupationMass_le E hE hs hepsilon)

/-- Direct original full-weight action consumer: genuine action summability
is derived from source admissibility before using the physical mass sum or
finite particle count. No positivity of the total mass is added. -/
theorem admissible_scaled_fallingFactorial_tendsto_and_bounds {c : ℕ → ℝ}
    (b : NlsGge.CoefficientBounds c) (L : ℝ) (hL : 0 < L)
    (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hAdm : Summable (fun m : ℤ =>
      NlsGge.Weights.weight c (2 * Real.pi * (m : ℝ) / L) * E m /
        (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ))) (k : ℕ) :
    let hs := (Spectral.admissible_mass_energy_summable b L hL E hE hAdm).1
    Tendsto (fun epsilon : ℝ => epsilon ^ k *
      ((particleNumber E hE hs epsilon).descFactorial k : ℝ))
      (𝓝[>] (0 : ℝ)) (𝓝 ((∑' m : ℤ, E m) ^ k)) ∧
    ∀ epsilon : ℝ, 0 < epsilon →
      0 ≤ epsilon ^ k * ((particleNumber E hE hs epsilon).descFactorial k : ℝ) ∧
      epsilon ^ k * ((particleNumber E hE hs epsilon).descFactorial k : ℝ) ≤
        (occupationMass E hE hs epsilon) ^ k ∧
      (occupationMass E hE hs epsilon) ^ k ≤ (∑' m : ℤ, E m) ^ k :=
  occupation_scaled_fallingFactorial_tendsto_and_bounds E hE
    (Spectral.admissible_mass_energy_summable b L hL E hE hAdm).1 k

end LiebLiniger.FixedPeriod
