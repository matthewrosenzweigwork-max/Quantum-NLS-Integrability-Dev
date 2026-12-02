import LiebLiniger.FixedPeriod.Spectral.RemainderBounds
import LiebLiniger.FixedPeriod.Spectral.GroundState
import Mathlib.Analysis.Convex.Deriv

/-! The source supporting-line comparison at the ordered labels. Pairing the
full interaction square gives exactly twice the source strict lower triangle;
no majorization assumption or replacement weight is used. -/
set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Spectral

open NlsGge NlsGge.Weights
open scoped BigOperators

variable {c : ℕ → ℝ}

/-- The supporting line of the unchanged entire weight, based at the label. -/
lemma fullWeight_supporting_line (b : CoefficientBounds c) (p k : ℝ) :
    deriv (weight c) p * (k - p) ≤ weight c k - weight c p := by
  have hd (x : ℝ) : DifferentiableAt ℝ (weight c) x :=
    (weight_hasDerivAt b.lower b.upper c b.lower_pos b.lower_le b.le_upper x).differentiableAt
  rcases lt_trichotomy p k with h | h | h
  · have hs := (fullWeight_convex b).deriv_le_slope (Set.mem_univ p)
      (Set.mem_univ k) h (hd p)
    rw [slope_def_field] at hs
    exact (le_div_iff₀ (sub_pos.mpr h)).mp hs
  · subst k
    simp only [sub_self, mul_zero, le_refl]
  · have hs := (fullWeight_convex b).slope_le_deriv (Set.mem_univ k)
      (Set.mem_univ p) h (hd p)
    rw [slope_def_field] at hs
    have hm := (div_le_iff₀ (sub_pos.mpr h)).mp hs
    nlinarith only [hm]

/-- Pairing the exact residual equations against any finite real coefficients.
The diagonal vanishes, so this is precisely the source triangular identity. -/
theorem bethe_weighted_triangle {N : ℕ} (L ε : ℝ) (p k d : Fin N → ℝ)
    (hroot : ∀ a, betheResidual L ε p k a = 0) :
    L * (∑ a, d a * (k a - p a)) =
      2 * ∑ a, ∑ b ∈ Finset.univ.filter (fun b => b < a),
        (d a - d b) * Real.arctan (ε / (k a - k b)) := by
  classical
  have heq (a : Fin N) : L * (k a - p a) =
      2 * ∑ b, Real.arctan (ε / (k a - k b)) := by
    have hz := hroot a
    rw [betheResidual_eq_all] at hz
    linarith only [hz]
  have hweighted : L * (∑ a, d a * (k a - p a)) =
      2 * ∑ a, ∑ b, d a * Real.arctan (ε / (k a - k b)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _ha
    calc
      L * (d a * (k a - p a)) = d a * (L * (k a - p a)) := by ring
      _ = d a * (2 * ∑ b, Real.arctan (ε / (k a - k b))) := by rw [heq a]
      _ = 2 * ∑ b, d a * Real.arctan (ε / (k a - k b)) := by
        rw [← Finset.mul_sum]
        ring
  have htranspose : (∑ a, ∑ b, d b * Real.arctan (ε / (k a - k b))) =
      -(∑ a, ∑ b, d a * Real.arctan (ε / (k a - k b))) := by
    calc
      _ = ∑ a, ∑ b, d a * Real.arctan (ε / (k b - k a)) := Finset.sum_comm
      _ = ∑ a, ∑ b, -(d a * Real.arctan (ε / (k a - k b))) := by
        apply Finset.sum_congr rfl
        intro a _ha
        apply Finset.sum_congr rfl
        intro b _hb
        rw [interaction_swap, mul_neg]
      _ = _ := by simp only [Finset.sum_neg_distrib]
  have hpair : L * (∑ a, d a * (k a - p a)) =
      ∑ a, ∑ b, (d a - d b) * Real.arctan (ε / (k a - k b)) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    rw [htranspose]
    linarith only [hweighted]
  rw [hpair]
  apply sum_symmetric_eq_twice_triangle
  · intro a b
    rw [interaction_swap ε k a b]
    ring
  · intro a
    rw [sub_self, zero_mul]

/-- S5-001 for every literal finite ordered Bethe solution, including repeated
labels and the empty configuration. The hypotheses are exact equations and order. -/
theorem finite_bethe_weight_comparison (b : CoefficientBounds c) {N : ℕ}
    (L ε : ℝ) (hL : 0 < L) (hε : 0 < ε) (p k : Fin N → ℝ)
    (hp : Monotone p) (hk : StrictMono k)
    (hroot : ∀ a, betheResidual L ε p k a = 0) :
    0 ≤ ∑ a, (weight c (k a) - weight c (p a)) := by
  classical
  have hd (x : ℝ) : DifferentiableAt ℝ (weight c) x :=
    (weight_hasDerivAt b.lower b.upper c b.lower_pos b.lower_le b.le_upper x).differentiableAt
  have hmono : Monotone (fun a => deriv (weight c) (p a)) := by
    intro a z haz
    exact (fullWeight_convex b).monotoneOn_deriv (fun x _ => hd x)
      (Set.mem_univ _) (Set.mem_univ _) (hp haz)
  have hsum : 0 ≤ ∑ a, ∑ z ∈ Finset.univ.filter (fun z => z < a),
      (deriv (weight c) (p a) - deriv (weight c) (p z)) *
        Real.arctan (ε / (k a - k z)) := by
    apply Finset.sum_nonneg
    intro a _ha
    apply Finset.sum_nonneg
    intro z hz
    have hza := (Finset.mem_filter.mp hz).2
    exact mul_nonneg (sub_nonneg.mpr (hmono hza.le))
      (Real.arctan_nonneg.mpr (div_nonneg hε.le (sub_pos.mpr (hk hza)).le))
  have ht : 0 ≤ ∑ a, deriv (weight c) (p a) * (k a - p a) := by
    apply (mul_nonneg_iff_of_pos_left hL).mp
    rw [bethe_weighted_triangle L ε p k (fun a => deriv (weight c) (p a)) hroot]
    exact mul_nonneg (by norm_num) hsum
  exact ht.trans (Finset.sum_le_sum (fun a _ => fullWeight_supporting_line b (p a) (k a)))

/-- The same comparison for the single canonical root choice already used by
all quantum remainder declarations. -/
theorem auxiliaryRoots_weight_comparison (b : CoefficientBounds c) {N : ℕ}
    (L ε : ℝ) (hL : 0 < L) (hε : 0 < ε) (p : Fin N → ℝ) (hp : Monotone p) :
    0 ≤ ∑ a, (weight c (auxiliaryRoots L ε hL hε p hp a) - weight c (p a)) := by
  have hs := auxiliaryRoots_spec L ε hL hε p hp
  exact finite_bethe_weight_comparison b L ε hL hε p _ hp hs.1 hs.2

/-- Grouping particles by their exact occupation mode recovers the original
finite remainder, with its source factor ε. -/
theorem configurationRemainder_eq_particle_sum (c : ℕ → ℝ) (L ε : ℝ)
    (hL : 0 < L) (hε : 0 < ε) (n : ℤ →₀ ℕ) :
    configurationRemainder c L ε hL hε n =
      ε * ∑ a : Fin (configurationSize n),
        (weight c (auxiliaryRoots L ε hL hε (configurationLabels L n)
          (configurationLabels_monotone L hL n) a) - weight c (configurationLabels L n a)) := by
  classical
  unfold configurationRemainder configurationLabelRemainder
  rw [← Finset.mul_sum]
  congr 1
  calc
    _ = ∑ m ∈ n.support, ∑ a ∈ Finset.univ.filter (fun a => configurationMode n a = m),
        (weight c (auxiliaryRoots L ε hL hε (configurationLabels L n)
          (configurationLabels_monotone L hL n) a) - weight c (configurationLabels L n a)) := by
      apply Finset.sum_congr rfl
      intro m _hm
      apply Finset.sum_congr rfl
      intro a ha
      rw [configurationLabels, (Finset.mem_filter.mp ha).2]
    _ = _ := Finset.sum_fiberwise_of_maps_to
      (fun a _ha => configurationMode_mem_support n a) _

/-- S5-001: nonnegativity holds for every actual finite occupation configuration. -/
theorem configurationRemainder_nonnegative (b : CoefficientBounds c) (L ε : ℝ)
    (hL : 0 < L) (hε : 0 < ε) (n : ℤ →₀ ℕ) :
    0 ≤ configurationRemainder c L ε hL hε n := by
  rw [configurationRemainder_eq_particle_sum]
  exact mul_nonneg hε.le (auxiliaryRoots_weight_comparison b L ε hL hε
    (configurationLabels L n) (configurationLabels_monotone L hL n))

/-- The exact measurable quantum remainder is nonnegative on the source
admissible action set, and also on its stipulated vacuum extension. -/
theorem quantum_remainder_nonnegative (b : CoefficientBounds c) (L ε : ℝ)
    (hL : 0 < L) (hε : 0 < ε) (E : ℤ → ℝ) :
    0 ≤ quantumRemainderExtended b L ε hL hε E :=
  configurationRemainder_nonnegative b L ε hL hε
    (admissibleOccupationConfiguration b L hL ε E)

end LiebLiniger.FixedPeriod.Spectral
