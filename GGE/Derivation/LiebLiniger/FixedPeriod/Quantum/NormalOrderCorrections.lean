import LiebLiniger.FixedPeriod.Quantum.WickSectorMap
import LiebLiniger.FixedPeriod.Quantum.FockSpace
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Analysis.Fourier.AddCircle

/-! Q2-015: positive-power corrections for actual Wick actions on the original
fixed-particle spatial state, embedded in the actual full symmetric Fock space.
All kernel degrees are permitted; different output sectors are orthogonal.
SOURCE ONLY / UNCOMPILED. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace LiebLiniger.FixedPeriod.Quantum
variable {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  [IsFiniteMeasure μ]

/-- Actual source Wick action on a fixed-N state, paired in the original full
physical Fock carrier. Neither an expectation identity nor a bound is an input. -/
def fixedNSectorWickExpectation (ε : ℝ) {p q : ℕ}
    (A : SymmetricSector μ p →L[ℂ] SymmetricSector μ q) (N : ℕ)
    (ψ : SymmetricSector μ N) : ℂ :=
  inner ℂ (lp.single (E := fun n => SymmetricSector μ n) 2 N ψ : FockSpace μ)
    (lp.single (E := fun n => SymmetricSector μ n) 2 (N + q - p)
      (wickSectorMap μ ε A N ψ) : FockSpace μ)

/-- Every number-changing kernel has zero expectation in the SAME fixed-N
state; the unavailable annihilation branch is zero before index arithmetic. -/
theorem fixedNSectorWickExpectation_eq_zero_of_ne (ε : ℝ) {p q : ℕ}
    (A : SymmetricSector μ p →L[ℂ] SymmetricSector μ q) (N : ℕ)
    (ψ : SymmetricSector μ N) (hpq : p ≠ q) :
    fixedNSectorWickExpectation μ ε A N ψ = 0 := by
  by_cases hn : p ≤ N
  · have hidx : N ≠ N + q - p := by omega
    unfold fixedNSectorWickExpectation
    rw [lp.inner_single_left (G := fun n => SymmetricSector μ n)]
    rw [lp.single_apply_ne (E := fun n => SymmetricSector μ n) 2 (N + q - p)
      (wickSectorMap μ ε A N ψ) hidx, inner_zero_right]
  · have hzero := wickSectorMap_of_lt μ ε A (Nat.lt_of_not_ge hn)
    simp only [fixedNSectorWickExpectation, hzero, ContinuousLinearMap.zero_apply,
      lp.single_zero, inner_zero_right]

/-- Cauchy--Schwarz on actual Fock single-sector vectors, with no balanced-
degree assumption and no assumed Wick bound. -/
theorem fixedNSectorWickExpectation_norm_le_opNorm (ε : ℝ) {p q : ℕ}
    (A : SymmetricSector μ p →L[ℂ] SymmetricSector μ q) (N : ℕ)
    (ψ : SymmetricSector μ N) (hψ : ‖ψ‖ = 1) :
    ‖fixedNSectorWickExpectation μ ε A N ψ‖ ≤ ‖wickSectorMap μ ε A N‖ := by
  have hinner : ‖fixedNSectorWickExpectation μ ε A N ψ‖ ≤
      ‖ψ‖ * ‖wickSectorMap μ ε A N ψ‖ := by
    simpa only [fixedNSectorWickExpectation,
      lp.norm_single (show (0 : ENNReal) < 2 by norm_num)] using
      norm_inner_le_norm
        (lp.single (E := fun n => SymmetricSector μ n) 2 N ψ : FockSpace μ)
        (lp.single (E := fun n => SymmetricSector μ n) 2 (N + q - p)
          (wickSectorMap μ ε A N ψ) : FockSpace μ)
  calc
    _ ≤ ‖ψ‖ * ‖wickSectorMap μ ε A N ψ‖ := hinner
    _ = ‖wickSectorMap μ ε A N ψ‖ := by rw [hψ, one_mul]
    _ ≤ ‖wickSectorMap μ ε A N‖ * ‖ψ‖ := (wickSectorMap μ ε A N).le_opNorm ψ
    _ = ‖wickSectorMap μ ε A N‖ := by rw [hψ, mul_one]

/-- Actual source fixed-number expectation is bounded uniformly for each
fixed kernel by the scaled-number bound. All p,q,N, including zero, remain. -/
theorem fixedNSectorWickExpectation_norm_le (ε : ℝ) (hε : 0 < ε) {p q : ℕ}
    (A : SymmetricSector μ p →L[ℂ] SymmetricSector μ q) (N : ℕ)
    (ψ : SymmetricSector μ N) (hψ : ‖ψ‖ = 1)
    (B : ℝ) (hB : 0 ≤ B) (hscaled : ε * (N : ℝ) ≤ B) :
    ‖fixedNSectorWickExpectation μ ε A N ψ‖ ≤ B ^ p * ‖A‖ := by
  by_cases hpq : p = q
  · subst q
    have hw := wickNumber_norm_le μ ε A hε (n := N)
    rw [norm_wickNumberMap_eq] at hw
    exact (fixedNSectorWickExpectation_norm_le_opNorm μ ε A N ψ hψ).trans
      (hw.1.trans (hw.2.trans
        (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (mul_nonneg hε.le (Nat.cast_nonneg N)) hscaled p)
          (norm_nonneg A))))
  · rw [fixedNSectorWickExpectation_eq_zero_of_ne μ ε A N ψ hpq, norm_zero]
    exact mul_nonneg (pow_nonneg hB p) (norm_nonneg A)

/-- A positive power of ε kills every fixed actual kernel expectation under
an eventual scaled-number bound. No number-preserving restriction is imposed. -/
theorem fixedNSectorWickExpectation_positive_power_tendsto {p q : ℕ}
    (A : SymmetricSector μ p →L[ℂ] SymmetricSector μ q)
    (ε : ℕ → ℝ) (N : ℕ → ℕ) (ψ : ∀ ℓ, SymmetricSector μ (N ℓ))
    (hε : ∀ ℓ, 0 < ε ℓ) (hεzero : Tendsto ε atTop (𝓝 0))
    (hψ : ∀ ℓ, ‖ψ ℓ‖ = 1)
    (hscaled : ∃ M : ℝ, ∀ᶠ ℓ in atTop, ε ℓ * (N ℓ : ℝ) ≤ M)
    (j : ℕ) (hj : 0 < j) :
    Tendsto (fun ℓ => (((ε ℓ) ^ j : ℝ) : ℂ) *
      fixedNSectorWickExpectation μ (ε ℓ) A (N ℓ) (ψ ℓ)) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := hscaled
  let B : ℝ := max 1 M
  have hB : 0 ≤ B := (show (0 : ℝ) ≤ 1 by norm_num).trans (le_max_left 1 M)
  have hlim : Tendsto (fun ℓ => (ε ℓ) ^ j * (B ^ p * ‖A‖)) atTop (𝓝 0) := by
    simpa only [zero_pow (Nat.ne_of_gt hj), zero_mul] using
      (hεzero.pow j).mul_const (B ^ p * ‖A‖)
  apply squeeze_zero_norm' ?_ hlim
  filter_upwards [hM] with ℓ hℓ
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hε ℓ).le j)]
  exact mul_le_mul_of_nonneg_left
    (fixedNSectorWickExpectation_norm_le μ (ε ℓ) (hε ℓ) A (N ℓ) (ψ ℓ) (hψ ℓ)
      B hB (hℓ.trans (le_max_right 1 M))) (pow_nonneg (hε ℓ).le j)

/-- Whole Q2-015: any fixed FINITE family of lower-degree actual kernels,
with independent input/output degrees, positive correction powers and arbitrary
fixed complex coefficients, vanishes on the original unit fixed-N states. -/
theorem normalOrderCorrections_tendsto_zero {ι : Type} [Fintype ι]
    (p q j : ι → ℕ) (A : ∀ i, SymmetricSector μ (p i) →L[ℂ] SymmetricSector μ (q i))
    (c : ι → ℂ) (hj : ∀ i, 0 < j i)
    (ε : ℕ → ℝ) (N : ℕ → ℕ) (ψ : ∀ ℓ, SymmetricSector μ (N ℓ))
    (hε : ∀ ℓ, 0 < ε ℓ) (hεzero : Tendsto ε atTop (𝓝 0))
    (hψ : ∀ ℓ, ‖ψ ℓ‖ = 1)
    (hscaled : ∃ M : ℝ, ∀ᶠ ℓ in atTop, ε ℓ * (N ℓ : ℝ) ≤ M) :
    Tendsto (fun ℓ => ∑ i, c i * ((((ε ℓ) ^ j i : ℝ) : ℂ) *
      fixedNSectorWickExpectation μ (ε ℓ) (A i) (N ℓ) (ψ ℓ))) atTop (𝓝 0) := by
  classical
  have hi : ∀ i : ι, Tendsto (fun ℓ => c i * ((((ε ℓ) ^ j i : ℝ) : ℂ) *
      fixedNSectorWickExpectation μ (ε ℓ) (A i) (N ℓ) (ψ ℓ))) atTop (𝓝 0) := by
    intro i
    simpa only [mul_zero] using tendsto_const_nhds.mul
      (fixedNSectorWickExpectation_positive_power_tendsto μ (A i) ε N ψ
        hε hεzero hψ hscaled (j i) (hj i))
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => hi i)

/-- Literal fixed-period source specialization. The volume measure is the physical
length measure on the circle, without probability normalization. Its finite
measure instance is earned from the positive finite period, not assumed in the
source-facing endpoint. -/
theorem physicalNormalOrderCorrections_tendsto_zero
    (L : ℝ) [Fact (0 < L)] {ι : Type} [Fintype ι]
    (p q j : ι → ℕ)
    (A : ∀ i, SymmetricSector (volume : Measure (AddCircle L)) (p i) →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) (q i))
    (c : ι → ℂ) (hj : ∀ i, 0 < j i)
    (ε : ℕ → ℝ) (N : ℕ → ℕ)
    (ψ : ∀ ℓ, SymmetricSector (volume : Measure (AddCircle L)) (N ℓ))
    (hε : ∀ ℓ, 0 < ε ℓ) (hεzero : Tendsto ε atTop (𝓝 0))
    (hψ : ∀ ℓ, ‖ψ ℓ‖ = 1)
    (hscaled : ∃ M : ℝ, ∀ᶠ ℓ in atTop, ε ℓ * (N ℓ : ℝ) ≤ M) :
    Tendsto (fun ℓ => ∑ i, c i * ((((ε ℓ) ^ j i : ℝ) : ℂ) *
      fixedNSectorWickExpectation (volume : Measure (AddCircle L))
        (ε ℓ) (A i) (N ℓ) (ψ ℓ))) atTop (𝓝 0) := by
  exact normalOrderCorrections_tendsto_zero
    (volume : Measure (AddCircle L)) p q j A c hj ε N ψ
    hε hεzero hψ hscaled

end LiebLiniger.FixedPeriod.Quantum
