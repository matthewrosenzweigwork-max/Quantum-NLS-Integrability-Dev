import LiebLiniger.FixedPeriod.Quantum.Q0005SourceFieldGraphClosure

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped BigOperators ComplexConjugate
namespace LiebLiniger.FixedPeriod.Quantum

variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]
local notation "H" => Lp ℂ 2 μ

/-- Exact factorial cancellation in the source Wick annihilation action,
including n=0. -/
theorem source_sqrt_succ_factorialWeight (n : ℕ) :
    Real.sqrt (((n + 1 : ℕ) : ℝ)) * factorialWeight (n + 1) =
      factorialWeight n := by
  have hp : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hq : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  rw [factorialWeight, factorialWeight]
  rw [Nat.factorial_succ]
  push_cast
  rw [Real.sqrt_mul (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity)]
  field_simp [ne_of_gt (Real.sqrt_pos.mpr hp),
    ne_of_gt (Real.sqrt_pos.mpr hq)]

/-- The ACTUAL source Wick annihilation map acts diagonally on the
factorial-normalized exponential sector, with no truncation or
replacement annihilation operator. -/
theorem sourceWickAnnihilation_exponentialSector_succ
    (f u : H) (n : ℕ) :
    sourceWickAnnihilation μ 1 f n (exponentialSector μ (n + 1) u) =
      (inner ℂ f u) • exponentialSector μ n u := by
  change sourceWickAnnihilation μ 1 f n
      ((factorialWeight (n + 1) : ℂ) • pureSymmetricTensor μ (n + 1) u) =
    (inner ℂ f u) • ((factorialWeight n : ℂ) • pureSymmetricTensor μ n u)
  rw [map_smul, sourceWickAnnihilation_pure]
  simp only [sourceWickElementaryCoefficient, Real.sqrt_one, one_mul,
    smul_smul]
  have hw : (factorialWeight (n + 1) : ℂ) *
      (Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) = (factorialWeight n : ℂ) := by
    calc
      _ = ((factorialWeight (n + 1) * Real.sqrt ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
        push_cast; ring
      _ = _ := by rw [mul_comm, source_sqrt_succ_factorialWeight]
  congr 1
  calc
    (factorialWeight (n + 1) : ℂ) *
        ((Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) * inner ℂ f u) =
      ((factorialWeight (n + 1) : ℂ) *
        (Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ)) * inner ℂ f u := by ring
    _ = _ := by rw [hw]; ring

/-- Exact source creation/annihilation recurrence on genuine finite Fock
truncations. No infinite-limit assumption or surrogate occupation basis. -/
theorem sourceFiniteParticleAnnihilation_coherentTruncation
    (f u : H) (N : ℕ) :
    sourceFiniteParticleAnnihilation μ 1 f
      (sourceFockTruncation μ (exponentialVector μ u) (N + 1)) =
    (inner ℂ f u) • sourceFockTruncation μ (exponentialVector μ u) N := by
  induction N with
  | zero =>
      simp [sourceFockTruncation, sourceFiniteParticleAnnihilation_lof_zero]
  | succ N ih =>
      have hstep : sourceFockTruncation μ (exponentialVector μ u) (N + 1 + 1) =
          sourceFockTruncation μ (exponentialVector μ u) (N + 1) +
          DirectSum.lof ℂ ℕ (fun j => SymmetricSector μ j) (N + 1)
            (exponentialSector μ (N + 1) u) := by
        simp [sourceFockTruncation, Finset.sum_range_succ,
          exponentialVector_apply]
      rw [hstep, map_add, ih, sourceFiniteParticleAnnihilation_lof_succ,
        sourceWickAnnihilation_exponentialSector_succ, map_smul]
      rw [show sourceFockTruncation μ (exponentialVector μ u) (N + 1) =
          sourceFockTruncation μ (exponentialVector μ u) N +
          DirectSum.lof ℂ ℕ (fun j => SymmetricSector μ j) N
            (exponentialSector μ N u) by
            simp [sourceFockTruncation, Finset.sum_range_succ,
              exponentialVector_apply]]
      rw [smul_add]

/-- Strong convergence of the literal finite-particle annihilation
operator on actual coherent truncations. Its limit is the expected scalar
times the entire original exponential vector, not a formal series. -/
theorem tendsto_sourceFiniteParticleAnnihilation_coherentTruncation
    (f u : H) :
    Tendsto (fun N : ℕ => sourceFiniteParticleFockEmbedding μ
      (sourceFiniteParticleAnnihilation μ 1 f
        (sourceFockTruncation μ (exponentialVector μ u) (N + 1))))
      atTop (𝓝 ((inner ℂ f u) • exponentialVector μ u)) := by
  have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => inner ℂ f u)
      atTop (𝓝 (inner ℂ f u))).smul
      (tendsto_sourceFockTruncation μ (exponentialVector μ u))
  simpa only [sourceFiniteParticleAnnihilation_coherentTruncation,
    map_smul] using h

end LiebLiniger.FixedPeriod.Quantum
