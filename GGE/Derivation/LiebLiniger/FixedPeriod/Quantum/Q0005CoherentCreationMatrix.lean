import LiebLiniger.FixedPeriod.Quantum.Q0005CoherentCreationLimit

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped BigOperators ComplexConjugate
namespace LiebLiniger.FixedPeriod.Quantum

variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]
local notation "H" => Lp ℂ 2 μ

private theorem sourceSector_inner_smul_left (n : ℕ) (c : ℂ)
    (x y : SymmetricSector μ n) :
    inner ℂ (c • x) y = (starRingEnd ℂ) c * inner ℂ x y := by
  change inner ℂ (c • (x : ProductL2 μ (Fin n))) (y : ProductL2 μ (Fin n)) = _
  exact inner_smul_left (𝕜 := ℂ) _ _ _

private theorem sourceSector_inner_smul_right (n : ℕ) (c : ℂ)
    (x y : SymmetricSector μ n) :
    inner ℂ x (c • y) = c * inner ℂ x y := by
  change inner ℂ (x : ProductL2 μ (Fin n)) (c • (y : ProductL2 μ (Fin n))) = _
  exact inner_smul_right (𝕜 := ℂ) _ _ _

/-- Exact three-factor cancellation of the true source Wick creation
coefficient with two exponential-sector factorial normalizations. -/
theorem source_creation_factorial_pair (n : ℕ) :
    factorialWeight (n + 1) * factorialWeight n *
      Real.sqrt ((n + 1 : ℕ) : ℝ) =
      ((n.factorial : ℝ)⁻¹) := by
  calc
    _ = factorialWeight n *
        (Real.sqrt ((n + 1 : ℕ) : ℝ) * factorialWeight (n + 1)) := by ring
    _ = factorialWeight n ^ 2 := by
      rw [source_sqrt_succ_factorialWeight]
      ring
    _ = _ := factorialWeight_sq n

/-- Every positive-sector source creation matrix element against the
original exponential test vector has the exact Gaussian power-series
coefficient, with no sector cutoff or altered Fock normalization. -/
theorem sourceWickCreation_exponentialSector_matrix (f g h : H) (n : ℕ) :
    inner ℂ (exponentialSector μ (n + 1) h)
      (sourceWickCreation μ 1 f n (exponentialSector μ n g)) =
    inner ℂ h f * (inner ℂ h g) ^ n / (n.factorial : ℂ) := by
  unfold exponentialSector
  rw [map_smul, sourceSector_inner_smul_left μ (n+1),
    sourceSector_inner_smul_right μ (n+1), Complex.conj_ofReal,
    sourceWickCreation_pairing]
  simp only [sourceWickElementaryCoefficient, Real.sqrt_one, one_mul]
  have hw : (factorialWeight (n + 1) : ℂ) *
      (factorialWeight n : ℂ) *
      (Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ) =
      (n.factorial : ℂ)⁻¹ := by
    have hh := congrArg (fun r : ℝ => (r : ℂ)) (source_creation_factorial_pair n)
    push_cast at hh
    simpa only [Nat.cast_add, Nat.cast_one] using hh
  calc
    _ = ((factorialWeight (n + 1) : ℂ) *
        (factorialWeight n : ℂ) *
        (Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ)) *
        (inner ℂ h f * (inner ℂ h g) ^ n) := by ring
    _ = _ := by rw [hw]; ring

/-- The original annihilation matrix coefficient on a successor complete
symmetric sector is EXACTLY the corresponding exponential-series term. -/
theorem sourceWickAnnihilation_exponentialSector_matrix
    (f g h : H) (n : ℕ) :
    inner ℂ (exponentialSector μ n h)
      (sourceWickAnnihilation μ 1 f n (exponentialSector μ (n + 1) g)) =
      inner ℂ f g * (inner ℂ h g) ^ n / (n.factorial : ℂ) := by
  rw [sourceWickAnnihilation_exponentialSector_succ,
    sourceSector_inner_smul_right μ n, inner_exponentialSector]
  ring

end LiebLiniger.FixedPeriod.Quantum
