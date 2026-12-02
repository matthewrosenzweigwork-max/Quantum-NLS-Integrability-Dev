import LiebLiniger.FixedPeriod.Quantum.Q2027ContractionContinuity
import LiebLiniger.FixedPeriod.Quantum.Q2027PhysicalFourierProduct

/-! Genuine bounded source-Wick sector blocks and their kernel norm topology.
The algebraic finite-particle direct sum is used ONLY for literal inclusions and
components; no norm or convergence is assigned to that algebraic space. Each
actual sector block is bounded, and its kernel dependence is earned from Q1-010.
SOURCE ONLY / UNCOMPILED. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped Topology BigOperators
namespace LiebLiniger.FixedPeriod.Quantum
variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]

local instance q2027_sectorBlockCLM_normedAddCommGroup (p q : ℕ) :
    NormedAddCommGroup (SymmetricSector μ p →L[ℂ] SymmetricSector μ q) := inferInstance

local instance q2027_sectorBlockCLM_normedSpace (p q : ℕ) :
    NormedSpace ℂ (SymmetricSector μ p →L[ℂ] SymmetricSector μ q) := inferInstance

/-- The actual source Wick map on a fixed complete particle sector is a
bounded linear function of its independent bounded homogeneous kernel. -/
def wickSectorMapKernelCLM (epsilon : ℝ) (hepsilon : 0 ≤ epsilon) (p q n : ℕ) :
    (SymmetricSector μ p →L[ℂ] SymmetricSector μ q) →L[ℂ]
      (SymmetricSector μ n →L[ℂ] SymmetricSector μ (n + q - p)) := by
  let T : (SymmetricSector μ p →L[ℂ] SymmetricSector μ q) →ₗ[ℂ]
      (SymmetricSector μ n →L[ℂ] SymmetricSector μ (n + q - p)) :=
    { toFun := fun A => wickSectorMap μ epsilon A n
      map_add' := fun A B => wickSectorMap_add_sourceKernel μ epsilon A B n
      map_smul' := fun c A => wickSectorMap_smul_sourceKernel μ epsilon A c n }
  exact T.mkContinuous (LLFPSectorCandidate.wickCoefficient epsilon p q n)
    (fun A => wickSectorMap_norm_le_coefficient μ epsilon A n hepsilon)

@[simp] theorem wickSectorMapKernelCLM_apply (epsilon : ℝ) (hepsilon : 0 ≤ epsilon)
    (p q n : ℕ) (A : SymmetricSector μ p →L[ℂ] SymmetricSector μ q) :
    wickSectorMapKernelCLM μ epsilon hepsilon p q n A = wickSectorMap μ epsilon A n := rfl

/-- Actual bounded matrix block from input n to output ell. Equality-only
source degree transport is used when the grades agree; every other block is
literally zero. This retains all unavailable-particle conventions. -/
def sourceWickSectorBlock (epsilon : ℝ) {p q : ℕ}
    (A : SymmetricSector μ p →L[ℂ] SymmetricSector μ q) (n ell : ℕ) :
    SymmetricSector μ n →L[ℂ] SymmetricSector μ ell :=
  if h : n + q - p = ell then
    (symmetricSectorCast μ h).toLinearIsometry.toContinuousLinearMap.comp
      (wickSectorMap μ epsilon A n)
  else 0

/-- This bounded block is EXACTLY the component of the actual finite-particle
source Wick map applied to the actual complete-sector inclusion. -/
theorem sourceWickSectorBlock_apply_component (epsilon : ℝ) {p q : ℕ}
    (A : SymmetricSector μ p →L[ℂ] SymmetricSector μ q) (n ell : ℕ)
    (v : SymmetricSector μ n) :
    sourceWickSectorBlock μ epsilon A n ell v =
      DirectSum.component ℂ ℕ (fun n : ℕ => ↥(SymmetricSector μ n)) ell
        (sourceFiniteParticleWick μ epsilon A (DirectSum.lof ℂ ℕ (fun n : ℕ => ↥(SymmetricSector μ n)) n v)) := by
  classical
  rw [sourceFiniteParticleWick_lof, DirectSum.component.of]
  by_cases h : n + q - p = ell
  · subst ell
    simp only [sourceWickSectorBlock, dif_pos rfl, ContinuousLinearMap.comp_apply]
    rfl
  · simp only [sourceWickSectorBlock, dif_neg h, ContinuousLinearMap.zero_apply]

/-- Earned operator-norm continuity of every actual fixed n-to-ell Wick block. -/
theorem continuous_sourceWickSectorBlock (epsilon : ℝ) (hepsilon : 0 ≤ epsilon)
    (p q n ell : ℕ) :
    Continuous (fun A : SymmetricSector μ p →L[ℂ] SymmetricSector μ q =>
      sourceWickSectorBlock μ epsilon A n ell) := by
  by_cases h : n + q - p = ell
  · simp only [sourceWickSectorBlock, dif_pos h]
    exact continuous_const.clm_comp (wickSectorMapKernelCLM μ epsilon hepsilon p q n).continuous
  · simp only [sourceWickSectorBlock, dif_neg h]
    exact continuous_const

/-- Actual bounded product block for independent original kernels. B first
lands in its literal source output grade, then A acts there. No particle-count
availability premise or totalized derivative identity is introduced. -/
def sourceWickProductSectorBlock (epsilon : ℝ) {p q r s : ℕ}
    (A : SymmetricSector μ p →L[ℂ] SymmetricSector μ q)
    (B : SymmetricSector μ r →L[ℂ] SymmetricSector μ s) (n ell : ℕ) :
    SymmetricSector μ n →L[ℂ] SymmetricSector μ ell :=
  (sourceWickSectorBlock μ epsilon A (n + s - r) ell).comp (wickSectorMap μ epsilon B n)

/-- Literal matrix component of actual source operator composition. -/
theorem sourceWickProductSectorBlock_apply_component (epsilon : ℝ) {p q r s : ℕ}
    (A : SymmetricSector μ p →L[ℂ] SymmetricSector μ q)
    (B : SymmetricSector μ r →L[ℂ] SymmetricSector μ s) (n ell : ℕ)
    (v : SymmetricSector μ n) :
    sourceWickProductSectorBlock μ epsilon A B n ell v =
      DirectSum.component ℂ ℕ (fun n : ℕ => ↥(SymmetricSector μ n)) ell
        (sourceFiniteParticleWick μ epsilon A
          (sourceFiniteParticleWick μ epsilon B (DirectSum.lof ℂ ℕ (fun n : ℕ => ↥(SymmetricSector μ n)) n v))) := by
  rw [sourceFiniteParticleWick_lof μ epsilon B n v]
  exact sourceWickSectorBlock_apply_component μ epsilon A (n + s - r) ell
    (wickSectorMap μ epsilon B n v)

/-- Actual finite sum of bounded derivative-contraction blocks, SAME j range
and source epsilon^j/j!. The target space is one fixed physical output sector. -/
def sourceWickDerivativeProductSectorBlock (epsilon : ℝ) {p q r s : ℕ}
    (A : SymmetricSector μ p →L[ℂ] SymmetricSector μ q)
    (B : SymmetricSector μ r →L[ℂ] SymmetricSector μ s) (n ell : ℕ) :
    SymmetricSector μ n →L[ℂ] SymmetricSector μ ell :=
  ∑ j ∈ Finset.range (min p s + 1), ((epsilon : ℂ) ^ j / (j.factorial : ℂ)) •
    sourceWickSectorBlock μ epsilon (sourceDerivativeContractionKernel μ A B j) n ell

/-- Literal component of the actual finite-particle derivative-product sum. -/
theorem sourceWickDerivativeProductSectorBlock_apply_component (epsilon : ℝ) {p q r s : ℕ}
    (A : SymmetricSector μ p →L[ℂ] SymmetricSector μ q)
    (B : SymmetricSector μ r →L[ℂ] SymmetricSector μ s) (n ell : ℕ)
    (v : SymmetricSector μ n) :
    sourceWickDerivativeProductSectorBlock μ epsilon A B n ell v =
      DirectSum.component ℂ ℕ (fun n : ℕ => ↥(SymmetricSector μ n)) ell
        (sourceWickDerivativeProduct μ epsilon A B (DirectSum.lof ℂ ℕ (fun n : ℕ => ↥(SymmetricSector μ n)) n v)) := by
  simp only [sourceWickDerivativeProductSectorBlock, sourceWickDerivativeProduct,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    sourceWickSectorBlock_apply_component]

/-- Joint operator-norm continuity of actual bounded source product blocks. -/
theorem continuous_sourceWickProductSectorBlock (epsilon : ℝ) (hepsilon : 0 ≤ epsilon)
    (p q r s n ell : ℕ) :
    Continuous (fun z : (SymmetricSector μ p →L[ℂ] SymmetricSector μ q) ×
        (SymmetricSector μ r →L[ℂ] SymmetricSector μ s) =>
      sourceWickProductSectorBlock μ epsilon z.1 z.2 n ell) :=
  ((continuous_sourceWickSectorBlock μ epsilon hepsilon p q (n + s - r) ell).comp
    continuous_fst).clm_comp
      ((wickSectorMapKernelCLM μ epsilon hepsilon r s n).continuous.comp continuous_snd)

/-- Joint operator-norm continuity of the actual finite derivative block sum;
source contraction continuity is earned by the actual Q2-026 bound upstream. -/
theorem continuous_sourceWickDerivativeProductSectorBlock (epsilon : ℝ) (hepsilon : 0 ≤ epsilon)
    (p q r s n ell : ℕ) :
    Continuous (fun z : (SymmetricSector μ p →L[ℂ] SymmetricSector μ q) ×
        (SymmetricSector μ r →L[ℂ] SymmetricSector μ s) =>
      sourceWickDerivativeProductSectorBlock μ epsilon z.1 z.2 n ell) := by
  unfold sourceWickDerivativeProductSectorBlock
  apply continuous_finset_sum
  intro j hj
  exact ((continuous_sourceWickSectorBlock μ epsilon hepsilon
    (p + r - j) (q + s - j) n ell).comp
      (continuous_sourceDerivativeContractionKernel μ p q r s j)).const_smul
        ((epsilon : ℂ) ^ j / (j.factorial : ℂ))
end LiebLiniger.FixedPeriod.Quantum
