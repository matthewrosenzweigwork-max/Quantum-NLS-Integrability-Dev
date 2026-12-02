import LiebLiniger.FixedPeriod.Quantum.Q0005SectorGrowth

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ComplexConjugate
namespace LiebLiniger.FixedPeriod.Quantum

variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]
local notation "H" => Lp ℂ 2 μ

/-- Exact square-root epsilon scaling of ACTUAL source Wick creation on
arbitrary complete physical symmetric sectors. No replacement field or
finite-mode cutoff enters. -/
theorem sourceWickCreation_epsilon_sqrt (epsilon : ℝ) (_he : 0 ≤ epsilon)
    (f : H) (n : ℕ) :
    sourceWickCreation μ epsilon f n =
      (Real.sqrt epsilon : ℂ) • sourceWickCreation μ 1 f n := by
  apply wickSymmetricSector_operator_eq_of_pure_pairings μ
  intro u v
  rw [smul_apply, inner_smul_right,
    sourceWickCreation_pairing, sourceWickCreation_pairing]
  simp [sourceWickElementaryCoefficient]
  ring

/-- The adjoint source annihilation has the exact same real square-root
parameter scaling at all nonnegative epsilon. -/
theorem sourceWickAnnihilation_epsilon_sqrt (epsilon : ℝ) (_he : 0 ≤ epsilon)
    (f : H) (n : ℕ) :
    sourceWickAnnihilation μ epsilon f n =
      (Real.sqrt epsilon : ℂ) • sourceWickAnnihilation μ 1 f n := by
  have h := congrArg
    (fun T : SymmetricSector μ n →L[ℂ] SymmetricSector μ (n + 1) => T.adjoint)
    (sourceWickCreation_epsilon_sqrt μ epsilon _he f n)
  simpa only [sourceWickCreation_eq_adjoint_annihilation,
    ContinuousLinearMap.adjoint_adjoint, map_smulₛₗ,
    Complex.conj_ofReal] using h

/-- Exact square-root epsilon scaling of the original global algebraic
finite-particle creation operator, proved from the complete-sector identity. -/
theorem sourceFiniteParticleCreation_epsilon_sqrt (epsilon : ℝ) (he : 0 ≤ epsilon)
    (f : H) :
    sourceFiniteParticleCreation μ epsilon f =
      (Real.sqrt epsilon : ℂ) • sourceFiniteParticleCreation μ 1 f := by
  apply LinearMap.ext
  intro v
  induction v using DirectSum.induction_on with
  | zero => simp
  | of n v =>
      change sourceFiniteParticleCreation μ epsilon f
        (DirectSum.lof ℂ ℕ (fun j => SymmetricSector μ j) n v) =
        (Real.sqrt epsilon : ℂ) • sourceFiniteParticleCreation μ 1 f
          (DirectSum.lof ℂ ℕ (fun j => SymmetricSector μ j) n v)
      rw [sourceFiniteParticleCreation_lof, sourceFiniteParticleCreation_lof,
        sourceWickCreation_epsilon_sqrt μ epsilon he f n]
      simp only [smul_apply, map_smul]
  | add v w hv hw =>
      simp only [map_add, LinearMap.smul_apply, hv, hw]

/-- Exact square-root epsilon scaling of the original global algebraic
finite-particle annihilation operator, including the source vacuum-zero
branch and all nonnegative epsilon. -/
theorem sourceFiniteParticleAnnihilation_epsilon_sqrt (epsilon : ℝ) (he : 0 ≤ epsilon)
    (f : H) :
    sourceFiniteParticleAnnihilation μ epsilon f =
      (Real.sqrt epsilon : ℂ) • sourceFiniteParticleAnnihilation μ 1 f := by
  apply LinearMap.ext
  intro v
  induction v using DirectSum.induction_on with
  | zero => simp
  | of n v =>
      cases n with
      | zero =>
          change sourceFiniteParticleAnnihilation μ epsilon f
            (DirectSum.lof ℂ ℕ (fun j => SymmetricSector μ j) 0 v) =
            (Real.sqrt epsilon : ℂ) • sourceFiniteParticleAnnihilation μ 1 f
              (DirectSum.lof ℂ ℕ (fun j => SymmetricSector μ j) 0 v)
          simp only [sourceFiniteParticleAnnihilation_lof_zero, smul_zero]
      | succ n =>
          change sourceFiniteParticleAnnihilation μ epsilon f
            (DirectSum.lof ℂ ℕ (fun j => SymmetricSector μ j) (n + 1) v) =
            (Real.sqrt epsilon : ℂ) • sourceFiniteParticleAnnihilation μ 1 f
              (DirectSum.lof ℂ ℕ (fun j => SymmetricSector μ j) (n + 1) v)
          rw [sourceFiniteParticleAnnihilation_lof_succ,
            sourceFiniteParticleAnnihilation_lof_succ,
            sourceWickAnnihilation_epsilon_sqrt μ epsilon he f n]
          simp only [smul_apply, map_smul]
  | add v w hv hw =>
      simp only [map_add, LinearMap.smul_apply, hv, hw]

/-- The literal epsilon-dependent source field, as the sum of the
source finite-particle creation and annihilation operators with precisely
the original Wick-sector coefficients. -/
def sourceFiniteParticleFieldAt (epsilon : ℝ) (f : H) :
    Module.End ℂ (SourceFiniteParticleSpace μ) :=
  sourceFiniteParticleCreation μ epsilon f + sourceFiniteParticleAnnihilation μ epsilon f

/-- The exact epsilon-dependent source field is the positive REAL square
root times the epsilon-one field, for every nonnegative epsilon and every
finite-particle vector in the original algebraic Fock domain. -/
theorem sourceFiniteParticleFieldAt_epsilon_sqrt (epsilon : ℝ) (he : 0 ≤ epsilon)
    (f : H) :
    sourceFiniteParticleFieldAt μ epsilon f =
      (Real.sqrt epsilon : ℂ) • sourceFiniteParticleField μ f := by
  unfold sourceFiniteParticleFieldAt sourceFiniteParticleField
  rw [sourceFiniteParticleCreation_epsilon_sqrt μ epsilon he f,
    sourceFiniteParticleAnnihilation_epsilon_sqrt μ epsilon he f]
  exact (smul_add _ _ _).symm

/-- The literal epsilon-zero field vanishes, including on the physical
vacuum and all complete finite sectors. -/
theorem sourceFiniteParticleFieldAt_zero (f : H) :
    sourceFiniteParticleFieldAt μ 0 f = 0 := by
  rw [sourceFiniteParticleFieldAt_epsilon_sqrt μ 0 (le_refl 0) f]
  simp

end LiebLiniger.FixedPeriod.Quantum
