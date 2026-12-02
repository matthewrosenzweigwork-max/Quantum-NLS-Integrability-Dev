import LiebLiniger.FixedPeriod.Conditional.Q6001

/-!
# LLFP-G-002: quantum diagonal Weyl observable

Frozen source line 1224; measurability uses the countable occupation configuration
(S4-017), and the unit-disk bound uses the normalized Bethe vector and Weyl unitarity.
There is no provider-contract hypothesis in this module.
-/

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory NlsGge
open scoped ENNReal
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Spectral

variable {c : ℕ → ℝ} (cb : CoefficientBounds c) (L : ℝ) [Fact (0 < L)]

local instance : MeasurableSpace (ℤ →₀ ℕ) := ⊤
local instance : MeasurableSingletonClass (ℤ →₀ ℕ) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- The Q6-001 Fock eigenstate has norm one, including the vacuum extension
outside the admissible action set. -/
theorem LLFPG002_fockEigenstate_norm (ε : ℝ) (hε : 0 < ε) (E : ℤ → ℝ) :
    ‖LLFPQ6_fockEigenstate cb L ε hε E‖ = 1 := by
  unfold LLFPQ6_fockEigenstate LLFPGBind_eigenstate
  rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
  exact LLFPGBind_configurationVec_norm L ε hε _

/-- The quantum diagonal factors through the measurable, countable occupation
configuration. No regularity of the Bethe eigenvectors as functions of `E` is assumed. -/
theorem LLFPG002_quantum_measurable (ε : ℝ) (hε : 0 < ε)
    (f : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    Measurable (fun E : ℤ → ℝ => LLFPQ6_weylExpectation cb L ε E f) := by
  let scalar : (ℤ →₀ ℕ) → ℂ := fun n =>
    let ψ := lp.single
      (E := fun k : ℕ => SymmetricSector (volume : Measure (AddCircle L)) k) 2
      (configurationSize n) (LLFPGBind_configurationVec L ε hε n)
    inner ℂ ψ (exponentialWeyl (volume : Measure (AddCircle L)) ε f ψ)
  have hm := (measurable_of_countable scalar).comp
    (admissibleOccupationConfiguration_measurable cb L (Fact.out : 0 < L) ε)
  simpa only [LLFPQ6_weylExpectation, dite_eq_left hε, LLFPQ6_fockEigenstate,
    LLFPGBind_eigenstate, Function.comp_def] using hm

/-- Cauchy--Schwarz, Weyl norm preservation and unit normalization give the
closed unit-disk bound for every action sequence. -/
theorem LLFPG002_quantum_norm_le_one (ε : ℝ) (hε : 0 < ε)
    (f : Lp ℂ 2 (volume : Measure (AddCircle L))) (E : ℤ → ℝ) :
    ‖LLFPQ6_weylExpectation cb L ε E f‖ ≤ 1 := by
  rw [LLFPQ6_weylExpectation, dite_eq_left hε]
  calc
    ‖inner ℂ (LLFPQ6_fockEigenstate cb L ε hε E)
        (exponentialWeyl (volume : Measure (AddCircle L)) ε f
          (LLFPQ6_fockEigenstate cb L ε hε E))‖ ≤
        ‖LLFPQ6_fockEigenstate cb L ε hε E‖ *
          ‖exponentialWeyl (volume : Measure (AddCircle L)) ε f
            (LLFPQ6_fockEigenstate cb L ε hε E)‖ := norm_inner_le_norm _ _
    _ = 1 := by rw [norm_exponentialWeyl, LLFPG002_fockEigenstate_norm, mul_one]

end LiebLiniger.FixedPeriod.Conditional
