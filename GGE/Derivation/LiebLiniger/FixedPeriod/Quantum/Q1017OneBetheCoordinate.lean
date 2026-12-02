import LiebLiniger.FixedPeriod.Quantum.VlaarWholeIdentification
import LiebLiniger.FixedPeriod.Quantum.OrderedCoordinateDTerm
import LiebLiniger.FixedPeriod.Quantum.SymmetricTensorBridges
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The first actual coordinate-kernel action needed by Q1-017: the physical
one-particle Bethe wave, realized inside the same complete circle sector, and
the already-earned ordered A/D actions on that exact vector. The Bethe
periodicity equation and the exponential-integral evaluation are separate
next steps; this file does not assert the transfer eigenvalue or completeness.
Source candidate only; not compiled or independently reviewed. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace LiebLiniger.FixedPeriod.Quantum
variable (L : ℝ) [Fact (0 < L)]

/-- The normalized one-particle coordinate Bethe wave, for real momentum k.
This is the one-particle specialization of the source symmetric Bethe ansatz. -/
def q1017OneBetheIntervalWave (k x : ℝ) : ℂ :=
  (Real.sqrt L : ℂ)⁻¹ * Complex.exp (Complex.I * ((k * x : ℝ) : ℂ))

/-- The actual source plane wave is square-integrable in the unnormalized
physical interval measure, using its bounded modulus. -/
theorem q1017OneBetheIntervalWave_memLp (k : ℝ) :
    MemLp (q1017OneBetheIntervalWave L k) 2 (transferIntervalMeasure L) := by
  apply MemLp.of_bound (show AEStronglyMeasurable (q1017OneBetheIntervalWave L k)
    (transferIntervalMeasure L) from (by unfold q1017OneBetheIntervalWave; fun_prop))
    ‖(Real.sqrt L : ℂ)⁻¹‖
  filter_upwards [] with x
  simp only [q1017OneBetheIntervalWave, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, le_refl]

/-- Explicit source Bethe vector in the actual physical symmetric one-particle
sector. It uses the SAME interval/circle isometry as Q1-016. -/
def q1017OneBetheVector (k : ℝ) : SymmetricSector (volume : Measure (AddCircle L)) 1 :=
  pureSymmetricTensor (volume : Measure (AddCircle L)) 1
    ((circleIntervalL2Equiv L).symm
      ((q1017OneBetheIntervalWave_memLp L k).toLp (q1017OneBetheIntervalWave L k)))

/-- The actual physical vector has the explicit source coordinate wave, not
an abstract vector postulated to have a transfer eigenvalue. -/
theorem q1017OneBetheVector_coordinate_ae (k : ℝ) :
    physicalTransferWavefunction L 1 (q1017OneBetheVector L k) =ᵐ[transferCoordinateMeasure L 1]
      fun x => q1017OneBetheIntervalWave L k (x 0) := by
  let u := (q1017OneBetheIntervalWave_memLp L k).toLp (q1017OneBetheIntervalWave L k)
  let v := (circleIntervalL2Equiv L).symm u
  have heq : (circleIntervalSymmetricSectorEquiv L 1
      (q1017OneBetheVector L k) : ProductL2 (transferIntervalMeasure L) (Fin 1)) =
      pureTensorL2 (ι := Fin 1) (transferIntervalMeasure L) u := by
    change circleIntervalProductL2Equiv L 1 (pureTensorL2 (ι := Fin 1)
      (volume : Measure (AddCircle L)) v) = _
    rw [← mixedTensorL2_diagonal, circleIntervalProductL2Equiv_mixedTensor,
      mixedTensorL2_diagonal, (circleIntervalL2Equiv L).apply_symm_apply]
  have hv := physicalTransferWavefunction_ae L 1 (q1017OneBetheVector L k)
  rw [heq] at hv
  have hp := coeFn_pureTensorL2 (ι := Fin 1) (transferIntervalMeasure L) u
  have hu : ∀ᵐ x ∂transferCoordinateMeasure L 1, ∀ i : Fin 1,
      u (x i) = q1017OneBetheIntervalWave L k (x i) := by
    apply Filter.eventually_all.mpr
    intro i
    exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin 1 => transferIntervalMeasure L)).eventually
      (q1017OneBetheIntervalWave_memLp L k).coeFn_toLp
  filter_upwards [hv, hp, hu] with x hx hp hxwave
  rw [hx, hp, Fintype.prod_unique]
  have hdefault : (default : Fin 1) = 0 := Subsingleton.elim _ _
  rw [hdefault]
  exact hxwave 0

/-- The positive-order A coordinate operator acts on this SAME explicit
physical Bethe vector by the literal source one-slot integral. -/
theorem q1017OneBetheVector_A_coordinate_action (k ε : ℝ) (ζ : ℂ) :
    ∀ᵐ x ∂transferCoordinateMeasure L 1,
      physicalTransferWavefunction L 1
        (wickNumberMap (volume : Measure (AddCircle L)) ε
          (transferCoefficientAOperator L ζ 1) 1 (q1017OneBetheVector L k)) x =
      (ε : ℂ) * transferAOrdinaryFormula L ζ 0 0
        (physicalTransferWavefunction L 1 (q1017OneBetheVector L k)) x := by
  filter_upwards [wickA_coordinate_formula_successive L ε ζ 0 0
    (q1017OneBetheVector L k)] with x hx
  have hm : StrictMono x := by
    intro i j hij
    have hij' : i = j := Subsingleton.elim i j
    subst j
    exact (lt_irrefl i hij).elim
  simpa only [Nat.zero_add, Nat.add_zero, pow_one] using hx hm

/-- The positive-order D coordinate operator acts on the same physical state,
with the original upper endpoint and without a cutoff or new premise. -/
theorem q1017OneBetheVector_D_coordinate_action (k ε : ℝ) (ζ : ℂ) :
    ∀ᵐ x ∂transferCoordinateMeasure L 1,
      physicalTransferWavefunction L 1
        (wickNumberMap (volume : Measure (AddCircle L)) ε
          (transferCoefficientDOperator L ζ 1) 1 (q1017OneBetheVector L k)) x =
      (ε : ℂ) * transferDOrdinaryFormula L ζ 0 0
        (physicalTransferWavefunction L 1 (q1017OneBetheVector L k)) x := by
  filter_upwards [wickD_coordinate_formula_successive L ε ζ 0 0
    (q1017OneBetheVector L k)] with x hx
  have hm : StrictMono x := by
    intro i j hij
    have hij' : i = j := Subsingleton.elim i j
    subst j
    exact (lt_irrefl i hij).elim
  simpa only [Nat.zero_add, Nat.add_zero, pow_one] using hx hm
end LiebLiniger.FixedPeriod.Quantum
end
