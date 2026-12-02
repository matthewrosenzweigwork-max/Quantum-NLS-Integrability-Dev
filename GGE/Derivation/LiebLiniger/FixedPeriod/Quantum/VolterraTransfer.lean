import LiebLiniger.FixedPeriod.Quantum.CircleIntervalL2
import NlsGge.Spectral.GenericRoughMatrixVolterraIdentification32V2
import NlsGge.Spectral.ComplexIntervalIntegralPrimitiveAbsolutelyContinuousV2
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
Literal rough-L² source transfer system. The coefficient is the manuscript
matrix, not the NLS spectral matrix. Translation x=t-L/2 places its centered
interval on [0,L] solely to consume the existing generic rough-L¹ Dyson API.
No monodromy trace identity, kernel expansion, or discriminant equality is an
assumption or a conclusion of this prefix. Author candidate; lane B compiles.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped Topology ComplexConjugate
namespace LiebLiniger.FixedPeriod.Quantum
open NlsGge.SpectralFoundations

variable (L : ℝ) [Fact (0 < L)]

/-- The SAME physical potential, pulled back without changing its L² norm. -/
def transferIntervalPotential (u : Lp ℂ 2 (volume : Measure (AddCircle L))) : ℝ → ℂ :=
  circleToIntervalL2 L u

/-- The literal source matrix Uζ(u;x), with no spectral-gauge substitution. -/
def transferSystemCoefficient (ζ : ℂ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (x : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  !![-Complex.I * ζ / 2, conj (transferIntervalPotential L u x);
      transferIntervalPotential L u x, Complex.I * ζ / 2]

/-- The actual coefficient after the explicit translation x=t-L/2. -/
def shiftedTransferSystemCoefficient (ζ : ℂ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  transferSystemCoefficient L ζ u (t - L / 2)

/-- The literal physical L² potential is genuinely L¹ on the centered interval. -/
theorem transferIntervalPotential_intervalIntegrable
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    IntervalIntegrable (transferIntervalPotential L u) volume (-(L / 2)) (L / 2) := by
  have hi : Integrable (transferIntervalPotential L u) (transferIntervalMeasure L) :=
    (Lp.memLp (circleToIntervalL2 L u)).integrable (by norm_num)
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le
    (by linarith [Fact.out (p := 0 < L)] : -(L / 2) ≤ L / 2)).mpr
  simpa only [IntegrableOn, transferIntervalMeasure, neg_div] using hi

/-- All four source coefficient entries are L¹, without a continuous field representative. -/
theorem transferSystemCoefficient_intervalIntegrable (ζ : ℂ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (i j : Fin 2) :
    IntervalIntegrable (fun x => transferSystemCoefficient L ζ u x i j)
      volume (-(L / 2)) (L / 2) := by
  have hi : Integrable (transferIntervalPotential L u) (transferIntervalMeasure L) :=
    (Lp.memLp (circleToIntervalL2 L u)).integrable (by norm_num)
  have hc : Integrable (fun x => conj (transferIntervalPotential L u x))
      (transferIntervalMeasure L) :=
    ((starL ℝ : ℂ ≃L⋆[ℝ] ℂ).toContinuousLinearMap).integrable_comp hi
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le
    (by linarith [Fact.out (p := 0 < L)] : -(L / 2) ≤ L / 2)).mpr
  change Integrable _ (volume.restrict (Icc (-(L / 2)) (L / 2)))
  have hmeasure : volume.restrict (Icc (-(L / 2)) (L / 2)) = transferIntervalMeasure L := by
    simp only [transferIntervalMeasure, neg_div]
  rw [hmeasure]
  fin_cases i <;> fin_cases j
  · change Integrable (fun _ : ℝ => -Complex.I * ζ / 2) (transferIntervalMeasure L)
    exact integrable_const _
  · change Integrable (fun x => conj (transferIntervalPotential L u x)) (transferIntervalMeasure L)
    exact hc
  · change Integrable (transferIntervalPotential L u) (transferIntervalMeasure L)
    exact hi
  · change Integrable (fun _ : ℝ => Complex.I * ζ / 2) (transferIntervalMeasure L)
    exact integrable_const _

/-- The source coefficient, on the translated interval, meets the generic API exactly. -/
theorem shiftedTransferSystemCoefficient_intervalIntegrable (ζ : ℂ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (i j : Fin 2) :
    IntervalIntegrable (fun t => shiftedTransferSystemCoefficient L ζ u t i j) volume 0 L := by
  have h := (transferSystemCoefficient_intervalIntegrable L ζ u i j).comp_add_right (-(L / 2))
  change IntervalIntegrable (fun t => transferSystemCoefficient L ζ u (t + -(L / 2)) i j) volume 0 L
  convert h using 1 <;> ring

/-- Actual constructed Dyson solution for this source coefficient. -/
def transferDysonShifted (ζ : ℂ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  genericRoughMatrixDysonTsum32 (shiftedTransferSystemCoefficient L ζ u) t

/-- The physical centered-coordinate representative is an explicit translation. -/
def transferDysonCentered (ζ : ℂ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (x : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ := transferDysonShifted L ζ u (x + L / 2)

/-- Its endpoint trace, defined from the actual source solution, not by the desired kernel series. -/
def transferDysonTrace (ζ : ℂ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) : ℂ :=
  Matrix.trace (transferDysonShifted L ζ u L)

/-- Actual continuity and Volterra equation for the literal source coefficient. -/
theorem transferDysonShifted_wellPosed (ζ : ℂ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    (∀ i j, ContinuousOn (fun t => transferDysonShifted L ζ u t i j) (Icc (0 : ℝ) L)) ∧
    (∀ t ∈ Icc (0 : ℝ) L, ∀ i j,
      transferDysonShifted L ζ u t i j = (1 : Matrix (Fin 2) (Fin 2) ℂ) i j +
        ∫ s in (0 : ℝ)..t,
          (shiftedTransferSystemCoefficient L ζ u s * transferDysonShifted L ζ u s) i j) :=
  genericRoughMatrixDysonTsum_wellPosed32 _ L (Fact.out : 0 < L).le
    (shiftedTransferSystemCoefficient_intervalIntegrable L ζ u)

/-- The actual source solution is absolutely continuous entrywise; L¹ is proved before primitives. -/
theorem transferDysonShifted_absolutelyContinuous (ζ : ℂ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (i j : Fin 2) :
    AbsolutelyContinuousOnInterval (fun t => transferDysonShifted L ζ u t i j) 0 L := by
  have hwp := transferDysonShifted_wellPosed L ζ u
  have hcontinuous : ContinuousOn (transferDysonShifted L ζ u) (Icc (0 : ℝ) L) := by
    exact continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => hwp.1 i j
  have hi := intervalIntegrable_genericRoughMatrixProduct32
    (shiftedTransferSystemCoefficient L ζ u) (transferDysonShifted L ζ u) L
    (Fact.out : 0 < L).le (shiftedTransferSystemCoefficient_intervalIntegrable L ζ u)
    hcontinuous i j
  have hp := complex_intervalIntegral_primitive_absolutelyContinuousV2 hi
    (Set.left_mem_uIcc : (0 : ℝ) ∈ Set.uIcc (0 : ℝ) L)
  have hc : AbsolutelyContinuousOnInterval
      (fun _ : ℝ => (1 : Matrix (Fin 2) (Fin 2) ℂ) i j) 0 L :=
    contDiffOn_const.absolutelyContinuousOnInterval
  apply (hc.add hp).congr
  intro t ht
  exact (hwp.2 t (by simpa only [uIcc_of_le (Fact.out : 0 < L).le] using ht) i j).symm

/-- The source solution is unique among actual continuous Volterra solutions. -/
theorem transferDysonShifted_unique (ζ : ℂ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L)))
    (F : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (hF : ContinuousOn F (Icc (0 : ℝ) L))
    (hVF : ∀ t ∈ Icc (0 : ℝ) L, ∀ i j,
      F t i j = (1 : Matrix (Fin 2) (Fin 2) ℂ) i j +
        ∫ s in (0 : ℝ)..t, (shiftedTransferSystemCoefficient L ζ u s * F s) i j) :
    ∀ t ∈ Icc (0 : ℝ) L, F t = transferDysonShifted L ζ u t :=
  genericRoughMatrixVolterraSolution_eq_Dyson32 _ L (Fact.out : 0 < L).le
    (shiftedTransferSystemCoefficient_intervalIntegrable L ζ u) F hF hVF

end LiebLiniger.FixedPeriod.Quantum
