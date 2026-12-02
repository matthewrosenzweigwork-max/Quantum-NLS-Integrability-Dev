import LiebLiniger.FixedPeriod.Quantum.PeriodFourierConvention
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic

/-! A geometric mass transport identity for the actual q(y)=L*u(L*y).
No Birkhoff map, prescribed action mass, smoothness or action identity is an
input. Identifying this norm with L*sum E still needs the actual inverse map. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace LiebLiniger.FixedPeriod.Quantum
variable (L : ℝ) [Fact (0 < L)]

/-- Actual spectral/PDE scaling multiplies physical squared L² mass by L.
The input uses physical mass-L volume; the output uses unit Haar probability. -/
theorem periodRescaledPhysicalPotential_norm_sq
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    ‖periodRescaledPhysicalPotential L u‖ ^ 2 = L * ‖u‖ ^ 2 := by
  have hL : 0 < L := Fact.out
  let a : ℝ := (eLpNorm (fun x : AddCircle L => u x) 2 AddCircle.haarAddCircle).toReal
  have hu : MemLp (fun x : AddCircle L => u x) 2 AddCircle.haarAddCircle :=
    (Lp.memLp u).haarAddCircle
  have hq : ‖periodRescaledPhysicalPotential L u‖ = L*a := by
    rw [periodRescaledPhysicalPotential, Lp.norm_toLp]
    change (eLpNorm ((L : ℂ) • ((fun x : AddCircle L => u x) ∘ periodDilationEquiv L))
      2 AddCircle.haarAddCircle).toReal = L*a
    rw [eLpNorm_const_smul, ENNReal.toReal_mul,
      eLpNorm_comp_measurePreserving hu.aestronglyMeasurable
        (periodDilationEquiv_measurePreserving_haar L)]
    simp only [a, toReal_enorm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL]
  have hm : (volume : Measure (AddCircle L)) =
      (Real.toNNReal L) • (AddCircle.haarAddCircle : Measure (AddCircle L)) := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    rfl
  have hUn : ‖u‖ = Real.sqrt L * a := by
    let f : AddCircle L → ℂ := fun x => u x
    have hmeasure : lpNorm f 2 (volume : Measure (AddCircle L)) =
        lpNorm f 2 ((Real.toNNReal L) •
          (AddCircle.haarAddCircle : Measure (AddCircle L))) :=
      congrArg (fun ν : Measure (AddCircle L) => lpNorm f 2 ν) hm
    have hscale := lpNorm_smul_measure_of_ne_top
      (μ := (AddCircle.haarAddCircle : Measure (AddCircle L)))
      (f := f) (p := (2 : ENNReal)) (by norm_num) (Real.toNNReal L)
    change lpNorm f 2 (volume : Measure (AddCircle L)) = Real.sqrt L * a
    rw [hmeasure, hscale]
    simp only [ENNReal.toReal_ofNat, NNReal.smul_def, NNReal.coe_rpow,
      Real.coe_toNNReal L hL.le]
    rw [Real.sqrt_eq_rpow]
    change L ^ ((2 : ℝ)⁻¹) * a = L ^ (1/(2 : ℝ)) * a
    rw [one_div]
  have hmass : ‖u‖ ^ 2 = L*a^2 := by
    rw [hUn, mul_pow, Real.sq_sqrt hL.le]
  rw [hq, mul_pow, hmass]
  ring

end LiebLiniger.FixedPeriod.Quantum
