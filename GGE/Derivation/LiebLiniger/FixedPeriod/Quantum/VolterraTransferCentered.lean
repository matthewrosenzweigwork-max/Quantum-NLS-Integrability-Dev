import LiebLiniger.FixedPeriod.Quantum.VolterraTransfer

/-! Literal centered-interval source equation, transported from the constructed
rough-L¹ Dyson state. This is existence/AC support for Q1-007; it asserts no
kernel expansion, discriminant identity, or regularity of an L² representative. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
namespace LiebLiniger.FixedPeriod.Quantum
open NlsGge.SpectralFoundations
variable (L : ℝ) [Fact (0 < L)]

/-- Continuity concerns the actual constructed solution, not the rough input. -/
theorem transferDysonCentered_continuousOn (ζ : ℂ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (i j : Fin 2) :
    ContinuousOn (fun x => transferDysonCentered L ζ u x i j)
      (Icc (-(L / 2)) (L / 2)) := by
  have hc := (transferDysonShifted_wellPosed L ζ u).1 i j
  apply hc.comp (continuous_id.add continuous_const).continuousOn
  intro x hx
  change 0 ≤ x + L / 2 ∧ x + L / 2 ≤ L
  constructor <;> linarith [hx.1, hx.2]

/-- Exact source Volterra equation on J=[-L/2,L/2], with no rescaling of u. -/
theorem transferDysonCentered_integral_equation (ζ : ℂ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L)))
    (x : ℝ) (hx : x ∈ Icc (-(L / 2)) (L / 2)) (i j : Fin 2) :
    transferDysonCentered L ζ u x i j = (1 : Matrix (Fin 2) (Fin 2) ℂ) i j +
      ∫ y in (-(L / 2))..x,
        (transferSystemCoefficient L ζ u y * transferDysonCentered L ζ u y) i j := by
  have ht : x + L / 2 ∈ Icc (0 : ℝ) L := by
    constructor <;> linarith [hx.1, hx.2]
  have heq := (transferDysonShifted_wellPosed L ζ u).2 (x + L / 2) ht i j
  change transferDysonShifted L ζ u (x + L / 2) i j = _
  rw [heq]
  congr 1
  let f : ℝ → ℂ := fun s =>
    (shiftedTransferSystemCoefficient L ζ u s * transferDysonShifted L ζ u s) i j
  have hchange := intervalIntegral.integral_comp_add_right f (L / 2)
    (a := -(L / 2)) (b := x)
  have hz : -(L / 2) + L / 2 = 0 := by ring
  rw [hz] at hchange
  change (∫ s in (0 : ℝ)..(x + L / 2), f s) = _
  rw [← hchange]
  apply intervalIntegral.integral_congr
  intro y hy
  have hc : y + L / 2 - L / 2 = y := by ring
  simp only [f, shiftedTransferSystemCoefficient, hc, transferDysonCentered]

/-- Genuine L¹ integrability of the centered coefficient times the actual state. -/
theorem transferDysonCentered_product_intervalIntegrable (ζ : ℂ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (i j : Fin 2) :
    IntervalIntegrable (fun y =>
      (transferSystemCoefficient L ζ u y * transferDysonCentered L ζ u y) i j)
      volume (-(L / 2)) (L / 2) := by
  have hl : -(L / 2) ≤ L / 2 := by linarith [Fact.out (p := 0 < L)]
  have hc (k : Fin 2) : ContinuousOn (fun y => transferDysonCentered L ζ u y k j)
      (uIcc (-(L / 2)) (L / 2)) := by
    simpa only [uIcc_of_le hl] using transferDysonCentered_continuousOn L ζ u k j
  simpa only [Matrix.mul_apply, Fin.sum_univ_two] using
    ((transferSystemCoefficient_intervalIntegrable L ζ u i 0).mul_continuousOn (hc 0)).add
      ((transferSystemCoefficient_intervalIntegrable L ζ u i 1).mul_continuousOn (hc 1))

/-- Entrywise absolute continuity on the literal source interval, proved from
its actual integrable matrix product before using the primitive identity. -/
theorem transferDysonCentered_absolutelyContinuous (ζ : ℂ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (i j : Fin 2) :
    AbsolutelyContinuousOnInterval (fun x => transferDysonCentered L ζ u x i j)
      (-(L / 2)) (L / 2) := by
  have hl : -(L / 2) ≤ L / 2 := by linarith [Fact.out (p := 0 < L)]
  have hi := transferDysonCentered_product_intervalIntegrable L ζ u i j
  have hp := complex_intervalIntegral_primitive_absolutelyContinuousV2 hi
    (Set.left_mem_uIcc : -(L / 2) ∈ uIcc (-(L / 2)) (L / 2))
  have hc : AbsolutelyContinuousOnInterval
      (fun _ : ℝ => (1 : Matrix (Fin 2) (Fin 2) ℂ) i j) (-(L / 2)) (L / 2) :=
    contDiffOn_const.absolutelyContinuousOnInterval
  apply (hc.add hp).congr
  intro x hx
  exact (transferDysonCentered_integral_equation L ζ u x
    (by simpa only [uIcc_of_le hl] using hx) i j).symm

/-- Actual normalization at the source left endpoint. -/
theorem transferDysonCentered_initial (ζ : ℂ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    transferDysonCentered L ζ u (-(L / 2)) = 1 := by
  ext i j
  have hl : -(L / 2) ≤ L / 2 := by linarith [Fact.out (p := 0 < L)]
  have h := transferDysonCentered_integral_equation L ζ u (-(L / 2)) ⟨le_rfl, hl⟩ i j
  simpa only [intervalIntegral.integral_same, add_zero] using h

/-- Actual source endpoint trace is the translated Dyson endpoint trace. -/
theorem transferDysonCentered_endpoint_trace (ζ : ℂ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    Matrix.trace (transferDysonCentered L ζ u (L / 2)) = transferDysonTrace L ζ u := by
  have h : L / 2 + L / 2 = L := by ring
  simp only [transferDysonCentered, transferDysonTrace, h]

end LiebLiniger.FixedPeriod.Quantum
