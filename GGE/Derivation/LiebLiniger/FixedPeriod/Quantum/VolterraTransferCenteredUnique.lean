import LiebLiniger.FixedPeriod.Quantum.VolterraTransferCentered

/-! Literal centered-interval uniqueness for the already constructed source
Volterra state. The compared solution premises are the actual source equation;
no uniqueness, localization, trace identity or target estimate is assumed. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
namespace LiebLiniger.FixedPeriod.Quantum
variable (L : ℝ) [Fact (0 < L)]

/-- The actual source solution is unique on the literal centered interval,
even among all continuous normalized Volterra states. -/
theorem transferDysonCentered_unique (ζ : ℂ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L)))
    (F : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hF : ContinuousOn F (Icc (-(L/2)) (L/2)))
    (hVF : ∀ x ∈ Icc (-(L/2)) (L/2), ∀ i j,
      F x i j = (1 : Matrix (Fin 2) (Fin 2) ℂ) i j +
        ∫ y in (-(L/2))..x, (transferSystemCoefficient L ζ u y * F y) i j) :
    ∀ x ∈ Icc (-(L/2)) (L/2), F x = transferDysonCentered L ζ u x := by
  let G : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun t => F (t-L/2)
  have hG : ContinuousOn G (Icc (0 : ℝ) L) := by
    apply hF.comp (continuous_id.sub continuous_const).continuousOn
    intro t ht
    change -(L/2) ≤ t-L/2 ∧ t-L/2 ≤ L/2
    constructor <;> linarith [ht.1, ht.2]
  have hVG : ∀ t ∈ Icc (0 : ℝ) L, ∀ i j,
      G t i j = (1 : Matrix (Fin 2) (Fin 2) ℂ) i j +
        ∫ s in (0 : ℝ)..t, (shiftedTransferSystemCoefficient L ζ u s * G s) i j := by
    intro t ht i j
    have hx : t-L/2 ∈ Icc (-(L/2)) (L/2) := by
      constructor <;> linarith [ht.1, ht.2]
    change F (t-L/2) i j = _
    rw [hVF (t-L/2) hx i j]
    congr 1
    have h := intervalIntegral.integral_comp_add_right
      (fun y => (transferSystemCoefficient L ζ u y * F y) i j) (-(L/2))
      (a := (0 : ℝ)) (b := t)
    simpa only [zero_add, ← sub_eq_add_neg, zero_sub, shiftedTransferSystemCoefficient, G] using h.symm
  have h := transferDysonShifted_unique L ζ u G hG hVG
  intro x hx
  have ht : x+L/2 ∈ Icc (0 : ℝ) L := by
    constructor <;> linarith [hx.1, hx.2]
  simpa only [G, add_sub_cancel_right, transferDysonCentered] using h (x+L/2) ht

/-- In particular this is uniqueness among the actual entrywise AC source
Volterra solutions, with all analytic premises of existence already earned. -/
theorem transferDysonCentered_unique_of_absolutelyContinuous (ζ : ℂ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L)))
    (F : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hF : ∀ i j, AbsolutelyContinuousOnInterval (fun x => F x i j) (-(L/2)) (L/2))
    (hVF : ∀ x ∈ Icc (-(L/2)) (L/2), ∀ i j,
      F x i j = (1 : Matrix (Fin 2) (Fin 2) ℂ) i j +
        ∫ y in (-(L/2))..x, (transferSystemCoefficient L ζ u y * F y) i j) :
    ∀ x ∈ Icc (-(L/2)) (L/2), F x = transferDysonCentered L ζ u x := by
  have hl : -(L/2) ≤ L/2 := by linarith [Fact.out (p := 0 < L)]
  apply transferDysonCentered_unique L ζ u F _ hVF
  apply continuousOn_pi.mpr
  intro i
  apply continuousOn_pi.mpr
  intro j
  simpa only [uIcc_of_le hl] using (hF i j).continuousOn

end LiebLiniger.FixedPeriod.Quantum
