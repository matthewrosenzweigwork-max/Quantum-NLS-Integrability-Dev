import LiebLiniger.FixedPeriod.Conditional.NlsTwoInverse
import Mathlib.MeasureTheory.Constructions.Pi

/-! Regroup the actual infinite product of pairs into independent sequences. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set NlsGge NlsGge.Pilot NlsGge.Weights NlsGge.Measure
namespace LiebLiniger.FixedPeriod.Conditional.NlsTwo

/-- Product regrouping is proved from finite-dimensional marginals, rather than stipulated. -/
theorem infinitePi_prod_zip {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : ℤ → Measure X) (ν : ℤ → Measure Y)
    [∀ n, IsProbabilityMeasure (μ n)] [∀ n, IsProbabilityMeasure (ν n)] :
    ((Measure.infinitePi μ).prod (Measure.infinitePi ν)).map
      (fun p n => (p.1 n, p.2 n)) =
        Measure.infinitePi (fun n => (μ n).prod (ν n)) := by
  have hfin (s : Finset ℤ) :
      ((Measure.infinitePi μ).prod (Measure.infinitePi ν)).map
        (fun p => fun i : s => (p.1 i, p.2 i)) =
          Measure.pi (fun i : s => (μ i).prod (ν i)) := by
    have hsX : Measurable (Finset.restrict s : (ℤ → X) → (s → X)) := by fun_prop
    have hsY : Measurable (Finset.restrict s : (ℤ → Y) → (s → Y)) := by fun_prop
    let e := MeasurableEquiv.arrowProdEquivProdArrow X Y s
    change ((Measure.infinitePi μ).prod (Measure.infinitePi ν)).map
      (e.symm ∘ Prod.map (Finset.restrict s) (Finset.restrict s)) = _
    rw [← Measure.map_map e.symm.measurable (by fun_prop),
      ← Measure.map_prod_map _ _ hsX hsY,
      Measure.infinitePi_map_restrict, Measure.infinitePi_map_restrict]
    exact (measurePreserving_arrowProdEquivProdArrow X Y s
      (fun i : s => μ i) (fun i : s => ν i)).symm.map_eq
  apply Measure.eq_infinitePi
  intro s t ht
  let A : Set (s → X × Y) := univ.pi (fun i : s => t i)
  have hA : MeasurableSet A := MeasurableSet.univ_pi (fun i => ht i)
  have heq : Set.pi (s : Set ℤ) t = (Finset.restrict s) ⁻¹' A := by
    ext x
    simp only [A, mem_preimage, mem_pi, mem_univ, forall_true_left, Finset.restrict]
    simp only [Subtype.forall, Finset.mem_coe]
  have hsP : Measurable (Finset.restrict s : (ℤ → X × Y) → (s → X × Y)) := by fun_prop
  rw [heq, ← Measure.map_apply hsP hA,
    Measure.map_map hsP (by fun_prop)]
  change (((Measure.infinitePi μ).prod (Measure.infinitePi ν)).map
    (fun p => fun i : s => (p.1 i, p.2 i))) A = _
  rw [hfin, Measure.pi_pi]
  · exact (Finset.prod_attach s (fun n => (μ n).prod (ν n) (t n)))

/-- Regrouping the product of action/Circle pairs gives the independent sequence laws. -/
theorem infinitePi_prod_group {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : ℤ → Measure X) (ν : ℤ → Measure Y)
    [∀ n, IsProbabilityMeasure (μ n)] [∀ n, IsProbabilityMeasure (ν n)] :
    (Measure.infinitePi (fun n => (μ n).prod (ν n))).map
      (fun p => (fun n => (p n).1, fun n => (p n).2)) =
        (Measure.infinitePi μ).prod (Measure.infinitePi ν) := by
  rw [← infinitePi_prod_zip μ ν, Measure.map_map (by fun_prop) (by fun_prop)]
  exact Measure.map_id

/-- The Gaussian's joint reflected actions and Circle phases are independent sequences. -/
theorem gaussian_reflected_joint {lo up : ℝ} (c : BoundedCoefficients lo up) :
    (fullWeightSequenceGaussian c.val).map reflectedActionAngles =
      (Spectral.fullWeightActionLaw (coefficientBounds c) 1).prod circlePhaseLaw := by
  have hpos (n : ℤ) : 0 < weight c.val (2 * Real.pi * (n : ℝ)) :=
    weight_pos lo up c.val c.property.1 (fun j => (c.property.2.2 j).1)
      (fun j => (c.property.2.2 j).2) _
  let (n : ℤ) : IsProbabilityMeasure (expMeasure
      (weight c.val (2 * Real.pi * (n : ℝ)))) :=
    isProbabilityMeasure_expMeasure (hpos n)
  unfold reflectedActionAngles
  have hpair := gaussian_reflected_actionCircle c
  have hgroup := congrArg (Measure.map
    (fun p : ℤ → ℝ × Circle => (fun n => (p n).1, fun n => (p n).2))) hpair
  rw [Measure.map_map (by fun_prop) (by fun_prop), infinitePi_prod_group] at hgroup
  simpa only [Function.comp_def, AddCircle.homeomorphCircle'_apply_mk,
    Spectral.fullWeightActionLaw, div_one, reflectedActionAngles, circlePhaseLaw] using hgroup

end LiebLiniger.FixedPeriod.Conditional.NlsTwo
