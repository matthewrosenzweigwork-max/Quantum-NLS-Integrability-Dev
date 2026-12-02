import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Group.Circle
import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.ProductMeasure

/-! Alternative uncompiled candidate using the pinned existing multivariate
Fourier algebra. All Haar measures below explicitly use normalized
AddCircle.haarAddCircle, independently of the ambient volume instance. -/

open MeasureTheory Function Set
open scoped BigOperators

namespace LLFPUnitTorusCandidate

local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

variable {d : Type*} [Fintype d]

/-- The finite-dimensional unit-angle product probability, including the
empty product. -/
noncomputable def unitTorusHaar (d : Type*) [Fintype d] :
    ProbabilityMeasure (UnitAddTorus d) :=
  (Measure.pi (fun _ : d =>
    (AddCircle.haarAddCircle : Measure UnitAddCircle))).toProbabilityMeasure

lemma unitCircle_integral_fourier (n : ℤ) :
    (∫ x : UnitAddCircle, fourier n x ∂AddCircle.haarAddCircle) =
      if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [ite_eq_right hn]
    exact integral_eq_zero_of_add_right_eq_neg
      (μ := (AddCircle.haarAddCircle : Measure UnitAddCircle))
      (fourier_add_half_inv_index hn (by norm_num))

lemma unitTorusHaar_integral_mFourier (ell : d → ℤ) :
    (∫ x, UnitAddTorus.mFourier ell x
      ∂(unitTorusHaar d : Measure (UnitAddTorus d))) =
      if ell = 0 then 1 else 0 := by
  classical
  change (∫ x : UnitAddTorus d, ∏ i, fourier (ell i) (x i)
    ∂Measure.pi (fun _ : d => (AddCircle.haarAddCircle : Measure UnitAddCircle))) = _
  rw [integral_fintype_prod_eq_prod]
  simp_rw [unitCircle_integral_fourier]
  by_cases he : ell = 0
  · simp [he]
  · rw [ite_eq_right he]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp he
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- Equality on the existing multivariate Fourier monomials determines a
finite Borel measure. The algebra, span and separation inputs are supplied
by Mathlib.Analysis.Fourier.AddCircleMulti. -/
lemma unitTorus_measure_eq_of_mFourier_integrals
    (mu nu : Measure (UnitAddTorus d)) [IsFiniteMeasure mu] [IsFiniteMeasure nu]
    (hchar : ∀ ell : d → ℤ,
      (∫ x, UnitAddTorus.mFourier ell x ∂mu) =
        ∫ x, UnitAddTorus.mFourier ell x ∂nu) : mu = nu := by
  let A : StarSubalgebra ℂ
      (BoundedContinuousFunction (UnitAddTorus d) ℂ) :=
    (UnitAddTorus.mFourierSubalgebra d).comap
      (BoundedContinuousFunction.toContinuousMapStarₐ ℂ)
  have hmap :
      A.map (BoundedContinuousFunction.toContinuousMapStarₐ ℂ) =
        UnitAddTorus.mFourierSubalgebra d := by
    ext f
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact hg
    · intro hf
      refine ⟨BoundedContinuousFunction.mkOfCompact f, ?_, rfl⟩
      change (BoundedContinuousFunction.mkOfCompact f).toContinuousMap ∈
        UnitAddTorus.mFourierSubalgebra d
      exact hf
  have hA :
      (A.map (BoundedContinuousFunction.toContinuousMapStarₐ ℂ)).SeparatesPoints := by
    rw [hmap]
    exact UnitAddTorus.mFourierSubalgebra_separatesPoints
  apply ext_of_forall_mem_subalgebra_integral_eq_of_pseudoEMetric_complete_countable hA
  intro f hf
  change f.toContinuousMap ∈
    (UnitAddTorus.mFourierSubalgebra d).toSubalgebra.toSubmodule at hf
  rw [UnitAddTorus.mFourierSubalgebra_coe] at hf
  change (∫ x, f.toContinuousMap x ∂mu) = ∫ x, f.toContinuousMap x ∂nu
  generalize f.toContinuousMap = g at hf ⊢
  induction hf using Submodule.span_induction with
  | mem g hg =>
      obtain ⟨ell, rfl⟩ := hg
      exact hchar ell
  | zero => simp
  | add g h hg hh ihg ihh =>
      change (∫ x, g x + h x ∂mu) = ∫ x, g x + h x ∂nu
      have hgm : Integrable (fun x : UnitAddTorus d => g x) mu :=
        (BoundedContinuousFunction.mkOfCompact g).integrable mu
      have hhm : Integrable (fun x : UnitAddTorus d => h x) mu :=
        (BoundedContinuousFunction.mkOfCompact h).integrable mu
      have hgn : Integrable (fun x : UnitAddTorus d => g x) nu :=
        (BoundedContinuousFunction.mkOfCompact g).integrable nu
      have hhn : Integrable (fun x : UnitAddTorus d => h x) nu :=
        (BoundedContinuousFunction.mkOfCompact h).integrable nu
      rw [integral_add hgm hhm, integral_add hgn hhn, ihg, ihh]
  | smul c g hg ih =>
      change (∫ x, c * g x ∂mu) = ∫ x, c * g x ∂nu
      rw [integral_const_mul, integral_const_mul, ih]

/-- Fourier coefficients equal to those of Haar characterize the actual
finite product Haar probability. -/
theorem unitTorus_probability_eq_haar_of_fourier
    (rho : ProbabilityMeasure (UnitAddTorus d))
    (hchar : ∀ ell : d → ℤ,
      (∫ x, UnitAddTorus.mFourier ell x ∂(rho : Measure (UnitAddTorus d))) =
        if ell = 0 then 1 else 0) :
    rho = unitTorusHaar d := by
  apply ProbabilityMeasure.toMeasure_injective
  apply unitTorus_measure_eq_of_mFourier_integrals
  intro ell
  exact (hchar ell).trans (unitTorusHaar_integral_mFourier ell).symm

noncomputable def unitTorusCircleHomeomorph (d : Type*) :
    UnitAddTorus d ≃ₜ (d → Circle) :=
  Homeomorph.piCongrRight fun _ : d =>
    AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero

/-- Uniform phases on the multiplicative circle are normalized unit-angle
Haar phases transported by the actual circle homeomorphism. -/
noncomputable def circleUniform : ProbabilityMeasure Circle :=
  ((AddCircle.haarAddCircle : Measure UnitAddCircle).toProbabilityMeasure).map
    (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero)

noncomputable def circleTorusHaar (d : Type*) [Fintype d] :
    ProbabilityMeasure (d → Circle) :=
  (unitTorusHaar d).map (unitTorusCircleHomeomorph d)

lemma circleTorusHaar_eq_product :
    (circleTorusHaar d : Measure (d → Circle)) =
      Measure.pi (fun _ : d => (circleUniform : Measure Circle)) := by
  change (Measure.pi (fun _ : d =>
      (AddCircle.haarAddCircle : Measure UnitAddCircle))).map
      (fun x i => AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero (x i)) =
    Measure.pi (fun _ : d =>
      (AddCircle.haarAddCircle : Measure UnitAddCircle).map
        (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero))
  exact Measure.pi_map_pi fun _ =>
    (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).continuous.measurable.aemeasurable

/-- This is the ordinary integer character in circle coordinates. -/
noncomputable def circleTorusCharacter (ell : d → ℤ) (x : d → Circle) : ℂ :=
  UnitAddTorus.mFourier ell ((unitTorusCircleHomeomorph d).symm x)

lemma circleTorusCharacter_eq_prod (ell : d → ℤ) (x : d → Circle) :
    circleTorusCharacter ell x = ∏ i, (x i : ℂ) ^ ell i := by
  unfold circleTorusCharacter UnitAddTorus.mFourier
  simp only [ContinuousMap.coe_mk]
  apply Finset.prod_congr rfl
  intro i hi
  rw [fourier_apply, AddCircle.toCircle_zsmul]
  have he : AddCircle.toCircle (((unitTorusCircleHomeomorph d).symm x) i) = x i := by
    rw [← AddCircle.homeomorphCircle_apply one_ne_zero]
    exact congrArg (fun y : d → Circle => y i)
      ((unitTorusCircleHomeomorph d).apply_symm_apply x)
  rw [he, Circle.coe_zpow]

/-- Source-facing finite product of circles, using exactly the usual
integer characters and the same actual product uniform probability. -/
theorem finiteTorus_probability_eq_haar_of_fourier
    (rho : ProbabilityMeasure (d → Circle))
    (hchar : ∀ ell : d → ℤ,
      (∫ x, (∏ i, (x i : ℂ) ^ ell i) ∂(rho : Measure (d → Circle))) =
        if ell = 0 then 1 else 0) :
    rho = circleTorusHaar d := by
  let e := unitTorusCircleHomeomorph d
  have hcoeff : ∀ ell : d → ℤ,
      (∫ x, UnitAddTorus.mFourier ell x
        ∂((rho.map e.symm) : Measure (UnitAddTorus d))) =
        if ell = 0 then 1 else 0 := by
    intro ell
    change (∫ x, UnitAddTorus.mFourier ell x
      ∂(rho : Measure (d → Circle)).map e.symm) = _
    rw [integral_map_of_stronglyMeasurable e.symm.continuous.measurable
      (UnitAddTorus.mFourier ell).continuous.stronglyMeasurable]
    change (∫ x, circleTorusCharacter ell x ∂(rho : Measure (d → Circle))) = _
    simpa only [circleTorusCharacter_eq_prod] using hchar ell
  have h := unitTorus_probability_eq_haar_of_fourier (rho.map e.symm) hcoeff
  apply ProbabilityMeasure.toMeasure_injective
  apply MeasurableEquiv.map_measurableEquiv_injective e.symm.toMeasurableEquiv
  change (rho : Measure (d → Circle)).map e.symm =
    (((unitTorusHaar d) : Measure (UnitAddTorus d)).map e).map e.symm
  rw [Measure.map_map e.symm.continuous.measurable e.continuous.measurable,
    show (e.symm ∘ e : UnitAddTorus d → UnitAddTorus d) = id from
      funext e.symm_apply_apply, Measure.map_id]
  exact congrArg ProbabilityMeasure.toMeasure h

end LLFPUnitTorusCandidate
