import NlsGge.Signed.FixedChargeReservesConsequences
import NlsGge.InfiniteVolume.Moments.ReferenceReservesFourier

/-!
# Exact finite physical canonical tilts

The full, summable charge energy splits by a finite real polynomial. After
positive finite partitions have been supplied, both actual finite laws are
exact probability tilts. These are finite-dimensional identities, not FP-05,
FP-11, or an assertion that a canonical limit exists.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open NlsGge.Hierarchy.Positive NlsGge.Signed
open scoped ENNReal

namespace NlsGge.Signed.Periodic.FiniteTilts

/-- A measurable chart transports multiplication by a density on its range.
No injectivity or inverse chart is needed. -/
theorem withDensity_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (f : X → Y) (hf : Measurable f)
    (g : Y → ℝ≥0∞) (hg : Measurable g) :
    (μ.map f).withDensity g = (μ.withDensity (g ∘ f)).map f := by
  apply Measure.ext
  intro A hA
  rw [withDensity_apply _ hA, Measure.map_apply hf hA,
    withDensity_apply _ (hf hA), setLIntegral_map hA hg hf]
  rfl

/-- The normalized tilt formula, with a genuine integrability witness before
its real expectation is used as a normalizer. -/
theorem tilted_eq_normalized {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [NeZero μ] (F : X → ℝ)
    (hi : Integrable (fun x => Real.exp (F x)) μ) :
    μ.tilted F = (ENNReal.ofReal (∫ x, Real.exp (F x) ∂μ))⁻¹ •
      μ.withDensity (fun x => ENNReal.ofReal (Real.exp (F x))) := by
  rw [Measure.tilted]
  have heq : (fun x => ENNReal.ofReal (Real.exp (F x) /
      ∫ x, Real.exp (F x) ∂μ)) =
      (ENNReal.ofReal (∫ x, Real.exp (F x) ∂μ))⁻¹ •
        (fun x => ENNReal.ofReal (Real.exp (F x))) := by
    funext x
    rw [ENNReal.ofReal_div_of_pos (integral_exp_pos hi)]
    simp only [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
  rw [heq, withDensity_smul' _ _ (ENNReal.inv_ne_top.mpr
    (ne_of_gt (ENNReal.ofReal_pos.mpr (integral_exp_pos hi))))]

/-- General normalized full-energy identity. The only hypotheses concern the
actual chart, energy split and positive finite partitions. -/
theorem canonical_tilt {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (base : Measure X) (chart : X → Y) (hc : Measurable chart)
    (E E' : X → ℝ) (hE : Measurable E) (F : Y → ℝ) (hF : Measurable F)
    (hsplit : ∀ x, E' x = E x - F (chart x))
    (hpos : 0 < ∫⁻ x, ENNReal.ofReal (Real.exp (-E x)) ∂base)
    (hfin : (∫⁻ x, ENNReal.ofReal (Real.exp (-E x)) ∂base) < ⊤)
    (hpos' : 0 < ∫⁻ x, ENNReal.ofReal (Real.exp (-E' x)) ∂base)
    (hfin' : (∫⁻ x, ENNReal.ofReal (Real.exp (-E' x)) ∂base) < ⊤) :
    let Z := ∫⁻ x, ENNReal.ofReal (Real.exp (-E x)) ∂base
    let Z' := ∫⁻ x, ENNReal.ofReal (Real.exp (-E' x)) ∂base
    let μ := (Z⁻¹ • base.withDensity (fun x => ENNReal.ofReal (Real.exp (-E x)))).map chart
    let ν := (Z'⁻¹ • base.withDensity (fun x => ENNReal.ofReal (Real.exp (-E' x)))).map chart
    IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
    Integrable (fun y => Real.exp (F y)) μ ∧
    0 < ∫ y, Real.exp (F y) ∂μ ∧
    (∫ y, Real.exp (F y) ∂μ) = Z'.toReal / Z.toReal ∧
    ν = μ.tilted F := by
  intro Z Z' μ ν
  have hpμ : IsProbabilityMeasure μ := by
    constructor
    dsimp only [μ]
    rw [Measure.map_apply hc MeasurableSet.univ, Set.preimage_univ,
      Measure.smul_apply, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hpos.ne' hfin.ne
  have hpν : IsProbabilityMeasure ν := by
    constructor
    dsimp only [ν]
    rw [Measure.map_apply hc MeasurableSet.univ, Set.preimage_univ,
      Measure.smul_apply, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hpos'.ne' hfin'.ne
  let := hpμ
  have hw : Measurable (fun y => ENNReal.ofReal (Real.exp (F y))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hF)
  have hlin : (∫⁻ y, ENNReal.ofReal (Real.exp (F y)) ∂μ) = Z⁻¹ * Z' := by
    have h := FixedCharge.lintegral_exp_charge_map_withDensity base chart hc E F hE hF 1 Z⁻¹
    simp only [one_mul] at h
    dsimp only [μ]
    rw [h]
    congr 1
    exact lintegral_congr fun x => congrArg
      (fun t : ℝ => ENNReal.ofReal (Real.exp (-t))) (hsplit x).symm
  have hlt : (∫⁻ y, ENNReal.ofReal (Real.exp (F y)) ∂μ) < ⊤ := by
    rw [hlin]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr hpos) hfin'
  have hi : Integrable (fun y => Real.exp (F y)) μ :=
    ⟨(Real.measurable_exp.comp hF).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all μ (fun _ => Real.exp_nonneg _))).mpr hlt⟩
  have hreal : (∫ y, Real.exp (F y) ∂μ) = Z'.toReal / Z.toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all μ (fun _ => Real.exp_nonneg _))
      (Real.measurable_exp.comp hF).aestronglyMeasurable, hlin,
      ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_mul_inv, mul_comm]
  have hM : ENNReal.ofReal (∫ y, Real.exp (F y) ∂μ) = Z⁻¹ * Z' := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all μ (fun _ => Real.exp_nonneg _)),
      hlin]
  refine ⟨hpμ, hpν, hi, integral_exp_pos hi, hreal, ?_⟩
  rw [tilted_eq_normalized μ F hi, hM]
  have hmul : (fun x => ENNReal.ofReal (Real.exp (-E x)) *
      ENNReal.ofReal (Real.exp (F (chart x)))) =
      fun x => ENNReal.ofReal (Real.exp (-E' x)) := by
    funext x
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, hsplit x]
    congr 2
    ring
  have hden : (base.withDensity (fun x => ENNReal.ofReal (Real.exp (-E x)))).withDensity
      ((fun y => ENNReal.ofReal (Real.exp (F y))) ∘ chart) =
      base.withDensity (fun x => ENNReal.ofReal (Real.exp (-E' x))) := by
    have h := withDensity_mul base
      (f := fun x => ENNReal.ofReal (Real.exp (-E x)))
      (g := fun x => ENNReal.ofReal (Real.exp (F (chart x))))
      (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hE.neg)) (hw.comp hc)
    exact h.symm.trans (congrArg base.withDensity hmul)
  dsimp only [μ, ν]
  rw [withDensity_map _ chart hc _ hw, withDensity_smul_measure, hden]
  simp_rw [Measure.map_smul _ hc.aemeasurable]
  rw [smul_smul, ENNReal.mul_inv (Or.inr hfin'.ne) (Or.inr hpos'.ne'), inv_inv]
  rw [show (Z * Z'⁻¹) * Z⁻¹ = Z'⁻¹ by
    rw [mul_right_comm, ENNReal.mul_inv_cancel hpos.ne' hfin.ne, one_mul]]


/-- Finite physical corrections split off the full summable energy. -/
theorem chargeEnergy_add_finsupp (β q : ℕ → ℝ) (P : ℕ →₀ ℝ)
    (hs : Summable (fun j => β j * q j)) :
    Summable (fun j => (β j + P j) * q j) ∧
      chargeEnergy (fun j => β j + P j) q =
        chargeEnergy β q + ∑ j ∈ P.support, P j * q j := by
  have hP : HasSum (fun j => P j * q j) (∑ j ∈ P.support, P j * q j) :=
    hasSum_sum_of_ne_finset_zero (fun j hj => by
      rw [Finsupp.notMem_support_iff.mp hj, zero_mul])
  have heq : (fun j => (β j + P j) * q j) = fun j => β j * q j + P j * q j := by
    funext j
    ring
  refine ⟨heq ▸ hs.add hP.summable, ?_⟩
  unfold chargeEnergy
  rw [heq, hs.tsum_add hP.summable, hP.tsum_eq]

end NlsGge.Signed.Periodic.FiniteTilts
