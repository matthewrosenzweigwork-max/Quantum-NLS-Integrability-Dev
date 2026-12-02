import LiebLiniger.FixedPeriod.Quantum.IntrinsicPositiveHusimiAddedFiber
import LiebLiniger.FixedPeriod.Quantum.Q2003HeadDensityMap

/-! Genuine arbitrary-positive-state Husimi marginal on actual all-sector
spatial Fock. Source positivity is explicit on both actual operators. Trace
preservation and every-fiber L1 are earned before probabilities and map.
The positive rank-one partial-trace predicate's equivalence to ALL bounded
observable trace duality remains a separate open source-acceptance gate.
No existence of arbitrary partial traces is claimed here.
SOURCE ONLY / UNCOMPILED. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators ENNReal InnerProductSpace TensorProduct
namespace LiebLiniger.FixedPeriod.Quantum

/-- A finite nonnegative real integral can be converted to its extended
integral before any specialization to a physical coherent density. -/
private theorem q2003_lintegral_of_integral_nonneg {Z : Type*} [MeasurableSpace Z]
    (ν : Measure Z) (f : Z → ℝ) (a : ℝ) (hf : Integrable f ν)
    (hn : ∀ z, 0 ≤ f z) (ha : (∫ z, f z ∂ν) = a) :
    (∫⁻ z, ENNReal.ofReal (f z) ∂ν) = ENNReal.ofReal a := by
  rw [← ofReal_integral_eq_lintegral_ofReal hf (Eventually.of_forall hn), ha]

/-- A nonnegative measurable real function with a finite extended integral
has the stated genuine real integral. -/
private theorem q2003_real_fiber_from_enn {Z : Type*} [MeasurableSpace Z]
    (ν : Measure Z) (f : Z → ℝ) (a : ℝ) (hf : AEStronglyMeasurable f ν)
    (hn : 0 ≤ᵐ[ν] f) (ha : 0 ≤ a)
    (hext : (∫⁻ z, ENNReal.ofReal (f z) ∂ν) = ENNReal.ofReal a) :
    Integrable f ν ∧ (∫ z, f z ∂ν) = a := by
  have hfinite : (∫⁻ z, ENNReal.ofReal (f z) ∂ν) ≠ ⊤ := by
    rw [hext]
    exact ENNReal.ofReal_ne_top
  have hi := (lintegral_ofReal_ne_top_iff_integrable hf hn).mp hfinite
  refine ⟨hi, ?_⟩
  have heq := ofReal_integral_eq_lintegral_ofReal hi hn
  rw [hext] at heq
  have hreal := congrArg ENNReal.toReal heq
  rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae hn), ENNReal.toReal_ofReal ha] at hreal
  exact hreal

/-- A real nonnegative density with genuinely integrable added-coordinate
fibers has the exact head pushforward on the original coordinate volumes. -/
private theorem q2003_head_map_of_integrable_fibers {d k : ℕ}
    (f : (Fin (d+k) → ℂ) → ℝ) (g : (Fin d → ℂ) → ℝ)
    (hf : AEMeasurable (fun u => ENNReal.ofReal (f u)) volume)
    (hn : ∀ u, 0 ≤ f u)
    (hfiber : ∀ z, Integrable (fun w : Fin k → ℂ => f (Fin.addCases z w)) volume ∧
      (∫ w : Fin k → ℂ, f (Fin.addCases z w)) = g z) :
    Measure.map (finHeadCoordinates d k)
      ((volume : Measure (Fin (d+k) → ℂ)).withDensity (fun u => ENNReal.ofReal (f u))) =
    (volume : Measure (Fin d → ℂ)).withDensity (fun z => ENNReal.ofReal (g z)) := by
  rw [finHeadCoordinates_map_withDensity_ae _ hf]
  congr 1
  funext z
  exact q2003_lintegral_of_integral_nonneg volume (fun w => f (Fin.addCases z w))
    (g z) (hfiber z).1 (fun w => hn (Fin.addCases z w)) (hfiber z).2

variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]

/-- Measurability on EVERY fixed kept vector, derived from actual countable
coherent L1 columns. An ambient product-AE statement is not silently sliced. -/
theorem intrinsicAddedQuadraticFiber_aestronglyMeasurable {d k : ℕ}
    (E : Fin (d+k) → Lp ℂ 2 μ) (hE : Orthonormal ℂ E)
    (epsilon : ℝ) (hepsilon : 0 < epsilon)
    (rho : IntrinsicFiniteModeFock μ E →L[ℂ] IntrinsicFiniteModeFock μ E)
    (hrho : rho.IsPositive) (x : IntrinsicFiniteModeFock μ (nestedKeptFrame μ E)) :
    AEStronglyMeasurable (intrinsicAddedQuadraticFiber μ E hE epsilon rho x) volume := by
  have hcol (a : AllModeOccupation (d+k)) :=
    intrinsicAddedQuadraticFiber_column_integrable μ E hE epsilon hepsilon rho x a
  have hsum : AEMeasurable
      (fun w : Fin k → ℂ => ∑' a : AllModeOccupation (d+k), ENNReal.ofReal
        (‖inner ℂ (intrinsicScaledCoherentVector μ (nestedAddedFrame μ E) epsilon w)
          (completedTensorPartialInner x (intrinsicNestedFockTensorEquiv μ E hE
            (q2003PositiveSquareRoot rho (intrinsicAllOccupationBasis μ E hE a))))‖ ^ 2)) volume :=
    AEMeasurable.ennreal_tsum (fun a =>
      (hcol a).aestronglyMeasurable.aemeasurable.ennreal_ofReal)
  have hext : AEMeasurable
      (fun w => ENNReal.ofReal (intrinsicAddedQuadraticFiber μ E hE epsilon rho x w)) volume := by
    simpa only [intrinsicAddedQuadraticFiber_ENN_eq_tsum μ E hE epsilon rho hrho x] using hsum
  have hreal := hext.ennreal_toReal.aestronglyMeasurable
  convert hreal using 1
  funext w
  exact (ENNReal.toReal_ofReal (hrho.re_inner_nonneg_right _)).symm

/-- Every fixed-kept-vector fiber is genuinely integrable. The nonnegative
extended identity and the finite actual rhoD quadratic precede conversion. -/
theorem intrinsicAddedQuadraticFiber_integrable_integral {d k : ℕ}
    (E : Fin (d+k) → Lp ℂ 2 μ) (hE : Orthonormal ℂ E)
    (epsilon : ℝ) (hepsilon : 0 < epsilon)
    (rhoE : IntrinsicFiniteModeFock μ E →L[ℂ] IntrinsicFiniteModeFock μ E)
    (hrhoE : rhoE.IsPositive)
    (rhoD : IntrinsicFiniteModeFock μ (nestedKeptFrame μ E) →L[ℂ]
      IntrinsicFiniteModeFock μ (nestedKeptFrame μ E)) (hrhoD : rhoD.IsPositive)
    (hpartial : intrinsicPositivePartialTrace μ E hE rhoE rhoD)
    (x : IntrinsicFiniteModeFock μ (nestedKeptFrame μ E)) :
    Integrable (intrinsicAddedQuadraticFiber μ E hE epsilon rhoE x) volume ∧
    (∫ w : Fin k → ℂ, intrinsicAddedQuadraticFiber μ E hE epsilon rhoE x w) =
      (inner ℂ x (rhoD x)).re := by
  have hnonneg : 0 ≤ᵐ[volume] intrinsicAddedQuadraticFiber μ E hE epsilon rhoE x :=
    Eventually.of_forall fun _ => hrhoE.re_inner_nonneg_right _
  have hmeas := intrinsicAddedQuadraticFiber_aestronglyMeasurable μ E hE epsilon
    hepsilon rhoE hrhoE x
  have hext := (intrinsicAddedQuadraticFiber_lintegral μ E hE epsilon hepsilon rhoE hrhoE x).trans
    (hpartial x).symm
  exact q2003_real_fiber_from_enn volume (intrinsicAddedQuadraticFiber μ E hE epsilon rhoE x)
    (inner ℂ x (rhoD x)).re hmeas hnonneg (hrhoD.re_inner_nonneg_right x) hext

/-- The independently defined ORIGINAL full coherent Born function is exactly
the earned tensor-fiber quadratic; SAME-vector factorization is a theorem. -/
theorem intrinsicCoherentBornDensity_addCases {d k : ℕ}
    (E : Fin (d+k) → Lp ℂ 2 μ) (hE : Orthonormal ℂ E)
    (epsilon : ℝ) (hepsilon : 0 < epsilon)
    (rho : IntrinsicFiniteModeFock μ E →L[ℂ] IntrinsicFiniteModeFock μ E)
    (z : Fin d → ℂ) (w : Fin k → ℂ) :
    intrinsicCoherentBornDensity μ E epsilon rho (Fin.addCases z w) =
      intrinsicAddedQuadraticFiber μ E hE epsilon rho
        (intrinsicScaledCoherentVector μ (nestedKeptFrame μ E) epsilon z) w := by
  let U := intrinsicNestedFockTensorEquiv μ E hE
  have hcoh := intrinsicNestedFockTensorEquiv_coherent μ E hE epsilon hepsilon z w
  have hfactor := congrArg (fun v : IntrinsicNestedFockTensorSpace μ E => U.symm v) hcoh
  have hinv := U.symm_apply_apply (intrinsicScaledCoherentVector μ E epsilon (Fin.addCases z w))
  have heq := hinv.symm.trans hfactor
  exact congrArg (fun v : IntrinsicFiniteModeFock μ E => (inner ℂ v (rho v)).re) heq

/-- Source actual added-mode integral, with genuine every-z fiber L1 first.
No supplied finite traceD, marginal, integrability or coherent binding premise.
The local statement holds without even requiring total traceE finite. -/
theorem intrinsicPositiveHusimi_added_integral {d k : ℕ}
    (E : Fin (d+k) → Lp ℂ 2 μ) (hE : Orthonormal ℂ E)
    (epsilon : ℝ) (hepsilon : 0 < epsilon)
    (rhoE : IntrinsicFiniteModeFock μ E →L[ℂ] IntrinsicFiniteModeFock μ E)
    (hrhoE : rhoE.IsPositive)
    (rhoD : IntrinsicFiniteModeFock μ (nestedKeptFrame μ E) →L[ℂ]
      IntrinsicFiniteModeFock μ (nestedKeptFrame μ E)) (hrhoD : rhoD.IsPositive)
    (hpartial : intrinsicPositivePartialTrace μ E hE rhoE rhoD) (z : Fin d → ℂ) :
    Integrable (fun w : Fin k → ℂ =>
      intrinsicCoherentBornDensity μ E epsilon rhoE (Fin.addCases z w)) volume ∧
    (∫ w : Fin k → ℂ, intrinsicCoherentBornDensity μ E epsilon rhoE (Fin.addCases z w)) =
      intrinsicCoherentBornDensity μ (nestedKeptFrame μ E) epsilon rhoD z := by
  have h := intrinsicAddedQuadraticFiber_integrable_integral μ E hE epsilon hepsilon
    rhoE hrhoE rhoD hrhoD hpartial (intrinsicScaledCoherentVector μ (nestedKeptFrame μ E) epsilon z)
  have hfun : (fun w : Fin k → ℂ =>
      intrinsicCoherentBornDensity μ E epsilon rhoE (Fin.addCases z w)) =
      intrinsicAddedQuadraticFiber μ E hE epsilon rhoE
        (intrinsicScaledCoherentVector μ (nestedKeptFrame μ E) epsilon z) := by
    funext w
    exact intrinsicCoherentBornDensity_addCases μ E hE epsilon hepsilon rhoE z w
  rw [hfun]
  change Integrable _ volume ∧ (∫ w : Fin k → ℂ, _) =
    (inner ℂ (intrinsicScaledCoherentVector μ (nestedKeptFrame μ E) epsilon z)
      (rhoD (intrinsicScaledCoherentVector μ (nestedKeptFrame μ E) epsilon z))).re
  exact h

/-- Actual general positive trace-one all-sector state and its actual positive
partial trace have probability Husimi laws and the literal head-coordinate
marginal. Trace preservation and every-z fiberL1 are earned internally.
No construction/existence of partialtrace and no wholeQ2-003 acceptance implied. -/
theorem intrinsicPositiveHusimi_nested_marginal {d k : ℕ}
    (E : Fin (d+k) → Lp ℂ 2 μ) (hE : Orthonormal ℂ E)
    (epsilon : ℝ) (hepsilon : 0 < epsilon)
    (rhoE : IntrinsicFiniteModeFock μ E →L[ℂ] IntrinsicFiniteModeFock μ E)
    (hrhoE : rhoE.IsPositive)
    (rhoD : IntrinsicFiniteModeFock μ (nestedKeptFrame μ E) →L[ℂ]
      IntrinsicFiniteModeFock μ (nestedKeptFrame μ E)) (hrhoD : rhoD.IsPositive)
    (htrace : intrinsicOccupationTraceENN μ E hE rhoE = 1)
    (hpartial : intrinsicPositivePartialTrace μ E hE rhoE rhoD) :
    IsProbabilityMeasure (intrinsicPositiveHusimiMeasure μ E epsilon rhoE) ∧
    IsProbabilityMeasure (intrinsicPositiveHusimiMeasure μ (nestedKeptFrame μ E) epsilon rhoD) ∧
    Measure.map (finHeadCoordinates d k) (intrinsicPositiveHusimiMeasure μ E epsilon rhoE) =
      intrinsicPositiveHusimiMeasure μ (nestedKeptFrame μ E) epsilon rhoD := by
  have htraceD : intrinsicOccupationTraceENN μ (nestedKeptFrame μ E)
      (nestedKeptFrame_orthonormal μ E hE) rhoD = 1 :=
    (intrinsicPositivePartialTrace_trace μ E hE rhoE hrhoE rhoD hrhoD hpartial).trans htrace
  have hfull := intrinsicPositiveHusimi_probability μ E hE epsilon hepsilon rhoE hrhoE htrace
  have hkept := intrinsicPositiveHusimi_probability μ (nestedKeptFrame μ E)
    (nestedKeptFrame_orthonormal μ E hE) epsilon hepsilon rhoD hrhoD htraceD
  have hfiber := intrinsicPositiveHusimi_added_integral μ E hE epsilon hepsilon
    rhoE hrhoE rhoD hrhoD hpartial
  refine ⟨hfull.2.2, hkept.2.2, ?_⟩
  exact q2003_head_map_of_integrable_fibers
    (intrinsicCoherentBornDensity μ E epsilon rhoE)
    (intrinsicCoherentBornDensity μ (nestedKeptFrame μ E) epsilon rhoD)
    (intrinsicCoherentBornDensity_aestronglyMeasurable μ E hE epsilon hepsilon
      rhoE hrhoE).aemeasurable.ennreal_ofReal
    (fun u => intrinsicCoherentBornDensity_nonneg μ E epsilon rhoE hrhoE u) hfiber

end LiebLiniger.FixedPeriod.Quantum

end
