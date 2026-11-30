import NlsGge.InfiniteVolume.Nls.PeriodicCanonicalDensity
import NlsGge.Signed.Retained.PeriodicNlsFlowUniqueness

/-! Spatial equivariance and stationarity of the SAME periodic trajectory,
from classical uniqueness and the complete FP-08 Prop. -/
set_option autoImplicit false
noncomputable section
open scoped ENNReal ContDiff
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Signed
open NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7FP08Probe
namespace NlsGge.InfiniteVolume.Nls

/-- Uniqueness of the smooth periodic cubic equation implies spatial
translation equivariance of the SAME flow witness. -/
theorem periodic_flow_periodTranslate
    (hFlow : PeriodicLawsConditional.FlowStatement) (L : ℝ) (hL : 0 < L)
    (y t : ℝ) (u : SmoothPeriodic L) :
    (hFlow L hL).choose t (CP7FP08Probe.periodTranslate L y u) =
      CP7FP08Probe.periodTranslate L y ((hFlow L hL).choose t u) := by
  let S := (hFlow L hL).choose
  have hS := (hFlow L hL).choose_spec
  have hcont := hS.2.2.2.1 u
  have hc : Continuous (fun q : ℝ × ℝ => (q.1, q.2 + y)) :=
    continuous_fst.prodMk (continuous_snd.add continuous_const)
  have hB : Continuous (fun q : ℝ × ℝ =>
      (CP7FP08Probe.periodTranslate L y (S q.1 u)).val.toFun q.2) ∧
      Continuous (fun q : ℝ × ℝ => deriv
        (CP7FP08Probe.periodTranslate L y (S q.1 u)).val.toFun q.2) ∧
      Continuous (fun q : ℝ × ℝ => iteratedDeriv 2
        (CP7FP08Probe.periodTranslate L y (S q.1 u)).val.toFun q.2) := by
    change Continuous (fun q : ℝ × ℝ => (S q.1 u).val.toFun (q.2 + y)) ∧
      Continuous (fun q : ℝ × ℝ => deriv (fun z => (S q.1 u).val.toFun (z + y)) q.2) ∧
      Continuous (fun q : ℝ × ℝ => iteratedDeriv 2 (fun z => (S q.1 u).val.toFun (z + y)) q.2)
    simp_rw [deriv_comp_add_const, iteratedDeriv_comp_add_const]
    exact ⟨hcont.1.comp hc, hcont.2.1.comp hc, hcont.2.2.1.comp hc⟩
  have htB : ∀ t x : ℝ,
      HasDerivAt (fun s => (CP7FP08Probe.periodTranslate L y (S s u)).val.toFun x)
        (-Complex.I * (-iteratedDeriv 2 (CP7FP08Probe.periodTranslate L y (S t u)).val.toFun x +
          2 * ((‖(CP7FP08Probe.periodTranslate L y (S t u)).val.toFun x‖ ^ 2 : ℝ) : ℂ) *
            (CP7FP08Probe.periodTranslate L y (S t u)).val.toFun x)) t := by
    intro t x
    change HasDerivAt (fun s => (S s u).val.toFun (x + y))
      (-Complex.I * (-iteratedDeriv 2 (fun z => (S t u).val.toFun (z + y)) x +
        2 * ((‖(S t u).val.toFun (x + y)‖ ^ 2 : ℝ) : ℂ) * (S t u).val.toFun (x + y))) t
    rw [iteratedDeriv_comp_add_const]
    exact hS.2.2.2.2.1 u t (x + y)
  have he := NlsFlow.smooth_classical_unique L hL
    (fun s => S s (CP7FP08Probe.periodTranslate L y u))
    (fun s => CP7FP08Probe.periodTranslate L y (S s u))
    ⟨(hS.2.2.2.1 _).1, (hS.2.2.2.1 _).2.1, (hS.2.2.2.1 _).2.2.1⟩
    hB (hS.2.2.2.2.1 _) htB (by dsimp only [S]; rw [hS.1, hS.1])
  exact congrFun he t

/-- Spatial shift intertwines the SAME Borel trajectories, pointwise. -/
theorem periodic_trajectory_spaceShift
    (hFlow : PeriodicLawsConditional.FlowStatement) (L : ℝ) (hL : 0 < L)
    (y : ℝ) (u : SmoothPeriodic L) :
    pathShift 0 y 0
      ((PeriodicLawsConditional.approved_flow_smooth_borel_trajectory hFlow L hL).2.choose u) =
    (PeriodicLawsConditional.approved_flow_smooth_borel_trajectory hFlow L hL).2.choose
      (CP7FP08Probe.periodTranslate L y u) := by
  apply SmoothNlsPath.ext
  funext z
  have hT := (PeriodicLawsConditional.approved_flow_smooth_borel_trajectory
    hFlow L hL).2.choose_spec.2.1
  change Complex.exp ((0 : ℂ) * Complex.I) *
    ((PeriodicLawsConditional.approved_flow_smooth_borel_trajectory
      hFlow L hL).2.choose u).toFun (z.1 + 0, z.2 + y) = _
  simp only [zero_mul, Complex.exp_zero, one_mul, add_zero]
  rw [hT, hT, periodic_flow_periodTranslate]
  rfl

section ExactSpatialStationarity
variable (hFP08 :
    ∀ (p b : ℝ), 2 < p → 0 < b → ∀ β : ℕ → ℝ, IsAdmissible p b β →
    ∀ (L : ℝ) (hL : 0 < L) (μ : Measure (SmoothPeriodic L)), IsProbabilityMeasure μ →
      IsFourierCanonicalLimit β L hL μ →
    ∀ S : ℝ → SmoothPeriodic L → SmoothPeriodic L,
      (∀ u, S 0 u = u) →
      (∀ u : SmoothPeriodic L,
        Continuous (fun q : ℝ × ℝ => (S q.1 u).val.toFun q.2) ∧
        Continuous (fun q : ℝ × ℝ => deriv (S q.1 u).val.toFun q.2) ∧
        Continuous (fun q : ℝ × ℝ => iteratedDeriv 2 (S q.1 u).val.toFun q.2)) →
      (∀ (u : SmoothPeriodic L) (t x : ℝ),
        HasDerivAt (fun s => (S s u).val.toFun x)
          (-Complex.I * (-iteratedDeriv 2 (S t u).val.toFun x +
            2 * ((‖(S t u).val.toFun x‖ ^ 2 : ℝ) : ℂ) * (S t u).val.toFun x)) t) →
      (∀ m : ℕ, 1 ≤ m → @Measurable (SmoothPeriodic L) (PeriodicSobolev L m) _
        (borel (PeriodicSobolev L m)) (physicalSobolevEmbedding L hL m)) ∧
      (∀ t : ℝ, Measurable (S t) ∧ μ.map (S t) = μ) ∧
      (∀ y : ℝ, Measurable (CP7FP08Probe.periodTranslate L y) ∧
        μ.map (CP7FP08Probe.periodTranslate L y) = μ) ∧
      (∀ α : ℝ, Measurable (phaseRotate L α) ∧ μ.map (phaseRotate L α) = μ))


include hFP08

/-- Every fixed real spatial shift preserves the actual canonical path law. -/
theorem periodic_pathLaw_space_stationary_of_FP08
    (hFlow : PeriodicLawsConditional.FlowStatement)
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (hβ : IsAdmissible p b β)
    (L : ℝ) (hL : 0 < L) (ν : ProbabilityMeasure (SmoothPeriodic L))
    (hν : IsFourierCanonicalLimit β L hL (ν : Measure (SmoothPeriodic L))) (y : ℝ) :
    let T := (PeriodicLawsConditional.approved_flow_smooth_borel_trajectory hFlow L hL).2.choose
    ((ν : Measure (SmoothPeriodic L)).map T).map (pathShift 0 y 0) =
      (ν : Measure (SmoothPeriodic L)).map T := by
  dsimp only
  have hm := periodic_trajectory_measurable hFlow L hL
  have hs : Measurable (pathShift 0 y 0) := (pathShiftHomeomorph 0 y 0).continuous.measurable
  have hInv := periodic_initial_spatial_invariant_of_FP08 hFP08 hFlow p b hp hb β hβ L hL ν hν y
  rw [Measure.map_map hs hm]
  have he : pathShift 0 y 0 ∘
      (PeriodicLawsConditional.approved_flow_smooth_borel_trajectory hFlow L hL).2.choose =
    (PeriodicLawsConditional.approved_flow_smooth_borel_trajectory hFlow L hL).2.choose ∘
      CP7FP08Probe.periodTranslate L y := funext (periodic_trajectory_spaceShift hFlow L hL y)
  rw [he, ← Measure.map_map hm hInv.1, hInv.2]

/-- Combined real time and space stationarity, with no rational restriction. -/
theorem periodic_pathLaw_shift_stationary_of_FP08
    (hFlow : PeriodicLawsConditional.FlowStatement)
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (hβ : IsAdmissible p b β)
    (L : ℝ) (hL : 0 < L) (ν : ProbabilityMeasure (SmoothPeriodic L))
    (hν : IsFourierCanonicalLimit β L hL (ν : Measure (SmoothPeriodic L))) (s y : ℝ) :
    let T := (PeriodicLawsConditional.approved_flow_smooth_borel_trajectory hFlow L hL).2.choose
    ((ν : Measure (SmoothPeriodic L)).map T).map (pathShift s y 0) =
      (ν : Measure (SmoothPeriodic L)).map T := by
  dsimp only
  have he : pathShift s y 0 = pathShift s 0 0 ∘ pathShift 0 y 0 := by
    funext u
    simp only [Function.comp_apply, pathShift_comp, add_zero, zero_add]
  have ht : Measurable (pathShift s 0 0) := (pathShiftHomeomorph s 0 0).continuous.measurable
  have hx : Measurable (pathShift 0 y 0) := (pathShiftHomeomorph 0 y 0).continuous.measurable
  rw [he, ← Measure.map_map ht hx,
    periodic_pathLaw_space_stationary_of_FP08 hFP08 hFlow p b hp hb β hβ L hL ν hν y,
    periodic_pathLaw_time_stationary_of_FP08 hFP08 hFlow p b hp hb β hβ L hL ν hν s]

end ExactSpatialStationarity
end NlsGge.InfiniteVolume.Nls
