import NlsGge.InfiniteVolume.Nls.Flow
import NlsGge.InfiniteVolume.Nls.PeriodicLawsFlowConditional
import NlsGge.Signed.IdentificationDefinitions
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Supporting marginal reductions for NS-05. These do not establish path
law tightness, limiting class support, or full-sequence path convergence.
The canonical initial input remains the COMPLETE exact approved ST-02 Prop.
No law/trajectory definition is installed or selected from an unproved result. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology NlsGge.InfiniteVolume
open NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7FP01Probe
namespace NlsGge.InfiniteVolume.Nls

/-- Borelness of the already constructed SAME periodic-flow trajectory. -/
theorem periodic_trajectory_measurable
    (hFlow : PeriodicLawsConditional.FlowStatement) (L : ℝ) (hL : 0 < L) :
    Measurable
      (PeriodicLawsConditional.approved_flow_smooth_borel_trajectory hFlow L hL).2.choose :=
  (PeriodicLawsConditional.approved_flow_smooth_borel_trajectory hFlow L hL).2.choose_spec.1

/-- Time-zero restriction is the literal periodic-field inclusion. -/
theorem periodic_trajectory_evaluate_zero
    (hFlow : PeriodicLawsConditional.FlowStatement) (L : ℝ) (hL : 0 < L)
    (u : SmoothPeriodic L) :
    evaluate 0
      ((PeriodicLawsConditional.approved_flow_smooth_borel_trajectory hFlow L hL).2.choose u)
      = u.val :=
  (PeriodicLawsConditional.approved_flow_smooth_borel_trajectory hFlow L hL).2.choose_spec.2.2 u

/-- The image is a probability for EVERY periodic initial probability. -/
theorem periodic_trajectory_map_probability
    (hFlow : PeriodicLawsConditional.FlowStatement) (L : ℝ) (hL : 0 < L)
    (ν : ProbabilityMeasure (SmoothPeriodic L)) :
    IsProbabilityMeasure ((ν : Measure (SmoothPeriodic L)).map
      (PeriodicLawsConditional.approved_flow_smooth_borel_trajectory hFlow L hL).2.choose) :=
  (Measure.isProbabilityMeasure_map_iff
    (periodic_trajectory_measurable hFlow L hL).aemeasurable).mpr inferInstance

/-- Its initial marginal is the ambient image of the SAME initial law. -/
theorem periodic_trajectory_map_initial
    (hFlow : PeriodicLawsConditional.FlowStatement) (L : ℝ) (hL : 0 < L)
    (ν : Measure (SmoothPeriodic L)) :
    (ν.map (PeriodicLawsConditional.approved_flow_smooth_borel_trajectory hFlow L hL).2.choose).map
      (evaluate 0) = ν.map (fun u : SmoothPeriodic L => u.val) := by
  have he : Measurable (evaluate 0 : SmoothNlsPath → SmoothLocal) :=
    (continuous_evaluate.comp (continuous_const.prodMk continuous_id)).measurable
  rw [Measure.map_map he (periodic_trajectory_measurable hFlow L hL)]
  congr 1
  funext u
  exact periodic_trajectory_evaluate_zero hFlow L hL u

/-- Bounded continuous initial tests are integrable, and their path-law
integrals are exactly the original periodic integrals. -/
theorem periodic_initial_test_integral
    (hFlow : PeriodicLawsConditional.FlowStatement) (L : ℝ) (hL : 0 < L)
    (ν : ProbabilityMeasure (SmoothPeriodic L)) (f : BoundedContinuousFunction SmoothLocal ℝ) :
    Integrable (fun u : SmoothNlsPath => f (evaluate 0 u))
      ((ν : Measure (SmoothPeriodic L)).map
        (PeriodicLawsConditional.approved_flow_smooth_borel_trajectory hFlow L hL).2.choose) ∧
    (∫ u : SmoothNlsPath, f (evaluate 0 u)
      ∂((ν : Measure (SmoothPeriodic L)).map
        (PeriodicLawsConditional.approved_flow_smooth_borel_trajectory hFlow L hL).2.choose)) =
      ∫ u : SmoothPeriodic L, f u.val ∂(ν : Measure (SmoothPeriodic L)) := by
  let T := (PeriodicLawsConditional.approved_flow_smooth_borel_trajectory hFlow L hL).2.choose
  have : IsProbabilityMeasure ((ν : Measure (SmoothPeriodic L)).map T) :=
    periodic_trajectory_map_probability hFlow L hL ν
  let g : BoundedContinuousFunction SmoothNlsPath ℝ :=
    f.compContinuous ⟨evaluate 0, continuous_evaluate.comp (continuous_const.prodMk continuous_id)⟩
  have hInt : Integrable (fun u : SmoothNlsPath => f (evaluate 0 u))
      ((ν : Measure (SmoothPeriodic L)).map T) :=
    g.integrable ((ν : Measure (SmoothPeriodic L)).map T)
  refine ⟨hInt, ?_⟩
  rw [integral_map (periodic_trajectory_measurable hFlow L hL).aemeasurable
    hInt.aestronglyMeasurable]
  simp_rw [periodic_trajectory_evaluate_zero]

/-- The target image is a Borel probability; full canonical-domain support
is a separate open canonical-law obligation. -/
theorem trajectory_map_probability
    (p a b : ℝ) (hp : 2 < p) (hb : 0 < b) (ha₀ : p / 2 < a) (ha₁ : a < p - 1)
    (μ : ProbabilityMeasure SmoothLocal) :
    IsProbabilityMeasure ((μ : Measure SmoothLocal).map (trajectory p a b)) :=
  (Measure.isProbabilityMeasure_map_iff
    (measurable_trajectory p a b hp hb ha₀ ha₁).aemeasurable).mpr inferInstance

/-- Restrict the COMPLETE named-witness ST-02 output to any positive-real
period sequence. This is a marginal result, not path convergence. -/
theorem canonical_initial_test_tendsto_of_ST02
    (β : ℕ → ℝ) (μ : ProbabilityMeasure SmoothLocal)
    (hST02 :
      (∀ L : {L : ℝ // 0 < L},
        ∃! ν : ProbabilityMeasure (SmoothPeriodic L.val),
          IsFourierCanonicalLimit β L.val L.property (ν : Measure (SmoothPeriodic L.val))) ∧
      (∀ ν : (L : {L : ℝ // 0 < L}) → ProbabilityMeasure (SmoothPeriodic L.val),
        (∀ L : {L : ℝ // 0 < L},
          IsFourierCanonicalLimit β L.val L.property (ν L : Measure (SmoothPeriodic L.val))) →
        ∀ f : BoundedContinuousFunction SmoothLocal ℝ,
          Tendsto (fun L : {L : ℝ // 0 < L} =>
            ∫ u : SmoothPeriodic L.val, f u.val ∂(ν L : Measure (SmoothPeriodic L.val)))
            atTop (𝓝 (∫ u : SmoothLocal, f u ∂(μ : Measure SmoothLocal)))) ∧
      (∀ μ' : ProbabilityMeasure SmoothLocal,
        (∀ ν : (L : {L : ℝ // 0 < L}) → ProbabilityMeasure (SmoothPeriodic L.val),
          (∀ L : {L : ℝ // 0 < L},
            IsFourierCanonicalLimit β L.val L.property (ν L : Measure (SmoothPeriodic L.val))) →
          ∀ f : BoundedContinuousFunction SmoothLocal ℝ,
            Tendsto (fun L : {L : ℝ // 0 < L} =>
              ∫ u : SmoothPeriodic L.val, f u.val ∂(ν L : Measure (SmoothPeriodic L.val)))
              atTop (𝓝 (∫ u : SmoothLocal, f u ∂(μ' : Measure SmoothLocal)))) → μ' = μ))
    (ν : (L : {L : ℝ // 0 < L}) → ProbabilityMeasure (SmoothPeriodic L.val))
    (hν : ∀ L : {L : ℝ // 0 < L},
      IsFourierCanonicalLimit β L.val L.property (ν L : Measure (SmoothPeriodic L.val)))
    (Lseq : ℕ → {L : ℝ // 0 < L}) (hLseq : Tendsto Lseq atTop atTop)
    (f : BoundedContinuousFunction SmoothLocal ℝ) :
    Tendsto (fun n => ∫ u : SmoothPeriodic (Lseq n).val, f u.val
      ∂(ν (Lseq n) : Measure (SmoothPeriodic (Lseq n).val))) atTop
      (𝓝 (∫ u : SmoothLocal, f u ∂(μ : Measure SmoothLocal))) :=
  (hST02.2.1 ν hν f).comp hLseq

/-- The initial tests of the actual smooth/Borel periodic path laws have
ST-02's canonical limit. No continuity of Ψ is used. -/
theorem periodic_initial_test_tendsto_of_ST02
    (hFlow : PeriodicLawsConditional.FlowStatement)
    (β : ℕ → ℝ) (μ : ProbabilityMeasure SmoothLocal)
    (hST02 :
      (∀ L : {L : ℝ // 0 < L},
        ∃! ν : ProbabilityMeasure (SmoothPeriodic L.val),
          IsFourierCanonicalLimit β L.val L.property (ν : Measure (SmoothPeriodic L.val))) ∧
      (∀ ν : (L : {L : ℝ // 0 < L}) → ProbabilityMeasure (SmoothPeriodic L.val),
        (∀ L : {L : ℝ // 0 < L},
          IsFourierCanonicalLimit β L.val L.property (ν L : Measure (SmoothPeriodic L.val))) →
        ∀ f : BoundedContinuousFunction SmoothLocal ℝ,
          Tendsto (fun L : {L : ℝ // 0 < L} =>
            ∫ u : SmoothPeriodic L.val, f u.val ∂(ν L : Measure (SmoothPeriodic L.val)))
            atTop (𝓝 (∫ u : SmoothLocal, f u ∂(μ : Measure SmoothLocal)))) ∧
      (∀ μ' : ProbabilityMeasure SmoothLocal,
        (∀ ν : (L : {L : ℝ // 0 < L}) → ProbabilityMeasure (SmoothPeriodic L.val),
          (∀ L : {L : ℝ // 0 < L},
            IsFourierCanonicalLimit β L.val L.property (ν L : Measure (SmoothPeriodic L.val))) →
          ∀ f : BoundedContinuousFunction SmoothLocal ℝ,
            Tendsto (fun L : {L : ℝ // 0 < L} =>
              ∫ u : SmoothPeriodic L.val, f u.val ∂(ν L : Measure (SmoothPeriodic L.val)))
              atTop (𝓝 (∫ u : SmoothLocal, f u ∂(μ' : Measure SmoothLocal)))) → μ' = μ))
    (ν : (L : {L : ℝ // 0 < L}) → ProbabilityMeasure (SmoothPeriodic L.val))
    (hν : ∀ L : {L : ℝ // 0 < L},
      IsFourierCanonicalLimit β L.val L.property (ν L : Measure (SmoothPeriodic L.val)))
    (Lseq : ℕ → {L : ℝ // 0 < L}) (hLseq : Tendsto Lseq atTop atTop)
    (f : BoundedContinuousFunction SmoothLocal ℝ) :
    Tendsto (fun n => ∫ u : SmoothNlsPath, f (evaluate 0 u)
      ∂((ν (Lseq n) : Measure (SmoothPeriodic (Lseq n).val)).map
        (PeriodicLawsConditional.approved_flow_smooth_borel_trajectory
          hFlow (Lseq n).val (Lseq n).property).2.choose)) atTop
      (𝓝 (∫ u : SmoothLocal, f u ∂(μ : Measure SmoothLocal))) := by
  simp_rw [(periodic_initial_test_integral hFlow _ _ _ f).2]
  exact canonical_initial_test_tendsto_of_ST02 β μ hST02 ν hν Lseq hLseq f

/-- Any weak path cluster of these SAME periodic laws has the canonical
initial marginal. This does not prove tightness or path-class support. -/
theorem periodic_cluster_initial_of_ST02
    (hFlow : PeriodicLawsConditional.FlowStatement)
    (β : ℕ → ℝ) (μ : ProbabilityMeasure SmoothLocal)
    (hST02 :
      (∀ L : {L : ℝ // 0 < L},
        ∃! ν : ProbabilityMeasure (SmoothPeriodic L.val),
          IsFourierCanonicalLimit β L.val L.property (ν : Measure (SmoothPeriodic L.val))) ∧
      (∀ ν : (L : {L : ℝ // 0 < L}) → ProbabilityMeasure (SmoothPeriodic L.val),
        (∀ L : {L : ℝ // 0 < L},
          IsFourierCanonicalLimit β L.val L.property (ν L : Measure (SmoothPeriodic L.val))) →
        ∀ f : BoundedContinuousFunction SmoothLocal ℝ,
          Tendsto (fun L : {L : ℝ // 0 < L} =>
            ∫ u : SmoothPeriodic L.val, f u.val ∂(ν L : Measure (SmoothPeriodic L.val)))
            atTop (𝓝 (∫ u : SmoothLocal, f u ∂(μ : Measure SmoothLocal)))) ∧
      (∀ μ' : ProbabilityMeasure SmoothLocal,
        (∀ ν : (L : {L : ℝ // 0 < L}) → ProbabilityMeasure (SmoothPeriodic L.val),
          (∀ L : {L : ℝ // 0 < L},
            IsFourierCanonicalLimit β L.val L.property (ν L : Measure (SmoothPeriodic L.val))) →
          ∀ f : BoundedContinuousFunction SmoothLocal ℝ,
            Tendsto (fun L : {L : ℝ // 0 < L} =>
              ∫ u : SmoothPeriodic L.val, f u.val ∂(ν L : Measure (SmoothPeriodic L.val)))
              atTop (𝓝 (∫ u : SmoothLocal, f u ∂(μ' : Measure SmoothLocal)))) → μ' = μ))
    (ν : (L : {L : ℝ // 0 < L}) → ProbabilityMeasure (SmoothPeriodic L.val))
    (hν : ∀ L : {L : ℝ // 0 < L},
      IsFourierCanonicalLimit β L.val L.property (ν L : Measure (SmoothPeriodic L.val)))
    (Lseq : ℕ → {L : ℝ // 0 < L}) (hLseq : Tendsto Lseq atTop atTop)
    (P : ProbabilityMeasure SmoothNlsPath)
    (hweak : ∀ F : BoundedContinuousFunction SmoothNlsPath ℝ,
      Tendsto (fun n => ∫ u : SmoothNlsPath, F u
        ∂((ν (Lseq n) : Measure (SmoothPeriodic (Lseq n).val)).map
          (PeriodicLawsConditional.approved_flow_smooth_borel_trajectory
            hFlow (Lseq n).val (Lseq n).property).2.choose)) atTop
        (𝓝 (∫ u : SmoothNlsPath, F u ∂(P : Measure SmoothNlsPath)))) :
    (P : Measure SmoothNlsPath).map (evaluate 0) = (μ : Measure SmoothLocal) := by
  let : PolishSpace SmoothLocal := SmoothField.polishSpace_smoothLocal
  have he : Measurable (evaluate 0 : SmoothNlsPath → SmoothLocal) :=
    (continuous_evaluate.comp (continuous_const.prodMk continuous_id)).measurable
  have : IsProbabilityMeasure ((P : Measure SmoothNlsPath).map (evaluate 0)) :=
    (Measure.isProbabilityMeasure_map_iff he.aemeasurable).mpr inferInstance
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have hInt := f.integrable ((P : Measure SmoothNlsPath).map (evaluate 0))
  rw [integral_map he.aemeasurable hInt.aestronglyMeasurable]
  let g : BoundedContinuousFunction SmoothNlsPath ℝ :=
    f.compContinuous ⟨evaluate 0, continuous_evaluate.comp (continuous_const.prodMk continuous_id)⟩
  exact tendsto_nhds_unique (hweak g)
    (periodic_initial_test_tendsto_of_ST02 hFlow β μ hST02 ν hν Lseq hLseq f)

end NlsGge.InfiniteVolume.Nls
