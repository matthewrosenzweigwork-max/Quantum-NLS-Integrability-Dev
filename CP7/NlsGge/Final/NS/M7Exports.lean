import NlsGge.InfiniteVolume.Nls.TrajectoryConvergence
import NlsGge.InfiniteVolume.Nls.PeriodicTightnessAssembly
import NlsGge.InfiniteVolume.Nls.PeriodicRectangleAssembly
import NlsGge.Final.CanonicalStaticLaw
import NlsGge.Signed.Retained.PeriodicNlsFlow
import NlsGge.Final.FP08Root
import NlsGge.Final.Moments.MO14
import NlsGge.Signed.FP06Chain

/-!
state/cp7-final-owner-exact-review-20261125.md sec3): the six theorems `*_literal_approved` and
`*_at_canonicalStaticLaw` for NS-05, NS-09, NS-14, placed beside the conditional base theorems
`periodicPathLaw_tendsto`, `periodic_mixed_moments_tightness_and_cluster`, `cluster_rectangle_energy_bound`.
The block from the `S25 BEGIN` marker to the `S25 END` marker is a verbatim copy of lines 22800-23068 of

of that probe is needed or copied (every other name is imported from the modules above). -/

-- ##### S25 BEGIN NS-05/09/14 hypothesis-free corollaries (appended to P4NS02Proof b7d83084) #####
section
set_option autoImplicit false
noncomputable section
open scoped ENNReal NNReal Topology CompactlySupported
open MeasureTheory Filter Topology NlsGge.InfiniteVolume
open NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7FP01Probe
namespace NlsGge.InfiniteVolume.Nls

/-- NS-05: the APPROVED statement text, character for character (binders `hPeriodicFlow`, `μ`, `hST02` retained),
proved by applying the augmented root to `canonical_nls_invariant`, `period_independent_derivative_moments`, `FP06ChainD1.mo01_holds`. -/
theorem periodicPathLaw_tendsto_literal_approved
    (p a b : ℝ) (β : ℕ → ℝ)
    (hp : 2 < p) (hb : 0 < b) (ha₀ : p / 2 < a) (ha₁ : a < p - 1)
    (hβ : NlsGge.Signed.IsAdmissible p b β)
    (hPeriodicFlow : PeriodicLawsConditional.FlowStatement)
    (μ : ProbabilityMeasure SmoothLocal)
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
              atTop (𝓝 (∫ u : SmoothLocal, f u ∂(μ' : Measure SmoothLocal)))) → μ' = μ)) :
    let T := fun L : {L : ℝ // 0 < L} =>
      (PeriodicLawsConditional.approved_flow_smooth_borel_trajectory
        hPeriodicFlow L.val L.property).2.choose
    ∀ ν : (L : {L : ℝ // 0 < L}) → ProbabilityMeasure (SmoothPeriodic L.val),
      (∀ L : {L : ℝ // 0 < L},
        IsFourierCanonicalLimit β L.val L.property (ν L : Measure (SmoothPeriodic L.val))) →
      ∀ Lseq : ℕ → {L : ℝ // 0 < L}, Tendsto Lseq atTop atTop →
        ∀ F : BoundedContinuousFunction SmoothNlsPath ℝ,
          Tendsto (fun n => ∫ u : SmoothNlsPath, F u
            ∂((ν (Lseq n) : Measure (SmoothPeriodic (Lseq n).val)).map (T (Lseq n))))
            atTop (𝓝 (∫ u : SmoothNlsPath, F u
              ∂((μ : Measure SmoothLocal).map (trajectory p a b)))) := by
  have hFP08 := NlsGge.Signed.Periodic.canonical_nls_invariant
  have hMO14 := NlsGge.InfiniteVolume.Moments.period_independent_derivative_moments
  have hMO01 := NlsGge.Signed.Periodic.FP06ChainD1.mo01_holds
  exact periodicPathLaw_tendsto p a b β hp hb ha₀ ha₁ hβ hFP08 hMO14 hMO01 hPeriodicFlow μ hST02

/-- NS-05 with every named Prop hypothesis discharged by a proved producer: the approved statement with
`hPeriodicFlow := actual_nls_flow_interface` and `μ := canonicalStaticLaw p b hp hb β hβ` (its `hST02` is
`canonical_smooth_weak_convergence`/`canonicalStaticLaw_spec`); the augmented-root inputs `hFP08`, `hMO14`, `hMO01` are
supplied by `canonical_nls_invariant`, `period_independent_derivative_moments`, `FP06ChainD1.mo01_holds`.
Nothing else is changed. -/
theorem periodicPathLaw_tendsto_at_canonicalStaticLaw
    (p a b : ℝ) (β : ℕ → ℝ)
    (hp : 2 < p) (hb : 0 < b) (ha₀ : p / 2 < a) (ha₁ : a < p - 1)
    (hβ : NlsGge.Signed.IsAdmissible p b β) :
    let μ : ProbabilityMeasure SmoothLocal :=
      NlsGge.Thermodynamic.canonicalStaticLaw p b hp hb β hβ
    let T := fun L : {L : ℝ // 0 < L} =>
      (PeriodicLawsConditional.approved_flow_smooth_borel_trajectory
        (NlsGge.Signed.Periodic.actual_nls_flow_interface : PeriodicLawsConditional.FlowStatement) L.val L.property).2.choose
    ∀ ν : (L : {L : ℝ // 0 < L}) → ProbabilityMeasure (SmoothPeriodic L.val),
      (∀ L : {L : ℝ // 0 < L},
        IsFourierCanonicalLimit β L.val L.property (ν L : Measure (SmoothPeriodic L.val))) →
      ∀ Lseq : ℕ → {L : ℝ // 0 < L}, Tendsto Lseq atTop atTop →
        ∀ F : BoundedContinuousFunction SmoothNlsPath ℝ,
          Tendsto (fun n => ∫ u : SmoothNlsPath, F u
            ∂((ν (Lseq n) : Measure (SmoothPeriodic (Lseq n).val)).map (T (Lseq n))))
            atTop (𝓝 (∫ u : SmoothNlsPath, F u
              ∂((μ : Measure SmoothLocal).map (trajectory p a b)))) := by
  have hFP08 := NlsGge.Signed.Periodic.canonical_nls_invariant
  have hMO14 := NlsGge.InfiniteVolume.Moments.period_independent_derivative_moments
  have hMO01 := NlsGge.Signed.Periodic.FP06ChainD1.mo01_holds
  have hST02 := And.intro (NlsGge.Thermodynamic.canonical_smooth_weak_convergence p b hp hb β hβ).1
    (NlsGge.Thermodynamic.canonicalStaticLaw_spec p b hp hb β hβ)
  exact periodicPathLaw_tendsto p a b β hp hb ha₀ ha₁ hβ
    hFP08 hMO14 hMO01 NlsGge.Signed.Periodic.actual_nls_flow_interface
    (NlsGge.Thermodynamic.canonicalStaticLaw p b hp hb β hβ) hST02

/-- NS-09: the APPROVED statement text, character for character (binders `hPeriodicFlow`, `μ`, `hST02` retained),
proved by applying the augmented root to `canonical_nls_invariant`, `period_independent_derivative_moments`. -/
theorem periodic_mixed_moments_tightness_and_cluster_literal_approved
    (p a b : ℝ) (β : ℕ → ℝ)
    (hp : 2 < p) (hb : 0 < b) (ha : p / 2 < a) (hap : a < p - 1)
    (hβ : NlsGge.Signed.IsAdmissible p b β)
    (hPeriodicFlow : PeriodicLawsConditional.FlowStatement)
    (μ : ProbabilityMeasure SmoothLocal)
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
              atTop (𝓝 (∫ u : SmoothLocal, f u ∂(μ' : Measure SmoothLocal)))) → μ' = μ)) :
    let T := fun L : {L : ℝ // 0 < L} =>
      (PeriodicLawsConditional.approved_flow_smooth_borel_trajectory
        hPeriodicFlow L.val L.property).2.choose
    ∀ ν : (L : {L : ℝ // 0 < L}) → ProbabilityMeasure (SmoothPeriodic L.val),
      (∀ L : {L : ℝ // 0 < L},
        IsFourierCanonicalLimit β L.val L.property (ν L : Measure (SmoothPeriodic L.val))) →
      let Pν : {L : ℝ // 0 < L} → ProbabilityMeasure SmoothNlsPath := fun L => (ν L).map (T L)
      (∀ r m q : ℕ, 1 ≤ q → ∃ C : ℝ, 0 < C ∧
        ∀ L : {r : ℝ // 0 < r}, 1 ≤ L.val → ∀ t x : ℝ,
          (∫⁻ u, ENNReal.ofReal (‖iteratedDeriv r
            (fun s => iteratedDeriv m (fun y => u.toFun (s, y)) x) t‖ ^ (2 * q))
            ∂(Pν L : Measure SmoothNlsPath)) ≤ ENNReal.ofReal C) ∧
      IsTightMeasureSet {μ : Measure SmoothNlsPath |
        ∃ L : {r : ℝ // 0 < r}, 1 ≤ L.val ∧ μ = (Pν L : Measure SmoothNlsPath)} ∧
      ∀ (L : ℕ → {r : ℝ // 0 < r}) (P : ProbabilityMeasure SmoothNlsPath),
        Tendsto L atTop atTop →
        Tendsto (fun n => Pν (L n)) atTop (𝓝 P) →
        (P : Measure SmoothNlsPath) {u | IsSolution u} = 1 ∧
        (∀ s y : ℝ, Measure.map (pathShift s y 0) (P : Measure SmoothNlsPath) = P) ∧
        Measure.map (evaluate 0) (P : Measure SmoothNlsPath) =
          (μ : Measure SmoothLocal) := by
  have hFP08 := NlsGge.Signed.Periodic.canonical_nls_invariant
  have hMO14 := NlsGge.InfiniteVolume.Moments.period_independent_derivative_moments
  exact periodic_mixed_moments_tightness_and_cluster p a b β hp hb ha hap hβ hFP08 hMO14 hPeriodicFlow μ hST02

/-- NS-09 with every named Prop hypothesis discharged by a proved producer: the approved statement with
`hPeriodicFlow := actual_nls_flow_interface` and `μ := canonicalStaticLaw p b hp hb β hβ` (its `hST02` is
`canonical_smooth_weak_convergence`/`canonicalStaticLaw_spec`); the augmented-root inputs `hFP08`, `hMO14` are
supplied by `canonical_nls_invariant`, `period_independent_derivative_moments`.
Nothing else is changed. -/
theorem periodic_mixed_moments_tightness_and_cluster_at_canonicalStaticLaw
    (p a b : ℝ) (β : ℕ → ℝ)
    (hp : 2 < p) (hb : 0 < b) (ha : p / 2 < a) (hap : a < p - 1)
    (hβ : NlsGge.Signed.IsAdmissible p b β) :
    let μ : ProbabilityMeasure SmoothLocal :=
      NlsGge.Thermodynamic.canonicalStaticLaw p b hp hb β hβ
    let T := fun L : {L : ℝ // 0 < L} =>
      (PeriodicLawsConditional.approved_flow_smooth_borel_trajectory
        (NlsGge.Signed.Periodic.actual_nls_flow_interface : PeriodicLawsConditional.FlowStatement) L.val L.property).2.choose
    ∀ ν : (L : {L : ℝ // 0 < L}) → ProbabilityMeasure (SmoothPeriodic L.val),
      (∀ L : {L : ℝ // 0 < L},
        IsFourierCanonicalLimit β L.val L.property (ν L : Measure (SmoothPeriodic L.val))) →
      let Pν : {L : ℝ // 0 < L} → ProbabilityMeasure SmoothNlsPath := fun L => (ν L).map (T L)
      (∀ r m q : ℕ, 1 ≤ q → ∃ C : ℝ, 0 < C ∧
        ∀ L : {r : ℝ // 0 < r}, 1 ≤ L.val → ∀ t x : ℝ,
          (∫⁻ u, ENNReal.ofReal (‖iteratedDeriv r
            (fun s => iteratedDeriv m (fun y => u.toFun (s, y)) x) t‖ ^ (2 * q))
            ∂(Pν L : Measure SmoothNlsPath)) ≤ ENNReal.ofReal C) ∧
      IsTightMeasureSet {μ : Measure SmoothNlsPath |
        ∃ L : {r : ℝ // 0 < r}, 1 ≤ L.val ∧ μ = (Pν L : Measure SmoothNlsPath)} ∧
      ∀ (L : ℕ → {r : ℝ // 0 < r}) (P : ProbabilityMeasure SmoothNlsPath),
        Tendsto L atTop atTop →
        Tendsto (fun n => Pν (L n)) atTop (𝓝 P) →
        (P : Measure SmoothNlsPath) {u | IsSolution u} = 1 ∧
        (∀ s y : ℝ, Measure.map (pathShift s y 0) (P : Measure SmoothNlsPath) = P) ∧
        Measure.map (evaluate 0) (P : Measure SmoothNlsPath) =
          (μ : Measure SmoothLocal) := by
  have hFP08 := NlsGge.Signed.Periodic.canonical_nls_invariant
  have hMO14 := NlsGge.InfiniteVolume.Moments.period_independent_derivative_moments
  have hST02 := And.intro (NlsGge.Thermodynamic.canonical_smooth_weak_convergence p b hp hb β hβ).1
    (NlsGge.Thermodynamic.canonicalStaticLaw_spec p b hp hb β hβ)
  exact periodic_mixed_moments_tightness_and_cluster p a b β hp hb ha hap hβ
    hFP08 hMO14 NlsGge.Signed.Periodic.actual_nls_flow_interface
    (NlsGge.Thermodynamic.canonicalStaticLaw p b hp hb β hβ) hST02

/-- NS-14: the APPROVED statement text, character for character (binders `hPeriodicFlow`, `μ`, `hST02` retained),
proved by applying the augmented root to `canonical_nls_invariant`, `FP06ChainD1.mo01_holds`. -/
theorem cluster_rectangle_energy_bound_literal_approved
    (p a b : ℝ) (β : ℕ → ℝ)
    (hp : 2 < p) (hb : 0 < b) (ha : p / 2 < a) (hap : a < p - 1)
    (hβ : NlsGge.Signed.IsAdmissible p b β)
    (hPeriodicFlow : PeriodicLawsConditional.FlowStatement)
    (μ : ProbabilityMeasure SmoothLocal)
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
              atTop (𝓝 (∫ u : SmoothLocal, f u ∂(μ' : Measure SmoothLocal)))) → μ' = μ)) :
    let T := fun L : {L : ℝ // 0 < L} =>
      (PeriodicLawsConditional.approved_flow_smooth_borel_trajectory
        hPeriodicFlow L.val L.property).2.choose
    ∀ ν : (L : {L : ℝ // 0 < L}) → ProbabilityMeasure (SmoothPeriodic L.val),
      (∀ L : {L : ℝ // 0 < L},
        IsFourierCanonicalLimit β L.val L.property (ν L : Measure (SmoothPeriodic L.val))) →
      let Pν : {L : ℝ // 0 < L} → ProbabilityMeasure SmoothNlsPath := fun L => (ν L).map (T L)
      let S : ℝ≥0∞ := ∑' j : ℕ, ENNReal.ofReal (((j : ℝ) + 1) ^ (p / 2 - 1 - a));
      S < ⊤ ∧ ∃ C : ℝ, 0 < C ∧
        ∀ P : ProbabilityMeasure SmoothNlsPath,
          (∃ L : ℕ → {r : ℝ // 0 < r},
          Tendsto L atTop atTop ∧
          Tendsto (fun n => Pν (L n)) atTop (𝓝 P)) →
          ∀ τ₀ τ₁ x₀ x₁ : ℝ, τ₀ ≤ τ₁ → x₀ ≤ x₁ →
            let bound := ENNReal.ofReal C * ENNReal.ofReal (τ₁ - τ₀) *
              ENNReal.ofReal (x₁ - x₀) * S;
            (∫⁻ u, (∫⁻ t in Set.Icc τ₀ τ₁, ∫⁻ x in Set.Icc x₀ x₁,
              PositiveEnergy.energy p a b (evaluate t u) x) ∂(P : Measure SmoothNlsPath)) ≤ bound ∧
            bound < ⊤ := by
  have hFP08 := NlsGge.Signed.Periodic.canonical_nls_invariant
  have hMO01 := NlsGge.Signed.Periodic.FP06ChainD1.mo01_holds
  exact cluster_rectangle_energy_bound p a b β hp hb ha hap hβ hFP08 hMO01 hPeriodicFlow μ hST02

/-- NS-14 with every named Prop hypothesis discharged by a proved producer: the approved statement with
`hPeriodicFlow := actual_nls_flow_interface` and `μ := canonicalStaticLaw p b hp hb β hβ` (its `hST02` is
`canonical_smooth_weak_convergence`/`canonicalStaticLaw_spec`); the augmented-root inputs `hFP08`, `hMO01` are
supplied by `canonical_nls_invariant`, `FP06ChainD1.mo01_holds`.
Nothing else is changed. -/
theorem cluster_rectangle_energy_bound_at_canonicalStaticLaw
    (p a b : ℝ) (β : ℕ → ℝ)
    (hp : 2 < p) (hb : 0 < b) (ha : p / 2 < a) (hap : a < p - 1)
    (hβ : NlsGge.Signed.IsAdmissible p b β) :
    let μ : ProbabilityMeasure SmoothLocal :=
      NlsGge.Thermodynamic.canonicalStaticLaw p b hp hb β hβ
    let T := fun L : {L : ℝ // 0 < L} =>
      (PeriodicLawsConditional.approved_flow_smooth_borel_trajectory
        (NlsGge.Signed.Periodic.actual_nls_flow_interface : PeriodicLawsConditional.FlowStatement) L.val L.property).2.choose
    ∀ ν : (L : {L : ℝ // 0 < L}) → ProbabilityMeasure (SmoothPeriodic L.val),
      (∀ L : {L : ℝ // 0 < L},
        IsFourierCanonicalLimit β L.val L.property (ν L : Measure (SmoothPeriodic L.val))) →
      let Pν : {L : ℝ // 0 < L} → ProbabilityMeasure SmoothNlsPath := fun L => (ν L).map (T L)
      let S : ℝ≥0∞ := ∑' j : ℕ, ENNReal.ofReal (((j : ℝ) + 1) ^ (p / 2 - 1 - a));
      S < ⊤ ∧ ∃ C : ℝ, 0 < C ∧
        ∀ P : ProbabilityMeasure SmoothNlsPath,
          (∃ L : ℕ → {r : ℝ // 0 < r},
          Tendsto L atTop atTop ∧
          Tendsto (fun n => Pν (L n)) atTop (𝓝 P)) →
          ∀ τ₀ τ₁ x₀ x₁ : ℝ, τ₀ ≤ τ₁ → x₀ ≤ x₁ →
            let bound := ENNReal.ofReal C * ENNReal.ofReal (τ₁ - τ₀) *
              ENNReal.ofReal (x₁ - x₀) * S;
            (∫⁻ u, (∫⁻ t in Set.Icc τ₀ τ₁, ∫⁻ x in Set.Icc x₀ x₁,
              PositiveEnergy.energy p a b (evaluate t u) x) ∂(P : Measure SmoothNlsPath)) ≤ bound ∧
            bound < ⊤ := by
  have hFP08 := NlsGge.Signed.Periodic.canonical_nls_invariant
  have hMO01 := NlsGge.Signed.Periodic.FP06ChainD1.mo01_holds
  have hST02 := And.intro (NlsGge.Thermodynamic.canonical_smooth_weak_convergence p b hp hb β hβ).1
    (NlsGge.Thermodynamic.canonicalStaticLaw_spec p b hp hb β hβ)
  exact cluster_rectangle_energy_bound p a b β hp hb ha hap hβ
    hFP08 hMO01 NlsGge.Signed.Periodic.actual_nls_flow_interface
    (NlsGge.Thermodynamic.canonicalStaticLaw p b hp hb β hβ) hST02

end NlsGge.InfiniteVolume.Nls
end
end
-- ##### S25 END #####
