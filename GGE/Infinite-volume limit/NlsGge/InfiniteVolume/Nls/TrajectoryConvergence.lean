import NlsGge.InfiniteVolume.Nls.TrajectoryConvergenceSupport
import NlsGge.Probability.UniqueWeakLimit

/-! NS-05 conditional production assembly. The full approved input Props
are explicit. The SAME μ and trajectory identify every weak subsequence.
This does not assert concrete realization of any conditional input. -/
set_option autoImplicit false
noncomputable section
open scoped ENNReal NNReal Topology CompactlySupported ContDiff
open MeasureTheory Filter NlsGge.InfiniteVolume NlsGge.Signed
open NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7FP01Probe
open NlsGge.Hierarchy.Positive
namespace NlsGge.InfiniteVolume.Nls

theorem periodicPathLaw_tendsto
    (p a b : ℝ) (β : ℕ → ℝ)
    (hp : 2 < p) (hb : 0 < b) (ha₀ : p / 2 < a) (ha₁ : a < p - 1)
    (hβ : NlsGge.Signed.IsAdmissible p b β)
    (hFP08 :
    ∀ (p b : ℝ), 2 < p → 0 < b → ∀ β : ℕ → ℝ, IsAdmissible p b β →
    ∀ (L : ℝ) (hL : 0 < L) (μ : Measure (SmoothPeriodic L)), IsProbabilityMeasure μ →
      CP7FP08Probe.IsFourierCanonicalLimit β L hL μ →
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
      (∀ α : ℝ, Measurable (CP7FP08Probe.phaseRotate L α) ∧ μ.map (CP7FP08Probe.phaseRotate L α) = μ))
    (hMO14 : (∀ m q : ℕ, 1 ≤ q → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (L : ℝ) (u : ℝ → ℂ), 0 < L → ContDiff ℝ ∞ u → Function.Periodic u L →
        (∫ x in (0 : ℝ)..L, ‖iteratedDeriv m u x‖ ^ (2 * q)) ≤
          C * periodCharge (q * (m + 1) - 1) L u) ∧
    (∀ (p b : ℝ), 2 < p → 0 < b → ∀ β : ℕ → ℝ, IsAdmissible p b β →
      ∀ μ : (L : ℝ) → 0 < L → Measure (SmoothPeriodic L),
        (∀ (L : ℝ) (hL : 0 < L), IsProbabilityMeasure (μ L hL)) →
        (∀ (L : ℝ) (hL : 0 < L), CP7FP08Probe.IsFourierCanonicalLimit β L hL (μ L hL)) →
      ∀ m q : ℕ, 1 ≤ q → ∃ C : ℝ, 0 ≤ C ∧
        ∀ (L : ℝ) (hL : 0 < L), 1 ≤ L → ∀ x : ℝ,
          Integrable (fun u : SmoothPeriodic L => ‖iteratedDeriv m u.val.toFun x‖ ^ (2 * q)) (μ L hL) ∧
          (∫ u : SmoothPeriodic L, ‖iteratedDeriv m u.val.toFun x‖ ^ (2 * q) ∂μ L hL) ≤ C))
    (hMO01 :
      (∀ (p b : ℝ), 2 < p → 0 < b → ∀ β : ℕ → ℝ, IsAdmissible p b β →
        ∃ CW : ℝ, 0 ≤ CW ∧
          ∀ (j : ℕ) (L : ℝ) (hL : 1 ≤ L) (μ : Measure (SmoothPeriodic L)),
            CP7FP01Probe.IsFourierCanonicalLimit β L (lt_of_lt_of_le one_pos hL) μ →
            (∫⁻ u, ENNReal.ofReal (NlsGge.Hierarchy.Positive.periodCharge j L u.val.toFun) ∂μ) < ⊤ ∧
            factorialWeight p b j / L *
              (∫⁻ u, ENNReal.ofReal (NlsGge.Hierarchy.Positive.periodCharge j L u.val.toFun) ∂μ).toReal ≤
                CW * ((j : ℝ) + 1) ^ (p / 2 - 1)) ∧
      (∀ (p b : ℝ), 2 < p → 0 < b → ∀ (σ : ℕ → ℝ) (BS η : ℝ),
        IsConvexReferenceWith p b σ BS η →
        ∀ (m : ℕ) (K : Set (Fin (m + 1) → ℝ)), IsCompact K →
        ∃ C : ℝ, 0 ≤ C ∧
          ∀ a ∈ K, ∀ (j : ℕ) (L : ℝ) (hL : 1 ≤ L) (μ : Measure (SmoothPeriodic L)),
            CP7FP01Probe.IsFourierCanonicalLimit
              (fun j => σ j + if h : j < m + 1 then a ⟨j, h⟩ else 0)
              L (lt_of_lt_of_le one_pos hL) μ →
            (∫⁻ u, ENNReal.ofReal (NlsGge.Hierarchy.Positive.periodCharge j L u.val.toFun) ∂μ) < ⊤ ∧
            factorialWeight p b j / L *
              (∫⁻ u, ENNReal.ofReal (NlsGge.Hierarchy.Positive.periodCharge j L u.val.toFun) ∂μ).toReal ≤
                C * ((j : ℝ) + 1) ^ (p / 2 - 1)))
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
  intro T ν hν Lseq hLseq F
  let : PolishSpace SmoothNlsPath := SmoothNlsPath.polishSpace_smoothNlsPath
  let Pν : {L : ℝ // 0 < L} → ProbabilityMeasure SmoothNlsPath :=
    fun L => (ν L).map (T L)
  let lam : ℕ → Measure SmoothNlsPath := fun n => (Pν (Lseq n) : Measure SmoothNlsPath)
  have : ∀ n, IsProbabilityMeasure (lam n) := fun n => (Pν (Lseq n)).2
  have : IsProbabilityMeasure ((μ : Measure SmoothLocal).map (trajectory p a b)) :=
    trajectory_map_probability p a b hp hb ha₀ ha₁ μ
  have htight := periodic_path_laws_tight_of_approved_inputs
    p a b β hp hb ha₀ ha₁ hβ hFP08 hMO14 hPeriodicFlow μ hST02 ν hν Lseq hLseq
  have hcompact : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set SmoothNlsPath,
      IsCompact K ∧ ∀ n, 1 - ε ≤ lam n K := by
    intro ε hε
    obtain ⟨K, hK, hmass⟩ :=
      isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp htight ε hε
    refine ⟨K, hK, fun n => ?_⟩
    exact (NlsGge.InfiniteVolume.Probability.compl_le_iff_one_sub_le
      (lam n) hK.isClosed.measurableSet ε).mp (hmass _ ⟨n, rfl⟩)
  apply NlsGge.Probability.weak_convergence_of_unique_subsequential_limit
    lam hcompact ((μ : Measure SmoothLocal).map (trajectory p a b)) _ F
  intro φ ρ hφ hρ hweak
  let P : ProbabilityMeasure SmoothNlsPath := ⟨ρ, hρ⟩
  have hsub : Tendsto (Lseq ∘ φ) atTop atTop := hLseq.comp hφ.tendsto_atTop
  have hconv : Tendsto (fun n => Pν (Lseq (φ n))) atTop (𝓝 P) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr hweak
  have hclass := periodic_cluster_class_full_of_approved_inputs
    p a b β hp hb ha₀ ha₁ hβ hFP08 hMO14 hMO01 hPeriodicFlow μ hST02
      ν hν (Lseq ∘ φ) hsub P hconv
  exact (periodic_cluster_identification_of_ST02_of_class
    p a b hp hb ha₀ ha₁ hPeriodicFlow β μ hST02
      ν hν (Lseq ∘ φ) hsub P hweak hclass).2

/-- Equality of the entire exported Prop with the literal conditional command. -/
theorem periodicPathLaw_tendsto_type_eq_approved :
    ((fun {P : Prop} (_ : P) => P) @periodicPathLaw_tendsto) =
    (∀
    (p a b : ℝ) (β : ℕ → ℝ)
    (hp : 2 < p) (hb : 0 < b) (ha₀ : p / 2 < a) (ha₁ : a < p - 1)
    (hβ : NlsGge.Signed.IsAdmissible p b β)
    (hFP08 :
    ∀ (p b : ℝ), 2 < p → 0 < b → ∀ β : ℕ → ℝ, IsAdmissible p b β →
    ∀ (L : ℝ) (hL : 0 < L) (μ : Measure (SmoothPeriodic L)), IsProbabilityMeasure μ →
      CP7FP08Probe.IsFourierCanonicalLimit β L hL μ →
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
      (∀ α : ℝ, Measurable (CP7FP08Probe.phaseRotate L α) ∧ μ.map (CP7FP08Probe.phaseRotate L α) = μ))
    (hMO14 : (∀ m q : ℕ, 1 ≤ q → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (L : ℝ) (u : ℝ → ℂ), 0 < L → ContDiff ℝ ∞ u → Function.Periodic u L →
        (∫ x in (0 : ℝ)..L, ‖iteratedDeriv m u x‖ ^ (2 * q)) ≤
          C * periodCharge (q * (m + 1) - 1) L u) ∧
    (∀ (p b : ℝ), 2 < p → 0 < b → ∀ β : ℕ → ℝ, IsAdmissible p b β →
      ∀ μ : (L : ℝ) → 0 < L → Measure (SmoothPeriodic L),
        (∀ (L : ℝ) (hL : 0 < L), IsProbabilityMeasure (μ L hL)) →
        (∀ (L : ℝ) (hL : 0 < L), CP7FP08Probe.IsFourierCanonicalLimit β L hL (μ L hL)) →
      ∀ m q : ℕ, 1 ≤ q → ∃ C : ℝ, 0 ≤ C ∧
        ∀ (L : ℝ) (hL : 0 < L), 1 ≤ L → ∀ x : ℝ,
          Integrable (fun u : SmoothPeriodic L => ‖iteratedDeriv m u.val.toFun x‖ ^ (2 * q)) (μ L hL) ∧
          (∫ u : SmoothPeriodic L, ‖iteratedDeriv m u.val.toFun x‖ ^ (2 * q) ∂μ L hL) ≤ C))
    (hMO01 :
      (∀ (p b : ℝ), 2 < p → 0 < b → ∀ β : ℕ → ℝ, IsAdmissible p b β →
        ∃ CW : ℝ, 0 ≤ CW ∧
          ∀ (j : ℕ) (L : ℝ) (hL : 1 ≤ L) (μ : Measure (SmoothPeriodic L)),
            CP7FP01Probe.IsFourierCanonicalLimit β L (lt_of_lt_of_le one_pos hL) μ →
            (∫⁻ u, ENNReal.ofReal (NlsGge.Hierarchy.Positive.periodCharge j L u.val.toFun) ∂μ) < ⊤ ∧
            factorialWeight p b j / L *
              (∫⁻ u, ENNReal.ofReal (NlsGge.Hierarchy.Positive.periodCharge j L u.val.toFun) ∂μ).toReal ≤
                CW * ((j : ℝ) + 1) ^ (p / 2 - 1)) ∧
      (∀ (p b : ℝ), 2 < p → 0 < b → ∀ (σ : ℕ → ℝ) (BS η : ℝ),
        IsConvexReferenceWith p b σ BS η →
        ∀ (m : ℕ) (K : Set (Fin (m + 1) → ℝ)), IsCompact K →
        ∃ C : ℝ, 0 ≤ C ∧
          ∀ a ∈ K, ∀ (j : ℕ) (L : ℝ) (hL : 1 ≤ L) (μ : Measure (SmoothPeriodic L)),
            CP7FP01Probe.IsFourierCanonicalLimit
              (fun j => σ j + if h : j < m + 1 then a ⟨j, h⟩ else 0)
              L (lt_of_lt_of_le one_pos hL) μ →
            (∫⁻ u, ENNReal.ofReal (NlsGge.Hierarchy.Positive.periodCharge j L u.val.toFun) ∂μ) < ⊤ ∧
            factorialWeight p b j / L *
              (∫⁻ u, ENNReal.ofReal (NlsGge.Hierarchy.Positive.periodCharge j L u.val.toFun) ∂μ).toReal ≤
                C * ((j : ℝ) + 1) ^ (p / 2 - 1)))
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
              atTop (𝓝 (∫ u : SmoothLocal, f u ∂(μ' : Measure SmoothLocal)))) → μ' = μ)),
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
              ∂((μ : Measure SmoothLocal).map (trajectory p a b))))) := rfl

end NlsGge.InfiniteVolume.Nls
