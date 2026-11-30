import NlsGge.InfiniteVolume.Nls.PeriodicTightnessAssembly
import NlsGge.InfiniteVolume.Nls.PeriodicRectangleAssembly
import NlsGge.InfiniteVolume.Nls.TrajectoryConvergenceTightness
import NlsGge.InfiniteVolume.Nls.TrajectoryConvergenceIdentification

/-! NS-05 support from the conditional NS-09/NS-14 assemblies.
All input Props are retained literally; no tightness or limiting-support premise
is added. Concrete input realization and independent acceptance remain separate. -/
set_option autoImplicit false
noncomputable section
open scoped ENNReal NNReal Topology CompactlySupported ContDiff
open MeasureTheory Filter NlsGge.InfiniteVolume NlsGge.Signed
open NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7FP01Probe
open NlsGge.Hierarchy.Positive
namespace NlsGge.InfiniteVolume.Nls

/-- Complete sequence tightness, including its finitely many periods below one. -/
theorem periodic_path_laws_tight_of_approved_inputs
    (p a b : ℝ) (β : ℕ → ℝ)
    (hp : 2 < p) (hb : 0 < b) (ha : p / 2 < a) (hap : a < p - 1)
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
    (hPeriodicFlow : PeriodicLawsConditional.FlowStatement)
    (μ : ProbabilityMeasure SmoothLocal)
    (hST02 :
      (∀ L : {L : ℝ // 0 < L},
        ∃! ν : ProbabilityMeasure (SmoothPeriodic L.val),
          CP7FP01Probe.IsFourierCanonicalLimit β L.val L.property (ν : Measure (SmoothPeriodic L.val))) ∧
      (∀ ν : (L : {L : ℝ // 0 < L}) → ProbabilityMeasure (SmoothPeriodic L.val),
        (∀ L : {L : ℝ // 0 < L},
          CP7FP01Probe.IsFourierCanonicalLimit β L.val L.property (ν L : Measure (SmoothPeriodic L.val))) →
        ∀ f : BoundedContinuousFunction SmoothLocal ℝ,
          Tendsto (fun L : {L : ℝ // 0 < L} =>
            ∫ u : SmoothPeriodic L.val, f u.val ∂(ν L : Measure (SmoothPeriodic L.val)))
            atTop (𝓝 (∫ u : SmoothLocal, f u ∂(μ : Measure SmoothLocal)))) ∧
      (∀ μ' : ProbabilityMeasure SmoothLocal,
        (∀ ν : (L : {L : ℝ // 0 < L}) → ProbabilityMeasure (SmoothPeriodic L.val),
          (∀ L : {L : ℝ // 0 < L},
            CP7FP01Probe.IsFourierCanonicalLimit β L.val L.property (ν L : Measure (SmoothPeriodic L.val))) →
          ∀ f : BoundedContinuousFunction SmoothLocal ℝ,
            Tendsto (fun L : {L : ℝ // 0 < L} =>
              ∫ u : SmoothPeriodic L.val, f u.val ∂(ν L : Measure (SmoothPeriodic L.val)))
              atTop (𝓝 (∫ u : SmoothLocal, f u ∂(μ' : Measure SmoothLocal)))) → μ' = μ))
    (ν : (L : {L : ℝ // 0 < L}) → ProbabilityMeasure (SmoothPeriodic L.val))
    (hν : ∀ L : {L : ℝ // 0 < L},
      CP7FP01Probe.IsFourierCanonicalLimit β L.val L.property
        (ν L : Measure (SmoothPeriodic L.val)))
    (Lseq : ℕ → {L : ℝ // 0 < L}) (hLseq : Tendsto Lseq atTop atTop)
    : IsTightMeasureSet (Set.range (fun n =>
      (ν (Lseq n) : Measure (SmoothPeriodic (Lseq n).val)).map
        (PeriodicLawsConditional.approved_flow_smooth_borel_trajectory
          hPeriodicFlow (Lseq n).val (Lseq n).property).2.choose)) := by
  let Pν : {L : ℝ // 0 < L} → ProbabilityMeasure SmoothNlsPath := fun L =>
    (ν L).map (PeriodicLawsConditional.approved_flow_smooth_borel_trajectory
      hPeriodicFlow L.val L.property).2.choose
  have htight := (periodic_mixed_moments_tightness_and_cluster
    p a b β hp hb ha hap hβ hFP08 hMO14 hPeriodicFlow μ hST02 ν hν).2.1
  have hevent : ∀ᶠ n in atTop, (1 : ℝ) ≤ (Lseq n).val :=
    hLseq.eventually (eventually_ge_atTop (⟨1, one_pos⟩ : {L : ℝ // 0 < L}))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hevent
  apply path_laws_tight_of_tight_tail (fun n => Pν (Lseq n)) N
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at htight ⊢
  intro ε hε
  obtain ⟨K, hK, hmass⟩ := htight ε hε
  refine ⟨K, hK, ?_⟩
  rintro ρ ⟨n, hn, rfl⟩
  exact hmass _ ⟨Lseq n, hN n hn, rfl⟩

/-- Class support is proved for the limiting law itself from stationarity and
its finite full-energy rectangle moment, before applying inverse uniqueness. -/
theorem periodic_cluster_class_full_of_approved_inputs
    (p a b : ℝ) (β : ℕ → ℝ)
    (hp : 2 < p) (hb : 0 < b) (ha : p / 2 < a) (hap : a < p - 1)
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
          CP7FP01Probe.IsFourierCanonicalLimit β L.val L.property (ν : Measure (SmoothPeriodic L.val))) ∧
      (∀ ν : (L : {L : ℝ // 0 < L}) → ProbabilityMeasure (SmoothPeriodic L.val),
        (∀ L : {L : ℝ // 0 < L},
          CP7FP01Probe.IsFourierCanonicalLimit β L.val L.property (ν L : Measure (SmoothPeriodic L.val))) →
        ∀ f : BoundedContinuousFunction SmoothLocal ℝ,
          Tendsto (fun L : {L : ℝ // 0 < L} =>
            ∫ u : SmoothPeriodic L.val, f u.val ∂(ν L : Measure (SmoothPeriodic L.val)))
            atTop (𝓝 (∫ u : SmoothLocal, f u ∂(μ : Measure SmoothLocal)))) ∧
      (∀ μ' : ProbabilityMeasure SmoothLocal,
        (∀ ν : (L : {L : ℝ // 0 < L}) → ProbabilityMeasure (SmoothPeriodic L.val),
          (∀ L : {L : ℝ // 0 < L},
            CP7FP01Probe.IsFourierCanonicalLimit β L.val L.property (ν L : Measure (SmoothPeriodic L.val))) →
          ∀ f : BoundedContinuousFunction SmoothLocal ℝ,
            Tendsto (fun L : {L : ℝ // 0 < L} =>
              ∫ u : SmoothPeriodic L.val, f u.val ∂(ν L : Measure (SmoothPeriodic L.val)))
              atTop (𝓝 (∫ u : SmoothLocal, f u ∂(μ' : Measure SmoothLocal)))) → μ' = μ))
    (ν : (L : {L : ℝ // 0 < L}) → ProbabilityMeasure (SmoothPeriodic L.val))
    (hν : ∀ L : {L : ℝ // 0 < L},
      CP7FP01Probe.IsFourierCanonicalLimit β L.val L.property
        (ν L : Measure (SmoothPeriodic L.val)))
    (Lseq : ℕ → {L : ℝ // 0 < L}) (hLseq : Tendsto Lseq atTop atTop)
    (P : ProbabilityMeasure SmoothNlsPath)
    (hweak : Tendsto (fun n => (ν (Lseq n)).map
      (PeriodicLawsConditional.approved_flow_smooth_borel_trajectory
        hPeriodicFlow (Lseq n).val (Lseq n).property).2.choose) atTop (𝓝 P)) :
    (P : Measure SmoothNlsPath) (borelPathClass p a b) = 1 := by
  have hcluster := (periodic_mixed_moments_tightness_and_cluster
    p a b β hp hb ha hap hβ hFP08 hMO14 hPeriodicFlow μ hST02 ν hν).2.2
      Lseq P hLseq hweak
  have hrect := cluster_rectangle_energy_bound
    p a b β hp hb ha hap hβ hFP08 hMO01 hPeriodicFlow μ hST02 ν hν
  obtain ⟨_, C, _, hbound⟩ := hrect
  have hsolution : ∀ᵐ u ∂(P : Measure SmoothNlsPath), IsSolution u :=
    (mem_ae_iff_prob_eq_one isClosed_isSolution.measurableSet).mpr hcluster.1
  have hshift : MeasurePreserving (pathShift 0 1 0)
      (P : Measure SmoothNlsPath) (P : Measure SmoothNlsPath) :=
    ⟨(pathShiftHomeomorph 0 1 0).continuous.measurable, hcluster.2.1 0 1⟩
  apply ae_canonicalPathClass_of_stationary_energy_moment p a b hp hb ha hap
    P hsolution hshift
  intro τ₀ τ₁ hτ
  have hB := hbound P ⟨Lseq, hLseq, hweak⟩ τ₀ τ₁ 0 1 hτ zero_le_one
  exact hB.1.trans_lt hB.2

end NlsGge.InfiniteVolume.Nls
