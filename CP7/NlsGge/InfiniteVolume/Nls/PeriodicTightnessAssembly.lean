import NlsGge.InfiniteVolume.Nls.PeriodicMixedMoments
import NlsGge.InfiniteVolume.Nls.PeriodicControlComparison
import NlsGge.InfiniteVolume.Nls.PeriodicSpatialStationarity

/-! NS-09 assembly. Conditional inputs are the COMPLETE approved statements.
The SAME canonical laws and SAME trajectory realize every moment, containment
and cluster obligation. Concrete input realization is a separate gate. -/
set_option autoImplicit false
noncomputable section
open scoped ENNReal NNReal Topology CompactlySupported ContDiff
open MeasureTheory Filter NlsGge.InfiniteVolume NlsGge.Signed
open NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7FP01Probe
open NlsGge.Hierarchy.Positive
namespace NlsGge.InfiniteVolume.Nls

theorem periodic_mixed_moments_tightness_and_cluster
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
              atTop (𝓝 (∫ u : SmoothLocal, f u ∂(μ' : Measure SmoothLocal)))) → μ' = μ)) :
    let T := fun L : {L : ℝ // 0 < L} =>
      (PeriodicLawsConditional.approved_flow_smooth_borel_trajectory
        hPeriodicFlow L.val L.property).2.choose
    ∀ ν : (L : {L : ℝ // 0 < L}) → ProbabilityMeasure (SmoothPeriodic L.val),
      (∀ L : {L : ℝ // 0 < L},
        CP7FP01Probe.IsFourierCanonicalLimit β L.val L.property (ν L : Measure (SmoothPeriodic L.val))) →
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
  intro T ν hν Pν
  refine ⟨periodic_mixed_moments_of_MO14_FP08 hFP08 hMO14 hPeriodicFlow
    p b hp hb β hβ ν hν, ?_, ?_⟩
  · let P : {L : {r : ℝ // 0 < r} // 1 ≤ L.val} → ProbabilityMeasure SmoothNlsPath :=
      fun L => Pν L.val
    have hcoordinate : ∀ α : SmoothNlsPath.JetIndex, ∃ C : ℝ≥0∞, C < ⊤ ∧
        ∀ i t x, (∫⁻ u, ENNReal.ofReal (‖u.mixedPartial α (t, x)‖ ^ 2)
          ∂(P i : Measure SmoothNlsPath)) ≤ C := by
      intro α
      obtain ⟨C, _, hbound⟩ := periodic_coordinate_square_moments_of_MO14_FP08
        hFP08 hMO14 hPeriodicFlow p b hp hb β hβ ν hν α
      exact ⟨ENNReal.ofReal C, ENNReal.ofReal_lt_top, fun i => hbound i.val i.property⟩
    have htight := isTightMeasureSet_of_coordinate_square_moments P hcoordinate
    have he : {ρ : Measure SmoothNlsPath | ∃ L : {r : ℝ // 0 < r},
        1 ≤ L.val ∧ ρ = (Pν L : Measure SmoothNlsPath)} =
        {ρ : Measure SmoothNlsPath | ∃ i, ρ = (P i : Measure SmoothNlsPath)} := by
      ext ρ
      constructor
      · rintro ⟨L, hL, rfl⟩
        exact ⟨⟨L, hL⟩, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨i.val, i.property, rfl⟩
    rw [he]
    exact htight
  · intro L P hL hweak
    refine ⟨periodic_cluster_solution_full hPeriodicFlow ν L P hweak, ?_, ?_⟩
    · intro s y
      apply pathShift_invariant_of_path_laws_tendsto (fun n => Pν (L n)) P hweak s y 0
      intro n
      exact periodic_pathLaw_shift_stationary_of_FP08 hFP08 hPeriodicFlow p b hp hb β hβ
        (L n).val (L n).property (ν (L n)) (hν (L n)) s y
    · apply periodic_cluster_initial_of_ST02 hPeriodicFlow β μ hST02 ν hν L hL P
      intro F
      exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak) F

/-- Literal Prop equality with the full approved conditional command. -/
theorem periodic_mixed_moments_tightness_and_cluster_type_eq_approved :
    ((fun {P : Prop} (_ : P) => P) @periodic_mixed_moments_tightness_and_cluster) =
    (∀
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
              atTop (𝓝 (∫ u : SmoothLocal, f u ∂(μ' : Measure SmoothLocal)))) → μ' = μ)),
    let T := fun L : {L : ℝ // 0 < L} =>
      (PeriodicLawsConditional.approved_flow_smooth_borel_trajectory
        hPeriodicFlow L.val L.property).2.choose
    ∀ ν : (L : {L : ℝ // 0 < L}) → ProbabilityMeasure (SmoothPeriodic L.val),
      (∀ L : {L : ℝ // 0 < L},
        CP7FP01Probe.IsFourierCanonicalLimit β L.val L.property (ν L : Measure (SmoothPeriodic L.val))) →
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
          (μ : Measure SmoothLocal)) := rfl

end NlsGge.InfiniteVolume.Nls
