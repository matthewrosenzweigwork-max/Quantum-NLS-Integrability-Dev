import NlsGge.InfiniteVolume.Nls.TrajectoryConvergenceReduction
import NlsGge.InfiniteVolume.Nls.BorelClassJets
import NlsGge.Signed.FiniteGapChartDensity

/-!
Time stationarity of the SAME approved periodic trajectory. The conditional
boundary hFP08 below is the COMPLETE independently approved FP-08 statement,
including Sobolev measurability and all three invariances. No canonical law
or input realization is constructed or assumed through a replacement definition.
-/
set_option autoImplicit false
noncomputable section
open scoped ENNReal ContDiff
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Signed
open NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7FP08Probe

namespace NlsGge.InfiniteVolume.Nls

/-- The group law intertwines time shift with the SAME selected flow witness. -/
theorem periodic_trajectory_timeShift
    (hFlow : PeriodicLawsConditional.FlowStatement) (L : ℝ) (hL : 0 < L)
    (s : ℝ) (u : SmoothPeriodic L) :
    pathShift s 0 0
      ((PeriodicLawsConditional.approved_flow_smooth_borel_trajectory hFlow L hL).2.choose u) =
    (PeriodicLawsConditional.approved_flow_smooth_borel_trajectory hFlow L hL).2.choose
      ((hFlow L hL).choose s u) := by
  apply SmoothNlsPath.ext
  funext z
  have hT := (PeriodicLawsConditional.approved_flow_smooth_borel_trajectory
    hFlow L hL).2.choose_spec.2.1
  change Complex.exp ((0 : ℂ) * Complex.I) *
    ((PeriodicLawsConditional.approved_flow_smooth_borel_trajectory
      hFlow L hL).2.choose u).toFun (z.1 + s, z.2 + 0) = _
  simp only [zero_mul, Complex.exp_zero, one_mul, add_zero]
  rw [hT, hT]
  exact congrArg (fun v : SmoothPeriodic L => v.val.toFun z.2)
    ((hFlow L hL).choose_spec.2.1 z.1 s u)

section ExactFP08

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

/-- FP-08 applies to the SAME S, without assuming canonical invariance anew. -/
theorem periodic_flow_invariant_of_FP08
    (hFlow : PeriodicLawsConditional.FlowStatement)
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (hβ : IsAdmissible p b β)
    (L : ℝ) (hL : 0 < L) (ν : ProbabilityMeasure (SmoothPeriodic L))
    (hν : IsFourierCanonicalLimit β L hL (ν : Measure (SmoothPeriodic L))) (t : ℝ) :
    Measurable ((hFlow L hL).choose t) ∧
      (ν : Measure (SmoothPeriodic L)).map ((hFlow L hL).choose t) = ν := by
  have hS := (hFlow L hL).choose_spec
  exact (hFP08 p b hp hb β hβ L hL ν inferInstance hν _ hS.1
    (fun u => ⟨(hS.2.2.2.1 u).1, (hS.2.2.2.1 u).2.1,
      (hS.2.2.2.1 u).2.2.1⟩) hS.2.2.2.2.1).2.1 t

/-- Every fixed real time shift preserves the actual periodic path law. -/
theorem periodic_pathLaw_time_stationary_of_FP08
    (hFlow : PeriodicLawsConditional.FlowStatement)
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (hβ : IsAdmissible p b β)
    (L : ℝ) (hL : 0 < L) (ν : ProbabilityMeasure (SmoothPeriodic L))
    (hν : IsFourierCanonicalLimit β L hL (ν : Measure (SmoothPeriodic L))) (s : ℝ) :
    let T := (PeriodicLawsConditional.approved_flow_smooth_borel_trajectory hFlow L hL).2.choose
    ((ν : Measure (SmoothPeriodic L)).map T).map (pathShift s 0 0) =
      (ν : Measure (SmoothPeriodic L)).map T := by
  dsimp only
  have hm := periodic_trajectory_measurable hFlow L hL
  have hs : Measurable (pathShift s 0 0) := (pathShiftHomeomorph s 0 0).continuous.measurable
  have hInv := periodic_flow_invariant_of_FP08 hFP08 hFlow p b hp hb β hβ L hL ν hν s
  rw [Measure.map_map hs hm]
  have he : pathShift s 0 0 ∘
      (PeriodicLawsConditional.approved_flow_smooth_borel_trajectory hFlow L hL).2.choose =
    (PeriodicLawsConditional.approved_flow_smooth_borel_trajectory hFlow L hL).2.choose ∘
      (hFlow L hL).choose s := funext (periodic_trajectory_timeShift hFlow L hL s)
  rw [he, ← Measure.map_map hm hInv.1, hInv.2]

/-- All time marginals equal the ambient inclusion of the SAME canonical law. -/
theorem periodic_pathLaw_evaluate_of_FP08
    (hFlow : PeriodicLawsConditional.FlowStatement)
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (hβ : IsAdmissible p b β)
    (L : ℝ) (hL : 0 < L) (ν : ProbabilityMeasure (SmoothPeriodic L))
    (hν : IsFourierCanonicalLimit β L hL (ν : Measure (SmoothPeriodic L))) (t : ℝ) :
    let T := (PeriodicLawsConditional.approved_flow_smooth_borel_trajectory hFlow L hL).2.choose
    ((ν : Measure (SmoothPeriodic L)).map T).map (evaluate t) =
      (ν : Measure (SmoothPeriodic L)).map (fun u => u.val) := by
  dsimp only
  have hm := periodic_trajectory_measurable hFlow L hL
  have hs : Measurable (pathShift t 0 0) := (pathShiftHomeomorph t 0 0).continuous.measurable
  have he : Measurable (evaluate 0 : SmoothNlsPath → SmoothLocal) :=
    (continuous_evaluate.comp (continuous_const.prodMk continuous_id)).measurable
  have heq : evaluate 0 ∘ pathShift t 0 0 = evaluate t := by
    funext u
    apply SmoothField.ext
    funext x
    simp only [Function.comp_apply, evaluate, pathShift, SmoothField.ofContDiff,
      Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, zero_add, add_zero]
  rw [← heq, ← Measure.map_map he hs,
    periodic_pathLaw_time_stationary_of_FP08 hFP08 hFlow p b hp hb β hβ L hL ν hν t]
  exact periodic_trajectory_map_initial hFlow L hL ν

/-- Transport of every nonnegative Borel spatial-jet observable to time zero.
No integrability is needed for this extended, nonnegative identity. -/
theorem periodic_spatialJet_lintegral_of_FP08
    (hFlow : PeriodicLawsConditional.FlowStatement)
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (hβ : IsAdmissible p b β)
    (L : ℝ) (hL : 0 < L) (ν : ProbabilityMeasure (SmoothPeriodic L))
    (hν : IsFourierCanonicalLimit β L hL (ν : Measure (SmoothPeriodic L)))
    (m q : ℕ) (t x : ℝ) :
    let T := (PeriodicLawsConditional.approved_flow_smooth_borel_trajectory hFlow L hL).2.choose
    (∫⁻ u, ENNReal.ofReal (‖spatialJet m u (t, x)‖ ^ (2 * q))
      ∂((ν : Measure (SmoothPeriodic L)).map T)) =
    ∫⁻ u, ENNReal.ofReal (‖iteratedDeriv m u.val.toFun x‖ ^ (2 * q))
      ∂(ν : Measure (SmoothPeriodic L)) := by
  dsimp only
  let f : SmoothLocal → ℝ≥0∞ := fun v =>
    ENNReal.ofReal (‖iteratedDeriv m v.toFun x‖ ^ (2 * q))
  have hf : Measurable f := by
    have he := (continuous_eval_const (⟨x, Set.mem_univ x⟩ :
      ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ))).comp (SmoothField.continuous_jet m)
    exact (he.norm.pow _).measurable.ennreal_ofReal
  have he : Measurable (evaluate t : SmoothNlsPath → SmoothLocal) :=
    (continuous_evaluate.comp (continuous_const.prodMk continuous_id)).measurable
  have hi : Measurable (fun u : SmoothPeriodic L => u.val) := measurable_subtype_coe
  have h := congrArg (fun μ : Measure SmoothLocal => ∫⁻ v, f v ∂μ)
    (periodic_pathLaw_evaluate_of_FP08 hFP08 hFlow p b hp hb β hβ L hL ν hν t)
  rw [lintegral_map hf he, lintegral_map hf hi] at h
  exact h

/-- Extended charge means at every time equal those of the SAME initial law.
This follows from stationarity, without assuming all-charge conservation. -/
theorem periodic_charge_lintegral_of_FP08
    (hFlow : PeriodicLawsConditional.FlowStatement)
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (hβ : IsAdmissible p b β)
    (L : ℝ) (hL : 0 < L) (ν : ProbabilityMeasure (SmoothPeriodic L))
    (hν : IsFourierCanonicalLimit β L hL (ν : Measure (SmoothPeriodic L))) (j : ℕ) (t : ℝ) :
    let T := (PeriodicLawsConditional.approved_flow_smooth_borel_trajectory hFlow L hL).2.choose
    (∫⁻ u, ENNReal.ofReal (NlsGge.Hierarchy.Positive.periodCharge j L (slice u t))
      ∂((ν : Measure (SmoothPeriodic L)).map T)) =
    ∫⁻ u, ENNReal.ofReal (NlsGge.Hierarchy.Positive.periodCharge j L u.val.toFun)
      ∂(ν : Measure (SmoothPeriodic L)) := by
  dsimp only
  let f : SmoothLocal → ℝ≥0∞ := fun v =>
    ENNReal.ofReal (NlsGge.Hierarchy.Positive.periodCharge j L v.toFun)
  have hf : Measurable f := (FiniteGap.measurable_periodCharge_smoothLocal L j).ennreal_ofReal
  have he : Measurable (evaluate t : SmoothNlsPath → SmoothLocal) :=
    (continuous_evaluate.comp (continuous_const.prodMk continuous_id)).measurable
  have hi : Measurable (fun u : SmoothPeriodic L => u.val) := measurable_subtype_coe
  have h := congrArg (fun μ : Measure SmoothLocal => ∫⁻ v, f v ∂μ)
    (periodic_pathLaw_evaluate_of_FP08 hFP08 hFlow p b hp hb β hβ L hL ν hν t)
  rw [lintegral_map hf he, lintegral_map hf hi] at h
  exact h

/-- The COMPLETE approved MO-01 Prop, with its two literal helper definitions
unfolded, gives the same all-grade bound at every time. CW precedes j,L,t,
and finiteness precedes conversion to a real mean. This is conditional work. -/
theorem periodic_charge_means_all_times_of_MO01_FP08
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
    (hFlow : PeriodicLawsConditional.FlowStatement)
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (hβ : IsAdmissible p b β) :
    ∃ CW : ℝ, 0 ≤ CW ∧
      ∀ (j : ℕ) (L : ℝ) (hL : 1 ≤ L) (ν : ProbabilityMeasure (SmoothPeriodic L)),
        CP7FP01Probe.IsFourierCanonicalLimit β L (lt_of_lt_of_le one_pos hL)
          (ν : Measure (SmoothPeriodic L)) → ∀ t : ℝ,
        let T := (PeriodicLawsConditional.approved_flow_smooth_borel_trajectory
          hFlow L (lt_of_lt_of_le one_pos hL)).2.choose
        let M := ∫⁻ u, ENNReal.ofReal (NlsGge.Hierarchy.Positive.periodCharge j L (slice u t))
          ∂((ν : Measure (SmoothPeriodic L)).map T)
        M < ⊤ ∧ factorialWeight p b j / L * M.toReal ≤
          CW * ((j : ℝ) + 1) ^ (p / 2 - 1) := by
  obtain ⟨CW, hCW, hbound⟩ := hMO01.1 p b hp hb β hβ
  refine ⟨CW, hCW, fun j L hL ν hν t => ?_⟩
  dsimp only
  rw [periodic_charge_lintegral_of_FP08 hFP08 hFlow p b hp hb β hβ L
    (lt_of_lt_of_le one_pos hL) ν hν j t]
  exact hbound j L hL ν hν

end ExactFP08
end NlsGge.InfiniteVolume.Nls
