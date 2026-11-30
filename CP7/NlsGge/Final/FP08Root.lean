import NlsGge.Signed.FP01Signed
import NlsGge.Signed.FiniteGapLimit
import NlsGge.Signed.FP06Chain
import NlsGge.Signed.FP05Main
import NlsGge.Signed.PeriodicInvarianceLimit
import NlsGge.Signed.PeriodicInvarianceBorel
import NlsGge.Signed.FiniteGapChartDensity
import NlsGge.Signed.Retained.PeriodicNlsFlow
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import NlsGge.Signed.PeriodicInvarianceFiniteGap
import NlsGge.Signed.Retained.PeriodicNlsFlowUniqueness

noncomputable section
open MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
open MeasureTheory NlsGge.Pilot NlsGge.GKDefinitionDesign NlsGge.Birkhoff

/-!
Section A: VERBATIM body (after imports) of wt/q1 NlsGge/Signed/Retained/PeriodicNlsFlowUniqueness.lean
  (sha256 d3bf262e…), absent from the frozen tree.
Section B: VERBATIM body (after imports) of wt/q1 NlsGge/Signed/PeriodicInvarianceFiniteGap.lean (sha256 0e8181e4…),
  absent from the frozen tree.
Section C: rethreaded FP-08 assembly. The flow clause uses ONLY the finite-gap exhaustion clause
  `(hFP01 …).2.2.2 μ hμ hlim).1` of FP-01, which carries no sign binder and is identical in the unsigned
  and signed FP-01 statements; the signed statement is supplied by the proved
  `signed_fixed_period_identification_signed_of_FP05` applied to the FP-05 term
  `FP05Root1121.FP05_of_FP04_FP06_FP11 fp04Statement_holds FP06ChainD1.fp06_holds FP06ChainD1.fp11_holds`.
-/

-- ===== Section A: verbatim PeriodicNlsFlowUniqueness body =====


-- ===== Section B: verbatim PeriodicInvarianceFiniteGap body =====


-- ===== Section C: rethreaded FP-08 assembly =====
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Hierarchy.Positive NlsGge.Signed
open scoped ENNReal ContDiff
namespace NlsGge.Signed.Periodic
open Invariance

/-- The constructed NLS flow preserves each canonical law, conditional only on the SIGNED FP-01
statement; only its finite-gap exhaustion clause (no sign binder) is used. -/
theorem canonical_physicalFlow_invariant_of_fp01Signed (hFP01 : FP01SignedStatement) :
    ∀ (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ), IsAdmissible p b β →
    ∀ (L : ℝ) (hL : 0 < L) (μ : Measure (SmoothPeriodic L)),
      IsProbabilityMeasure μ → CP7FP08Probe.IsFourierCanonicalLimit β L hL μ →
      ∀ t : ℝ, Measurable (NlsFlow.physicalFlow L hL t) ∧ μ.map (NlsFlow.physicalFlow L hL t) = μ := by
  intro p b hp hb β hβ L hL μ hμ hlim t
  let : IsProbabilityMeasure μ := hμ
  refine ⟨measurable_physicalFlow L hL t, ?_⟩
  have hmon : Monotone NlsGge.Pilot.symmetricModes := by
    intro N M hNM n hn
    simp only [NlsGge.Pilot.symmetricModes, Finset.mem_Icc] at hn ⊢
    omega
  have hexh : ∀ n : ℤ, ∃ k : ℕ, n ∈ NlsGge.Pilot.symmetricModes k := by
    intro n
    refine ⟨n.natAbs, ?_⟩
    simp only [NlsGge.Pilot.symmetricModes, Finset.mem_Icc]
    omega
  obtain ⟨hE, hpos, hfin, htests⟩ :=
    ((hFP01 p b hp hb β hβ L hL).2.2.2 μ hμ hlim).1
      NlsGge.Pilot.symmetricModes hmon hexh
  obtain ⟨F, hF, hcompat⟩ := NlsFlow.physical_sobolev_clause L hL 1 le_rfl
  apply map_eq_of_sobolev_test_limits L hL μ
    (fun N => FiniteGap.finiteGapLaw β L hL (NlsGge.Pilot.symmetricModes N) (hE N) (hpos N) (hfin N))
    (NlsFlow.physicalFlow L hL t) (F t) (hF t) (hcompat t)
  · intro N
    exact finiteGapLaw_nls β L hL _ (hE N) (hpos N) (hfin N) t
  · exact htests 1 le_rfl

/-- The proved signed FP-01 (Lane-free: FP-05 root term reproduced inline). -/
theorem fp01Signed_holds_P3 : FP01SignedStatement :=
  signed_fixed_period_identification_signed_of_FP05
    (FP05Root1121.FP05_of_FP04_FP06_FP11 fp04Statement_holds FP06ChainD1.fp06_holds FP06ChainD1.fp11_holds)

end NlsGge.Signed.Periodic

namespace NlsGge.Signed.Periodic
open CP7FP08Probe

/-- Formal statement. -/
theorem canonical_nls_invariant :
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
      -- the Sobolev embeddings used by the test functions are Borel (so the FP-01 integrals are genuine)
      (∀ m : ℕ, 1 ≤ m → @Measurable (SmoothPeriodic L) (PeriodicSobolev L m) _
        (borel (PeriodicSobolev L m)) (physicalSobolevEmbedding L hL m)) ∧
      -- NLS invariance
      (∀ t : ℝ, Measurable (S t) ∧ μ.map (S t) = μ) ∧
      -- spatial translation invariance
      (∀ y : ℝ, Measurable (periodTranslate L y) ∧ μ.map (periodTranslate L y) = μ) ∧
      -- constant phase invariance
      (∀ α : ℝ, Measurable (phaseRotate L α) ∧ μ.map (phaseRotate L α) = μ) := by
  intro p b hp hb β hβ L hL μ hμ hlim S hS0 hSreg hSpde
  letI : IsProbabilityMeasure μ := hμ
  have hS : S = NlsFlow.physicalFlow L hL :=
    NlsFlow.classical_flow_eq_physicalFlow L hL S hS0 hSreg hSpde
  refine ⟨fun m _ => Invariance.measurable_sobolev_embedding L hL m, ?_, ?_, ?_⟩
  · rw [hS]
    exact canonical_physicalFlow_invariant_of_fp01Signed fp01Signed_holds_P3 p b hp hb β hβ L hL μ hμ hlim
  · exact fun y => Invariance.canonical_translate_invariant β L hL μ hlim y
  · exact fun α => Invariance.canonical_phase_invariant β L hL μ hlim α

end NlsGge.Signed.Periodic


--
-- (a) The root's type, elaborated inside `namespace NlsGge.Signed.Periodic` with `open CP7FP08Probe`, names
--     `NlsGge.Signed.Periodic.periodTranslate` (PhysicalPeriodIdentities); it is definitionally the approved constant.
theorem fp08_periodTranslate_pin :
    @NlsGge.Signed.Periodic.periodTranslate = @NlsGge.Signed.Periodic.CP7FP08Probe.periodTranslate := rfl

-- (b) The approved proposition with every constant written fully qualified (text of R5's
--
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Hierarchy.Positive NlsGge.Signed in
theorem fp08_root_has_approved_constants :
    ∀ (p b : ℝ), 2 < p → 0 < b → ∀ β : ℕ → ℝ, IsAdmissible p b β →
    ∀ (L : ℝ) (hL : 0 < L) (μ : Measure (NlsGge.Signed.Periodic.SmoothPeriodic L)), IsProbabilityMeasure μ →
      NlsGge.Signed.Periodic.CP7FP08Probe.IsFourierCanonicalLimit β L hL μ →
    ∀ S : ℝ → NlsGge.Signed.Periodic.SmoothPeriodic L → NlsGge.Signed.Periodic.SmoothPeriodic L,
      (∀ u, S 0 u = u) →
      (∀ u : NlsGge.Signed.Periodic.SmoothPeriodic L,
        Continuous (fun q : ℝ × ℝ => (S q.1 u).val.toFun q.2) ∧
        Continuous (fun q : ℝ × ℝ => deriv (S q.1 u).val.toFun q.2) ∧
        Continuous (fun q : ℝ × ℝ => iteratedDeriv 2 (S q.1 u).val.toFun q.2)) →
      (∀ (u : NlsGge.Signed.Periodic.SmoothPeriodic L) (t x : ℝ),
        HasDerivAt (fun s => (S s u).val.toFun x)
          (-Complex.I * (-iteratedDeriv 2 (S t u).val.toFun x +
            2 * ((‖(S t u).val.toFun x‖ ^ 2 : ℝ) : ℂ) * (S t u).val.toFun x)) t) →
      (∀ m : ℕ, 1 ≤ m → @Measurable (NlsGge.Signed.Periodic.SmoothPeriodic L) (NlsGge.Signed.Periodic.PeriodicSobolev L m) _
        (borel (NlsGge.Signed.Periodic.PeriodicSobolev L m)) (NlsGge.Signed.Periodic.physicalSobolevEmbedding L hL m)) ∧
      (∀ t : ℝ, Measurable (S t) ∧ μ.map (S t) = μ) ∧
      (∀ y : ℝ, Measurable (NlsGge.Signed.Periodic.CP7FP08Probe.periodTranslate L y) ∧
        μ.map (NlsGge.Signed.Periodic.CP7FP08Probe.periodTranslate L y) = μ) ∧
      (∀ α : ℝ, Measurable (NlsGge.Signed.Periodic.CP7FP08Probe.phaseRotate L α) ∧
        μ.map (NlsGge.Signed.Periodic.CP7FP08Probe.phaseRotate L α) = μ) :=
  NlsGge.Signed.Periodic.canonical_nls_invariant
