import NlsGge.Signed.Retained.Birkhoff
import Mathlib
import NlsGge.Atomic.G6.G6024Sup2Core
import NlsGge.Atomic.G6.G6026SupCore
import NlsGge.Atomic.KST.KST065
import NlsGge.Birkhoff.BirkhoffAPI38
import NlsGge.Birkhoff.S04Moments38
import NlsGge.Hierarchy.RiccatiSmoothPeriodicSobolevCarrierFromFourierDecayRecovery30Third
import NlsGge.InfiniteVolume.Hierarchy.Classes
import NlsGge.InfiniteVolume.Hierarchy.GeneratorsVariationalPeriodic
import NlsGge.InfiniteVolume.Hierarchy.GeneratorsVariational
import NlsGge.InfiniteVolume.PositiveEnergy.InverseNorms
import NlsGge.Hierarchy.Positive.Interpolation
import NlsGge.InfiniteVolume.Hierarchy.Energy
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import NlsGge.InfiniteVolume.Hierarchy.Generators
import NlsGge.Hierarchy.Positive.Definitions
import NlsGge.InfiniteVolume.Hierarchy.GeneratorsJetPrincipal
import NlsGge.InfiniteVolume.Hierarchy.PathSpaces
import NlsGge.InfiniteVolume.Hierarchy.PeriodicNormalForm
import NlsGge.InfiniteVolume.Hierarchy.PeriodicNormalFormBridge
import NlsGge.Atomic.LIB.LIB035
import NlsGge.ThirdConsultation.Sobolev.Round5
import NlsGge.ThirdConsultation.G6.SobolevBirkhoffCompatCore
import NlsGge.Hierarchy.Positive.Coercivity
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Data.List.Perm.Basic
import NlsGge.InfiniteVolume.Hierarchy.GeneratorsVariationalAnalytic
import NlsGge.Hierarchy.Positive.FormalResolvent
import NlsGge.Hierarchy.Positive.GradeChange
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Algebra.Polynomial.Degree.Operations
import NlsGge.InfiniteVolume.Hierarchy.GeneratorsVariationalMatrix
import NlsGge.InfiniteVolume.Nls.PathSpacesTopology
import NlsGge.Signed.Retained.PeriodicNlsFlow
import NlsGge.Signed.PeriodicInvarianceBorel
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import NlsGge.NLS38.ClassicalSolution38
import NlsGge.NLS38.PhaseGroup38
import NlsGge.Signed.IdentificationDefinitions
import NlsGge.Signed.PhysicalPeriodDefinitions
import NlsGge.Signed.PhysicalPeriodIdentities
import NlsGge.Signed.Retained.PeriodicNlsFlowUnit
import NlsGge.ThirdConsultation.G6.Round5
import NlsGge.ThirdConsultation.G6.SobolevBirkhoff
import NlsGge.ThirdConsultation.G6.SobolevBirkhoffCompat
import NlsGge.ThirdConsultation.KO.Basic
import NlsGge.Signed.PeriodicInvarianceLimit
import NlsGge.Signed.SymbolDefinitions
import NlsGge.Signed.FiniteGapChart
import NlsGge.Signed.FiniteGapChartDensity
import NlsGge.NLS38.TorusTwist38
import NlsGge.InfiniteVolume.Hierarchy.PeriodicNormalFormIdentification
import NlsGge.Signed.Retained.PeriodicNlsFlowPeriod
import NlsGge.Signed.PeriodicGaussian
import NlsGge.Signed.FP01Signed
import NlsGge.Signed.FP05Main
import NlsGge.Signed.FP06Chain
import NlsGge.Signed.FiniteGapLimit
import NlsGge.InfiniteVolume.Fields.LocalSpacesPolishHelpers
import NlsGge.InfiniteVolume.Fields.LocalSpacesSmoothPolish
import NlsGge.InfiniteVolume.Fields.LocalSpacesInclusion
import NlsGge.InfiniteVolume.Fields.LocalSpacesExhaustion
import NlsGge.InfiniteVolume.Fields.LocalSpacesWeightedPolishClosed
import NlsGge.InfiniteVolume.Fields.LogWeighted
import NlsGge.InfiniteVolume.Fields.FourierLocalization
import NlsGge.InfiniteVolume.Fields.LogGaussianSupportWeights
import NlsGge.InfiniteVolume.Fields.LogGaussianSupportReconstruction
import NlsGge.InfiniteVolume.Fields.LogGaussianSupportLocalization
import NlsGge.InfiniteVolume.PositiveEnergy.MultiplierDecay
import NlsGge.InfiniteVolume.Fields.LocalizationOperators
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import NlsGge.InfiniteVolume.Nls.PathSpaces
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.UrysohnsLemma
import NlsGge.InfiniteVolume.Nls.Localization
import NlsGge.InfiniteVolume.PositiveEnergy.Definitions
import Mathlib.Analysis.Complex.Exponential
import NlsGge.InfiniteVolume.PositiveEnergy.RiccatiInverse
import Mathlib.LinearAlgebra.Countable
import Mathlib.Topology.MetricSpace.Polish
import NlsGge.InfiniteVolume.Probability.BorelInverse
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Prod
import NlsGge.Signed.PeriodicInvarianceCharges
import NlsGge.InfiniteVolume.PositiveEnergy.LocalizedTightness
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import NlsGge.Sobolev.WeightedProjection
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import NlsGge.InfiniteVolume.Fields.Weighted
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import NlsGge.Probability.Disintegration
import NlsGge.InfiniteVolume.Specification.Exterior
import NlsGge.InfiniteVolume.Specification.KernelDefinitions
import NlsGge.InfiniteVolume.Specification.GaussianClass
import NlsGge.InfiniteVolume.Specification.EnergyClass
import NlsGge.InfiniteVolume.Specification.CellToCircleAdapter
import NlsGge.Signed.ReferenceDefinitions
import NlsGge.InfiniteVolume.Specification.SP05GrandAssembly
import NlsGge.Signed.Convexification
import NlsGge.InfiniteVolume.Specification.SP01FullAssembly
import NlsGge.Signed.ReferenceIndependenceFP07Uniqueness
import NlsGge.Signed.ReferenceIndependenceFP07Root
import NlsGge.Signed.IdentificationUniqueness
import NlsGge.InfiniteVolume.Hierarchy.BorelClassEquiv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Order.Interval.Set.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Function.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import NlsGge.InfiniteVolume.Hierarchy.GeneratorsVariationalLocal
import NlsGge.InfiniteVolume.Analysis.GevreyCutoffs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import NlsGge.InfiniteVolume.Hierarchy.BorelClassShift
import NlsGge.InfiniteVolume.Hierarchy.GeneratorsBasic
import NlsGge.InfiniteVolume.Hierarchy.Interpolation
import NlsGge.InfiniteVolume.Hierarchy.LocalizationAverage
import NlsGge.InfiniteVolume.Hierarchy.LocalizationBilinear
import NlsGge.InfiniteVolume.Hierarchy.LocalizationBounds
import NlsGge.InfiniteVolume.Hierarchy.LocalizationBridge
import NlsGge.InfiniteVolume.Hierarchy.LocalizationEvalBound
import NlsGge.InfiniteVolume.Hierarchy.LocalizationInterpolation
import NlsGge.InfiniteVolume.Hierarchy.LocalizationJoint
import NlsGge.InfiniteVolume.Hierarchy.LocalizationOperator
import NlsGge.InfiniteVolume.Hierarchy.LocalizationParam
import NlsGge.InfiniteVolume.Hierarchy.LocalizationSobolev
import NlsGge.InfiniteVolume.Hierarchy.LocalizationStructure
import NlsGge.InfiniteVolume.Hierarchy.LocalizationTail
import NlsGge.InfiniteVolume.Hierarchy.LocalizationTime
import NlsGge.InfiniteVolume.Hierarchy.LocalizationTime2
import NlsGge.InfiniteVolume.Hierarchy.LocalizationTruncation
import NlsGge.InfiniteVolume.Hierarchy.LocalizationVariation
import NlsGge.InfiniteVolume.Hierarchy.SobolevEmbedCLM
import NlsGge.InfiniteVolume.Hierarchy.TemporalBoxAssembly
import NlsGge.InfiniteVolume.Hierarchy.TemporalBoxCutoff
import NlsGge.InfiniteVolume.Hierarchy.TemporalBoxSobolev
import NlsGge.InfiniteVolume.Hierarchy.TemporalCompactSmooth
import NlsGge.InfiniteVolume.Hierarchy.TemporalDerivativeSlices
import NlsGge.InfiniteVolume.Hierarchy.TemporalDerivativeWords
import NlsGge.InfiniteVolume.Hierarchy.TemporalEnergy
import NlsGge.InfiniteVolume.Hierarchy.TemporalEnergyEstimates
import NlsGge.InfiniteVolume.Hierarchy.TemporalEnergyWeights
import NlsGge.InfiniteVolume.Hierarchy.TemporalFiniteCoordinates
import NlsGge.InfiniteVolume.Hierarchy.TemporalGradedPowers
import NlsGge.InfiniteVolume.Hierarchy.TemporalHilbertCutoff
import NlsGge.InfiniteVolume.Hierarchy.TemporalHilbertFourier
import NlsGge.InfiniteVolume.Hierarchy.TemporalHilbertPlancherel
import NlsGge.InfiniteVolume.Hierarchy.TemporalHilbertSmooth
import NlsGge.InfiniteVolume.Hierarchy.TemporalHilbertSobolev
import NlsGge.InfiniteVolume.Hierarchy.TemporalJetBounds
import NlsGge.InfiniteVolume.Hierarchy.TemporalJetEvolution
import NlsGge.InfiniteVolume.Hierarchy.TemporalJetSup
import NlsGge.InfiniteVolume.Hierarchy.TemporalMixedRegularity
import NlsGge.InfiniteVolume.Hierarchy.TemporalMultilinearCoordinates
import NlsGge.InfiniteVolume.Hierarchy.TemporalPolynomialEvolution
import NlsGge.InfiniteVolume.Hierarchy.TemporalRadiusOneFin
import NlsGge.InfiniteVolume.Hierarchy.TemporalRiccati
import NlsGge.InfiniteVolume.Hierarchy.TemporalRiccatiEvolution
import NlsGge.InfiniteVolume.Hierarchy.TemporalTimeBoxSobolev
import NlsGge.InfiniteVolume.Hierarchy.TemporalWeightedMixed
import NlsGge.InfiniteVolume.Hierarchy.TemporalWeightedWords
import NlsGge.InfiniteVolume.Nls.Interpolation
import NlsGge.InfiniteVolume.Nls.PeriodicLawsFlowConditional
import NlsGge.Final.HI.PathLaw
import NlsGge.Final.Moments.MO14

/-! ===== P3 HI-16 stage 1 (author P3, CP7, 2026-11-24): B1 mixed-jet representation and B2 time-t field law.
B1: for a level path solving every component equation, each ordered mixed jet word is the evaluation of ONE fixed jet
polynomial (independent of the path, the time and the point) at the spatial jets of the time-t slice.  Route: induction on
the word (leftmost letter outermost, `iteratedFDeriv_succ_apply_left'`); a spatial letter is `jetDer`
(`hasDerivAt_eval_jets`), a time letter j is `timeJetDer j` (HI-09 `hasDerivAt_update_eval_jetPoly`, reached through the
coordinate reindexing `Fin (n+1) ≃ Finset.range (n+1)`).
B2: the time-t level-n slice is the IN-HP periodic flow at a finite time vector, so its law under `hierarchyCanonicalLaw`
is `hierarchyCanonicalLaw` (`p2_flowInvarianceInput`).  Helper lemmas only; no target statement is asserted here. -/

section P3HI16Stage1
set_option autoImplicit false
noncomputable section
namespace NlsGge.InfiniteVolume.Hierarchy.P3HI16

open MeasureTheory
open scoped ENNReal NNReal ContDiff

/-! ### B1: the mixed-jet polynomial -/

/-- one letter: the spatial letter `n+1` acts by `jetDer`, a time letter `j ≤ n` by `timeJetDer j` -/
def p3hi16_letterDer (n : ℕ) (i : Fin (n + 2)) (P : JetPoly) : JetPoly :=
  if i.val = n + 1 then jetDer P else TemporalSupport.timeJetDer i.val P

/-- the polynomial of an ordered word (leftmost letter outermost) -/
def p3hi16_wordPoly (n : ℕ) : (k : ℕ) → (Fin k → Fin (n + 2)) → JetPoly
  | 0, _ => MvPolynomial.X (0, false)
  | k + 1, β => p3hi16_letterDer n (β 0) (p3hi16_wordPoly n k (Fin.tail β))

/-- the polynomial of a jet index -/
def p3hi16_mixedJetPoly {n : ℕ} (α : LevelPath.JetIndex n) : JetPoly :=
  p3hi16_wordPoly n α.1 α.2

/-- all component equations of one level path (the level-`n` content of `IsComponentSolution`) -/
def p3hi16_IsLevelSolution {n : ℕ} (f : LevelPath n) : Prop :=
  ∀ (j : Fin (n + 1)) (t : Fin (n + 1) → ℝ) (x : ℝ),
    HasDerivAt (fun s => f.toFun (Function.update t j s, x))
      (hiGenerator j.val (fun y => f.toFun (t, y)) x) (t j)

theorem p3hi16_isLevelSolution_of_component {F : CompatiblePath} (hF : IsComponentSolution F) (n : ℕ) :
    p3hi16_IsLevelSolution (F.val n) :=
  fun j t x => hF n j t x

/-- the coordinate reindexing used to reach the HI-09 joint-solution API -/
def p3hi16_finRangeEquiv (n : ℕ) : Fin (n + 1) ≃ ↥(Finset.range (n + 1)) where
  toFun i := ⟨i.val, Finset.mem_range.2 i.isLt⟩
  invFun s := ⟨s.val, Finset.mem_range.1 s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def p3hi16_reindex {n : ℕ} (f : LevelPath n) : (↥(Finset.range (n + 1)) → ℝ) → ℝ → ℂ :=
  fun s y => f.toFun (s ∘ p3hi16_finRangeEquiv n, y)

theorem p3hi16_reindex_jointSolution {n : ℕ} {f : LevelPath n} (hf : p3hi16_IsLevelSolution f) :
    CP7HI09Probe.IsJointSolution (Finset.range (n + 1)) (p3hi16_reindex f) := by
  refine ⟨?_, fun j t x => ?_⟩
  · have hl : ContDiff ℝ ∞ (fun z : (↥(Finset.range (n + 1)) → ℝ) × ℝ =>
        ((fun i => z.1 (p3hi16_finRangeEquiv n i)), z.2)) :=
      (contDiff_pi.2 fun i => (contDiff_apply ℝ ℝ (p3hi16_finRangeEquiv n i)).comp contDiff_fst).prodMk
        contDiff_snd
    exact f.contDiff.comp hl
  · have h := hf ((p3hi16_finRangeEquiv n).symm j) (t ∘ p3hi16_finRangeEquiv n) x
    have hfun : (fun s => p3hi16_reindex f (Function.update t j s) x) =
        fun s => f.toFun (Function.update (t ∘ p3hi16_finRangeEquiv n) ((p3hi16_finRangeEquiv n).symm j) s, x) := by
      funext s
      have hc : Function.update t j s ∘ p3hi16_finRangeEquiv n =
          Function.update (t ∘ p3hi16_finRangeEquiv n) ((p3hi16_finRangeEquiv n).symm j) s :=
        Function.update_comp_equiv t (p3hi16_finRangeEquiv n) j s
      simp only [p3hi16_reindex, hc]
    rw [hfun]
    exact h

/-- the HI-09 temporal chain rule, transported to the `Fin (n+1)` time coordinates of a level path -/
theorem p3hi16_hasDerivAt_time_eval {n : ℕ} {f : LevelPath n} (hf : p3hi16_IsLevelSolution f)
    (j : Fin (n + 1)) (Q : JetPoly) (t : Fin (n + 1) → ℝ) (x : ℝ) :
    HasDerivAt (fun s => MvPolynomial.eval (jets (fun y => f.toFun (Function.update t j s, y))
        (cf (fun y => f.toFun (Function.update t j s, y))) x) Q)
      (MvPolynomial.eval (jets (fun y => f.toFun (t, y)) (cf (fun y => f.toFun (t, y))) x)
        (TemporalSupport.timeJetDer j.val Q)) (t j) := by
  have h := TemporalSupport.hasDerivAt_update_eval_jetPoly (p3hi16_reindex_jointSolution hf)
    (p3hi16_finRangeEquiv n j) Q (t ∘ (p3hi16_finRangeEquiv n).symm) x
  have hc : ∀ s : ℝ, Function.update (t ∘ (p3hi16_finRangeEquiv n).symm) (p3hi16_finRangeEquiv n j) s ∘
      p3hi16_finRangeEquiv n = Function.update t j s := by
    intro s
    funext i
    simp only [Function.comp_apply, Function.update_apply, Equiv.apply_eq_iff_eq, Equiv.symm_apply_apply]
  have hv : ∀ s : ℝ, p3hi16_reindex f (Function.update (t ∘ (p3hi16_finRangeEquiv n).symm) (p3hi16_finRangeEquiv n j) s) =
      fun y => f.toFun (Function.update t j s, y) := by
    intro s
    funext y
    simp only [p3hi16_reindex, hc s]
  simp only [hv] at h
  exact h

theorem p3hi16_coordinateDirection_time {n : ℕ} (i : Fin (n + 2)) (hb : ¬ i.val = n + 1) (j : Fin (n + 1))
    (hj : j.val = i.val) :
    LevelPath.coordinateDirection i = (Pi.single j (1 : ℝ), (0 : ℝ)) := by
  unfold LevelPath.coordinateDirection
  refine Prod.ext (funext fun k => ?_) ?_
  · show (if i.val = k.val then (1 : ℝ) else 0) = (Pi.single j (1 : ℝ) : Fin (n + 1) → ℝ) k
    by_cases h : i.val = k.val
    · have hkj : k = j := Fin.ext (h.symm.trans hj.symm)
      rw [if_pos h, hkj, Pi.single_eq_same]
    · have hkj : k ≠ j := fun hh => h (by rw [hh, hj])
      rw [if_neg h, Pi.single_eq_of_ne hkj]
  · show (if i.val = n + 1 then (1 : ℝ) else 0) = 0
    rw [if_neg hb]

/-- **B1 (word form)**: every ordered mixed derivative of a level solution is one fixed jet polynomial
evaluated at the spatial jets of its time slice. -/
theorem p3hi16_word_eq_eval {n : ℕ} {f : LevelPath n} (hf : p3hi16_IsLevelSolution f) :
    ∀ (k : ℕ) (β : Fin k → Fin (n + 2)) (z : (Fin (n + 1) → ℝ) × ℝ),
      iteratedFDeriv ℝ k f.toFun z (fun i => LevelPath.coordinateDirection (β i)) =
        MvPolynomial.eval (jets (fun y => f.toFun (z.1, y)) (cf (fun y => f.toFun (z.1, y))) z.2)
          (p3hi16_wordPoly n k β) := by
  intro k
  induction k with
  | zero =>
    intro β z
    obtain ⟨t, x⟩ := z
    rw [iteratedFDeriv_zero_apply]
    simp only [p3hi16_wordPoly, MvPolynomial.eval_X, jets, Bool.false_eq_true, ite_false, iteratedDeriv_zero]
  | succ k ih =>
    intro β z
    obtain ⟨t, x⟩ := z
    have hdiffI := f.contDiff.differentiable_iteratedFDeriv (m := k) (by exact_mod_cast WithTop.coe_lt_top k)
    rw [(hdiffI (t, x)).iteratedFDeriv_succ_apply_left' (m := fun i => LevelPath.coordinateDirection (β i))]
    have he : (fun y => iteratedFDeriv ℝ k f.toFun y (Fin.tail fun i => LevelPath.coordinateDirection (β i))) =
        fun y : (Fin (n + 1) → ℝ) × ℝ => MvPolynomial.eval (jets (fun w => f.toFun (y.1, w))
          (cf (fun w => f.toFun (y.1, w))) y.2) (p3hi16_wordPoly n k (Fin.tail β)) :=
      funext fun y => ih (Fin.tail β) y
    have hD : DifferentiableAt ℝ (fun y : (Fin (n + 1) → ℝ) × ℝ => MvPolynomial.eval (jets (fun w => f.toFun (y.1, w))
          (cf (fun w => f.toFun (y.1, w))) y.2) (p3hi16_wordPoly n k (Fin.tail β))) (t, x) := by
      rw [← he]
      exact hdiffI.continuousMultilinear_apply_const _ (t, x)
    rw [he]
    have hslice : ContDiff ℝ ∞ (fun y => f.toFun (t, y)) := f.contDiff.comp (contDiff_const.prodMk contDiff_id)
    show fderiv ℝ (fun y : (Fin (n + 1) → ℝ) × ℝ => MvPolynomial.eval (jets (fun w => f.toFun (y.1, w))
        (cf (fun w => f.toFun (y.1, w))) y.2) (p3hi16_wordPoly n k (Fin.tail β))) (t, x)
          (LevelPath.coordinateDirection (β 0)) =
      MvPolynomial.eval (jets (fun y => f.toFun (t, y)) (cf (fun y => f.toFun (t, y))) x)
        (p3hi16_letterDer n (β 0) (p3hi16_wordPoly n k (Fin.tail β)))
    by_cases hb : (β 0).val = n + 1
    · have hdir : LevelPath.coordinateDirection (β 0) = ((0 : Fin (n + 1) → ℝ), (1 : ℝ)) := by
        have hl : β 0 = Fin.last (n + 1) := Fin.ext hb
        rw [hl]
        exact LevelPath.coordinateDirection_last
      rw [hdir, p3hi16_letterDer, if_pos hb]
      have h1 := hD.hasFDerivAt.comp_hasDerivAt_of_eq x
        ((hasDerivAt_const x t).prodMk (hasDerivAt_id' x)) rfl
      have h2 := hasDerivAt_eval_jets _ _ hslice (contDiff_cf hslice) (p3hi16_wordPoly n k (Fin.tail β)) x
      exact h1.unique h2
    · have hj : (β 0).val < n + 1 := by have := (β 0).isLt; omega
      obtain ⟨j, hjdef⟩ : ∃ j : Fin (n + 1), j.val = (β 0).val := ⟨⟨(β 0).val, hj⟩, rfl⟩
      rw [p3hi16_coordinateDirection_time (β 0) hb j hjdef, p3hi16_letterDer, if_neg hb, ← hjdef]
      have hy : ((t, x) : (Fin (n + 1) → ℝ) × ℝ) = (Function.update t j (t j), x) := by
        rw [Function.update_eq_self]
      have h1 := hD.hasFDerivAt.comp_hasDerivAt_of_eq (t j)
        ((hasDerivAt_update t j (t j)).prodMk (hasDerivAt_const (t j) x)) hy
      have h2 := p3hi16_hasDerivAt_time_eval hf j (p3hi16_wordPoly n k (Fin.tail β)) t x
      exact h1.unique h2

/-- **B1 (jet-index form)** for any compatible path solving every component equation -/
theorem p3hi16_jet_eq_eval {F : CompatiblePath} (hF : IsComponentSolution F) (n : ℕ)
    (α : LevelPath.JetIndex n) (t : Fin (n + 1) → ℝ) (x : ℝ) :
    (F.val n).jet α (t, x) =
      MvPolynomial.eval (jets (levelSlice F n t) (cf (levelSlice F n t)) x) (p3hi16_mixedJetPoly α) :=
  p3hi16_word_eq_eval (p3hi16_isLevelSolution_of_component hF n) α.1 α.2 (t, x)

/-- **B1 for the IN-HP witness**: the slice is the level-`n` periodic field `pathField L hL n u t` -/
theorem p3hi16_rawJet_eq_eval (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement) (L : ℝ) (hL : 0 < L)
    (u : NlsGge.Signed.Periodic.SmoothPeriodic L) (n : ℕ) (α : LevelPath.JetIndex n)
    (t : Fin (n + 1) → ℝ) (x : ℝ) :
    ((CP7PeriodicLawsRawProbe.rawCompatiblePath hIN L hL u).val n).jet α (t, x) =
      MvPolynomial.eval (jets (CP7PeriodicLawsRawProbe.pathField L hL n u t).val.toFun
        (cf (CP7PeriodicLawsRawProbe.pathField L hL n u t).val.toFun) x) (p3hi16_mixedJetPoly α) :=
  p3hi16_jet_eq_eval (CP7PeriodicLawsRawProbe.rawCompatiblePath_isComponentSolution hIN L hL u) n α t x

/-- measurability of a fixed raw jet (the first AEMeasurable conjunct of form A is its corollary below) -/
theorem p3hi16_measurable_rawJet (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement) (L : ℝ) (hL : 0 < L)
    (n : ℕ) (α : LevelPath.JetIndex n) (z : (Fin (n + 1) → ℝ) × ℝ) :
    Measurable (fun u : NlsGge.Signed.Periodic.SmoothPeriodic L =>
      ((CP7PeriodicLawsRawProbe.rawCompatiblePath hIN L hL u).val n).jet α z) :=
  ((continuous_eval_const z).comp (LevelPath.continuous_jet α)).measurable.comp
    ((CP7HierarchyPeriodicR97.measurable_compatiblePath_iff _).1
      (CP7HierarchyPeriodicR97.measurable_rawCompatiblePath hIN L hL) n)

theorem p3hi16_aemeasurable_rawJet_pow (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement) (L : ℝ) (hL : 0 < L)
    (n : ℕ) (α : LevelPath.JetIndex n) (z : (Fin (n + 1) → ℝ) × ℝ) (r : ℝ)
    (μ : Measure (NlsGge.Signed.Periodic.SmoothPeriodic L)) :
    AEMeasurable (fun u : NlsGge.Signed.Periodic.SmoothPeriodic L =>
      ENNReal.ofReal (‖((CP7PeriodicLawsRawProbe.rawCompatiblePath hIN L hL u).val n).jet α z‖ ^ r)) μ :=
  (ENNReal.measurable_ofReal.comp ((p3hi16_measurable_rawJet hIN L hL n α z).norm.pow_const r)).aemeasurable

/-! ### B2: the time-t field law -/

/-- the finite time vector whose first `n+1` entries are `t` -/
def p3hi16_timesOf {n : ℕ} (t : Fin (n + 1) → ℝ) : FiniteTimes :=
  ⟨fun j => if hj : j < n + 1 then t ⟨j, hj⟩ else 0, by
    show ∃ d : ℕ, ∀ j : ℕ, d < j → _
    exact ⟨n, fun j hj => dif_neg (by omega)⟩⟩

theorem p3hi16_timesOf_supportBound {n : ℕ} (t : Fin (n + 1) → ℝ) :
    FiniteTimes.supportBound (p3hi16_timesOf t) ≤ n :=
  supportBound_le (fun j hj => by
    show (if hj' : j < n + 1 then t ⟨j, hj'⟩ else 0) = 0
    exact dif_neg (by omega))

theorem p3hi16_timesOf_restrict {n : ℕ} (t : Fin (n + 1) → ℝ) :
    (fun i : Fin (n + 1) => (p3hi16_timesOf t).val i.val) = t := by
  funext i
  show (if hj : i.val < n + 1 then t ⟨i.val, hj⟩ else 0) = t i
  exact dif_pos i.isLt

theorem p3hi16_pathField_eq_periodicFlow (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement) (L : ℝ) (hL : 0 < L)
    (n : ℕ) (u : NlsGge.Signed.Periodic.SmoothPeriodic L) (t : Fin (n + 1) → ℝ) :
    CP7PeriodicLawsRawProbe.pathField L hL n u t =
      CP7PeriodicLawsRawProbe.periodicFlow hIN L hL (p3hi16_timesOf t) u := by
  rw [CP7PeriodicLawsRawProbe.periodicFlow_eq hIN L hL (p3hi16_timesOf t) u (p3hi16_timesOf_supportBound t),
    p3hi16_timesOf_restrict]

theorem p3hi16_measurable_timeSlice (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement) (L : ℝ) (hL : 0 < L)
    (n : ℕ) (t : Fin (n + 1) → ℝ) :
    Measurable (fun u : NlsGge.Signed.Periodic.SmoothPeriodic L => CP7PeriodicLawsRawProbe.pathField L hL n u t) := by
  have e : (fun u : NlsGge.Signed.Periodic.SmoothPeriodic L => CP7PeriodicLawsRawProbe.pathField L hL n u t) =
      CP7PeriodicLawsRawProbe.periodicFlow hIN L hL (p3hi16_timesOf t) :=
    funext fun u => p3hi16_pathField_eq_periodicFlow hIN L hL n u t
  rw [e]
  exact CP7HierarchyPeriodicR97.measurable_periodicFlow hIN L hL _

/-- **B2**: the level-`n` field at any joint time `t` has law `hierarchyCanonicalLaw` -/
theorem p3hi16_timeSlice_law (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement) (c : ℕ → ℝ≥0)
    (cminus cplus : ℝ) (hcm : 0 < cminus) (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus)
    (L : ℝ) (hL : 0 < L) (n : ℕ) (t : Fin (n + 1) → ℝ) :
    (hierarchyCanonicalLaw c cminus cplus hcm hc L hL).map
        (fun u => CP7PeriodicLawsRawProbe.pathField L hL n u t) =
      hierarchyCanonicalLaw c cminus cplus hcm hc L hL := by
  have e : (fun u : NlsGge.Signed.Periodic.SmoothPeriodic L => CP7PeriodicLawsRawProbe.pathField L hL n u t) =
      CP7PeriodicLawsRawProbe.periodicFlow hIN L hL (p3hi16_timesOf t) :=
    funext fun u => p3hi16_pathField_eq_periodicFlow hIN L hL n u t
  rw [e]
  exact CP7HierarchyPeriodicR97.p2_flowInvarianceInput hIN c cminus cplus hcm hc L hL _
    (hierarchyCanonicalLaw_spec c cminus cplus hcm hc L hL).1
    (hierarchyCanonicalLaw_spec c cminus cplus hcm hc L hL).2.1 (p3hi16_timesOf t)

/-- B2, integral form -/
theorem p3hi16_lintegral_timeSlice (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement) (c : ℕ → ℝ≥0)
    (cminus cplus : ℝ) (hcm : 0 < cminus) (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus)
    (L : ℝ) (hL : 0 < L) (n : ℕ) (t : Fin (n + 1) → ℝ)
    (G : NlsGge.Signed.Periodic.SmoothPeriodic L → ℝ≥0∞)
    (hG : AEMeasurable G (hierarchyCanonicalLaw c cminus cplus hcm hc L hL)) :
    ∫⁻ u, G (CP7PeriodicLawsRawProbe.pathField L hL n u t) ∂(hierarchyCanonicalLaw c cminus cplus hcm hc L hL) =
      ∫⁻ u, G u ∂(hierarchyCanonicalLaw c cminus cplus hcm hc L hL) := by
  have hlaw := p3hi16_timeSlice_law hIN c cminus cplus hcm hc L hL n t
  have hG' : AEMeasurable G ((hierarchyCanonicalLaw c cminus cplus hcm hc L hL).map
      (fun u => CP7PeriodicLawsRawProbe.pathField L hL n u t)) := by
    rw [hlaw]
    exact hG
  calc ∫⁻ u, G (CP7PeriodicLawsRawProbe.pathField L hL n u t) ∂(hierarchyCanonicalLaw c cminus cplus hcm hc L hL)
      = ∫⁻ v, G v ∂((hierarchyCanonicalLaw c cminus cplus hcm hc L hL).map
          (fun u => CP7PeriodicLawsRawProbe.pathField L hL n u t)) :=
        (lintegral_map' hG' (p3hi16_measurable_timeSlice hIN L hL n t).aemeasurable).symm
    _ = ∫⁻ u, G u ∂(hierarchyCanonicalLaw c cminus cplus hcm hc L hL) := by rw [hlaw]

/-! ### B1 + B2: the reduction consumed by B3 -/

/-- the time-zero jet functional is measurable (it is the raw jet at time zero) -/
theorem p3hi16_aemeasurable_time0 (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement) (L : ℝ) (hL : 0 < L)
    (n : ℕ) (α : LevelPath.JetIndex n) (x r : ℝ) (μ : Measure (NlsGge.Signed.Periodic.SmoothPeriodic L)) :
    AEMeasurable (fun u : NlsGge.Signed.Periodic.SmoothPeriodic L =>
      ENNReal.ofReal (‖MvPolynomial.eval (jets u.val.toFun (cf u.val.toFun) x) (p3hi16_mixedJetPoly α)‖ ^ r)) μ := by
  have e : (fun u : NlsGge.Signed.Periodic.SmoothPeriodic L =>
      ENNReal.ofReal (‖MvPolynomial.eval (jets u.val.toFun (cf u.val.toFun) x) (p3hi16_mixedJetPoly α)‖ ^ r)) =
      fun u => ENNReal.ofReal (‖((CP7PeriodicLawsRawProbe.rawCompatiblePath hIN L hL u).val n).jet α (0, x)‖ ^ r) := by
    funext u
    rw [p3hi16_rawJet_eq_eval hIN L hL u n α 0 x, CP7PeriodicLawsRawProbe.pathField_zero hIN L hL n u]
  rw [e]
  exact p3hi16_aemeasurable_rawJet_pow hIN L hL n α (0, x) r μ

/-- **stage-1 output for B3**: the r-th moment of any mixed jet at any joint time `t` equals the r-th moment, under the
same law, of one fixed jet polynomial evaluated at the spatial jets of the initial field (no extra hypothesis). -/
theorem p3hi16_jetMoment_eq_time0 (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement) (c : ℕ → ℝ≥0)
    (cminus cplus : ℝ) (hcm : 0 < cminus) (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus)
    (L : ℝ) (hL : 0 < L) (n : ℕ) (α : LevelPath.JetIndex n) (t : Fin (n + 1) → ℝ) (x r : ℝ) :
    ∫⁻ u, ENNReal.ofReal (‖((CP7PeriodicLawsRawProbe.rawCompatiblePath hIN L hL u).val n).jet α (t, x)‖ ^ r)
        ∂(hierarchyCanonicalLaw c cminus cplus hcm hc L hL) =
      ∫⁻ u, ENNReal.ofReal (‖MvPolynomial.eval (jets u.val.toFun (cf u.val.toFun) x) (p3hi16_mixedJetPoly α)‖ ^ r)
        ∂(hierarchyCanonicalLaw c cminus cplus hcm hc L hL) := by
  have h1 : (fun u : NlsGge.Signed.Periodic.SmoothPeriodic L =>
      ENNReal.ofReal (‖((CP7PeriodicLawsRawProbe.rawCompatiblePath hIN L hL u).val n).jet α (t, x)‖ ^ r)) =
      fun u => ENNReal.ofReal (‖MvPolynomial.eval (jets (CP7PeriodicLawsRawProbe.pathField L hL n u t).val.toFun
        (cf (CP7PeriodicLawsRawProbe.pathField L hL n u t).val.toFun) x) (p3hi16_mixedJetPoly α)‖ ^ r) := by
    funext u
    rw [p3hi16_rawJet_eq_eval hIN L hL u n α t x]
  rw [h1]
  exact p3hi16_lintegral_timeSlice hIN c cminus cplus hcm hc L hL n t
    (fun v => ENNReal.ofReal (‖MvPolynomial.eval (jets v.val.toFun (cf v.val.toFun) x) (p3hi16_mixedJetPoly α)‖ ^ r))
    (p3hi16_aemeasurable_time0 hIN L hL n α x r _)

end NlsGge.InfiniteVolume.Hierarchy.P3HI16
end
end P3HI16Stage1


/-! ===== P3 HI-16 stage 2 (author P3, CP7, 2026-11-24): B3, the pointwise conjunct of form A.
Route (proof:HI-16, spatial jets at fixed time): `p3hi16_jetMoment_eq_time0` (stage 1: B1 + B2) reduces to the
time-zero polynomial `eval P_α (jets u x)`; `finite_family_jet_bound` gives `|eval P_α| ≤ C₀ (1 + Σ_{a≤A} |∂^a u(x)|)^M`;
`x^{Mr} ≤ x^{2q}` for `x ≥ 1`, `2q ≥ Mr`, and the finite power-mean inequality; MO-14 clause 2 at `positiveFactorialFour c`
(`p2_positiveFactorialFour_admissible`) supplies integrability FIRST and then the uniform bounds `E|∂^a u(x)|^{2q} ≤ C_a`
(Bochner), converted to the lintegral by `ofReal_integral_eq_lintegral_ofReal`.  The constant is chosen before L, t, x. -/

section P3HI16Stage2
set_option autoImplicit false
noncomputable section
namespace NlsGge.InfiniteVolume.Hierarchy.P3HI16

open MeasureTheory
open scoped ENNReal NNReal ContDiff

/-- finite power-mean bound: `(1 + Σ_{a≤A} d_a)^{2q} ≤ (A+2)^{2q-1} (1 + Σ_{a≤A} d_a^{2q})` -/
theorem p3hi16_onePlusSum_pow_le (A q : ℕ) (hq1 : 1 ≤ q) (d : ℕ → ℝ) (hd : ∀ a, 0 ≤ d a) :
    (1 + ∑ a ∈ Finset.range (A + 1), d a) ^ (2 * q) ≤
      ((A + 2 : ℕ) : ℝ) ^ (2 * q - 1) * (1 + ∑ a ∈ Finset.range (A + 1), d a ^ (2 * q)) := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 2 * q = N + 1 := ⟨2 * q - 1, by omega⟩
  have hN' : 2 * q - 1 = N := by omega
  rw [hN', hN]
  let g : ℕ → ℝ := fun i => if i = 0 then 1 else d (i - 1)
  have hg0 : ∀ i ∈ Finset.range (A + 2), 0 ≤ g i := by
    intro i _
    show 0 ≤ (if i = 0 then (1 : ℝ) else d (i - 1))
    split_ifs
    · exact zero_le_one
    · exact hd _
  have hgs : ∀ i : ℕ, g (i + 1) = d i := by
    intro i
    show (if i + 1 = 0 then (1 : ℝ) else d (i + 1 - 1)) = d i
    rw [if_neg (Nat.succ_ne_zero i), Nat.add_sub_cancel]
  have hgz : g 0 = 1 := by
    show (if (0 : ℕ) = 0 then (1 : ℝ) else d (0 - 1)) = 1
    rw [if_pos rfl]
  have hsum1 : ∑ i ∈ Finset.range (A + 2), g i = 1 + ∑ a ∈ Finset.range (A + 1), d a := by
    rw [Finset.sum_range_succ', hgz]
    simp only [hgs]
    ring
  have hsum2 : ∑ i ∈ Finset.range (A + 2), g i ^ (N + 1) = 1 + ∑ a ∈ Finset.range (A + 1), d a ^ (N + 1) := by
    rw [Finset.sum_range_succ', hgz, one_pow]
    simp only [hgs]
    ring
  have h := pow_sum_le_card_mul_sum_pow hg0 N
  rw [hsum1, hsum2, Finset.card_range] at h
  exact h

/-- the pointwise real inequality used inside the expectation -/
theorem p3hi16_rpow_bound (A M : ℕ) (C0 r : ℝ) (hC0 : 0 ≤ C0) (hr : 0 < r) (q : ℕ) (hq1 : 1 ≤ q)
    (hq : (M : ℝ) * r ≤ 2 * (q : ℝ)) (e : ℝ) (d : ℕ → ℝ) (hd : ∀ a, 0 ≤ d a) (he : 0 ≤ e)
    (hb : e ≤ C0 * (1 + ∑ a ∈ Finset.range (A + 1), d a) ^ M) :
    e ^ r ≤ C0 ^ r * ((A + 2 : ℕ) : ℝ) ^ (2 * q - 1) * (1 + ∑ a ∈ Finset.range (A + 1), d a ^ (2 * q)) := by
  have hS : 0 ≤ ∑ a ∈ Finset.range (A + 1), d a := Finset.sum_nonneg fun a _ => hd a
  have h1 : (1 : ℝ) ≤ 1 + ∑ a ∈ Finset.range (A + 1), d a := by linarith
  have h0 : (0 : ℝ) ≤ 1 + ∑ a ∈ Finset.range (A + 1), d a := by linarith
  have hexp : (M : ℝ) * r ≤ ((2 * q : ℕ) : ℝ) := by push_cast; linarith
  calc e ^ r ≤ (C0 * (1 + ∑ a ∈ Finset.range (A + 1), d a) ^ M) ^ r := Real.rpow_le_rpow he hb hr.le
    _ = C0 ^ r * ((1 + ∑ a ∈ Finset.range (A + 1), d a) ^ M) ^ r := Real.mul_rpow hC0 (pow_nonneg h0 M)
    _ = C0 ^ r * (1 + ∑ a ∈ Finset.range (A + 1), d a) ^ ((M : ℝ) * r) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
    _ ≤ C0 ^ r * (1 + ∑ a ∈ Finset.range (A + 1), d a) ^ (((2 * q : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 hexp) (Real.rpow_nonneg hC0 r)
    _ = C0 ^ r * (1 + ∑ a ∈ Finset.range (A + 1), d a) ^ (2 * q) := by rw [Real.rpow_natCast]
    _ ≤ C0 ^ r * (((A + 2 : ℕ) : ℝ) ^ (2 * q - 1) * (1 + ∑ a ∈ Finset.range (A + 1), d a ^ (2 * q))) :=
        mul_le_mul_of_nonneg_left (p3hi16_onePlusSum_pow_le A q hq1 d hd) (Real.rpow_nonneg hC0 r)
    _ = C0 ^ r * ((A + 2 : ℕ) : ℝ) ^ (2 * q - 1) * (1 + ∑ a ∈ Finset.range (A + 1), d a ^ (2 * q)) := by ring

/-- **B3: the pointwise conjunct of HI-16 form A** (hIN-conditional, same quantifier order: the constant `C` is chosen
after `hIN c cminus cplus hcm hc n α r` and before `L hL t x`). -/
theorem p3hi16_pointwise (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement) (c : ℕ → ℝ≥0) (cminus cplus : ℝ)
    (hcm : 0 < cminus) (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus)
    (n : ℕ) (α : LevelPath.JetIndex n) (r : ℝ) (hr : 0 < r) :
    ∃ C : ℝ, ∀ (L : ℝ) (hL : 0 < L), 1 ≤ L → ∀ (t : Fin (n + 1) → ℝ) (x : ℝ),
      AEMeasurable (fun u : NlsGge.Signed.Periodic.SmoothPeriodic L => ENNReal.ofReal
        (‖((CP7PeriodicLawsRawProbe.rawCompatiblePath hIN L hL u).val n).jet α (t, x)‖ ^ r))
          (hierarchyCanonicalLaw c cminus cplus hcm hc L hL) ∧
      ∫⁻ u, ENNReal.ofReal (‖((CP7PeriodicLawsRawProbe.rawCompatiblePath hIN L hL u).val n).jet α (t, x)‖ ^ r)
          ∂(hierarchyCanonicalLaw c cminus cplus hcm hc L hL) ≤ ENNReal.ofReal C := by
  obtain ⟨A, M, C0, hC0, hbound⟩ :=
    TemporalSupport.finite_family_jet_bound ({()} : Finset Unit) (fun _ => p3hi16_mixedJetPoly α)
  obtain ⟨q, hqdef⟩ : ∃ q : ℕ, q = ⌈(M : ℝ) * r⌉₊ + 1 := ⟨_, rfl⟩
  have hq1 : 1 ≤ q := by omega
  have hq : (M : ℝ) * r ≤ 2 * (q : ℝ) := by
    have hc1 := Nat.le_ceil ((M : ℝ) * r)
    have hc0 : (0 : ℝ) ≤ (⌈(M : ℝ) * r⌉₊ : ℝ) := Nat.cast_nonneg _
    have hq' : (q : ℝ) = (⌈(M : ℝ) * r⌉₊ : ℝ) + 1 := by rw [hqdef]; push_cast; ring
    linarith
  have hadm := CP7HierarchyPeriodicR97.p2_positiveFactorialFour_admissible c cminus cplus hcm hc
  have hmo : ∀ a : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (L : ℝ) (hL : 0 < L), 1 ≤ L → ∀ x : ℝ,
        Integrable (fun u : NlsGge.Signed.Periodic.SmoothPeriodic L => ‖iteratedDeriv a u.val.toFun x‖ ^ (2 * q))
          (hierarchyCanonicalLaw c cminus cplus hcm hc L hL) ∧
        (∫ u : NlsGge.Signed.Periodic.SmoothPeriodic L, ‖iteratedDeriv a u.val.toFun x‖ ^ (2 * q)
          ∂(hierarchyCanonicalLaw c cminus cplus hcm hc L hL)) ≤ C := fun a =>
    NlsGge.InfiniteVolume.Moments.period_independent_derivative_moments.2 4 1 (by norm_num) one_pos
      (CP7HierarchyPeriodicR97.positiveFactorialFour c) hadm
      (fun L hL => hierarchyCanonicalLaw c cminus cplus hcm hc L hL)
      (fun L hL => (hierarchyCanonicalLaw_spec c cminus cplus hcm hc L hL).1)
      (fun L hL => (hierarchyCanonicalLaw_spec c cminus cplus hcm hc L hL).2.1) a q hq1
  choose Cm hCm0 hCm using hmo
  refine ⟨C0 ^ r * ((A + 2 : ℕ) : ℝ) ^ (2 * q - 1) * (1 + ∑ a ∈ Finset.range (A + 1), Cm a),
    fun L hL hL1 t x => ⟨p3hi16_aemeasurable_rawJet_pow hIN L hL n α (t, x) r _, ?_⟩⟩
  rw [p3hi16_jetMoment_eq_time0 hIN c cminus cplus hcm hc L hL n α t x r]
  haveI : IsProbabilityMeasure (hierarchyCanonicalLaw c cminus cplus hcm hc L hL) :=
    (hierarchyCanonicalLaw_spec c cminus cplus hcm hc L hL).1
  have hK : 0 ≤ C0 ^ r * ((A + 2 : ℕ) : ℝ) ^ (2 * q - 1) :=
    mul_nonneg (Real.rpow_nonneg hC0 r) (pow_nonneg (Nat.cast_nonneg _) _)
  -- integrability first
  have hsumint : Integrable (fun u : NlsGge.Signed.Periodic.SmoothPeriodic L =>
      ∑ a ∈ Finset.range (A + 1), ‖iteratedDeriv a u.val.toFun x‖ ^ (2 * q))
        (hierarchyCanonicalLaw c cminus cplus hcm hc L hL) :=
    integrable_finsetSum (Finset.range (A + 1))
      (f := fun a (u : NlsGge.Signed.Periodic.SmoothPeriodic L) => ‖iteratedDeriv a u.val.toFun x‖ ^ (2 * q))
      (fun a _ => (hCm a L hL hL1 x).1)
  have honeint : Integrable (fun u : NlsGge.Signed.Periodic.SmoothPeriodic L =>
      1 + ∑ a ∈ Finset.range (A + 1), ‖iteratedDeriv a u.val.toFun x‖ ^ (2 * q))
        (hierarchyCanonicalLaw c cminus cplus hcm hc L hL) :=
    (integrable_const (1 : ℝ)).add hsumint
  have hGint : Integrable (fun u : NlsGge.Signed.Periodic.SmoothPeriodic L =>
      C0 ^ r * ((A + 2 : ℕ) : ℝ) ^ (2 * q - 1) *
        (1 + ∑ a ∈ Finset.range (A + 1), ‖iteratedDeriv a u.val.toFun x‖ ^ (2 * q)))
        (hierarchyCanonicalLaw c cminus cplus hcm hc L hL) :=
    honeint.const_mul _
  have hG0 : ∀ u : NlsGge.Signed.Periodic.SmoothPeriodic L, 0 ≤ C0 ^ r * ((A + 2 : ℕ) : ℝ) ^ (2 * q - 1) *
      (1 + ∑ a ∈ Finset.range (A + 1), ‖iteratedDeriv a u.val.toFun x‖ ^ (2 * q)) := fun u =>
    mul_nonneg hK (add_nonneg zero_le_one (Finset.sum_nonneg fun a _ => pow_nonneg (norm_nonneg _) _))
  have hpt : ∀ u : NlsGge.Signed.Periodic.SmoothPeriodic L,
      ENNReal.ofReal (‖MvPolynomial.eval (jets u.val.toFun (cf u.val.toFun) x) (p3hi16_mixedJetPoly α)‖ ^ r) ≤
        ENNReal.ofReal (C0 ^ r * ((A + 2 : ℕ) : ℝ) ^ (2 * q - 1) *
          (1 + ∑ a ∈ Finset.range (A + 1), ‖iteratedDeriv a u.val.toFun x‖ ^ (2 * q))) := fun u =>
    ENNReal.ofReal_le_ofReal (p3hi16_rpow_bound A M C0 r hC0 hr q hq1 hq _
      (fun a => ‖iteratedDeriv a u.val.toFun x‖) (fun a => norm_nonneg _) (norm_nonneg _)
      (hbound u.val.toFun (NlsGge.Signed.Periodic.smoothPeriodic_contDiff L u) x () (Finset.mem_singleton_self _)))
  have hint_eq : ∫ u, C0 ^ r * ((A + 2 : ℕ) : ℝ) ^ (2 * q - 1) *
      (1 + ∑ a ∈ Finset.range (A + 1), ‖iteratedDeriv a u.val.toFun x‖ ^ (2 * q))
        ∂(hierarchyCanonicalLaw c cminus cplus hcm hc L hL) =
      C0 ^ r * ((A + 2 : ℕ) : ℝ) ^ (2 * q - 1) *
        (1 + ∑ a ∈ Finset.range (A + 1), ∫ u, ‖iteratedDeriv a u.val.toFun x‖ ^ (2 * q)
          ∂(hierarchyCanonicalLaw c cminus cplus hcm hc L hL)) := by
    rw [integral_const_mul, integral_add (integrable_const (1 : ℝ)) hsumint,
      integral_finsetSum (Finset.range (A + 1)) (fun a _ => (hCm a L hL hL1 x).1), integral_const]
    simp
  calc ∫⁻ u, ENNReal.ofReal (‖MvPolynomial.eval (jets u.val.toFun (cf u.val.toFun) x) (p3hi16_mixedJetPoly α)‖ ^ r)
        ∂(hierarchyCanonicalLaw c cminus cplus hcm hc L hL)
      ≤ ∫⁻ u, ENNReal.ofReal (C0 ^ r * ((A + 2 : ℕ) : ℝ) ^ (2 * q - 1) *
          (1 + ∑ a ∈ Finset.range (A + 1), ‖iteratedDeriv a u.val.toFun x‖ ^ (2 * q)))
            ∂(hierarchyCanonicalLaw c cminus cplus hcm hc L hL) := lintegral_mono hpt
    _ = ENNReal.ofReal (∫ u, C0 ^ r * ((A + 2 : ℕ) : ℝ) ^ (2 * q - 1) *
          (1 + ∑ a ∈ Finset.range (A + 1), ‖iteratedDeriv a u.val.toFun x‖ ^ (2 * q))
            ∂(hierarchyCanonicalLaw c cminus cplus hcm hc L hL)) :=
        (ofReal_integral_eq_lintegral_ofReal hGint (Filter.Eventually.of_forall hG0)).symm
    _ ≤ ENNReal.ofReal (C0 ^ r * ((A + 2 : ℕ) : ℝ) ^ (2 * q - 1) * (1 + ∑ a ∈ Finset.range (A + 1), Cm a)) := by
        apply ENNReal.ofReal_le_ofReal
        rw [hint_eq]
        exact mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (Finset.sum_le_sum fun a _ => (hCm a L hL hL1 x).2)) hK

end NlsGge.InfiniteVolume.Hierarchy.P3HI16
end
end P3HI16Stage2

-- ===== BEGIN wiring section of p3-hi16/P3HI16Wiring.lean (verbatim) =====


-- ##### P3HI16 BEGIN WIRING #####
section P3HI16Wiring
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.Hierarchy NlsGge.Signed NlsGge.Signed.Periodic
open NlsGge.Signed.Periodic.CP7FP01Probe
open NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsR96 NlsGge.InfiniteVolume.Hierarchy.CP7HierarchyPeriodicR97
namespace NlsGge.InfiniteVolume.Hierarchy.P3HI16

/-- Form B = the approved HI-16 rev2 statement body (p1-stmt/v2/parts/hi16_stmt_v2.lean b0ca0b1c), verbatim. -/
def HI16FormB : Prop :=
    ∀ (c : ℕ → ℝ≥0) (cminus cplus : ℝ), 0 < cminus → (∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) →
    ∀ Ψ : (L : ℝ) → 0 < L → SmoothPeriodic L → CompatiblePath,
      (∀ (L : ℝ) (hL : 0 < L), ∃ hper : ∀ u, Ψ L hL u ∈ periodicPathSet L,
        ∀ u : SmoothPeriodic L, rawOfPeriodicPath L ⟨Ψ L hL u, hper u⟩ = fun n t => rawPathL2 L n u t) →
    ∀ μ : (L : ℝ) → 0 < L → Measure (SmoothPeriodic L),
      (∀ (L : ℝ) (hL : 0 < L), IsProbabilityMeasure (μ L hL)) →
      (∀ (L : ℝ) (hL : 0 < L), IsFourierCanonicalLimit (positiveFactorialFour c) L hL (μ L hL)) →
    ∀ (n : ℕ) (α : LevelPath.JetIndex n) (r : ℝ), 0 < r →
      (∃ C : ℝ, ∀ (L : ℝ) (hL : 0 < L), 1 ≤ L → ∀ (t : Fin (n + 1) → ℝ) (x : ℝ),
        AEMeasurable (fun u : SmoothPeriodic L => ENNReal.ofReal (‖((Ψ L hL u).val n).jet α (t, x)‖ ^ r)) (μ L hL) ∧
        ∫⁻ u, ENNReal.ofReal (‖((Ψ L hL u).val n).jet α (t, x)‖ ^ r) ∂(μ L hL) ≤ ENNReal.ofReal C) ∧
      (∀ a b : Fin (n + 1) → ℝ, a ≤ b → ∃ C : ℝ, ∀ (L : ℝ) (hL : 0 < L), 1 ≤ L → ∀ k : ℤ,
        AEMeasurable (fun u : SmoothPeriodic L => ⨆ t ∈ Icc a b, ⨆ x ∈ Icc (k : ℝ) (k + 1),
          ENNReal.ofReal (‖((Ψ L hL u).val n).jet α (t, x)‖ ^ r)) (μ L hL) ∧
        ∫⁻ u, (⨆ t ∈ Icc a b, ⨆ x ∈ Icc (k : ℝ) (k + 1),
          ENNReal.ofReal (‖((Ψ L hL u).val n).jet α (t, x)‖ ^ r)) ∂(μ L hL) ≤ ENNReal.ofReal C)

/-- Form A (R40 v2 shape): `∀ hIN c cminus cplus hcm hc n α r, 0 < r → …` over `rawCompatiblePath hIN` and
`hierarchyCanonicalLaw`; obtained from form B by deleting the Ψ/μ binders and substituting (mechanical). -/
def HI16FormA : Prop :=
    ∀ (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement) (c : ℕ → ℝ≥0) (cminus cplus : ℝ) (hcm : 0 < cminus)
      (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus),
    ∀ (n : ℕ) (α : LevelPath.JetIndex n) (r : ℝ), 0 < r →
      (∃ C : ℝ, ∀ (L : ℝ) (hL : 0 < L), 1 ≤ L → ∀ (t : Fin (n + 1) → ℝ) (x : ℝ),
        AEMeasurable (fun u : SmoothPeriodic L => ENNReal.ofReal (‖((CP7PeriodicLawsRawProbe.rawCompatiblePath hIN L hL u).val n).jet α (t, x)‖ ^ r)) (hierarchyCanonicalLaw c cminus cplus hcm hc L hL) ∧
        ∫⁻ u, ENNReal.ofReal (‖((CP7PeriodicLawsRawProbe.rawCompatiblePath hIN L hL u).val n).jet α (t, x)‖ ^ r) ∂(hierarchyCanonicalLaw c cminus cplus hcm hc L hL) ≤ ENNReal.ofReal C) ∧
      (∀ a b : Fin (n + 1) → ℝ, a ≤ b → ∃ C : ℝ, ∀ (L : ℝ) (hL : 0 < L), 1 ≤ L → ∀ k : ℤ,
        AEMeasurable (fun u : SmoothPeriodic L => ⨆ t ∈ Icc a b, ⨆ x ∈ Icc (k : ℝ) (k + 1),
          ENNReal.ofReal (‖((CP7PeriodicLawsRawProbe.rawCompatiblePath hIN L hL u).val n).jet α (t, x)‖ ^ r)) (hierarchyCanonicalLaw c cminus cplus hcm hc L hL) ∧
        ∫⁻ u, (⨆ t ∈ Icc a b, ⨆ x ∈ Icc (k : ℝ) (k + 1),
          ENNReal.ofReal (‖((CP7PeriodicLawsRawProbe.rawCompatiblePath hIN L hL u).val n).jet α (t, x)‖ ^ r)) ∂(hierarchyCanonicalLaw c cminus cplus hcm hc L hL) ≤ ENNReal.ofReal C)

/-- Form B implies form A (packaging by `rawCompatiblePath_mem` / `rawOfPeriodicPath_rawPeriodicPath`; the law
hypotheses by `hierarchyCanonicalLaw_spec`). -/
theorem hi16_formA_of_formB (hB : HI16FormB) : HI16FormA := by
  intro hIN c cminus cplus hcm hc n α r hr
  exact hB c cminus cplus hcm hc (fun L hL => CP7PeriodicLawsRawProbe.rawCompatiblePath hIN L hL)
    (fun L hL => ⟨rawCompatiblePath_mem hIN L hL, rawOfPeriodicPath_rawPeriodicPath hIN L hL⟩)
    (fun L hL => hierarchyCanonicalLaw c cminus cplus hcm hc L hL)
    (fun L hL => (hierarchyCanonicalLaw_spec c cminus cplus hcm hc L hL).1)
    (fun L hL => (hierarchyCanonicalLaw_spec c cminus cplus hcm hc L hL).2.1) n α r hr

/-- Conversely, under one IN-BIRKHOFF witness, form A gives form B: every packaged `Ψ` is `rawCompatiblePath hIN`
(`rawOfPeriodicPath_injective`) and every FP-01 law family is `hierarchyCanonicalLaw` (uniqueness). -/
theorem hi16_formB_of_formA (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement) (hA : HI16FormA) : HI16FormB := by
  intro c cminus cplus hcm hc Ψ hΨ μ hμ1 hμ2 n α r hr
  have hΨe : Ψ = fun L hL => CP7PeriodicLawsRawProbe.rawCompatiblePath hIN L hL := by
    funext L hL u
    obtain ⟨hper, h⟩ := hΨ L hL
    exact congrArg Subtype.val (rawOfPeriodicPath_injective L hL
      ((h u).trans (rawOfPeriodicPath_rawPeriodicPath hIN L hL u).symm))
  have hμe : μ = fun L hL => hierarchyCanonicalLaw c cminus cplus hcm hc L hL := by
    funext L hL
    exact (hierarchyCanonicalLaw_spec c cminus cplus hcm hc L hL).2.2 (μ L hL) (hμ1 L hL) (hμ2 L hL)
  subst hΨe hμe
  exact hA hIN c cminus cplus hcm hc n α r hr

end NlsGge.InfiniteVolume.Hierarchy.P3HI16
end
end P3HI16Wiring
-- ##### P3HI16 END WIRING #####

-- ===== END wiring section =====

/-! ===== P3 HI-16 stage 3 (author P3, CP7, 2026-11-24): B4 (box-supremum conjunct) and ASSEMBLY of HI16FormA.
B4 route (proof:HI-16): on the closed box `[a,b] × [k,k+1]`, the HI-10 compact Sobolev inequality
(`TimeBoxSupport.exists_uniform_time_box_sobolev`, `n+2` real variables, order `n+2`, translated box, constant chosen
before the field) bounds `|∂^α f_n|²` by finitely many box integrals of `|∂^{v·α} f_n|²`, every `v·α` again a jet word
(`wordDerivative` composition); then `z^r ≤ 1 + z^{2m}`, finite power means, Jensen on the box
(`ConvexOn.map_set_average_le`), Tonelli (`lintegral_lintegral_swap`), and the B3 bound `p3hi16_pointwise` for each
word at exponent `2m`.  Measurability of the uncountable supremum: it is a lower-semicontinuous function of the level
path (supremum of continuous evaluations, `lowerSemicontinuous_iSup`) composed with the measurable witness. -/

section P3HI16Stage3
set_option autoImplicit false
noncomputable section
namespace NlsGge.InfiniteVolume.Hierarchy.P3HI16

open MeasureTheory
open scoped ENNReal NNReal ContDiff

/-! ### jet words and the box coordinates -/

/-- the concatenated word `v · α` (new letters outermost) -/
def p3hi16_wordCat {n r : ℕ} (v : Fin r → Fin (n + 2)) (α : LevelPath.JetIndex n) : LevelPath.JetIndex n :=
  ⟨(List.ofFn v ++ List.ofFn α.2).length, fun i => (List.ofFn v ++ List.ofFn α.2).get i⟩

theorem p3hi16_jet_eq_word {n : ℕ} (P : LevelPath n) (α : LevelPath.JetIndex n) :
    (fun z => P.jet α z) = TemporalSupport.wordDerivative (LevelPath.coordinateDirection (n := n))
      (List.ofFn α.2) P.toFun :=
  funext fun z => (TemporalSupport.wordDerivative_ofFn (LevelPath.coordinateDirection (n := n)) P.contDiff
    α.1 α.2 z).symm

theorem p3hi16_contDiff_jet {n : ℕ} (P : LevelPath n) (α : LevelPath.JetIndex n) :
    ContDiff ℝ ∞ (fun z => P.jet α z) := by
  rw [p3hi16_jet_eq_word]
  exact TemporalSupport.contDiff_wordDerivative _ _ P.contDiff

/-- a mixed derivative of a jet is the jet of the concatenated word -/
theorem p3hi16_iteratedFDeriv_jet {n : ℕ} (P : LevelPath n) (α : LevelPath.JetIndex n) (r : ℕ)
    (v : Fin r → Fin (n + 2)) (z : (Fin (n + 1) → ℝ) × ℝ) :
    iteratedFDeriv ℝ r (fun z => P.jet α z) z (fun i => LevelPath.coordinateDirection (v i)) =
      P.jet (p3hi16_wordCat v α) z := by
  rw [p3hi16_jet_eq_word, ← TemporalSupport.wordDerivative_ofFn (LevelPath.coordinateDirection (n := n))
    (TemporalSupport.contDiff_wordDerivative (LevelPath.coordinateDirection (n := n)) (List.ofFn α.2) P.contDiff) r v z]
  have happ : TemporalSupport.wordDerivative (LevelPath.coordinateDirection (n := n)) (List.ofFn v)
      (TemporalSupport.wordDerivative (LevelPath.coordinateDirection (n := n)) (List.ofFn α.2) P.toFun) =
      TemporalSupport.wordDerivative (LevelPath.coordinateDirection (n := n)) (List.ofFn v ++ List.ofFn α.2)
        P.toFun := by
    unfold TemporalSupport.wordDerivative
    rw [List.foldr_append]
  rw [happ]
  exact TemporalSupport.wordDerivative_eq_iteratedFDeriv (LevelPath.coordinateDirection (n := n)) _ P.contDiff z

/-- the linear identification of `ℝ^{n+2}` with (times, space) -/
def p3hi16_Lc (n : ℕ) : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) × ℝ :=
  (ContinuousLinearMap.pi fun i : Fin (n + 1) =>
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 2) => ℝ) (Fin.castSucc i)).prod
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 2) => ℝ) (Fin.last (n + 1)))

theorem p3hi16_Lc_single {n : ℕ} (j : Fin (n + 2)) :
    p3hi16_Lc n (Pi.single j 1) = LevelPath.coordinateDirection j := by
  refine Prod.ext (funext fun i => ?_) ?_
  · show (Pi.single j (1 : ℝ) : Fin (n + 2) → ℝ) (Fin.castSucc i) = (if j.val = i.val then (1 : ℝ) else 0)
    by_cases h : j.val = i.val
    · have hj : Fin.castSucc i = j := Fin.ext (by rw [Fin.coe_castSucc]; exact h.symm)
      rw [hj, Pi.single_eq_same, if_pos h]
    · have hj : Fin.castSucc i ≠ j := fun hh => h (by rw [← hh, Fin.coe_castSucc])
      rw [Pi.single_eq_of_ne hj, if_neg h]
  · show (Pi.single j (1 : ℝ) : Fin (n + 2) → ℝ) (Fin.last (n + 1)) = (if j.val = n + 1 then (1 : ℝ) else 0)
    by_cases h : j.val = n + 1
    · have hj : Fin.last (n + 1) = j := Fin.ext (by rw [Fin.val_last]; exact h.symm)
      rw [hj, Pi.single_eq_same, if_pos h]
    · have hj : Fin.last (n + 1) ≠ j := fun hh => h (by rw [← hh, Fin.val_last])
      rw [Pi.single_eq_of_ne hj, if_neg h]

/-- box-coordinate derivatives of a translated jet are jets of concatenated words -/
theorem p3hi16_shift_deriv {n : ℕ} (P : LevelPath n) (α : LevelPath.JetIndex n) (p0 : (Fin (n + 1) → ℝ) × ℝ)
    (r : ℕ) (v : Fin r → Fin (n + 2)) (y : Fin (n + 2) → ℝ) :
    iteratedFDeriv ℝ r (fun y : Fin (n + 2) → ℝ => P.jet α (p3hi16_Lc n y + p0)) y (fun i => Pi.single (v i) 1) =
      P.jet (p3hi16_wordCat v α) (p3hi16_Lc n y + p0) := by
  have hc : ContDiff ℝ ∞ (fun w : (Fin (n + 1) → ℝ) × ℝ => P.jet α (w + p0)) :=
    (p3hi16_contDiff_jet P α).comp (contDiff_id.add contDiff_const)
  have h := (p3hi16_Lc n).iteratedFDeriv_comp_right hc y (i := r) (by exact_mod_cast le_top)
  have h2 := congrArg (fun D : ContinuousMultilinearMap ℝ (fun _ : Fin r => Fin (n + 2) → ℝ) ℂ =>
    D (fun i => Pi.single (v i) 1)) h
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_comp_add_right,
    p3hi16_Lc_single] at h2
  exact h2.trans (p3hi16_iteratedFDeriv_jet P α r v _)

/-- the HI-10 compact Sobolev inequality on the translated box `[a,b] × [k,k+1]` (constant before `P, α, k`) -/
theorem p3hi16_box_sobolev (n : ℕ) (a b : Fin (n + 1) → ℝ) (hab : a ≤ b) :
    ∃ T Cs : ℝ, 1 ≤ T ∧ 0 < Cs ∧ ∀ (P : LevelPath n) (α : LevelPath.JetIndex n) (k : ℤ)
      (t : Fin (n + 1) → ℝ) (x : ℝ), t ∈ Set.Icc a b → x ∈ Set.Icc (k : ℝ) (k + 1) →
      ‖P.jet α (t, x)‖ ^ 2 ≤ Cs * ∑ r ∈ Finset.range (n + 2 + 1), ∑ v : Fin r → Fin (n + 2),
        ∫ y in Set.Icc (fun _ : Fin (n + 2) => -T - 1) (fun _ => T + 1),
          ‖P.jet (p3hi16_wordCat v α) (p3hi16_Lc n y + (a, (k : ℝ)))‖ ^ 2 := by
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = 1 + ∑ i, (b i - a i) := ⟨_, rfl⟩
  have hsum0 : 0 ≤ ∑ i, (b i - a i) := Finset.sum_nonneg fun i _ => sub_nonneg.2 (hab i)
  have hT : 1 ≤ T := by rw [hTdef]; linarith
  have hbi : ∀ i, b i - a i ≤ T := fun i => by
    have := Finset.single_le_sum (f := fun i => b i - a i) (fun j _ => sub_nonneg.2 (hab j)) (Finset.mem_univ i)
    rw [hTdef]
    linarith
  have hs : (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 2))) : ℝ) < 2 * ((n + 2 : ℕ) : ℝ) := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
    push_cast
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  obtain ⟨Cs, hCs, hsob⟩ := TimeBoxSupport.exists_uniform_time_box_sobolev (Fin (n + 2)) T hT (n + 2) hs
  refine ⟨T, Cs, hT, hCs, fun P α k t x ht hx => ?_⟩
  obtain ⟨y0, hy0⟩ : ∃ y0 : Fin (n + 2) → ℝ,
      y0 = Fin.snoc (α := fun _ => ℝ) (fun i => t i - a i) (x - k) := ⟨_, rfl⟩
  have hpt : p3hi16_Lc n y0 + (a, (k : ℝ)) = (t, x) := by
    refine Prod.ext (funext fun i => ?_) ?_
    · show y0 (Fin.castSucc i) + a i = t i
      simp only [hy0, Fin.snoc_castSucc]
      ring
    · show y0 (Fin.last (n + 1)) + (k : ℝ) = x
      simp only [hy0, Fin.snoc_last]
      ring
  have hmem : y0 ∈ Set.Icc (fun _ : Fin (n + 2) => -T) (fun _ => T) := by
    rw [Set.mem_Icc, Pi.le_def, Pi.le_def]
    refine ⟨fun j => ?_, fun j => ?_⟩
    · refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [hy0, Fin.snoc_last]
        linarith [hx.1]
      · simp only [hy0, Fin.snoc_castSucc]
        linarith [ht.1 i, ht.2 i, hbi i]
    · refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [hy0, Fin.snoc_last]
        linarith [hx.2]
      · simp only [hy0, Fin.snoc_castSucc]
        linarith [ht.1 i, ht.2 i, hbi i]
  have hf : ContDiff ℝ ∞ (fun y : Fin (n + 2) → ℝ => P.jet α (p3hi16_Lc n y + (a, (k : ℝ)))) :=
    (p3hi16_contDiff_jet P α).comp ((p3hi16_Lc n).contDiff.add contDiff_const)
  have h := hsob ℂ (fun y : Fin (n + 2) → ℝ => P.jet α (p3hi16_Lc n y + (a, (k : ℝ)))) hf y0 hmem
  calc ‖P.jet α (t, x)‖ ^ 2 = ‖P.jet α (p3hi16_Lc n y0 + (a, (k : ℝ)))‖ ^ 2 := by rw [hpt]
    _ ≤ _ := h
    _ = _ := by simp_rw [p3hi16_shift_deriv P α (a, (k : ℝ))]

/-! ### elementary inequalities -/

theorem p3hi16_rpow_le_one_add (z r : ℝ) (hz : 0 ≤ z) (hr : 0 < r) (m : ℕ) (hrm : r ≤ 2 * ((m : ℝ) + 1)) :
    z ^ r ≤ 1 + (z ^ 2) ^ (m + 1) := by
  have hp : 0 ≤ (z ^ 2) ^ (m + 1) := pow_nonneg (sq_nonneg z) _
  by_cases h1 : z ≤ 1
  · have := Real.rpow_le_one hz h1 hr.le
    linarith
  · push_neg at h1
    have h2 : z ^ r ≤ z ^ (((2 * (m + 1) : ℕ)) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1.le (by push_cast; linarith)
    rw [Real.rpow_natCast, pow_mul] at h2
    linarith

theorem p3hi16_double_sum_pow (d s : ℕ) (X : (r : ℕ) → (Fin r → Fin d) → ℝ) (hX : ∀ r v, 0 ≤ X r v) (m : ℕ) :
    (∑ r ∈ Finset.range s, ∑ v : Fin r → Fin d, X r v) ^ (m + 1) ≤
      (s : ℝ) ^ m * ∑ r ∈ Finset.range s, (Fintype.card (Fin r → Fin d) : ℝ) ^ m *
        ∑ v : Fin r → Fin d, X r v ^ (m + 1) := by
  have h1 := pow_sum_le_card_mul_sum_pow (s := Finset.range s) (f := fun r => ∑ v : Fin r → Fin d, X r v)
    (fun r _ => Finset.sum_nonneg fun v _ => hX r v) m
  rw [Finset.card_range] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => ?_) (pow_nonneg (Nat.cast_nonneg _) _))
  have h2 := pow_sum_le_card_mul_sum_pow (s := (Finset.univ : Finset (Fin r → Fin d))) (f := X r)
    (fun v _ => hX r v) m
  rw [Finset.card_univ] at h2
  exact h2

/-- Jensen on a set of finite positive measure: `(∫_B h)^{m+1} ≤ |B|^m ∫_B h^{m+1}` -/
theorem p3hi16_jensen {E : Type*} [MeasurableSpace E] (ν : Measure E) (B : Set E) (h0B : ν B ≠ 0)
    (hBfin : ν B ≠ ⊤) (h : E → ℝ) (hnn : ∀ y, 0 ≤ h y) (hi : IntegrableOn h B ν) (m : ℕ)
    (hi2 : IntegrableOn (fun y => h y ^ (m + 1)) B ν) :
    (∫ y in B, h y ∂ν) ^ (m + 1) ≤ (ν B).toReal ^ m * ∫ y in B, h y ^ (m + 1) ∂ν := by
  have hJ := (convexOn_pow (m + 1)).map_set_average_le (continuous_pow (m + 1)).continuousOn isClosed_Ici
    h0B hBfin (Filter.Eventually.of_forall fun y => (hnn y : h y ∈ Set.Ici (0 : ℝ))) hi hi2
  simp only [setAverage_eq, smul_eq_mul] at hJ
  have hV : 0 < (ν B).toReal := ENNReal.toReal_pos h0B hBfin
  have hVr : ν.real B = (ν B).toReal := rfl
  rw [hVr] at hJ
  calc (∫ y in B, h y ∂ν) ^ (m + 1) =
        (ν B).toReal ^ (m + 1) * ((ν B).toReal⁻¹ * ∫ y in B, h y ∂ν) ^ (m + 1) := by
        rw [mul_pow, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hV.ne', one_pow, one_mul]
    _ ≤ (ν B).toReal ^ (m + 1) * ((ν B).toReal⁻¹ * ∫ y in B, h y ^ (m + 1) ∂ν) :=
        mul_le_mul_of_nonneg_left hJ (pow_nonneg hV.le _)
    _ = (ν B).toReal ^ m * ∫ y in B, h y ^ (m + 1) ∂ν := by
        rw [pow_succ, mul_assoc, ← mul_assoc ((ν B).toReal), mul_inv_cancel₀ hV.ne', one_mul]

/-! ### the deterministic box bound -/

theorem p3hi16_boxSup_le {n : ℕ} (P : LevelPath n) (α : LevelPath.JetIndex n) (a b : Fin (n + 1) → ℝ) (k : ℤ)
    (B : Set (Fin (n + 2) → ℝ)) (hBc : IsCompact B) (hB0 : volume B ≠ 0) (hBfin : volume B ≠ ⊤)
    (Cs : ℝ) (hCs : 0 < Cs) (r : ℝ) (hr : 0 < r) (m' : ℕ) (hrm : r ≤ 2 * ((m' : ℝ) + 1))
    (W : ℝ) (hW0 : 0 ≤ W)
    (hcardW : ∀ r' ∈ Finset.range (n + 2 + 1), (Fintype.card (Fin r' → Fin (n + 2)) : ℝ) ^ m' ≤ W)
    (K : ℝ) (hK : K = Cs ^ (m' + 1) * (((n + 2 + 1 : ℕ) : ℝ) ^ m' * (W * (volume B).toReal ^ m')))
    (hsobP : ∀ (t : Fin (n + 1) → ℝ) (x : ℝ), t ∈ Set.Icc a b → x ∈ Set.Icc (k : ℝ) (k + 1) →
      ‖P.jet α (t, x)‖ ^ 2 ≤ Cs * ∑ r' ∈ Finset.range (n + 2 + 1), ∑ v : Fin r' → Fin (n + 2),
        ∫ y in B, ‖P.jet (p3hi16_wordCat v α) (p3hi16_Lc n y + (a, (k : ℝ)))‖ ^ 2) :
    (⨆ t ∈ Set.Icc a b, ⨆ x ∈ Set.Icc (k : ℝ) (k + 1), ENNReal.ofReal (‖P.jet α (t, x)‖ ^ r)) ≤
      1 + ENNReal.ofReal K * ∑ r' ∈ Finset.range (n + 2 + 1), ∑ v : Fin r' → Fin (n + 2),
        ∫⁻ y in B, ENNReal.ofReal (‖P.jet (p3hi16_wordCat v α) (p3hi16_Lc n y + (a, (k : ℝ)))‖ ^ (2 * (m' + 1))) := by
  have hV0 : 0 < (volume B).toReal := ENNReal.toReal_pos hB0 hBfin
  have hK0 : 0 ≤ K := by
    rw [hK]
    exact mul_nonneg (pow_nonneg hCs.le _)
      (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (mul_nonneg hW0 (pow_nonneg hV0.le _)))
  have hcont : ∀ (r' : ℕ) (v : Fin r' → Fin (n + 2)) (e : ℕ),
      Continuous (fun y : Fin (n + 2) → ℝ => ‖P.jet (p3hi16_wordCat v α) (p3hi16_Lc n y + (a, (k : ℝ)))‖ ^ e) := fun r' v e =>
    (((P.jet (p3hi16_wordCat v α)).continuous.comp ((p3hi16_Lc n).continuous.add continuous_const)).norm).pow e
  have hint : ∀ (r' : ℕ) (v : Fin r' → Fin (n + 2)) (e : ℕ),
      IntegrableOn (fun y : Fin (n + 2) → ℝ => ‖P.jet (p3hi16_wordCat v α) (p3hi16_Lc n y + (a, (k : ℝ)))‖ ^ e) B := fun r' v e =>
    (hcont r' v e).continuousOn.integrableOn_compact hBc
  have hI0 : ∀ (r' : ℕ) (v : Fin r' → Fin (n + 2)) (e : ℕ), 0 ≤ ∫ y in B, ‖P.jet (p3hi16_wordCat v α) (p3hi16_Lc n y + (a, (k : ℝ)))‖ ^ e := fun r' v e =>
    integral_nonneg fun y => pow_nonneg (norm_nonneg _) _
  have hJ : ∀ (r' : ℕ) (v : Fin r' → Fin (n + 2)),
      (∫ y in B, ‖P.jet (p3hi16_wordCat v α) (p3hi16_Lc n y + (a, (k : ℝ)))‖ ^ 2) ^ (m' + 1) ≤ (volume B).toReal ^ m' * ∫ y in B, ‖P.jet (p3hi16_wordCat v α) (p3hi16_Lc n y + (a, (k : ℝ)))‖ ^ (2 * (m' + 1)) := by
    intro r' v
    have h := p3hi16_jensen volume B hB0 hBfin (fun y => ‖P.jet (p3hi16_wordCat v α) (p3hi16_Lc n y + (a, (k : ℝ)))‖ ^ 2) (fun y => pow_nonneg (norm_nonneg _) _)
      (hint r' v 2) m' (((hcont r' v 2).pow (m' + 1)).continuousOn.integrableOn_compact hBc)
    simp only [← pow_mul] at h
    exact h
  have hSpow : (∑ r' ∈ Finset.range (n + 2 + 1), ∑ v : Fin r' → Fin (n + 2), ∫ y in B, ‖P.jet (p3hi16_wordCat v α) (p3hi16_Lc n y + (a, (k : ℝ)))‖ ^ 2) ^ (m' + 1) ≤
      ((n + 2 + 1 : ℕ) : ℝ) ^ m' * (W * ((volume B).toReal ^ m' *
        ∑ r' ∈ Finset.range (n + 2 + 1), ∑ v : Fin r' → Fin (n + 2), ∫ y in B, ‖P.jet (p3hi16_wordCat v α) (p3hi16_Lc n y + (a, (k : ℝ)))‖ ^ (2 * (m' + 1)))) := by
    refine (p3hi16_double_sum_pow (n + 2) (n + 2 + 1) (fun r' v => ∫ y in B, ‖P.jet (p3hi16_wordCat v α) (p3hi16_Lc n y + (a, (k : ℝ)))‖ ^ 2)
      (fun r' v => hI0 r' v 2) m').trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (Nat.cast_nonneg _) _))
    calc ∑ r' ∈ Finset.range (n + 2 + 1), (Fintype.card (Fin r' → Fin (n + 2)) : ℝ) ^ m' *
          ∑ v : Fin r' → Fin (n + 2), (∫ y in B, ‖P.jet (p3hi16_wordCat v α) (p3hi16_Lc n y + (a, (k : ℝ)))‖ ^ 2) ^ (m' + 1)
        ≤ ∑ r' ∈ Finset.range (n + 2 + 1), W * ((volume B).toReal ^ m' *
          ∑ v : Fin r' → Fin (n + 2), ∫ y in B, ‖P.jet (p3hi16_wordCat v α) (p3hi16_Lc n y + (a, (k : ℝ)))‖ ^ (2 * (m' + 1))) := by
          refine Finset.sum_le_sum fun r' hr' => ?_
          calc (Fintype.card (Fin r' → Fin (n + 2)) : ℝ) ^ m' *
                ∑ v : Fin r' → Fin (n + 2), (∫ y in B, ‖P.jet (p3hi16_wordCat v α) (p3hi16_Lc n y + (a, (k : ℝ)))‖ ^ 2) ^ (m' + 1)
              ≤ W * ∑ v : Fin r' → Fin (n + 2), ((volume B).toReal ^ m' * ∫ y in B, ‖P.jet (p3hi16_wordCat v α) (p3hi16_Lc n y + (a, (k : ℝ)))‖ ^ (2 * (m' + 1))) :=
                mul_le_mul (hcardW r' hr') (Finset.sum_le_sum fun v _ => hJ r' v)
                  (Finset.sum_nonneg fun v _ => pow_nonneg (hI0 r' v 2) _) hW0
            _ = W * ((volume B).toReal ^ m' * ∑ v : Fin r' → Fin (n + 2), ∫ y in B, ‖P.jet (p3hi16_wordCat v α) (p3hi16_Lc n y + (a, (k : ℝ)))‖ ^ (2 * (m' + 1))) := by
                rw [← Finset.mul_sum]
      _ = W * ((volume B).toReal ^ m' *
          ∑ r' ∈ Finset.range (n + 2 + 1), ∑ v : Fin r' → Fin (n + 2), ∫ y in B, ‖P.jet (p3hi16_wordCat v α) (p3hi16_Lc n y + (a, (k : ℝ)))‖ ^ (2 * (m' + 1))) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
  set S : ℝ := ∑ r' ∈ Finset.range (n + 2 + 1), ∑ v : Fin r' → Fin (n + 2), ∫ y in B, ‖P.jet (p3hi16_wordCat v α) (p3hi16_Lc n y + (a, (k : ℝ)))‖ ^ 2 with hSdef
  set Q : ℝ := ∑ r' ∈ Finset.range (n + 2 + 1), ∑ v : Fin r' → Fin (n + 2), ∫ y in B, ‖P.jet (p3hi16_wordCat v α) (p3hi16_Lc n y + (a, (k : ℝ)))‖ ^ (2 * (m' + 1))
    with hQdef
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun r' _ => Finset.sum_nonneg fun v _ => hI0 r' v 2
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun r' _ => Finset.sum_nonneg fun v _ => hI0 r' v _
  have hpt : ∀ (t : Fin (n + 1) → ℝ) (x : ℝ), t ∈ Set.Icc a b → x ∈ Set.Icc (k : ℝ) (k + 1) →
      ‖P.jet α (t, x)‖ ^ r ≤ 1 + K * Q := by
    intro t x ht hx
    have h1 := p3hi16_rpow_le_one_add ‖P.jet α (t, x)‖ r (norm_nonneg _) hr m' hrm
    have h2 := pow_le_pow_left₀ (sq_nonneg _) (hsobP t x ht hx) (m' + 1)
    have h3 : (Cs * S) ^ (m' + 1) ≤ K * Q := by
      rw [mul_pow, hK]
      calc Cs ^ (m' + 1) * S ^ (m' + 1)
          ≤ Cs ^ (m' + 1) * (((n + 2 + 1 : ℕ) : ℝ) ^ m' * (W * ((volume B).toReal ^ m' * Q))) :=
            mul_le_mul_of_nonneg_left hSpow (pow_nonneg hCs.le _)
        _ = Cs ^ (m' + 1) * (((n + 2 + 1 : ℕ) : ℝ) ^ m' * (W * (volume B).toReal ^ m')) * Q := by ring
    linarith
  have hQe : ENNReal.ofReal Q = ∑ r' ∈ Finset.range (n + 2 + 1), ∑ v : Fin r' → Fin (n + 2),
      ∫⁻ y in B, ENNReal.ofReal (‖P.jet (p3hi16_wordCat v α) (p3hi16_Lc n y + (a, (k : ℝ)))‖ ^ (2 * (m' + 1))) := by
    rw [hQdef, ENNReal.ofReal_sum_of_nonneg (fun r' _ => Finset.sum_nonneg fun v _ => hI0 r' v _)]
    refine Finset.sum_congr rfl fun r' _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun v _ => hI0 r' v _)]
    refine Finset.sum_congr rfl fun v _ => ?_
    exact ofReal_integral_eq_lintegral_ofReal (hint r' v _)
      (Filter.Eventually.of_forall fun y => pow_nonneg (norm_nonneg _) _)
  refine iSup₂_le fun t ht => iSup₂_le fun x hx => ?_
  calc ENNReal.ofReal (‖P.jet α (t, x)‖ ^ r) ≤ ENNReal.ofReal (1 + K * Q) := ENNReal.ofReal_le_ofReal (hpt t x ht hx)
    _ = 1 + ENNReal.ofReal K * ENNReal.ofReal Q := by
        rw [ENNReal.ofReal_add zero_le_one (mul_nonneg hK0 hQ0), ENNReal.ofReal_one, ENNReal.ofReal_mul hK0]
    _ = _ := by rw [hQe]

/-! ### measurability -/

theorem p3hi16_measurable_jet_comp (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement) (L : ℝ) (hL : 0 < L)
    (n : ℕ) (β : LevelPath.JetIndex n) (p0 : (Fin (n + 1) → ℝ) × ℝ) (e : ℕ) :
    Measurable (fun z : NlsGge.Signed.Periodic.SmoothPeriodic L × (Fin (n + 2) → ℝ) =>
      ENNReal.ofReal (‖((CP7PeriodicLawsRawProbe.rawCompatiblePath hIN L hL z.1).val n).jet β (p3hi16_Lc n z.2 + p0)‖ ^ e)) := by
  have hΨ : Measurable (fun u : NlsGge.Signed.Periodic.SmoothPeriodic L => (CP7PeriodicLawsRawProbe.rawCompatiblePath hIN L hL u).val n) :=
    (CP7HierarchyPeriodicR97.measurable_compatiblePath_iff _).1
      (CP7HierarchyPeriodicR97.measurable_rawCompatiblePath hIN L hL) n
  have h1 : Measurable (fun z : NlsGge.Signed.Periodic.SmoothPeriodic L × (Fin (n + 2) → ℝ) => (CP7PeriodicLawsRawProbe.rawCompatiblePath hIN L hL z.1).val n) :=
    hΨ.comp measurable_fst
  have h2 : Measurable (fun z : NlsGge.Signed.Periodic.SmoothPeriodic L × (Fin (n + 2) → ℝ) => p3hi16_Lc n z.2 + p0) :=
    ((p3hi16_Lc n).continuous.add continuous_const).measurable.comp measurable_snd
  have h12 : Measurable (fun z : NlsGge.Signed.Periodic.SmoothPeriodic L × (Fin (n + 2) → ℝ) =>
      ((CP7PeriodicLawsRawProbe.rawCompatiblePath hIN L hL z.1).val n, p3hi16_Lc n z.2 + p0)) := h1.prodMk h2
  have hc : Continuous (fun w : LevelPath n × ((Fin (n + 1) → ℝ) × ℝ) => w.1.jet β w.2) :=
    LevelPath.continuous_jet_apply β
  have h3 : Measurable (fun z : NlsGge.Signed.Periodic.SmoothPeriodic L × (Fin (n + 2) → ℝ) =>
      ((CP7PeriodicLawsRawProbe.rawCompatiblePath hIN L hL z.1).val n).jet β (p3hi16_Lc n z.2 + p0)) := hc.measurable.comp h12
  exact ENNReal.measurable_ofReal.comp (h3.norm.pow_const e)

/-- the box supremum is measurable: a lower-semicontinuous function of the level path, composed with the witness -/
theorem p3hi16_measurable_boxSup (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement) (L : ℝ) (hL : 0 < L)
    (n : ℕ) (α : LevelPath.JetIndex n) (r : ℝ) (hr : 0 < r) (a b : Fin (n + 1) → ℝ) (k : ℤ) :
    Measurable (fun u : NlsGge.Signed.Periodic.SmoothPeriodic L => ⨆ t ∈ Set.Icc a b, ⨆ x ∈ Set.Icc (k : ℝ) (k + 1),
      ENNReal.ofReal (‖((CP7PeriodicLawsRawProbe.rawCompatiblePath hIN L hL u).val n).jet α (t, x)‖ ^ r)) := by
  have hlsc : LowerSemicontinuous (fun P : LevelPath n => ⨆ t ∈ Set.Icc a b, ⨆ x ∈ Set.Icc (k : ℝ) (k + 1),
      ENNReal.ofReal (‖P.jet α (t, x)‖ ^ r)) := by
    refine lowerSemicontinuous_iSup fun t => lowerSemicontinuous_iSup fun _ =>
      lowerSemicontinuous_iSup fun x => lowerSemicontinuous_iSup fun _ => ?_
    exact (ENNReal.continuous_ofReal.comp ((((continuous_eval_const (t, x)).comp
      (LevelPath.continuous_jet α)).norm).rpow_const fun _ => Or.inr hr.le)).lowerSemicontinuous
  exact hlsc.measurable.comp ((CP7HierarchyPeriodicR97.measurable_compatiblePath_iff _).1
    (CP7HierarchyPeriodicR97.measurable_rawCompatiblePath hIN L hL) n)

/-- Tonelli for one word: the box integral of the `e`-th moment -/
theorem p3hi16_tonelli_word (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement) (c : ℕ → ℝ≥0) (cminus cplus : ℝ)
    (hcm : 0 < cminus) (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) (L : ℝ) (hL : 0 < L)
    (n : ℕ) (β : LevelPath.JetIndex n) (p0 : (Fin (n + 1) → ℝ) × ℝ) (e : ℕ) (Cb : ℝ)
    (hCb : ∀ (t : Fin (n + 1) → ℝ) (x : ℝ),
      ∫⁻ u, ENNReal.ofReal (‖((CP7PeriodicLawsRawProbe.rawCompatiblePath hIN L hL u).val n).jet β (t, x)‖ ^ (e : ℝ)) ∂(hierarchyCanonicalLaw c cminus cplus hcm hc L hL) ≤ ENNReal.ofReal Cb)
    (B : Set (Fin (n + 2) → ℝ)) :
    ∫⁻ u, (∫⁻ y in B, ENNReal.ofReal (‖((CP7PeriodicLawsRawProbe.rawCompatiblePath hIN L hL u).val n).jet β (p3hi16_Lc n y + p0)‖ ^ e)) ∂(hierarchyCanonicalLaw c cminus cplus hcm hc L hL) ≤
      ENNReal.ofReal (max Cb 0) * volume B := by
  haveI : IsProbabilityMeasure (hierarchyCanonicalLaw c cminus cplus hcm hc L hL) := (hierarchyCanonicalLaw_spec c cminus cplus hcm hc L hL).1
  rw [lintegral_lintegral_swap (μ := hierarchyCanonicalLaw c cminus cplus hcm hc L hL) (ν := volume.restrict B)
    (f := fun (u : NlsGge.Signed.Periodic.SmoothPeriodic L) (y : Fin (n + 2) → ℝ) =>
      ENNReal.ofReal (‖((CP7PeriodicLawsRawProbe.rawCompatiblePath hIN L hL u).val n).jet β (p3hi16_Lc n y + p0)‖ ^ e))
    (p3hi16_measurable_jet_comp hIN L hL n β p0 e).aemeasurable]
  have hy : ∀ y : Fin (n + 2) → ℝ,
      ∫⁻ u, ENNReal.ofReal (‖((CP7PeriodicLawsRawProbe.rawCompatiblePath hIN L hL u).val n).jet β (p3hi16_Lc n y + p0)‖ ^ e) ∂(hierarchyCanonicalLaw c cminus cplus hcm hc L hL) ≤
        ENNReal.ofReal (max Cb 0) := by
    intro y
    have h := hCb (p3hi16_Lc n y + p0).1 (p3hi16_Lc n y + p0).2
    simp only [Prod.mk.eta, Real.rpow_natCast] at h
    exact h.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  calc _ ≤ ∫⁻ y in B, ENNReal.ofReal (max Cb 0) := lintegral_mono hy
    _ = ENNReal.ofReal (max Cb 0) * volume B := setLIntegral_const B _

/-- **B4: the box-supremum conjunct of HI-16 form A** (hIN-conditional, same quantifier order) -/
theorem p3hi16_box (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement) (c : ℕ → ℝ≥0) (cminus cplus : ℝ)
    (hcm : 0 < cminus) (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus)
    (n : ℕ) (α : LevelPath.JetIndex n) (r : ℝ) (hr : 0 < r) :
    ∀ a b : Fin (n + 1) → ℝ, a ≤ b → ∃ C : ℝ, ∀ (L : ℝ) (hL : 0 < L), 1 ≤ L → ∀ k : ℤ,
      AEMeasurable (fun u : NlsGge.Signed.Periodic.SmoothPeriodic L => ⨆ t ∈ Set.Icc a b, ⨆ x ∈ Set.Icc (k : ℝ) (k + 1),
        ENNReal.ofReal (‖((CP7PeriodicLawsRawProbe.rawCompatiblePath hIN L hL u).val n).jet α (t, x)‖ ^ r)) (hierarchyCanonicalLaw c cminus cplus hcm hc L hL) ∧
      ∫⁻ u, (⨆ t ∈ Set.Icc a b, ⨆ x ∈ Set.Icc (k : ℝ) (k + 1),
        ENNReal.ofReal (‖((CP7PeriodicLawsRawProbe.rawCompatiblePath hIN L hL u).val n).jet α (t, x)‖ ^ r)) ∂(hierarchyCanonicalLaw c cminus cplus hcm hc L hL) ≤ ENNReal.ofReal C := by
  intro a b hab
  obtain ⟨T, Cs, hT, hCs, hsob⟩ := p3hi16_box_sobolev n a b hab
  obtain ⟨m', hm'⟩ : ∃ m' : ℕ, m' = ⌈r / 2⌉₊ := ⟨_, rfl⟩
  have hrm : r ≤ 2 * ((m' : ℝ) + 1) := by
    have h1 := Nat.le_ceil (r / 2)
    have h2 : (m' : ℝ) = (⌈r / 2⌉₊ : ℝ) := by rw [hm']
    linarith
  obtain ⟨B, hB⟩ : ∃ B : Set (Fin (n + 2) → ℝ), B = Set.Icc (fun _ => -T - 1) (fun _ => T + 1) := ⟨_, rfl⟩
  rw [← hB] at hsob
  have hBc : IsCompact B := by rw [hB]; exact isCompact_Icc
  have hBfin : volume B ≠ ⊤ := hBc.measure_lt_top.ne
  have hB0 : volume B ≠ 0 := by
    rw [hB, Real.volume_Icc_pi]
    exact Finset.prod_ne_zero_iff.2 fun i _ =>
      (ENNReal.ofReal_pos.2 (by show (0 : ℝ) < (T + 1) - (-T - 1); linarith)).ne'
  have hV0 : 0 < (volume B).toReal := ENNReal.toReal_pos hB0 hBfin
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = ∑ r' ∈ Finset.range (n + 2 + 1), (Fintype.card (Fin r' → Fin (n + 2)) : ℝ) ^ m' :=
    ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hW]; exact Finset.sum_nonneg fun _ _ => pow_nonneg (Nat.cast_nonneg _) _
  have hcardW : ∀ r' ∈ Finset.range (n + 2 + 1), (Fintype.card (Fin r' → Fin (n + 2)) : ℝ) ^ m' ≤ W := by
    intro r' hr'
    rw [hW]
    exact Finset.single_le_sum (f := fun r' => (Fintype.card (Fin r' → Fin (n + 2)) : ℝ) ^ m')
      (fun _ _ => pow_nonneg (Nat.cast_nonneg _) _) hr'
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = Cs ^ (m' + 1) * (((n + 2 + 1 : ℕ) : ℝ) ^ m' * (W * (volume B).toReal ^ m')) :=
    ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hK]
    exact mul_nonneg (pow_nonneg hCs.le _)
      (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (mul_nonneg hW0 (pow_nonneg hV0.le _)))
  have hpw := fun q : (Σ r' : ℕ, Fin r' → Fin (n + 2)) =>
    p3hi16_pointwise hIN c cminus cplus hcm hc n (p3hi16_wordCat q.2 α) ((2 * (m' + 1) : ℕ) : ℝ) (by positivity)
  choose Cq hCq using hpw
  have hCnn : 0 ≤ K * ∑ r' ∈ Finset.range (n + 2 + 1), ∑ v : Fin r' → Fin (n + 2),
      max (Cq ⟨r', v⟩) 0 * (volume B).toReal :=
    mul_nonneg hK0 (Finset.sum_nonneg fun r' _ => Finset.sum_nonneg fun v _ =>
      mul_nonneg (le_max_right _ _) hV0.le)
  refine ⟨1 + K * ∑ r' ∈ Finset.range (n + 2 + 1), ∑ v : Fin r' → Fin (n + 2),
      max (Cq ⟨r', v⟩) 0 * (volume B).toReal,
    fun L hL hL1 k => ⟨(p3hi16_measurable_boxSup hIN L hL n α r hr a b k).aemeasurable, ?_⟩⟩
  haveI : IsProbabilityMeasure (hierarchyCanonicalLaw c cminus cplus hcm hc L hL) := (hierarchyCanonicalLaw_spec c cminus cplus hcm hc L hL).1
  have hptu : ∀ u : NlsGge.Signed.Periodic.SmoothPeriodic L, (⨆ t ∈ Set.Icc a b, ⨆ x ∈ Set.Icc (k : ℝ) (k + 1),
      ENNReal.ofReal (‖((CP7PeriodicLawsRawProbe.rawCompatiblePath hIN L hL u).val n).jet α (t, x)‖ ^ r)) ≤
      1 + ENNReal.ofReal K * ∑ r' ∈ Finset.range (n + 2 + 1), ∑ v : Fin r' → Fin (n + 2),
        ∫⁻ y in B, ENNReal.ofReal (‖((CP7PeriodicLawsRawProbe.rawCompatiblePath hIN L hL u).val n).jet (p3hi16_wordCat v α) (p3hi16_Lc n y + (a, (k : ℝ)))‖ ^ (2 * (m' + 1))) := fun u =>
    p3hi16_boxSup_le _ α a b k B hBc hB0 hBfin Cs hCs r hr m' hrm W hW0 hcardW K hK
      (fun t x ht hx => hsob _ α k t x ht hx)
  have hmeas : ∀ (r' : ℕ) (v : Fin r' → Fin (n + 2)), Measurable (fun u : NlsGge.Signed.Periodic.SmoothPeriodic L =>
      ∫⁻ y in B, ENNReal.ofReal (‖((CP7PeriodicLawsRawProbe.rawCompatiblePath hIN L hL u).val n).jet (p3hi16_wordCat v α) (p3hi16_Lc n y + (a, (k : ℝ)))‖ ^ (2 * (m' + 1)))) := fun r' v =>
    (p3hi16_measurable_jet_comp hIN L hL n (p3hi16_wordCat v α) (a, (k : ℝ)) (2 * (m' + 1))).lintegral_prod_right'
  have htw : ∀ (r' : ℕ) (v : Fin r' → Fin (n + 2)),
      ∫⁻ u, (∫⁻ y in B, ENNReal.ofReal (‖((CP7PeriodicLawsRawProbe.rawCompatiblePath hIN L hL u).val n).jet (p3hi16_wordCat v α) (p3hi16_Lc n y + (a, (k : ℝ)))‖ ^ (2 * (m' + 1)))) ∂(hierarchyCanonicalLaw c cminus cplus hcm hc L hL) ≤
        ENNReal.ofReal (max (Cq ⟨r', v⟩) 0) * volume B := fun r' v =>
    p3hi16_tonelli_word hIN c cminus cplus hcm hc L hL n (p3hi16_wordCat v α) (a, (k : ℝ)) (2 * (m' + 1))
      (Cq ⟨r', v⟩) (fun t x => (hCq ⟨r', v⟩ L hL hL1 t x).2) B
  calc ∫⁻ u, (⨆ t ∈ Set.Icc a b, ⨆ x ∈ Set.Icc (k : ℝ) (k + 1),
          ENNReal.ofReal (‖((CP7PeriodicLawsRawProbe.rawCompatiblePath hIN L hL u).val n).jet α (t, x)‖ ^ r)) ∂(hierarchyCanonicalLaw c cminus cplus hcm hc L hL)
      ≤ ∫⁻ u, (1 + ENNReal.ofReal K * ∑ r' ∈ Finset.range (n + 2 + 1), ∑ v : Fin r' → Fin (n + 2),
          ∫⁻ y in B, ENNReal.ofReal (‖((CP7PeriodicLawsRawProbe.rawCompatiblePath hIN L hL u).val n).jet (p3hi16_wordCat v α) (p3hi16_Lc n y + (a, (k : ℝ)))‖ ^ (2 * (m' + 1)))) ∂(hierarchyCanonicalLaw c cminus cplus hcm hc L hL) := lintegral_mono hptu
    _ = 1 + ENNReal.ofReal K * ∑ r' ∈ Finset.range (n + 2 + 1), ∑ v : Fin r' → Fin (n + 2),
          ∫⁻ u, (∫⁻ y in B, ENNReal.ofReal (‖((CP7PeriodicLawsRawProbe.rawCompatiblePath hIN L hL u).val n).jet (p3hi16_wordCat v α) (p3hi16_Lc n y + (a, (k : ℝ)))‖ ^ (2 * (m' + 1)))) ∂(hierarchyCanonicalLaw c cminus cplus hcm hc L hL) := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_finsetSum' _ (fun r' _ => (Finset.measurable_sum _ fun v _ => hmeas r' v).aemeasurable)]
        congr 2
        refine Finset.sum_congr rfl fun r' _ => ?_
        exact lintegral_finsetSum' _ (fun v _ => (hmeas r' v).aemeasurable)
    _ ≤ 1 + ENNReal.ofReal K * ∑ r' ∈ Finset.range (n + 2 + 1), ∑ v : Fin r' → Fin (n + 2),
          ENNReal.ofReal (max (Cq ⟨r', v⟩) 0) * volume B := by
        gcongr with r' _ v _
        exact htw r' v
    _ = ENNReal.ofReal (1 + K * ∑ r' ∈ Finset.range (n + 2 + 1), ∑ v : Fin r' → Fin (n + 2),
          max (Cq ⟨r', v⟩) 0 * (volume B).toReal) := by
        rw [ENNReal.ofReal_add zero_le_one hCnn, ENNReal.ofReal_one, ENNReal.ofReal_mul hK0,
          ENNReal.ofReal_sum_of_nonneg (fun r' _ => Finset.sum_nonneg fun v _ =>
            mul_nonneg (le_max_right _ _) hV0.le)]
        congr 2
        refine Finset.sum_congr rfl fun r' _ => ?_
        rw [ENNReal.ofReal_sum_of_nonneg (fun v _ => mul_nonneg (le_max_right _ _) hV0.le)]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [ENNReal.ofReal_mul (le_max_right _ _), ENNReal.ofReal_toReal hBfin]

/-! ### ASSEMBLY: HI16FormA (exact `def` of the wiring section, verbatim above) -/

/-- **HI-16 form A**, hIN-conditional (the only input is the IN-BIRKHOFF binder `hIN` inside `HI16FormA`) -/
theorem hi16_formA_holds : HI16FormA := by
  intro hIN c cminus cplus hcm hc n α r hr
  exact ⟨p3hi16_pointwise hIN c cminus cplus hcm hc n α r hr, p3hi16_box hIN c cminus cplus hcm hc n α r hr⟩

/-- pin: the first conjunct of `HI16FormA` is exactly the type of `p3hi16_pointwise` -/
example (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement) (c : ℕ → ℝ≥0) (cminus cplus : ℝ)
    (hcm : 0 < cminus) (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus)
    (n : ℕ) (α : LevelPath.JetIndex n) (r : ℝ) (hr : 0 < r) :
    ∃ C : ℝ, ∀ (L : ℝ) (hL : 0 < L), 1 ≤ L → ∀ (t : Fin (n + 1) → ℝ) (x : ℝ),
      AEMeasurable (fun u : NlsGge.Signed.Periodic.SmoothPeriodic L => ENNReal.ofReal
        (‖((CP7PeriodicLawsRawProbe.rawCompatiblePath hIN L hL u).val n).jet α (t, x)‖ ^ r)) (hierarchyCanonicalLaw c cminus cplus hcm hc L hL) ∧
      ∫⁻ u, ENNReal.ofReal (‖((CP7PeriodicLawsRawProbe.rawCompatiblePath hIN L hL u).val n).jet α (t, x)‖ ^ r) ∂(hierarchyCanonicalLaw c cminus cplus hcm hc L hL) ≤ ENNReal.ofReal C :=
  (hi16_formA_holds hIN c cminus cplus hcm hc n α r hr).1

/-- pin: the second conjunct of `HI16FormA` is exactly the type of `p3hi16_box` -/
example (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement) (c : ℕ → ℝ≥0) (cminus cplus : ℝ)
    (hcm : 0 < cminus) (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus)
    (n : ℕ) (α : LevelPath.JetIndex n) (r : ℝ) (hr : 0 < r) :
    ∀ a b : Fin (n + 1) → ℝ, a ≤ b → ∃ C : ℝ, ∀ (L : ℝ) (hL : 0 < L), 1 ≤ L → ∀ k : ℤ,
      AEMeasurable (fun u : NlsGge.Signed.Periodic.SmoothPeriodic L => ⨆ t ∈ Set.Icc a b, ⨆ x ∈ Set.Icc (k : ℝ) (k + 1),
        ENNReal.ofReal (‖((CP7PeriodicLawsRawProbe.rawCompatiblePath hIN L hL u).val n).jet α (t, x)‖ ^ r)) (hierarchyCanonicalLaw c cminus cplus hcm hc L hL) ∧
      ∫⁻ u, (⨆ t ∈ Set.Icc a b, ⨆ x ∈ Set.Icc (k : ℝ) (k + 1),
        ENNReal.ofReal (‖((CP7PeriodicLawsRawProbe.rawCompatiblePath hIN L hL u).val n).jet α (t, x)‖ ^ r)) ∂(hierarchyCanonicalLaw c cminus cplus hcm hc L hL) ≤ ENNReal.ofReal C :=
  (hi16_formA_holds hIN c cminus cplus hcm hc n α r hr).2

end NlsGge.InfiniteVolume.Hierarchy.P3HI16
end
end P3HI16Stage3
