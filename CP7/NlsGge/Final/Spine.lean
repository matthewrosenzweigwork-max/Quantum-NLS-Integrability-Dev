import NlsGge.Signed.IdentificationDefinitions
import NlsGge.InfiniteVolume.Fields.LocalSpacesPolishHelpers
import NlsGge.InfiniteVolume.Fields.LocalSpacesSmoothPolish
import NlsGge.InfiniteVolume.Fields.LocalSpacesInclusion
import NlsGge.InfiniteVolume.Fields.LocalSpacesExhaustion
import NlsGge.InfiniteVolume.Fields.LocalSpacesWeightedPolishClosed
import NlsGge.InfiniteVolume.Fields.LogWeighted
import NlsGge.InfiniteVolume.Fields.FourierLocalization
import NlsGge.Signed.PeriodicGaussian
import NlsGge.InfiniteVolume.Fields.LogGaussianSupportWeights
import NlsGge.InfiniteVolume.Fields.LogGaussianSupportReconstruction
import NlsGge.InfiniteVolume.Fields.LogGaussianSupportLocalization
import NlsGge.InfiniteVolume.PositiveEnergy.MultiplierDecay
import NlsGge.InfiniteVolume.Fields.LocalizationOperators
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import NlsGge.InfiniteVolume.Nls.PathSpaces
import NlsGge.InfiniteVolume.PositiveEnergy.InverseNorms
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import NlsGge.InfiniteVolume.Nls.PathSpacesTopology
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.UrysohnsLemma
import Mathlib
import NlsGge.InfiniteVolume.Nls.Localization
import NlsGge.InfiniteVolume.PositiveEnergy.Definitions
import Mathlib.Analysis.Complex.Exponential
import NlsGge.InfiniteVolume.PositiveEnergy.RiccatiInverse
import Mathlib.LinearAlgebra.Countable
import Mathlib.Topology.MetricSpace.Polish
import NlsGge.InfiniteVolume.Probability.BorelInverse
import NlsGge.Signed.Retained.PeriodicNlsFlow
import NlsGge.Signed.PeriodicInvarianceBorel
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import NlsGge.Signed.FiniteGapChartDensity
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Prod
import NlsGge.Signed.PeriodicInvarianceCharges
import NlsGge.InfiniteVolume.PositiveEnergy.LocalizedTightness
import NlsGge.Signed.SymbolDefinitions
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import NlsGge.Sobolev.WeightedProjection
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import NlsGge.InfiniteVolume.Fields.Weighted
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import NlsGge.Signed.FP01Signed
import NlsGge.Signed.FiniteGapLimit
import NlsGge.Signed.FP06Chain
import NlsGge.Signed.FP05Main
import NlsGge.Signed.PeriodicInvarianceLimit
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import NlsGge.Probability.Disintegration
import NlsGge.InfiniteVolume.Specification.Exterior
import NlsGge.InfiniteVolume.Specification.KernelDefinitions
import NlsGge.InfiniteVolume.Specification.GaussianClass
import NlsGge.InfiniteVolume.Specification.EnergyClass
import NlsGge.InfiniteVolume.Specification.CellToCircleAdapter
import NlsGge.Signed.ReferenceDefinitions
import NlsGge.Hierarchy.Positive.Definitions
import NlsGge.InfiniteVolume.Specification.SP05GrandAssembly
import NlsGge.Signed.Convexification
import NlsGge.InfiniteVolume.Specification.SP01FullAssembly
import NlsGge.Signed.ReferenceIndependenceFP07Uniqueness
import NlsGge.Signed.ReferenceIndependenceFP07Root
import NlsGge.Signed.IdentificationUniqueness
import NlsGge.InfiniteVolume.Fields.LocalSpaces
import NlsGge.InfiniteVolume.Fields.LocalSpacesWeightedPolishLog
import NlsGge.InfiniteVolume.Fields.LocalSpacesWeightedPolishLogST08
import NlsGge.InfiniteVolume.Fields.LocalSpacesWeightedPolishST07
import NlsGge.InfiniteVolume.Fields.LocalSpacesWeightedPolishST08
import NlsGge.InfiniteVolume.Fields.LogGaussianSupportCompact
import NlsGge.InfiniteVolume.Fields.LogGaussianSupportGevrey
import NlsGge.InfiniteVolume.Fields.LogGaussianSupportGevreyFourier
import NlsGge.InfiniteVolume.Fields.LogGaussianSupportOperators
import NlsGge.InfiniteVolume.Fields.LogGaussianSupportRatios
import NlsGge.InfiniteVolume.Nls.Amplitude
import NlsGge.InfiniteVolume.Nls.AveragedMeasures
import NlsGge.InfiniteVolume.Nls.BorelClass
import NlsGge.InfiniteVolume.Nls.BorelClassAveraged
import NlsGge.InfiniteVolume.Nls.BorelClassBorel
import NlsGge.InfiniteVolume.Nls.BorelClassConditional
import NlsGge.InfiniteVolume.Nls.BorelClassEnergy
import NlsGge.InfiniteVolume.Nls.BorelClassInjective
import NlsGge.InfiniteVolume.Nls.BorelClassJets
import NlsGge.InfiniteVolume.Nls.BorelClassMeasurable
import NlsGge.InfiniteVolume.Nls.BorelClassRadius
import NlsGge.InfiniteVolume.Nls.BorelClassRadiusVague
import NlsGge.InfiniteVolume.Nls.BorelClassShift
import NlsGge.InfiniteVolume.Nls.BorelClassTimeShift
import NlsGge.InfiniteVolume.Nls.BorelClassVague
import NlsGge.InfiniteVolume.Nls.BorelClassVagueTools
import NlsGge.InfiniteVolume.Nls.BorelClassWindow
import NlsGge.InfiniteVolume.Nls.BorelClasses
import NlsGge.InfiniteVolume.Nls.Classes
import NlsGge.InfiniteVolume.Nls.Difference
import NlsGge.InfiniteVolume.Nls.Difference.EnergyWindow
import NlsGge.InfiniteVolume.Nls.Difference.FixedTime
import NlsGge.InfiniteVolume.Nls.Difference.FixedTimeBound
import NlsGge.InfiniteVolume.Nls.Difference.NormBounds
import NlsGge.InfiniteVolume.Nls.Difference.Spatial
import NlsGge.InfiniteVolume.Nls.Difference.Terms
import NlsGge.InfiniteVolume.Nls.Difference.TimeDerivative
import NlsGge.InfiniteVolume.Nls.Domain
import NlsGge.InfiniteVolume.Nls.DomainInverse
import NlsGge.InfiniteVolume.Nls.Flow
import NlsGge.InfiniteVolume.Nls.Interpolation
import NlsGge.InfiniteVolume.Nls.LocalNorms
import NlsGge.InfiniteVolume.Nls.LocalNormsLog
import NlsGge.InfiniteVolume.Nls.MajorantHelpers
import NlsGge.InfiniteVolume.Nls.PeriodicCanonicalDensity
import NlsGge.InfiniteVolume.Nls.PeriodicCanonicalRectangles
import NlsGge.InfiniteVolume.Nls.PeriodicDensityNumerics
import NlsGge.InfiniteVolume.Nls.PeriodicLawsFlowConditional
import NlsGge.InfiniteVolume.Nls.PeriodicRectangles
import NlsGge.InfiniteVolume.Nls.PeriodicStationarityConditional
import NlsGge.InfiniteVolume.Nls.PeriodicTightness
import NlsGge.InfiniteVolume.Nls.TrajectoryConvergenceReduction
import NlsGge.InfiniteVolume.Nls.UniformSobolev
import NlsGge.InfiniteVolume.Nls.Uniqueness
import NlsGge.InfiniteVolume.Nls.Uniqueness.Decay
import NlsGge.InfiniteVolume.Nls.Uniqueness.Dilation
import NlsGge.InfiniteVolume.Nls.Uniqueness.DilationClass
import NlsGge.InfiniteVolume.Nls.Uniqueness.Scalar
import NlsGge.InfiniteVolume.Nls.Uniqueness.ShortInterval
import NlsGge.InfiniteVolume.Probability.LocalPositiveMeasures
import NlsGge.InfiniteVolume.Probability.LocalPositiveMeasuresAux
import NlsGge.InfiniteVolume.Probability.RieszRepresentation
import NlsGge.InfiniteVolume.Probability.TightSubsequence
import NlsGge.InfiniteVolume.Thermodynamic.ConvergenceAssembly
import NlsGge.InfiniteVolume.Thermodynamic.TightnessCanonicalTail
import NlsGge.InfiniteVolume.Thermodynamic.TightnessCompactEmbedding
import NlsGge.InfiniteVolume.Thermodynamic.TightnessCompatibleProduct
import NlsGge.InfiniteVolume.Thermodynamic.TightnessCutoffAssembly
import NlsGge.InfiniteVolume.Thermodynamic.TightnessGeneric
import NlsGge.InfiniteVolume.Thermodynamic.TightnessSmallPeriods
import NlsGge.InfiniteVolume.Thermodynamic.TightnessStaticEnergy
import NlsGge.InfiniteVolume.Thermodynamic.TightnessWeightedLift
import NlsGge.Probability.CommonSpecification
import NlsGge.Probability.ConditionalExpectation
import NlsGge.Probability.ForwardMartingale
import NlsGge.Probability.LocalPositiveMeasures
import NlsGge.Probability.MeasureConvergence
import NlsGge.Probability.MeasureUniqueness
import NlsGge.Probability.RadonNikodym
import NlsGge.Probability.UniqueWeakLimit
import NlsGge.Signed.PeriodicInvarianceFiniteGap
import NlsGge.Signed.Retained.PeriodicNlsFlowUniqueness
import NlsGge.Final.FP08Root
import NlsGge.Final.SP06aPart1


/-! P3 (CP7, 2026-11-24) ST-02 UNCONDITIONAL, single-file evidence in the frozen candidate T. Generated by build_st02holds.py,
verified by verify_st02holds.py. Imports: those of P3ST02.lean (SP06Holds.lean's imports are a subset).
SEG1: P3ST02.lean (ff15bdfa…) after its imports, verbatim (contains P3ST01Unconditional_v2's body once, SP-02, FP-07 pins,
  the ST-02 conditional and `st02_of_sp06`).

  P3ST01Unconditional_v2 body (byte-identical to the one in SEG1) is omitted, and (ii) in its frame copy of the SP06R4 block
  (sp06_cond_frame_signs.lean 862621f5) the two lines `namespace/end NlsGge.Specification.SP06R4` read `…SP06R4Frame`,
  because SEG1 already declares `NlsGge.Specification.SP06R4.SP06Statement` (e821dbef) and the two declaration texts are
  NOT byte-identical (they differ only in whitespace/line breaks; token sequences equal). `P3_SP06Statement_frame_eq` pins
  the two by rfl. Every `SP06R4.SP06Statement` reference in SEG2 resolves to SEG1's declaration.
  Its two parts (before and after the omitted body) are each wrapped by one added `section` and closing `end`s.

  `set_option autoImplicit false` to `end NlsGge.Thermodynamic`, verbatim except `:= by`/`sorry` -> `:=`/the proof term). -/
-- ##### ST02HOLDS BEGIN SEG1 #####
section

/-! P3 (CP7, 2026-11-24) ST-02 conditional ONLY on SP-06, single-file evidence in the frozen candidate



  inlined in PART1, verbatim (the RadonNikodym/MeasureUniqueness blocks duplicate PART1's M052/M053 and are omitted).
M078/M079: NlsGge.Probability.UniqueWeakLimit (T) and Thermodynamic.ConvergenceAssembly (wt/q1 79b24b3c…), verbatim bodies,
  wrapped like M001-M077 (one added `section` before, closing `end`s after).
SP02BODY (wrapped likewise): SP02GrandT.lean from its SP-02 grand body marker to the end, verbatim (sp02_unconditional and its pins).

  that lines 45-690 (namespace SonnetBR3, byte-identical to T SP01FullAssembly.lean:49-694) and 869-954 (namespace
  CP7FP07Probe, byte-identical to T ReferenceIndependenceFP07Uniqueness.lean:18-103) are omitted, T's declarations being
  imported instead; wrapped by one added `section` and closing `end`s.
P3: rfl pins of the conditional's input/output Props and the final theorem `st02_of_sp06`. -/
-- ##### P3ST02 BEGIN PART1 #####
section

/-!

  (75 inlined modules M001-M075 + ST conditional block + `st01_of_fp08` + rfl pins).
Part 2: the two modules inlined by the FP-08 root, each ONCE, as blocks M076/M077 wrapped exactly like M001-M075
  (verbatim body; one added `section` before and closing `end`s after). Neither occurs among M001-M075.

  (rethreaded FP-08 assembly, root `canonical_nls_invariant`, v2 pins).
Part 4: `st01_holds_P3` and the FP-08 consumer/producer rfl pin. -/
-- ===== BEGIN PART1 =====

/-!
Each `M###` block is the VERBATIM body (all lines after the import block) of one NlsGge module that has no build
output in the frozen tree (absent there, then copied from wt/q1; or present there as source but unbuilt, then copied
from the frozen tree's own source), in dependency order. The ONLY added lines are one `section` before and closing
`end`s after each body (closing the module's own unclosed scopes, then the added section), so that module-local
`open`/`variable`/`set_option` declarations stay module-local. Block `ST`: VERBATIM lines after the imports of

conditional root (its statement-probe section, which contains `sorry`, is NOT copied); block `ST` is wrapped the same way
(one `section` before, closing `end`s after). -/

--
section


end
-- ===== END M001 =====

--
section


end
-- ===== END M002 =====

--
section


end
-- ===== END M003 =====

--
section


end
-- ===== END M004 =====

--
section


end
-- ===== END M005 =====

--
section


end
-- ===== END M006 =====

--
section


end
-- ===== END M007 =====

--
section


end
-- ===== END M008 =====

--
section


end
-- ===== END M009 =====

-- ===== BEGIN M010 NlsGge.InfiniteVolume.Thermodynamic.TightnessWeightedLift (verbatim body of wt/q1/NlsGge/InfiniteVolume/Thermodynamic/TightnessWeightedLift.lean, lines 4-end) =====
section


end
-- ===== END M010 =====

--
section


end
-- ===== END M011 =====

--
section


end
-- ===== END M012 =====

--
section


end
-- ===== END M013 =====

--
section


end
-- ===== END M014 =====

--
section


end
-- ===== END M015 =====

--
section


end
-- ===== END M016 =====

--
section


end
-- ===== END M017 =====

--
section


end
-- ===== END M018 =====

--
section


end
-- ===== END M019 =====

--
section


end
-- ===== END M020 =====

--
section


end
-- ===== END M021 =====

--
section


end
-- ===== END M022 =====

--
section


end
-- ===== END M023 =====

--
section


end
-- ===== END M024 =====

--
section


end
-- ===== END M025 =====

--
section


end
-- ===== END M026 =====

--
section


end
-- ===== END M027 =====

--
section


end
-- ===== END M028 =====

--
section


end
-- ===== END M029 =====

--
section


end
-- ===== END M030 =====

--
section


end
-- ===== END M031 =====

--
section


end
-- ===== END M032 =====

--
section


end
-- ===== END M033 =====

--
section


end
-- ===== END M034 =====

--
section


end
-- ===== END M035 =====

--
section


end
-- ===== END M036 =====

--
section


end
-- ===== END M037 =====

--
section


end
-- ===== END M038 =====

--
section


end
-- ===== END M039 =====

--
section


end
-- ===== END M040 =====

--
section


end
-- ===== END M041 =====

--
section


end
-- ===== END M042 =====

--
section


end
-- ===== END M043 =====

--
section


end
-- ===== END M044 =====

--
section


end
-- ===== END M045 =====

--
section


end
-- ===== END M046 =====

--
section


end
-- ===== END M047 =====

--
section


end
-- ===== END M048 =====

--
section


end
-- ===== END M049 =====

--
section


end
-- ===== END M050 =====

--
section


end
-- ===== END M051 =====

--
section


end
-- ===== END M052 =====

--
section


end
-- ===== END M053 =====

--
section


end
-- ===== END M054 =====

--
section


end
-- ===== END M055 =====

--
section


end
-- ===== END M056 =====

--
section


end
-- ===== END M057 =====

--
section


end
-- ===== END M058 =====

-- ===== BEGIN M059 NlsGge.InfiniteVolume.Nls.PeriodicLawsFlowConditional (verbatim body of wt/q1/NlsGge/InfiniteVolume/Nls/PeriodicLawsFlowConditional.lean, lines 6-end) =====
section


end
-- ===== END M059 =====

-- ===== BEGIN M060 NlsGge.InfiniteVolume.Nls.TrajectoryConvergenceReduction (verbatim body of wt/q1/NlsGge/InfiniteVolume/Nls/TrajectoryConvergenceReduction.lean, lines 5-end) =====
section


end
-- ===== END M060 =====

-- ===== BEGIN M061 NlsGge.InfiniteVolume.Nls.PeriodicStationarityConditional (verbatim body of wt/q1/NlsGge/InfiniteVolume/Nls/PeriodicStationarityConditional.lean, lines 4-end) =====
section


end
-- ===== END M061 =====

-- ===== BEGIN M062 NlsGge.InfiniteVolume.Nls.PeriodicTightness (verbatim body of wt/q1/NlsGge/InfiniteVolume/Nls/PeriodicTightness.lean, lines 4-end) =====
section


end
-- ===== END M062 =====

-- ===== BEGIN M063 NlsGge.InfiniteVolume.Nls.PeriodicRectangles (verbatim body of wt/q1/NlsGge/InfiniteVolume/Nls/PeriodicRectangles.lean, lines 5-end) =====
section


end
-- ===== END M063 =====

-- ===== BEGIN M064 NlsGge.InfiniteVolume.Nls.PeriodicCanonicalDensity (verbatim body of wt/q1/NlsGge/InfiniteVolume/Nls/PeriodicCanonicalDensity.lean, lines 5-end) =====
section


end
-- ===== END M064 =====

-- ===== BEGIN M065 NlsGge.InfiniteVolume.Nls.PeriodicDensityNumerics (verbatim body of wt/q1/NlsGge/InfiniteVolume/Nls/PeriodicDensityNumerics.lean, lines 4-end) =====
section


end
-- ===== END M065 =====

-- ===== BEGIN M066 NlsGge.InfiniteVolume.Nls.PeriodicCanonicalRectangles (verbatim body of wt/q1/NlsGge/InfiniteVolume/Nls/PeriodicCanonicalRectangles.lean, lines 3-end) =====
section


end
-- ===== END M066 =====

-- ===== BEGIN M067 NlsGge.InfiniteVolume.Thermodynamic.TightnessStaticEnergy (verbatim body of wt/q1/NlsGge/InfiniteVolume/Thermodynamic/TightnessStaticEnergy.lean, lines 3-end) =====
section



end
-- ===== END M067 =====

--
section


end
-- ===== END M068 =====

-- ===== BEGIN M069 NlsGge.InfiniteVolume.Thermodynamic.TightnessCompactEmbedding (verbatim body of wt/q1/NlsGge/InfiniteVolume/Thermodynamic/TightnessCompactEmbedding.lean, lines 4-end) =====
section


end
-- ===== END M069 =====

--
section


end
-- ===== END M070 =====

-- ===== BEGIN M071 NlsGge.InfiniteVolume.Thermodynamic.TightnessGeneric (verbatim body of wt/q1/NlsGge/InfiniteVolume/Thermodynamic/TightnessGeneric.lean, lines 2-end) =====
section


end
-- ===== END M071 =====

-- ===== BEGIN M072 NlsGge.InfiniteVolume.Thermodynamic.TightnessCompatibleProduct (verbatim body of wt/q1/NlsGge/InfiniteVolume/Thermodynamic/TightnessCompatibleProduct.lean, lines 4-end) =====
section


end
-- ===== END M072 =====

-- ===== BEGIN M073 NlsGge.InfiniteVolume.Thermodynamic.TightnessCutoffAssembly (verbatim body of wt/q1/NlsGge/InfiniteVolume/Thermodynamic/TightnessCutoffAssembly.lean, lines 3-end) =====
section


end
-- ===== END M073 =====

-- ===== BEGIN M074 NlsGge.InfiniteVolume.Thermodynamic.TightnessCanonicalTail (verbatim body of wt/q1/NlsGge/InfiniteVolume/Thermodynamic/TightnessCanonicalTail.lean, lines 3-end) =====
section


end
-- ===== END M074 =====

-- ===== BEGIN M075 NlsGge.InfiniteVolume.Thermodynamic.TightnessSmallPeriods (verbatim body of wt/q1/NlsGge/InfiniteVolume/Thermodynamic/TightnessSmallPeriods.lean, lines 2-end) =====
section


end
-- ===== END M075 =====

--
section

/-! Conditional ST-01 with the exact approved conclusion. Only the COMPLETE
approved FP-01, FP-08 and MO-01 Props are conditional inputs. -/
set_option autoImplicit false
noncomputable section
open scoped NNReal ENNReal ContDiff
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Signed
open NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7FP01Probe
open NlsGge.Hierarchy.Positive
namespace NlsGge.Thermodynamic
variable (hFP01 :
    ∀ (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (hβ : IsAdmissible p b β) (L : ℝ) (hL : 0 < L),
      -- every finite Fourier normalizer is a genuine positive finite number
      (∃ (hE : ∀ N : ℕ, FourierEnergySummable β L N),
        ∀ N : ℕ, 0 < fourierPartition β L N (hE N) ∧ fourierPartition β L N (hE N) < ⊤) ∧
      -- every finite-gap (active set Λ) normalizer is a genuine positive finite number
      (∀ Λ : Finset ℤ, ∃ hE : FiniteGap.FiniteGapEnergySummable β L hL Λ,
        0 < FiniteGap.finiteGapPartition β L hL Λ hE ∧ FiniteGap.finiteGapPartition β L hL Λ hE < ⊤) ∧
      -- one Borel probability μ_{W,L} on smooth fields: the Sobolev weak limit of the Fourier laws, unique
      (∃! μ : Measure (SmoothPeriodic L), IsProbabilityMeasure μ ∧ IsFourierCanonicalLimit β L hL μ) ∧
      (∀ μ : Measure (SmoothPeriodic L), IsProbabilityMeasure μ → IsFourierCanonicalLimit β L hL μ →
        -- every increasing finite-gap exhaustion: positive finite normalizers and Sobolev weak convergence to μ
        (∀ Λs : ℕ → Finset ℤ, Monotone Λs → (∀ n : ℤ, ∃ k : ℕ, n ∈ Λs k) →
          ∃ (hE : ∀ k : ℕ, FiniteGap.FiniteGapEnergySummable β L hL (Λs k))
            (hpos : ∀ k : ℕ, 0 < FiniteGap.finiteGapPartition β L hL (Λs k) (hE k))
            (hfin : ∀ k : ℕ, FiniteGap.finiteGapPartition β L hL (Λs k) (hE k) < ⊤),
            ∀ m : ℕ, 1 ≤ m → ∀ G : BoundedContinuousFunction (PeriodicSobolev L m) ℝ,
              Tendsto (fun k : ℕ => ∫ u, G (physicalSobolevEmbedding L hL m u)
                  ∂(FiniteGap.finiteGapLaw β L hL (Λs k) (hE k) (hpos k) (hfin k)))
                atTop (𝓝 (∫ u, G (physicalSobolevEmbedding L hL m u) ∂μ))) ∧
        -- weak convergence in the physical weighted space X_{S,s,L} = WeightedCircle (convexSobolevWeight … S s) L of DEF-WEIGHTED,
        -- for EACH convexifying reference S = W + a₀ + a₂ r² of β and each 1/2 < s < 1 - 1/p; laws on smooth fields are carried by X
        -- through its measurable field realization `smoothFromCoefficients` (same μ, same finite-gap laws)
        (∀ (a₀ a₂ : ℝ) (ha₀ : 0 ≤ a₀) (ha₂ : 0 ≤ a₂) (hσ : IsConvexReference p b (physicalCorrection β a₀ a₂)) (s : ℝ), 1 / 2 < s → s < 1 - 1 / p →
          ∃ ν : @Measure (NlsGge.InfiniteVolume.WeightedCircle
              (NlsGge.InfiniteVolume.convexSobolevWeight (lt_trans two_pos hp) hσ s) L) (borel _),
            @IsProbabilityMeasure _ (borel _) ν ∧
            @Measure.map _ _ (borel _) _ (smoothFromCoefficients (lt_trans two_pos hp) hb hσ s hL) ν = μ ∧
            (∃ (hE : ∀ N : ℕ, FourierEnergySummable β L N)
              (hpos : ∀ N : ℕ, 0 < fourierPartition β L N (hE N))
              (hfin : ∀ N : ℕ, fourierPartition β L N (hE N) < ⊤),
              ∀ G : BoundedContinuousFunction (NlsGge.InfiniteVolume.WeightedCircle
                  (NlsGge.InfiniteVolume.convexSobolevWeight (lt_trans two_pos hp) hσ s) L) ℝ,
                Tendsto (fun N : ℕ => ∫ z, G (coordsToCircle
                    (NlsGge.InfiniteVolume.convexSobolevWeight (lt_trans two_pos hp) hσ s) L N z)
                    ∂(normalizedFourierCoordinateMeasure β L N (hE N) (hpos N) (hfin N)))
                  atTop (𝓝 (∫ x, G x ∂ν))) ∧
            (∀ Λs : ℕ → Finset ℤ, Monotone Λs → (∀ n : ℤ, ∃ k : ℕ, n ∈ Λs k) →
              ∃ (hE : ∀ k : ℕ, FiniteGap.FiniteGapEnergySummable β L hL (Λs k))
                (hpos : ∀ k : ℕ, 0 < FiniteGap.finiteGapPartition β L hL (Λs k) (hE k))
                (hfin : ∀ k : ℕ, FiniteGap.finiteGapPartition β L hL (Λs k) (hE k) < ⊤)
                (ν' : ℕ → @Measure (NlsGge.InfiniteVolume.WeightedCircle
                  (NlsGge.InfiniteVolume.convexSobolevWeight (lt_trans two_pos hp) hσ s) L) (borel _)),
                (∀ k : ℕ, @IsProbabilityMeasure _ (borel _) (ν' k) ∧
                  @Measure.map _ _ (borel _) _ (smoothFromCoefficients (lt_trans two_pos hp) hb hσ s hL) (ν' k) =
                    FiniteGap.finiteGapLaw β L hL (Λs k) (hE k) (hpos k) (hfin k)) ∧
                ∀ G : BoundedContinuousFunction (NlsGge.InfiniteVolume.WeightedCircle
                    (NlsGge.InfiniteVolume.convexSobolevWeight (lt_trans two_pos hp) hσ s) L) ℝ,
                  Tendsto (fun k : ℕ => ∫ x, G x ∂(ν' k)) atTop (𝓝 (∫ x, G x ∂ν)))) ∧
        -- likelihood representation for each convexifying reference S = W + a₀ + a₂ r²
        (∀ (a₀ a₂ : ℝ) (ha₀ : 0 ≤ a₀) (ha₂ : 0 ≤ a₂) (hσ : IsConvexReference p b (physicalCorrection β a₀ a₂)),
          ∃ (f : SmoothPeriodic L → ℝ) (hE : ∀ N : ℕ, FourierEnergySummable β L N),
            Measurable f ∧ (∀ u, 0 < f u) ∧
            Integrable f (physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hσ L hL) ∧
            0 < ∫ u, f u ∂(physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hσ L hL) ∧
            (∀ N : ℕ, Integrable (fun u : SmoothPeriodic L =>
                liftedFourierDensity β (physicalCorrection β a₀ a₂) L N (hE N) u.val)
              (physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hσ L hL)) ∧
            Tendsto (fun N : ℕ => ∫ u, |liftedFourierDensity β (physicalCorrection β a₀ a₂) L N (hE N) u.val - f u|
                ∂(physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hσ L hL))
              atTop (𝓝 0) ∧
            μ = (ENNReal.ofReal (∫ u, f u ∂(physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hσ L hL)))⁻¹ •
              (physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hσ L hL).withDensity
                (fun u => ENNReal.ofReal (f u)))))
variable (hFP08 :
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


variable (hMO01 :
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

include hFP01 hFP08 hMO01

/-- ST-01, conditional only on the three complete approved physical input Props. -/
theorem canonical_tightness
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ)
    (hβ : IsAdmissible p b β) :
    (∀ L : {L : ℝ // 0 < L},
      ∃! ν : ProbabilityMeasure (SmoothPeriodic L.val),
        IsFourierCanonicalLimit β L.val L.property (ν : Measure (SmoothPeriodic L.val))) ∧
    ∀ (a₀ a₂ : ℝ), 0 ≤ a₀ → 0 ≤ a₂ →
    ∀ (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
      (σ : ℝ), 1 < σ → σ < p / 2 →
    ∀ (sys : GevreyCutoffSystem σ) (s : ℝ), 1 / 2 < s → s < 1 - 1 / p →
    let X := LocalWeighted (evenSeries (physicalCorrection β a₀ a₂))
      (IsConvexReference.evenSeries_pos (lt_trans two_pos hp) hsc) s sys
    (∀ (L : {L : ℝ // 0 < L}) (ν : ProbabilityMeasure (SmoothPeriodic L.val)),
      IsFourierCanonicalLimit β L.val L.property (ν : Measure (SmoothPeriodic L.val)) →
      ∃! lam : ProbabilityMeasure X,
        lam.map (fun u : X => u.val) = ν.map (fun u : SmoothPeriodic L.val => u.val)) ∧
    ∀ (L : ℕ → {L : ℝ // 0 < L}),
      Tendsto (fun n => (L n).val) atTop atTop →
    ∀ (ν : (n : ℕ) → ProbabilityMeasure (SmoothPeriodic (L n).val)),
      (∀ n, IsFourierCanonicalLimit β (L n).val (L n).property
        (ν n : Measure (SmoothPeriodic (L n).val))) →
    ∀ (lam : ℕ → ProbabilityMeasure X),
      (∀ n, (lam n).map (fun u : X => u.val) =
        (ν n).map (fun u : SmoothPeriodic (L n).val => u.val)) →
    (∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set X, IsCompact K ∧
      ∀ n, 1 - ε ≤ (lam n : Measure X) K) ∧
    (∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set SmoothLocal, IsCompact K ∧
      ∀ n, 1 - ε ≤ ((ν n).map (fun u : SmoothPeriodic (L n).val => u.val) :
        Measure SmoothLocal) K) ∧
    (∃ (φ : ℕ → ℕ) (μ : ProbabilityMeasure X), StrictMono φ ∧
      Tendsto (lam ∘ φ) atTop (𝓝 μ) ∧
      Tendsto (fun k => (ν (φ k)).map
        (fun u : SmoothPeriodic (L (φ k)).val => u.val)) atTop
        (𝓝 (μ.map (fun u : X => u.val)))) ∧
    (∀ (φ : ℕ → ℕ) (μ : ProbabilityMeasure X), StrictMono φ →
      Tendsto (lam ∘ φ) atTop (𝓝 μ) →
      Tendsto (fun k => (ν (φ k)).map
        (fun u : SmoothPeriodic (L (φ k)).val => u.val)) atTop
        (𝓝 (μ.map (fun u : X => u.val)))) := by
  constructor
  · intro L
    obtain ⟨μ, hμ, huniq⟩ := (hFP01 p b hp hb β hβ L.val L.property).2.2.1
    refine ⟨⟨μ, hμ.1⟩, hμ.2, ?_⟩
    intro ν hν
    exact Subtype.ext (huniq ν ⟨inferInstance, hν⟩)
  · intro a₀ a₂ ha₀ ha₂ hsc σ hσ hσp sys s hs hsp
    dsimp only
    constructor
    · intro L ν hν
      obtain ⟨ρ, hρ, hmap, _, _⟩ :=
        ((hFP01 p b hp hb β hβ L.val L.property).2.2.2 ν inferInstance hν).2.1 a₀ a₂ ha₀ ha₂ hsc s hs hsp
      exact ST01Lift.exists_unique_local_lift p b hp hb _ hsc σ hσ hσp sys s L.val L.property ν ρ hρ hmap
    · intro L hL ν hν lam hlam
      let sc := physicalCorrection β a₀ a₂
      let X := LocalWeighted (evenSeries sc) (IsConvexReference.evenSeries_pos (lt_trans two_pos hp) hsc) s sys
      letI : PolishSpace X := localConvexWeighted_polishSpace' sys hp hb hsc (zero_lt_one.trans hσ) hσp s
      have hi : Continuous (fun u : X => u.val) :=
        continuous_localSpace_inclusion_convex (lt_trans two_pos hp) hb hsc sys
      obtain ⟨a, ha, _, has, _⟩ := ST01Generic.exists_stronger_damping_exponent hp hs hsp
      obtain ⟨N, hN⟩ := ST01Generic.exists_period_tail_ge_one L hL
      have htails := ST01Static.canonical_cutoff_norm_tails hFP08 hMO01 p b hp hb β hβ
        sc hsc σ hσ hσp sys s a ha (fun n => L (n + N)) hN
        (fun n => ν (n + N)) (fun n => hν (n + N))
        (fun n => lam (n + N)) (fun n => hlam (n + N))
      have hcoord := ST01Product.compact_cutoffs_of_stronger_norm_tails
        (evenSeries sc) (IsConvexReference.evenSeries_pos (lt_trans two_pos hp) hsc)
        sys has (fun n => lam (n + N)) htails
      have hctail := ST01Product.localWeighted_compact_containment_of_cutoffs
        p b hp hb sc hsc σ hσ hσp sys s (fun n => lam (n + N)) hcoord
      have hc := ST01Generic.compact_containment_of_tail lam N hctail
      have himage := ST01Generic.compact_containment_image lam (fun u : X => u.val) hi hc
      have hsub := ST01Generic.subsequence_and_image_of_compact_containment lam (fun u : X => u.val) hi hc
      refine ⟨hc, ?_, ?_, ?_⟩
      · intro ε hε
        obtain ⟨K, hK, h⟩ := himage ε hε
        exact ⟨K, hK, fun n => by rw [← hlam n]; exact h n⟩
      · obtain ⟨φ, μ, hφ, h1, h2⟩ := hsub
        refine ⟨φ, μ, hφ, h1, ?_⟩
        have e : (fun k => (ν (φ k)).map (fun u : SmoothPeriodic (L (φ k)).val => u.val)) =
            fun k => (lam (φ k)).map (fun u : X => u.val) := funext fun k => (hlam (φ k)).symm
        rw [e]; exact h2
      · intro φ μ _ hlim
        have e : (fun k => (ν (φ k)).map (fun u : SmoothPeriodic (L (φ k)).val => u.val)) =
            fun k => (lam (φ k)).map (fun u : X => u.val) := funext fun k => (hlam (φ k)).symm
        rw [e]
        exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim hi


end NlsGge.Thermodynamic

/-! ===== ST-01 conditional root (TightnessRoot.lean ab5e5bff content with the AMENDED FP-01 statement) ===== -/
namespace NlsGge.Thermodynamic
/-- the complete approved FP-01 statement body, verbatim from `signed_fixed_period_identification_of_FP05` -/
def FP01Statement : Prop :=
    ∀ (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (hβ : IsAdmissible p b β) (L : ℝ) (hL : 0 < L),
      -- every finite Fourier normalizer is a genuine positive finite number
      (∃ (hE : ∀ N : ℕ, FourierEnergySummable β L N),
        ∀ N : ℕ, 0 < fourierPartition β L N (hE N) ∧ fourierPartition β L N (hE N) < ⊤) ∧
      -- every finite-gap (active set Λ) normalizer is a genuine positive finite number
      (∀ Λ : Finset ℤ, ∃ hE : FiniteGap.FiniteGapEnergySummable β L hL Λ,
        0 < FiniteGap.finiteGapPartition β L hL Λ hE ∧ FiniteGap.finiteGapPartition β L hL Λ hE < ⊤) ∧
      -- one Borel probability μ_{W,L} on smooth fields: the Sobolev weak limit of the Fourier laws, unique
      (∃! μ : Measure (SmoothPeriodic L), IsProbabilityMeasure μ ∧ IsFourierCanonicalLimit β L hL μ) ∧
      (∀ μ : Measure (SmoothPeriodic L), IsProbabilityMeasure μ → IsFourierCanonicalLimit β L hL μ →
        -- every increasing finite-gap exhaustion: positive finite normalizers and Sobolev weak convergence to μ
        (∀ Λs : ℕ → Finset ℤ, Monotone Λs → (∀ n : ℤ, ∃ k : ℕ, n ∈ Λs k) →
          ∃ (hE : ∀ k : ℕ, FiniteGap.FiniteGapEnergySummable β L hL (Λs k))
            (hpos : ∀ k : ℕ, 0 < FiniteGap.finiteGapPartition β L hL (Λs k) (hE k))
            (hfin : ∀ k : ℕ, FiniteGap.finiteGapPartition β L hL (Λs k) (hE k) < ⊤),
            ∀ m : ℕ, 1 ≤ m → ∀ G : BoundedContinuousFunction (PeriodicSobolev L m) ℝ,
              Tendsto (fun k : ℕ => ∫ u, G (physicalSobolevEmbedding L hL m u)
                  ∂(FiniteGap.finiteGapLaw β L hL (Λs k) (hE k) (hpos k) (hfin k)))
                atTop (𝓝 (∫ u, G (physicalSobolevEmbedding L hL m u) ∂μ))) ∧
        -- weak convergence in the physical weighted space X_{S,s,L} = WeightedCircle (convexSobolevWeight … S s) L of DEF-WEIGHTED,
        -- for EACH convexifying reference S = W + a₀ + a₂ r² of β and each 1/2 < s < 1 - 1/p; laws on smooth fields are carried by X
        -- through its measurable field realization `smoothFromCoefficients` (same μ, same finite-gap laws)
        (∀ (a₀ a₂ : ℝ) (ha₀ : 0 ≤ a₀) (ha₂ : 0 ≤ a₂) (hσ : IsConvexReference p b (physicalCorrection β a₀ a₂)) (s : ℝ), 1 / 2 < s → s < 1 - 1 / p →
          ∃ ν : @Measure (NlsGge.InfiniteVolume.WeightedCircle
              (NlsGge.InfiniteVolume.convexSobolevWeight (lt_trans two_pos hp) hσ s) L) (borel _),
            @IsProbabilityMeasure _ (borel _) ν ∧
            @Measure.map _ _ (borel _) _ (smoothFromCoefficients (lt_trans two_pos hp) hb hσ s hL) ν = μ ∧
            (∃ (hE : ∀ N : ℕ, FourierEnergySummable β L N)
              (hpos : ∀ N : ℕ, 0 < fourierPartition β L N (hE N))
              (hfin : ∀ N : ℕ, fourierPartition β L N (hE N) < ⊤),
              ∀ G : BoundedContinuousFunction (NlsGge.InfiniteVolume.WeightedCircle
                  (NlsGge.InfiniteVolume.convexSobolevWeight (lt_trans two_pos hp) hσ s) L) ℝ,
                Tendsto (fun N : ℕ => ∫ z, G (coordsToCircle
                    (NlsGge.InfiniteVolume.convexSobolevWeight (lt_trans two_pos hp) hσ s) L N z)
                    ∂(normalizedFourierCoordinateMeasure β L N (hE N) (hpos N) (hfin N)))
                  atTop (𝓝 (∫ x, G x ∂ν))) ∧
            (∀ Λs : ℕ → Finset ℤ, Monotone Λs → (∀ n : ℤ, ∃ k : ℕ, n ∈ Λs k) →
              ∃ (hE : ∀ k : ℕ, FiniteGap.FiniteGapEnergySummable β L hL (Λs k))
                (hpos : ∀ k : ℕ, 0 < FiniteGap.finiteGapPartition β L hL (Λs k) (hE k))
                (hfin : ∀ k : ℕ, FiniteGap.finiteGapPartition β L hL (Λs k) (hE k) < ⊤)
                (ν' : ℕ → @Measure (NlsGge.InfiniteVolume.WeightedCircle
                  (NlsGge.InfiniteVolume.convexSobolevWeight (lt_trans two_pos hp) hσ s) L) (borel _)),
                (∀ k : ℕ, @IsProbabilityMeasure _ (borel _) (ν' k) ∧
                  @Measure.map _ _ (borel _) _ (smoothFromCoefficients (lt_trans two_pos hp) hb hσ s hL) (ν' k) =
                    FiniteGap.finiteGapLaw β L hL (Λs k) (hE k) (hpos k) (hfin k)) ∧
                ∀ G : BoundedContinuousFunction (NlsGge.InfiniteVolume.WeightedCircle
                    (NlsGge.InfiniteVolume.convexSobolevWeight (lt_trans two_pos hp) hσ s) L) ℝ,
                  Tendsto (fun k : ℕ => ∫ x, G x ∂(ν' k)) atTop (𝓝 (∫ x, G x ∂ν)))) ∧
        -- likelihood representation for each convexifying reference S = W + a₀ + a₂ r²
        (∀ (a₀ a₂ : ℝ) (ha₀ : 0 ≤ a₀) (ha₂ : 0 ≤ a₂) (hσ : IsConvexReference p b (physicalCorrection β a₀ a₂)),
          ∃ (f : SmoothPeriodic L → ℝ) (hE : ∀ N : ℕ, FourierEnergySummable β L N),
            Measurable f ∧ (∀ u, 0 < f u) ∧
            Integrable f (physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hσ L hL) ∧
            0 < ∫ u, f u ∂(physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hσ L hL) ∧
            (∀ N : ℕ, Integrable (fun u : SmoothPeriodic L =>
                liftedFourierDensity β (physicalCorrection β a₀ a₂) L N (hE N) u.val)
              (physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hσ L hL)) ∧
            Tendsto (fun N : ℕ => ∫ u, |liftedFourierDensity β (physicalCorrection β a₀ a₂) L N (hE N) u.val - f u|
                ∂(physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hσ L hL))
              atTop (𝓝 0) ∧
            μ = (ENNReal.ofReal (∫ u, f u ∂(physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hσ L hL)))⁻¹ •
              (physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hσ L hL).withDensity
                (fun u => ENNReal.ofReal (f u))))

/-- the complete approved FP-08 statement body (`canonical_nls_invariant`) -/
def FP08Statement : Prop :=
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
      (∀ α : ℝ, Measurable (CP7FP08Probe.phaseRotate L α) ∧ μ.map (CP7FP08Probe.phaseRotate L α) = μ)

/-- the complete approved MO-01 statement body (`factorial_charge_means`) -/
def MO01Statement : Prop :=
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
                C * ((j : ℝ) + 1) ^ (p / 2 - 1))

/-- the exact approved ST-01 type (`canonical_tightness`) as a `Prop`. -/
def ST01Statement : Prop :=
    ∀ (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (hβ : IsAdmissible p b β),
    (∀ L : {L : ℝ // 0 < L},
      ∃! ν : ProbabilityMeasure (SmoothPeriodic L.val),
        IsFourierCanonicalLimit β L.val L.property (ν : Measure (SmoothPeriodic L.val))) ∧
    ∀ (a₀ a₂ : ℝ), 0 ≤ a₀ → 0 ≤ a₂ →
    ∀ (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
      (σ : ℝ), 1 < σ → σ < p / 2 →
    ∀ (sys : GevreyCutoffSystem σ) (s : ℝ), 1 / 2 < s → s < 1 - 1 / p →
    let X := LocalWeighted (evenSeries (physicalCorrection β a₀ a₂))
      (IsConvexReference.evenSeries_pos (lt_trans two_pos hp) hsc) s sys
    (∀ (L : {L : ℝ // 0 < L}) (ν : ProbabilityMeasure (SmoothPeriodic L.val)),
      IsFourierCanonicalLimit β L.val L.property (ν : Measure (SmoothPeriodic L.val)) →
      ∃! lam : ProbabilityMeasure X,
        lam.map (fun u : X => u.val) = ν.map (fun u : SmoothPeriodic L.val => u.val)) ∧
    ∀ (L : ℕ → {L : ℝ // 0 < L}),
      Tendsto (fun n => (L n).val) atTop atTop →
    ∀ (ν : (n : ℕ) → ProbabilityMeasure (SmoothPeriodic (L n).val)),
      (∀ n, IsFourierCanonicalLimit β (L n).val (L n).property
        (ν n : Measure (SmoothPeriodic (L n).val))) →
    ∀ (lam : ℕ → ProbabilityMeasure X),
      (∀ n, (lam n).map (fun u : X => u.val) =
        (ν n).map (fun u : SmoothPeriodic (L n).val => u.val)) →
    (∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set X, IsCompact K ∧
      ∀ n, 1 - ε ≤ (lam n : Measure X) K) ∧
    (∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set SmoothLocal, IsCompact K ∧
      ∀ n, 1 - ε ≤ ((ν n).map (fun u : SmoothPeriodic (L n).val => u.val) :
        Measure SmoothLocal) K) ∧
    (∃ (φ : ℕ → ℕ) (μ : ProbabilityMeasure X), StrictMono φ ∧
      Tendsto (lam ∘ φ) atTop (𝓝 μ) ∧
      Tendsto (fun k => (ν (φ k)).map
        (fun u : SmoothPeriodic (L (φ k)).val => u.val)) atTop
        (𝓝 (μ.map (fun u : X => u.val)))) ∧
    (∀ (φ : ℕ → ℕ) (μ : ProbabilityMeasure X), StrictMono φ →
      Tendsto (lam ∘ φ) atTop (𝓝 μ) →
      Tendsto (fun k => (ν (φ k)).map
        (fun u : SmoothPeriodic (L (φ k)).val => u.val)) atTop
        (𝓝 (μ.map (fun u : X => u.val)))) 

/-- ST-01 conditional on the three complete approved physical input statements. -/
theorem canonical_tightness_of_inputs_signs (h1 : FP01Statement) (h8 : FP08Statement) (hm : MO01Statement) :
    ST01Statement :=
  fun p b hp hb β hβ => canonical_tightness h1 h8 hm p b hp hb β hβ



end NlsGge.Thermodynamic
end
end
-- ===== END ST =====

-- ===== P3 section: instantiation with proved frozen-tree terms (only FP-08 left open) and sorry-free pins =====
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Signed
open NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7FP01Probe
open NlsGge.Hierarchy.Positive
open scoped NNReal ENNReal ContDiff
namespace NlsGge.Thermodynamic

/-- Signed FP-01, proved (Lane-free: FP01Signed + the FP-05 root term reproduced inline). -/
theorem fp01Statement_holds_P3 : FP01Statement :=
  NlsGge.Signed.Periodic.signed_fixed_period_identification_signed_of_FP05
    (NlsGge.Signed.Periodic.FP05Root1121.FP05_of_FP04_FP06_FP11 NlsGge.Signed.Periodic.fp04Statement_holds
      NlsGge.Signed.Periodic.FP06ChainD1.fp06_holds NlsGge.Signed.Periodic.FP06ChainD1.fp11_holds)

/-- MO-01, proved (FP06ChainD1). -/
theorem mo01Statement_holds_P3 : MO01Statement := NlsGge.Signed.Periodic.FP06ChainD1.mo01_holds

/-- ST-01 conditional ONLY on the approved FP-08 statement. -/
theorem st01_of_fp08 (h8 : FP08Statement) : ST01Statement :=
  canonical_tightness_of_inputs_signs fp01Statement_holds_P3 h8 mo01Statement_holds_P3

/-- rfl pins of the ST01-local input Props to the frozen proved-term types. -/
theorem P3_FP01Statement_eq_FP01SignedStatement :
    FP01Statement = NlsGge.Signed.Periodic.FP01SignedStatement := rfl
theorem P3_MO01Statement_eq_MO01Root : MO01Statement = NlsGge.InfiniteVolume.Moments.MO01Statement := rfl

end NlsGge.Thermodynamic
end

--
-- (lines 17-18), type lines copied mechanically (trailing ` := by` dropped).
section
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Signed
open NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7FP01Probe
open scoped ENNReal
namespace NlsGge.Thermodynamic
theorem P3_ST01Statement_eq_approved : ST01Statement =
  ∀ (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (hβ : IsAdmissible p b β),
    (∀ L : {L : ℝ // 0 < L},
      ∃! ν : ProbabilityMeasure (SmoothPeriodic L.val),
        IsFourierCanonicalLimit β L.val L.property (ν : Measure (SmoothPeriodic L.val))) ∧
    ∀ (a₀ a₂ : ℝ), 0 ≤ a₀ → 0 ≤ a₂ →
    ∀ (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
      (σ : ℝ), 1 < σ → σ < p / 2 →
    ∀ (sys : GevreyCutoffSystem σ) (s : ℝ), 1 / 2 < s → s < 1 - 1 / p →
    let X := LocalWeighted (evenSeries (physicalCorrection β a₀ a₂))
      (IsConvexReference.evenSeries_pos (lt_trans two_pos hp) hsc) s sys
    (∀ (L : {L : ℝ // 0 < L}) (ν : ProbabilityMeasure (SmoothPeriodic L.val)),
      IsFourierCanonicalLimit β L.val L.property (ν : Measure (SmoothPeriodic L.val)) →
      ∃! lam : ProbabilityMeasure X,
        lam.map (fun u : X => u.val) = ν.map (fun u : SmoothPeriodic L.val => u.val)) ∧
    ∀ (L : ℕ → {L : ℝ // 0 < L}),
      Tendsto (fun n => (L n).val) atTop atTop →
    ∀ (ν : (n : ℕ) → ProbabilityMeasure (SmoothPeriodic (L n).val)),
      (∀ n, IsFourierCanonicalLimit β (L n).val (L n).property
        (ν n : Measure (SmoothPeriodic (L n).val))) →
    ∀ (lam : ℕ → ProbabilityMeasure X),
      (∀ n, (lam n).map (fun u : X => u.val) =
        (ν n).map (fun u : SmoothPeriodic (L n).val => u.val)) →
    (∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set X, IsCompact K ∧
      ∀ n, 1 - ε ≤ (lam n : Measure X) K) ∧
    (∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set SmoothLocal, IsCompact K ∧
      ∀ n, 1 - ε ≤ ((ν n).map (fun u : SmoothPeriodic (L n).val => u.val) :
        Measure SmoothLocal) K) ∧
    (∃ (φ : ℕ → ℕ) (μ : ProbabilityMeasure X), StrictMono φ ∧
      Tendsto (lam ∘ φ) atTop (𝓝 μ) ∧
      Tendsto (fun k => (ν (φ k)).map
        (fun u : SmoothPeriodic (L (φ k)).val => u.val)) atTop
        (𝓝 (μ.map (fun u : X => u.val)))) ∧
    (∀ (φ : ℕ → ℕ) (μ : ProbabilityMeasure X), StrictMono φ →
      Tendsto (lam ∘ φ) atTop (𝓝 μ) →
      Tendsto (fun k => (ν (φ k)).map
        (fun u : SmoothPeriodic (L (φ k)).val => u.val)) atTop
        (𝓝 (μ.map (fun u : X => u.val)))) := rfl

/-- The approved ST-01 header (lines copied mechanically), with the single extra binder `h8 : FP08Statement`. -/
theorem canonical_tightness_of_fp08_P3 (h8 : FP08Statement)
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ)
    (hβ : IsAdmissible p b β) :
    (∀ L : {L : ℝ // 0 < L},
      ∃! ν : ProbabilityMeasure (SmoothPeriodic L.val),
        IsFourierCanonicalLimit β L.val L.property (ν : Measure (SmoothPeriodic L.val))) ∧
    ∀ (a₀ a₂ : ℝ), 0 ≤ a₀ → 0 ≤ a₂ →
    ∀ (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
      (σ : ℝ), 1 < σ → σ < p / 2 →
    ∀ (sys : GevreyCutoffSystem σ) (s : ℝ), 1 / 2 < s → s < 1 - 1 / p →
    let X := LocalWeighted (evenSeries (physicalCorrection β a₀ a₂))
      (IsConvexReference.evenSeries_pos (lt_trans two_pos hp) hsc) s sys
    (∀ (L : {L : ℝ // 0 < L}) (ν : ProbabilityMeasure (SmoothPeriodic L.val)),
      IsFourierCanonicalLimit β L.val L.property (ν : Measure (SmoothPeriodic L.val)) →
      ∃! lam : ProbabilityMeasure X,
        lam.map (fun u : X => u.val) = ν.map (fun u : SmoothPeriodic L.val => u.val)) ∧
    ∀ (L : ℕ → {L : ℝ // 0 < L}),
      Tendsto (fun n => (L n).val) atTop atTop →
    ∀ (ν : (n : ℕ) → ProbabilityMeasure (SmoothPeriodic (L n).val)),
      (∀ n, IsFourierCanonicalLimit β (L n).val (L n).property
        (ν n : Measure (SmoothPeriodic (L n).val))) →
    ∀ (lam : ℕ → ProbabilityMeasure X),
      (∀ n, (lam n).map (fun u : X => u.val) =
        (ν n).map (fun u : SmoothPeriodic (L n).val => u.val)) →
    (∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set X, IsCompact K ∧
      ∀ n, 1 - ε ≤ (lam n : Measure X) K) ∧
    (∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set SmoothLocal, IsCompact K ∧
      ∀ n, 1 - ε ≤ ((ν n).map (fun u : SmoothPeriodic (L n).val => u.val) :
        Measure SmoothLocal) K) ∧
    (∃ (φ : ℕ → ℕ) (μ : ProbabilityMeasure X), StrictMono φ ∧
      Tendsto (lam ∘ φ) atTop (𝓝 μ) ∧
      Tendsto (fun k => (ν (φ k)).map
        (fun u : SmoothPeriodic (L (φ k)).val => u.val)) atTop
        (𝓝 (μ.map (fun u : X => u.val)))) ∧
    (∀ (φ : ℕ → ℕ) (μ : ProbabilityMeasure X), StrictMono φ →
      Tendsto (lam ∘ φ) atTop (𝓝 μ) →
      Tendsto (fun k => (ν (φ k)).map
        (fun u : SmoothPeriodic (L (φ k)).val => u.val)) atTop
        (𝓝 (μ.map (fun u : X => u.val)))) :=
  st01_of_fp08 h8 p b hp hb β hβ
end NlsGge.Thermodynamic
end

--
section
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Hierarchy.Positive NlsGge.Signed
open scoped ENNReal ContDiff
namespace NlsGge.Signed.Periodic
open CP7FP08Probe
theorem P3_FP08Statement_eq_approved : NlsGge.Thermodynamic.FP08Statement =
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
      (∀ α : ℝ, Measurable (phaseRotate L α) ∧ μ.map (phaseRotate L α) = μ) := rfl
end NlsGge.Signed.Periodic
end


-- ===== END PART1 =====
-- ===== BEGIN M076 NlsGge.Signed.Retained.PeriodicNlsFlowUniqueness (verbatim body of wt/q1/NlsGge/Signed/Retained/PeriodicNlsFlowUniqueness.lean, lines 4-end) =====
section


end
-- ===== END M076 =====
-- ===== BEGIN M077 NlsGge.Signed.PeriodicInvarianceFiniteGap (verbatim body of wt/q1/NlsGge/Signed/PeriodicInvarianceFiniteGap.lean, lines 3-end) =====
section


end
noncomputable section
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Hierarchy.Positive NlsGge.Signed
open scoped ENNReal ContDiff
-- ===== END M077 =====
-- ===== BEGIN PART3 =====

-- ===== END PART3 =====

-- ===== PART 4 =====
namespace NlsGge.Thermodynamic

/-- The FP-08 statement consumed by ST-01 is exactly the type proved by the FP-08 root. -/
theorem P3_FP08Statement_eq_root_type :
    FP08Statement = type_of% @NlsGge.Signed.Periodic.canonical_nls_invariant := rfl

/-- ST-01, unconditional. -/
theorem st01_holds_P3 : ST01Statement := st01_of_fp08 NlsGge.Signed.Periodic.canonical_nls_invariant

end NlsGge.Thermodynamic


-- ===== PART 5 (v2; R18 note N1): lines above are P3ST01Unconditional.lean (6e9b9c64…) unchanged =====
-- The FP-08 statement consumed by ST-01, pinned to the approved FP-08 type with every approved-file constant fully
-- qualified (type text of R5's `r5_root_has_approved_constants`, R5FP08Check2.lean:569-588), so no bare name can resolve
-- to `NlsGge.Signed.Periodic.periodTranslate`. The separate `fp08_periodTranslate_pin` (Part 3) is retained.
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Hierarchy.Positive NlsGge.Signed in
theorem P3_FP08Statement_eq_approved_qualified : NlsGge.Thermodynamic.FP08Statement =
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
        μ.map (NlsGge.Signed.Periodic.CP7FP08Probe.phaseRotate L α) = μ) := rfl
end


end
-- ##### P3ST02 END PART1 #####
-- ##### P3ST02 BEGIN SP02INL #####
/-! ===== INLINED verbatim (import lines removed): T NlsGge/Probability/ConditionalExpectation.lean sha256 e50d38e9175135e806ca4f31527f37810909883f0198f8c95bb56fb8fe2965fd. ===== -/
section P4InlineConditionalExpectation
end P4InlineConditionalExpectation
/-! ===== INLINED verbatim (import lines removed): T NlsGge/Probability/ForwardMartingale.lean sha256 c9ac9a8d111b4bb632c2b8bf111392f989f74bdd8fff16c81bc7ac22ef2d834b. ===== -/
section P4InlineForwardMartingale
end P4InlineForwardMartingale
/-! ===== INLINED verbatim (import lines removed): T NlsGge/Probability/CommonSpecification.lean sha256 c00b5d8a41bc3a42e641744ffaadc8b0f53f049b0523a450960d2383115fba1a. ===== -/
section P4InlineCommonSpecification
end P4InlineCommonSpecification
-- ##### P3ST02 END SP02INL #####
--
section


end
-- ===== END M078 =====
-- ===== BEGIN M079 NlsGge.InfiniteVolume.Thermodynamic.ConvergenceAssembly (verbatim body of wt/q1/NlsGge/InfiniteVolume/Thermodynamic/ConvergenceAssembly.lean, lines 5-end) =====
section


end
-- ===== END M079 =====
-- ##### P3ST02 BEGIN SP02BODY #####
section
/-! ===== SP-02 grand (author T-SP02, 2026-11-21). AUTHOR artifact; independent review required.
Below: lines 683-1328 and 1569-1966 of SIGN-RESTORE-20261120/rethread/sp02_from_sp05_signs.lean (77d05bd4, the
sign-rethreaded reviewed conditional proof), verbatim.  Its lines 13-682 (approved r3 block) and 1329-1568 (SP05R1 statement
blocks) are byte-identical to text already in grand3 and are dropped (build_sp02_grand.py asserts this).  The wrapper re-issues
the top-level context of the dropped header (its lines 30-35). ===== -/
section SP02GrandBody
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
-- END R3 BLOCK

/-! ## SP-02 conditional (author sp02-cond): section 1, sigma-algebra facts -/
namespace NlsGge.Specification.SP02Cond

open MeasureTheory ProbabilityTheory
open NlsGge.InfiniteVolume NlsGge.Specification

theorem exteriorSigma_anti {A B : Set ℝ} (h : A ⊆ B) : exteriorSigma B ≤ exteriorSigma A := by
  refine iSup_le fun x => ?_
  exact le_iSup (fun y : {x : ℝ // x ∉ A} =>
    MeasurableSpace.comap (fun u : SmoothLocal => u.toFun y.1) (borel ℂ)) ⟨x.1, fun hx => x.2 (h hx)⟩

theorem measurable_eval_exteriorSigma {A : Set ℝ} {y : ℝ} (hy : y ∉ A) :
    Measurable[exteriorSigma A] (fun u : SmoothLocal => u.toFun y) := by
  have hle : MeasurableSpace.comap (fun u : SmoothLocal => u.toFun y) (borel ℂ) ≤ exteriorSigma A :=
    le_iSup (fun z : {x : ℝ // x ∉ A} =>
      MeasurableSpace.comap (fun u : SmoothLocal => u.toFun z.1) (borel ℂ)) ⟨y, hy⟩
  exact (comap_measurable (fun u : SmoothLocal => u.toFun y)).mono hle le_rfl

theorem measurable_restrict_exteriorSigma {A : Set ℝ} (V : TopologicalSpace.Opens ℝ)
    (hV : Disjoint (V : Set ℝ) A) :
    Measurable[exteriorSigma A]
      (SmoothField.restrict (le_top : V ≤ ⊤) : SmoothLocal → SmoothField V) := by
  obtain ⟨D, hc, hd, hgen⟩ := exists_countable_dense_evaluation_set V
  letI : Countable D := hc.to_subtype
  have key : Measurable[exteriorSigma A]
      ((denseEvaluationMap V D) ∘ (SmoothField.restrict (le_top : V ≤ ⊤) : SmoothLocal → SmoothField V)) := by
    refine @measurable_pi_iff _ _ _ (exteriorSigma A) _ _ |>.mpr fun x => ?_
    have hx : (x.1 : ℝ) ∈ (V : Set ℝ) := x.1.2
    have hxA : (x.1 : ℝ) ∉ A := fun h => (Set.disjoint_left.mp hV hx) h
    have h1 := measurable_eval_exteriorSigma hxA
    have heq : (fun u : SmoothLocal =>
        (denseEvaluationMap V D ∘ (SmoothField.restrict (le_top : V ≤ ⊤) : SmoothLocal → SmoothField V)) u x)
        = fun u : SmoothLocal => u.toFun (x.1 : ℝ) := by
      funext u
      simp [denseEvaluationMap, SmoothField.restrict, Set.indicator_of_mem hx]
    rw [heq]; exact h1
  rw [measurable_iff_comap_le]
  have h2 : (SmoothField.instMeasurableSpace : MeasurableSpace (SmoothField V)) =
      MeasurableSpace.comap (denseEvaluationMap V D) (borel (D → ℂ)) := hgen.symm
  refine le_trans (MeasurableSpace.comap_mono (le_of_eq h2)) ?_
  rw [MeasurableSpace.comap_comp]
  have hb : (borel (D → ℂ)) = MeasurableSpace.pi := (BorelSpace.measurable_eq (α := D → ℂ)).symm
  rw [hb]
  exact key.comap_le

end NlsGge.Specification.SP02Cond

/-! ## section 2: the exhaustion data `X_n = r_{A_n}`, `Y_n = r_{C_{A_n}}` and the observation filtration -/
namespace NlsGge.Specification.SP02Cond

open MeasureTheory ProbabilityTheory
open NlsGge.InfiniteVolume NlsGge.Specification NlsGge.Specification.SonnetBR3

section Data

variable {additional : ℕ → ExteriorChoice} (F : ExteriorFamily additional)

/-- The family entry realizing the `n`-th unit-collar exhaustion step (`F.contains_exhaustion`). -/
noncomputable def kIdx (n : ℕ) : ℕ := Classical.choose (F.contains_exhaustion n)

/-- The `n`-th exhaustion choice. -/
noncomputable abbrev chN (n : ℕ) : ExteriorChoice := F.choice (kIdx F n)

theorem chN_interior (n : ℕ) :
    (chN F n).region.interior = Set.Ioo (-(n + 1 : ℝ)) (n + 1 : ℝ) :=
  (Classical.choose_spec (F.contains_exhaustion n)).1

theorem chN_collars (n : ℕ) :
    (chN F n).region.collars =
      (Set.Ioo (-(n + 1 : ℝ) - 1) (-(n + 1 : ℝ)) ∪ Set.Ioo (n + 1 : ℝ) ((n + 1 : ℝ) + 1)) :=
  (Classical.choose_spec (F.contains_exhaustion n)).2

/-- interior patch of the `n`-th step -/
noncomputable abbrev intP (n : ℕ) : TopologicalSpace.Opens ℝ := (chN F n).region.interiorPatch
/-- collar patch of the `n`-th step -/
noncomputable abbrev colP (n : ℕ) : TopologicalSpace.Opens ℝ := (chN F n).region.collarPatch

theorem intP_coe (n : ℕ) : ((intP F n : TopologicalSpace.Opens ℝ) : Set ℝ) =
    Set.Ioo (-(n + 1 : ℝ)) (n + 1 : ℝ) := chN_interior F n

theorem colP_coe (n : ℕ) : ((colP F n : TopologicalSpace.Opens ℝ) : Set ℝ) =
    (Set.Ioo (-(n + 1 : ℝ) - 1) (-(n + 1 : ℝ)) ∪ Set.Ioo (n + 1 : ℝ) ((n + 1 : ℝ) + 1)) :=
  chN_collars F n

theorem intP_le_intP_succ (n : ℕ) : intP F n ≤ intP F (n + 1) := by
  intro x hx
  have h : x ∈ Set.Ioo (-(n + 1 : ℝ)) (n + 1 : ℝ) := by rw [← intP_coe F n]; exact hx
  have : x ∈ Set.Ioo (-((n + 1 : ℕ) + 1 : ℝ)) ((n + 1 : ℕ) + 1 : ℝ) := by
    push_cast; constructor <;> linarith [h.1, h.2]
  rw [← intP_coe F (n + 1)] at this; exact this

theorem colP_le_intP_succ (n : ℕ) : colP F n ≤ intP F (n + 1) := by
  intro x hx
  have h : x ∈ (Set.Ioo (-(n + 1 : ℝ) - 1) (-(n + 1 : ℝ)) ∪ Set.Ioo (n + 1 : ℝ) ((n + 1 : ℝ) + 1)) := by
    rw [← colP_coe F n]; exact hx
  have : x ∈ Set.Ioo (-((n + 1 : ℕ) + 1 : ℝ)) ((n + 1 : ℕ) + 1 : ℝ) := by
    push_cast
    rcases h with h | h <;> constructor <;> linarith [h.1, h.2]
  rw [← intP_coe F (n + 1)] at this; exact this

theorem intP_le_succ_intP (n : ℕ) : intP F n ≤ (⊤ : TopologicalSpace.Opens ℝ) := le_top

/-- `X_n u = r_{A_n} u` -/
noncomputable def Xn (n : ℕ) (u : SmoothLocal) : SmoothField (intP F n) :=
  SmoothField.restrict (le_top : intP F n ≤ ⊤) u

/-- `Y_n u = r_{C_{A_n}} u` -/
noncomputable def Yn (n : ℕ) (u : SmoothLocal) : SmoothField (colP F n) :=
  SmoothField.restrict (le_top : colP F n ≤ ⊤) u

theorem Xn_eq (n : ℕ) : Xn F n = restrictInterior (chN F n) := rfl
theorem Yn_eq (n : ℕ) : Yn F n = restrictCollar (chN F n) := rfl

theorem measurable_Xn (n : ℕ) : Measurable (Xn F n) :=
  (smooth_structure_maps_measurable.1 (le_top : intP F n ≤ ⊤))

theorem measurable_Yn (n : ℕ) : Measurable (Yn F n) :=
  (smooth_structure_maps_measurable.1 (le_top : colP F n ≤ ⊤))

end Data

end NlsGge.Specification.SP02Cond


/-! The observation sigma-fields for the SP02 exhaustion
(`04_specification_uniqueness.tex`, lines 1050–1057). -/

set_option autoImplicit false

open MeasureTheory
open scoped Topology

namespace NlsGge.Specification.SP02Cond

open NlsGge.InfiniteVolume

variable {additional : ℕ → ExteriorChoice} (F : ExteriorFamily additional)

/-- The sigma-field generated by the interior and collar observations at step `n`. -/
noncomputable abbrev observationSigma (n : ℕ) : MeasurableSpace SmoothLocal :=
  MeasurableSpace.comap (fun u => (Xn F n u, Yn F n u))
    ((borel (SmoothField (intP F n))).prod (borel (SmoothField (colP F n))))

private theorem measurable_eval_comp_restrict {m : MeasurableSpace SmoothLocal}
    {U : TopologicalSpace.Opens ℝ} {x : ℝ} (hx : x ∈ (U : Set ℝ))
    (h : Measurable[m] (SmoothField.restrict (le_top : U ≤ ⊤))) :
    Measurable[m] (fun u : SmoothLocal => u.toFun x) := by
  have hjet : Continuous (fun v : SmoothField U => v.jet 0 ⟨x, hx⟩) :=
    (continuous_eval_const ⟨x, hx⟩).comp (SmoothField.continuous_jet 0)
  have heval : Continuous (fun v : SmoothField U => v.toFun x) :=
    hjet.congr fun v => by simp only [SmoothField.jet, ContinuousMap.coe_mk, iteratedDeriv_zero]
  simpa only [Function.comp_def, SmoothField.restrict, Set.indicator_of_mem hx] using
    heval.measurable.comp h

private theorem measurable_of_evaluations {m : MeasurableSpace SmoothLocal}
    {U : TopologicalSpace.Opens ℝ} {f : SmoothLocal → SmoothField U}
    (h : ∀ x ∈ (U : Set ℝ), Measurable[m] (fun u => (f u).toFun x)) :
    Measurable[m] f := by
  obtain ⟨D, hcount, hdense⟩ := TopologicalSpace.exists_countable_dense (U : Set ℝ)
  let : Countable D := hcount.to_subtype
  have heval : @Measurable SmoothLocal (D → ℂ) m MeasurableSpace.pi
      (denseEvaluationMap U D ∘ f) :=
    measurable_pi_iff.mpr fun x => h x.1 x.1.2
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap f (borel (SmoothField U)) ≤ m
  rw [← smoothField_borel_generated_by_dense_evaluations U D hcount hdense,
    MeasurableSpace.comap_comp, ← BorelSpace.measurable_eq (α := D → ℂ)]
  exact heval.comap_le

private theorem restrict_Xn {U : TopologicalSpace.Opens ℝ} {n : ℕ}
    (h : U ≤ intP F n) (u : SmoothLocal) :
    SmoothField.restrict h (Xn F n u) = SmoothField.restrict (le_top : U ≤ ⊤) u := by
  apply SmoothField.ext
  funext x
  by_cases hx : x ∈ (U : Set ℝ)
  · simp only [Xn, SmoothField.restrict, Set.indicator_of_mem hx, Set.indicator_of_mem (h hx)]
  · simp only [SmoothField.restrict, Set.indicator_of_notMem hx]

private theorem measurable_Xn_observation (n : ℕ) :
    Measurable[observationSigma F n] (Xn F n) :=
  (comap_measurable (fun u => (Xn F n u, Yn F n u))).fst

private theorem measurable_Yn_observation (n : ℕ) :
    Measurable[observationSigma F n] (Yn F n) :=
  (comap_measurable (fun u => (Xn F n u, Yn F n u))).snd

private theorem measurable_eval_observation (n : ℕ) {x : ℝ}
    (hx : x ∈ (intP F (n + 1) : Set ℝ)) :
    Measurable[observationSigma F n] (fun u : SmoothLocal => u.toFun x) := by
  by_cases hcol : x ∈ (colP F n : Set ℝ)
  · exact measurable_eval_comp_restrict hcol (measurable_Yn_observation F n)
  -- Outside the two open collars the padded patch lies in the closed interior.
  have hbounds : -(n + 1 : ℝ) ≤ x ∧ x ≤ (n + 1 : ℝ) := by
    rw [intP_coe] at hx
    rw [colP_coe] at hcol
    push_cast at hx
    constructor
    · exact le_of_not_gt fun h => hcol (Or.inl ⟨by linarith only [hx.1], h⟩)
    · exact le_of_not_gt fun h => hcol (Or.inr ⟨h, hx.2⟩)
  have hclosure : x ∈ closure (intP F n : Set ℝ) := by
    rw [intP_coe, closure_Ioo (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)]
    exact hbounds
  obtain ⟨points, hpoints, htendsto⟩ := mem_closure_iff_seq_limit.mp hclosure
  refine @measurable_of_tendsto_metrizable SmoothLocal ℂ (observationSigma F n) _ _ _ _
    (fun k u => u.toFun (points k)) _ (fun k =>
      measurable_eval_comp_restrict (hpoints k) (measurable_Xn_observation F n)) ?_
  rw [tendsto_pi_nhds]
  intro u
  exact ((SmoothField.contDiff_toFun u).continuous.tendsto x).comp htendsto

/-- Observing the interior and both open collars generates the Borel pullback
of restriction to the padded open interval. The two joining values are limits
of interior evaluations. -/
theorem observationSigma_eq_comap_Xn_succ (n : ℕ) :
    observationSigma F n =
      MeasurableSpace.comap (Xn F (n + 1)) (borel (SmoothField (intP F (n + 1)))) := by
  apply le_antisymm
  · have hX := (smooth_structure_maps_measurable.1 (intP_le_intP_succ F n)).comp
      (comap_measurable (Xn F (n + 1)))
    have hY := (smooth_structure_maps_measurable.1 (colP_le_intP_succ F n)).comp
      (comap_measurable (Xn F (n + 1)))
    have hpair := hX.prodMk hY
    simp only [Function.comp_def, restrict_Xn] at hpair
    exact hpair.comap_le
  · rw [← measurable_iff_comap_le]
    apply measurable_of_evaluations
    intro x hx
    simpa only [Xn, SmoothField.restrict, Set.indicator_of_mem hx] using
      measurable_eval_observation F n hx

/-- The observation sigma-fields increase along the exhaustion. -/
theorem monotone_observationSigma : Monotone (observationSigma F) :=
  monotone_nat_of_le_succ fun n => by
    rw [observationSigma_eq_comap_Xn_succ F n]
    exact (measurable_Xn_observation F (n + 1)).comap_le

/-- The increasing interior and collar observations generate the whole-line
Borel sigma-field. -/
theorem iSup_observationSigma : (⨆ n, observationSigma F n) = borel SmoothLocal := by
  apply le_antisymm
  · exact iSup_le fun n => ((measurable_Xn F n).prodMk (measurable_Yn F n)).comap_le
  · have hid : Measurable[⨆ n, observationSigma F n] (id : SmoothLocal → SmoothLocal) := by
      apply measurable_of_evaluations
      intro x _
      obtain ⟨n, hn⟩ := exists_nat_gt |x|
      have hx : x ∈ (intP F (n + 1) : Set ℝ) := by
        rw [intP_coe]
        push_cast
        have hnext : (n : ℝ) < ((n : ℝ) + 1) + 1 :=
          (lt_add_one _).trans (lt_add_one _)
        exact abs_lt.mp (hn.trans hnext)
      exact (measurable_eval_observation F n hx).mono
        (le_iSup (observationSigma F) n) le_rfl
    have hle := hid.comap_le
    rw [MeasurableSpace.comap_id] at hle
    exact hle

end NlsGge.Specification.SP02Cond

/-! ## section 4: closure of the concrete class under conditioning (hypothesis `hcondition` of PB-04) -/
namespace NlsGge.Specification.SP02Cond

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open NlsGge.InfiniteVolume NlsGge.Specification NlsGge.Specification.SonnetBR3

theorem region_interior_subset_Ioo (r : CollaredRegion) :
    ∃ N : ℕ, r.interior ⊆ Set.Ioo (-(N + 1 : ℝ)) (N + 1 : ℝ) := by
  have hb : Bornology.IsBounded r.interior := by
    unfold CollaredRegion.interior
    rw [Bornology.isBounded_biUnion_finset]
    intro c _
    exact Metric.isBounded_Ioo _ _
  obtain ⟨C, hC⟩ := (isBounded_iff_forall_norm_le).mp hb
  refine ⟨⌈C⌉₊, fun x hx => ?_⟩
  have h1 : |x| ≤ C := by simpa [Real.norm_eq_abs] using hC x hx
  have h2 : C ≤ (⌈C⌉₊ : ℝ) := Nat.le_ceil C
  rw [Set.mem_Ioo]
  constructor <;> linarith [abs_le.mp h1 |>.1, abs_le.mp h1 |>.2]

theorem integral_cond_eq (P : Measure SmoothLocal) {B : Set SmoothLocal} (hB : MeasurableSet B)
    {A' : Set SmoothLocal} (hBA' : B =ᵐ[P] A') (h : SmoothLocal → ℝ) :
    ∫ u, h u ∂(P[|B]) = ((P B)⁻¹).toReal * ∫ u, A'.indicator h u ∂P := by
  unfold ProbabilityTheory.cond
  rw [integral_smul_measure, smul_eq_mul, ← integral_indicator hB]
  congr 1
  exact integral_congr_ae (indicator_ae_eq_of_ae_eq_set hBA')

end NlsGge.Specification.SP02Cond

/-! ## section 5: the concrete class is closed under conditioning on completed-tail events -/
namespace NlsGge.Specification.SP02Cond

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.PositiveEnergy NlsGge.Signed
open NlsGge.Specification NlsGge.Specification.SonnetBR3

section Closure

variable {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {β : ℕ → ℝ} {a₀ a₂ : ℝ}
  (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
  {additional : ℕ → ExteriorChoice} (F : ExteriorFamily additional)
  (A : AdmissibleExteriorFamily (sigmaStar p) F)

/-- exterior sigma-field of the `n`-th exhaustion interior -/
noncomputable abbrev EN (n : ℕ) : MeasurableSpace SmoothLocal :=
  exteriorSigma ((chN F n).region.interior)

theorem measurableSet_EN_le {n : ℕ} {r : CollaredRegion}
    (hsub : r.interior ⊆ (chN F n).region.interior) {s : Set SmoothLocal}
    (hs : MeasurableSet[EN F n] s) : MeasurableSet[exteriorSigma r.interior] s :=
  exteriorSigma_anti hsub s hs

theorem exteriorIdentity_cond (P : Measure SmoothLocal) [IsProbabilityMeasure P]
    (k : ℕ)
    (hP : ExteriorIdentity P (F.choice k)
      (physicalCollarKernel hp hb hsc (F.choice k).region (A.cutoff k) (A.cell k)))
    {B : Set SmoothLocal} (hB : MeasurableSet B)
    (hBn : ∀ n, ∃ A' : Set SmoothLocal, MeasurableSet[EN F n] A' ∧ B =ᵐ[P] A') (hPB : 0 < P B) :
    ExteriorIdentity (P[|B]) (F.choice k)
      (physicalCollarKernel hp hb hsc (F.choice k).region (A.cutoff k) (A.cell k)) := by
  intro f hf hfb g hg hgb
  obtain ⟨N, hN⟩ := region_interior_subset_Ioo (F.choice k).region
  obtain ⟨A', hA', hBA'⟩ := hBn N
  have hsub : (F.choice k).region.interior ⊆ (chN F N).region.interior := by
    rw [chN_interior]; exact hN
  have hA'k : MeasurableSet[exteriorSigma (F.choice k).region.interior] A' :=
    measurableSet_EN_le F hsub hA'
  have hA'meas : MeasurableSet A' := exteriorSigma_le_borel _ _ hA'k
  obtain ⟨Cg, hCg⟩ := hgb
  have hg' : Measurable[exteriorSigma (F.choice k).region.interior] (A'.indicator g) :=
    hg.indicator hA'k
  have hg'b : ∃ C : ℝ, ∀ u, ‖A'.indicator g u‖ ≤ C := by
    refine ⟨Cg, fun u => ?_⟩
    by_cases hu : u ∈ A'
    · simpa [Set.indicator_of_mem hu] using hCg u
    · simp only [Set.indicator_of_notMem hu, norm_zero]
      exact le_trans (norm_nonneg _) (hCg u)
  have key := hP f hf hfb (A'.indicator g) hg' hg'b
  rw [integral_cond_eq P hB hBA' (fun u => g u * f (restrictInterior (F.choice k) u)),
    integral_cond_eq P hB hBA' (fun u => g u *
      ∫ v, f v ∂(physicalCollarKernel hp hb hsc (F.choice k).region (A.cutoff k) (A.cell k)
        (restrictCollar (F.choice k) u)))]
  congr 1
  have e1 : (A'.indicator fun u => g u * f (restrictInterior (F.choice k) u)) =
      fun u => A'.indicator g u * f (restrictInterior (F.choice k) u) := by
    funext u; by_cases hu : u ∈ A' <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hu]
  have e2 : (A'.indicator fun u => g u *
      ∫ v, f v ∂(physicalCollarKernel hp hb hsc (F.choice k).region (A.cutoff k) (A.cell k)
        (restrictCollar (F.choice k) u))) =
      fun u => A'.indicator g u *
      ∫ v, f v ∂(physicalCollarKernel hp hb hsc (F.choice k).region (A.cutoff k) (A.cell k)
        (restrictCollar (F.choice k) u)) := by
    funext u; by_cases hu : u ∈ A' <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hu]
  rw [e1, e2]; exact key

/-- Closure of the concrete class `𝒞_W` under conditioning on a completed-tail event of positive
probability (source: `04_specification_uniqueness.tex:1082-1111`, the "closure under conditioning"
paragraph of `proof:SP-02`; the constant `M` changes, the exponent `a` and start index `J` do not). -/
theorem cond_mem_class (P : Measure SmoothLocal)
    (hP : InSpecificationEnergyClass hp hb hsc F A P)
    {B : Set SmoothLocal} (hB : MeasurableSet B)
    (hBn : ∀ n, ∃ A' : Set SmoothLocal, MeasurableSet[EN F n] A' ∧ B =ᵐ[P] A') (hPB : 0 < P B) :
    InSpecificationEnergyClass hp hb hsc F A (P[|B]) := by
  haveI : IsProbabilityMeasure P := hP.1
  refine ⟨cond_isProbabilityMeasure hPB.ne', ?_, ?_, ?_⟩
  · intro U hU
    exact (((cond_absolutelyContinuous (μ := P) (s := B)).map
      (smooth_structure_maps_measurable.1 (le_top : U ≤ ⊤))).trans (hP.2.1 U hU))
  · intro k
    exact exteriorIdentity_cond hp hb hsc F A P k (hP.2.2.1 k) hB hBn hPB
  · obtain ⟨J, a, M, h1, h2, hM⟩ := hP.2.2.2
    have hPBlt : P B ≠ ⊤ := measure_ne_top P B
    refine ⟨J, a, ((P B)⁻¹).toNNReal * M, h1, h2, fun n => ?_⟩
    unfold ProbabilityTheory.cond
    rw [lintegral_smul_measure]
    have : ∫⁻ u, specificationCellEnergy β a J n u ∂(P.restrict B) ≤ (M : ℝ≥0∞) :=
      le_trans (lintegral_mono' Measure.restrict_le_self le_rfl) (hM n)
    calc (P B)⁻¹ * ∫⁻ u, specificationCellEnergy β a J n u ∂(P.restrict B)
        ≤ (P B)⁻¹ * (M : ℝ≥0∞) := by gcongr
      _ = (((P B)⁻¹).toNNReal * M : ℝ≥0) := by
          rw [ENNReal.coe_mul, ENNReal.coe_toNNReal (ENNReal.inv_ne_top.mpr hPB.ne')]

end Closure

end NlsGge.Specification.SP02Cond

/-! ## section 6: exterior measurability of the collar observation and the conditional-expectation form of the DLR identity -/
namespace NlsGge.Specification.SP02Cond

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.PositiveEnergy NlsGge.Signed
open NlsGge.Specification NlsGge.Specification.SonnetBR3

section Kernel

variable {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {β : ℕ → ℝ} {a₀ a₂ : ℝ}
  (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
  {additional : ℕ → ExteriorChoice} (F : ExteriorFamily additional)
  (A : AdmissibleExteriorFamily (sigmaStar p) F)

theorem colP_disjoint_interior (n m : ℕ) (hmn : m ≤ n) :
    Disjoint ((colP F n : TopologicalSpace.Opens ℝ) : Set ℝ) ((chN F m).region.interior) := by
  rw [colP_coe, chN_interior]
  rw [Set.disjoint_left]
  intro x hx hx'
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  rcases hx with hx | hx <;> [linarith [hx.2, hx'.1]; linarith [hx.1, hx'.2]]

theorem measurable_Yn_EN (n m : ℕ) (hmn : m ≤ n) : Measurable[EN F m] (Yn F n) :=
  measurable_restrict_exteriorSigma (colP F n) (colP_disjoint_interior F n m hmn)

/-- The `n`-th concrete collar kernel `K_{W,A_n}`. -/
noncomputable def Kn (n : ℕ) : Kernel (SmoothField (colP F n)) (SmoothField (intP F n)) :=
  physicalCollarKernel hp hb hsc (F.choice (kIdx F n)).region (A.cutoff (kIdx F n)) (A.cell (kIdx F n))

instance Kn_isMarkov (n : ℕ) : IsMarkovKernel (Kn hp hb hsc F A n) :=
  physicalCollarKernel_isMarkov hp hb hsc _ _ _

theorem condExp_Xn_eq (P : Measure SmoothLocal) [IsProbabilityMeasure P] (n : ℕ)
    (hP : ExteriorIdentity P (F.choice (kIdx F n)) (Kn hp hb hsc F A n))
    (f : SmoothField (intP F n) → ℝ) (hf : Measurable f) (hfb : ∃ M : ℝ, ∀ x, |f x| ≤ M) :
    P[(fun ω => f (Xn F n ω)) | EN F n] =ᵐ[P]
      (fun ω => ∫ x, f x ∂(Kn hp hb hsc F A n) (Yn F n ω)) := by
  obtain ⟨M, hM⟩ := hfb
  have hm : EN F n ≤ borel SmoothLocal := exteriorSigma_le_borel _
  haveI : IsFiniteMeasure (P.trim hm) := isFiniteMeasure_trim hm
  have hfX : Measurable (fun ω => f (Xn F n ω)) := hf.comp (measurable_Xn F n)
  have hfXint : Integrable (fun ω => f (Xn F n ω)) P :=
    Integrable.of_bound hfX.aestronglyMeasurable M (Filter.Eventually.of_forall fun ω => by
      simpa [Real.norm_eq_abs] using hM _)
  set G : SmoothField (colP F n) → ℝ := fun c => ∫ x, f x ∂(Kn hp hb hsc F A n) c with hG
  have hGmeas : Measurable G := (hf.stronglyMeasurable.integral_kernel).measurable
  have hGb : ∀ c, |G c| ≤ M := fun c => by
    have := norm_integral_le_of_norm_le_const (μ := (Kn hp hb hsc F A n) c) (f := f) (C := M)
      (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hM x)
    simpa [Real.norm_eq_abs] using this
  have hgm : Measurable[EN F n] (fun ω => G (Yn F n ω)) :=
    hGmeas.comp (measurable_Yn_EN F n n le_rfl)
  have hgint : Integrable (fun ω => G (Yn F n ω)) P :=
    Integrable.of_bound ((hGmeas.comp (measurable_Yn F n)).aestronglyMeasurable) M
      (Filter.Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hGb _)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hfXint
    (fun s _ _ => hgint.integrableOn) (fun s hs _ => ?_)
    (hgm.stronglyMeasurable.aestronglyMeasurable)).symm
  have hsB : MeasurableSet s := hm s hs
  have key := hP f hf ⟨M, fun x => by simpa [Real.norm_eq_abs] using hM x⟩
    (s.indicator (fun _ => (1 : ℝ))) (measurable_const.indicator hs)
    ⟨1, fun u => by by_cases hu : u ∈ s <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hu]⟩
  rw [← integral_indicator hsB, ← integral_indicator hsB]
  have e1 : (s.indicator fun ω => G (Yn F n ω)) =
      fun u => s.indicator (fun _ => (1 : ℝ)) u *
        ∫ v, f v ∂(Kn hp hb hsc F A n) (restrictCollar (F.choice (kIdx F n)) u) := by
    funext u; by_cases hu : u ∈ s <;> simp [hG, Set.indicator_of_mem, Set.indicator_of_notMem, hu, Yn, restrictCollar, chN]
  have e2 : (s.indicator fun ω => f (Xn F n ω)) =
      fun u => s.indicator (fun _ => (1 : ℝ)) u * f (restrictInterior (F.choice (kIdx F n)) u) := by
    funext u; by_cases hu : u ∈ s <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hu, Xn, restrictInterior, chN]
  rw [e1, e2]; exact key.symm

end Kernel

end NlsGge.Specification.SP02Cond

/-! ## section 7: application of the certified PB-04 (`common_collar_uniqueness`) -/
namespace NlsGge.Specification.SP02Cond

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.PositiveEnergy NlsGge.Signed
open NlsGge.Specification NlsGge.Specification.SonnetBR3

section Apply

instance standardBorelSmoothField (U : TopologicalSpace.Opens ℝ) : StandardBorelSpace (SmoothField U) := by
  haveI := SmoothField.polishSpace_smoothField U
  infer_instance

variable {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {β : ℕ → ℝ} {a₀ a₂ : ℝ}
  (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
  {additional : ℕ → ExteriorChoice} (F : ExteriorFamily additional)
  (A : AdmissibleExteriorFamily (sigmaStar p) F)

/-- The hypothesis `hmodulus` of PB-04 for the SP-02 data: for any two members of the concrete class
`𝒞_W`, uniform-in-`n` mutual absolute-continuity modulus of the collar marginals `P ∘ Y_n⁻¹`,
`Q ∘ Y_n⁻¹` (source: `04_specification_uniqueness.tex:1068-1081`, supplied there by SP-05). -/
def SP02ModulusInput : Prop :=
  ∀ P Q : Measure SmoothLocal, InSpecificationEnergyClass hp hb hsc F A P →
    InSpecificationEnergyClass hp hb hsc F A Q →
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) (S : Set (SmoothField (colP F n))),
      MeasurableSet S →
      (((P.map (Yn F n)) S < ENNReal.ofReal δ → (Q.map (Yn F n)) S < ENNReal.ofReal ε) ∧
       ((Q.map (Yn F n)) S < ENNReal.ofReal δ → (P.map (Yn F n)) S < ENNReal.ofReal ε))

/-- PB-04 applied to the concrete class: every hypothesis except the modulus is proved. -/
theorem sp02_of_modulus (hmod : SP02ModulusInput hp hb hsc F A)
    (P Q : Measure SmoothLocal)
    (hP : InSpecificationEnergyClass hp hb hsc F A P)
    (hQ : InSpecificationEnergyClass hp hb hsc F A Q) : P = Q := by
  have := NlsGge.Probability.common_collar_uniqueness (Ω := SmoothLocal)
    {P | InSpecificationEnergyClass hp hb hsc F A P} (fun P hP => hP.1)
    (fun n => SmoothField (intP F n)) (fun n => SmoothField (colP F n))
    (Xn F) (Yn F) (measurable_Xn F) (measurable_Yn F)
    ⟨monotone_observationSigma F, iSup_observationSigma F⟩
    (fun n => EN F n) (fun n => exteriorSigma_le_borel _)
    (fun m n hmn => exteriorSigma_anti (by
      rw [chN_interior, chN_interior]
      intro x hx
      have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩) )
    (fun n => measurable_Yn_EN F n n le_rfl)
    (fun m => Filter.eventually_atTop.mpr ⟨m, fun n hn => measurable_Yn_EN F n m hn⟩)
    (Kn hp hb hsc F A)
    (fun n P hP f hf hfb => by
      haveI : IsProbabilityMeasure P := hP.1
      exact condExp_Xn_eq hp hb hsc F A P n (hP.2.2.1 (kIdx F n)) f hf hfb)
    (fun P hP Q hQ => hmod P Q hP hQ)
    (fun P hP B hB hBn hPB => cond_mem_class hp hb hsc F A P hP hB hBn hPB)
  exact this.2.2 P hP Q hQ

end Apply

end NlsGge.Specification.SP02Cond

/-! ## section 7b: the modulus from a common fixed reference family (the form SP-05 supplies) -/
namespace NlsGge.Specification.SP02Cond

open MeasureTheory
open scoped ENNReal NNReal
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.PositiveEnergy NlsGge.Signed
open NlsGge.Specification NlsGge.Specification.SonnetBR3

section Reference

variable {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {β : ℕ → ℝ} {a₀ a₂ : ℝ}
  (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
  {additional : ℕ → ExteriorChoice} (F : ExteriorFamily additional)
  (A : AdmissibleExteriorFamily (sigmaStar p) F)

/-- The content of SP-05's target-marginal clause as used in `proof:SP-02`
(`04_specification_uniqueness.tex:1068-1081`): ONE reference family `R_n` on the collar-observation
spaces (the translate by `±(n+1)` of one fixed product of intrinsic restrictions), independent of the
law, such that every member of `𝒞_W` has uniform-in-`n` mutual absolute-continuity moduli against it. -/
def SP05CollarReference : Prop :=
  ∃ R : ∀ n, Measure (SmoothField (colP F n)),
    ∀ P : Measure SmoothLocal, InSpecificationEnergyClass hp hb hsc F A P →
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) (S : Set (SmoothField (colP F n))),
        MeasurableSet S →
        (((R n) S < ENNReal.ofReal δ → (P.map (Yn F n)) S < ENNReal.ofReal ε) ∧
         ((P.map (Yn F n)) S < ENNReal.ofReal δ → (R n) S < ENNReal.ofReal ε))

theorem sp02ModulusInput_of_reference (h : SP05CollarReference hp hb hsc F A) :
    SP02ModulusInput hp hb hsc F A := by
  obtain ⟨R, hR⟩ := h
  intro P Q hP hQ ε hε
  obtain ⟨δQ1, hδQ1, hQ1⟩ := hR Q hQ ε hε
  obtain ⟨δP1, hδP1, hP1⟩ := hR P hP ε hε
  obtain ⟨δP2, hδP2, hP2⟩ := hR P hP δQ1 hδQ1
  obtain ⟨δQ2, hδQ2, hQ2⟩ := hR Q hQ δP1 hδP1
  refine ⟨min δP2 δQ2, lt_min hδP2 hδQ2, fun n S hS => ⟨fun hlt => ?_, fun hlt => ?_⟩⟩
  · have h1 : (P.map (Yn F n)) S < ENNReal.ofReal δP2 :=
      lt_of_lt_of_le hlt (ENNReal.ofReal_le_ofReal (min_le_left _ _))
    exact (hQ1 n S hS).1 ((hP2 n S hS).2 h1)
  · have h1 : (Q.map (Yn F n)) S < ENNReal.ofReal δQ2 :=
      lt_of_lt_of_le hlt (ENNReal.ofReal_le_ofReal (min_le_right _ _))
    exact (hP1 n S hS).1 ((hQ2 n S hS).2 h1)

end Reference

end NlsGge.Specification.SP02Cond

/-! ## section 8: the exact approved SP-02 statement and the conditional theorem -/
namespace NlsGge.Specification.SP02Cond

open MeasureTheory
open scoped ENNReal NNReal
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.PositiveEnergy NlsGge.Signed
open NlsGge.Specification NlsGge.Specification.SonnetBR3

/-- SP-02 (`thm:SP-02`, `04_specification_uniqueness.tex:1039-1047`): the binders and conclusion of the
approved `NlsGge.Specification.SP02R4.sp02_r4` (statement_r4.lean sha256 2db08083...), as a `Prop`.
The type equality with the approved theorem is `SP02Cond.typeEq` in the probe file
`sp02_cond_typeeq_probe.lean`. -/
def SP02Statement : Prop :=
  ∀ {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    (β : ℕ → ℝ) (hβ : IsAdmissible p b β) {a₀ a₂ : ℝ} (ha₀ : 0 ≤ a₀) (ha₂ : 0 ≤ a₂)
    (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
    {additional : ℕ → ExteriorChoice} (F : ExteriorFamily additional)
    (A : AdmissibleExteriorFamily (sigmaStar p) F)
    (P Q : Measure SmoothLocal)
    (hP : InSpecificationEnergyClass hp hb hsc F A P)
    (hQ : InSpecificationEnergyClass hp hb hsc F A Q),
    P = Q

/-- The ONLY remaining antecedent (strongest, reference-family form): the content of SP-05's
target-marginal clause as used in `proof:SP-02` (`04_specification_uniqueness.tex:1068-1081`).  It
implies PB-04's modulus hypothesis (`sp02ModulusInput_of_reference`).  Not the literal SP-05 statement. -/
def SP05CollarReferenceHypothesis : Prop :=
  ∀ {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    (β : ℕ → ℝ) (hβ : IsAdmissible p b β) {a₀ a₂ : ℝ} (ha₀ : 0 ≤ a₀) (ha₂ : 0 ≤ a₂)
    (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
    {additional : ℕ → ExteriorChoice} (F : ExteriorFamily additional)
    (A : AdmissibleExteriorFamily (sigmaStar p) F),
    SP05CollarReference hp hb hsc F A

/-- Weaker form: PB-04's modulus hypothesis for every datum of SP-02, i.e. the
uniform mutual absolute-continuity modulus of the collar marginals of any two members of `𝒞_W`
(source `04_specification_uniqueness.tex:1068-1081`, where it is obtained from Proposition SP-05 and
Theorem MO-07).  It is a derived consequence of SP-05 for the line family `{P, Q}`; it is NOT
the literal SP-05 statement (no Lean packet for SP-05 exists). -/
def SP02ModulusHypothesis : Prop :=
  ∀ {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    (β : ℕ → ℝ) (hβ : IsAdmissible p b β) {a₀ a₂ : ℝ} (ha₀ : 0 ≤ a₀) (ha₂ : 0 ≤ a₂)
    (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
    {additional : ℕ → ExteriorChoice} (F : ExteriorFamily additional)
    (A : AdmissibleExteriorFamily (sigmaStar p) F),
    SP02ModulusInput hp hb hsc F A

/-- SP-02 conditional on the modulus hypothesis only (all other hypotheses of the certified PB-04 are
proved above; SP-06 is not used by the approved conclusion). -/
theorem sp02_conditional (H : SP02ModulusHypothesis) : SP02Statement :=
  fun {_ _} hp hb β hβ {_ _} ha₀ ha₂ hsc {_} F A P Q hP hQ =>
    sp02_of_modulus hp hb hsc F A (H hp hb β hβ ha₀ ha₂ hsc F A) P Q hP hQ

/-- SP-02 conditional on the reference-family form of SP-05's target-marginal clause. -/
theorem sp02_conditional_of_reference (H : SP05CollarReferenceHypothesis) : SP02Statement :=
  sp02_conditional fun {_ _} hp hb β hβ {_ _} ha₀ ha₂ hsc {_} F A =>
    sp02ModulusInput_of_reference hp hb hsc F A (H hp hb β hβ ha₀ ha₂ hsc F A)

end NlsGge.Specification.SP02Cond


/-!

The block above (imports + R3 block) is the byte-identical approved DEF-SPEC-CLASS / DEF-LOCAL-KERNEL r3 block.
-/


/-! ## section 9: the measurable translation bijection of the collar space onto the two fixed unit patches -/
namespace NlsGge.Specification.SP02Cond

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ContDiff
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.PositiveEnergy NlsGge.Signed
open NlsGge.Specification NlsGge.Specification.SonnetBR3 NlsGge.Specification.SP05R1

section Split

variable {additional : ℕ → ExteriorChoice} (F : ExteriorFamily additional) (n : ℕ)

/-- Left endpoints of the two unit collars of step `n`: `(-(n+2), -(n+1))` and `(n+1, n+2)`. -/
noncomputable def xn (n : ℕ) : Fin 2 → ℝ := ![-((n : ℝ) + 2), (n : ℝ) + 1]

/-- The `j`-th collar piece `(x_j, x_j+1)`. -/
def piece (n : ℕ) (j : Fin 2) : Set ℝ := Set.Ioo (xn n j) (xn n j + 1)

theorem colP_eq_pieces : ((colP F n : TopologicalSpace.Opens ℝ) : Set ℝ) = piece n 0 ∪ piece n 1 := by
  rw [colP_coe]
  ext z
  simp only [piece, xn, Set.mem_union, Set.mem_Ioo, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · left; constructor <;> linarith
    · right; constructor <;> linarith

theorem piece_disjoint : Disjoint (piece n 0) (piece n 1) := by
  rw [Set.disjoint_left]
  intro z h0 h1
  simp only [piece, xn, Set.mem_Ioo, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith [h0.2, h1.1]

theorem piece_subset (j : Fin 2) : piece n j ⊆ ((colP F n : TopologicalSpace.Opens ℝ) : Set ℝ) := by
  rw [colP_eq_pieces]
  fin_cases j
  · exact Set.subset_union_left
  · exact Set.subset_union_right

theorem piece_mem (j : Fin 2) {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    y + xn n j ∈ ((colP F n : TopologicalSpace.Opens ℝ) : Set ℝ) := by
  apply piece_subset F n j
  simp only [piece, Set.mem_Ioo]
  constructor <;> linarith [hy.1, hy.2]

theorem mem_piece_iff (j : Fin 2) (z : ℝ) : z ∈ piece n j ↔ z - xn n j ∈ Set.Ioo (0 : ℝ) 1 := by
  simp only [piece, Set.mem_Ioo]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

/-- `v ↦ ((τ_{x_j} v)|_{(0,1)})_j` on the collar patch. -/
noncomputable def splitField (v : SmoothField (colP F n)) (j : Fin 2) : SmoothField (fixedPatch 1) where
  toFun := (Set.Ioo (0 : ℝ) 1).indicator fun y => v.toFun (y + xn n j)
  contDiffOn := by
    have hmaps : Set.MapsTo (fun y : ℝ => y + xn n j) (Set.Ioo (0 : ℝ) 1)
        ((colP F n : TopologicalSpace.Opens ℝ) : Set ℝ) := fun y hy => piece_mem F n j hy
    have hcd : ContDiffOn ℝ ∞ (fun y : ℝ => v.toFun (y + xn n j)) (Set.Ioo (0 : ℝ) 1) :=
      v.contDiffOn.comp (contDiff_id.add contDiff_const).contDiffOn hmaps
    exact hcd.congr fun y hy => Set.indicator_of_mem hy _
  zero_off y hy := Set.indicator_of_notMem hy _

/-- the merged value at `z` -/
noncomputable def mergeFun (g : ∀ j : Fin 2, SmoothField (fixedPatch 1)) (z : ℝ) : ℂ :=
  ∑ j : Fin 2, (piece n j).indicator (fun z => (g j).toFun (z - xn n j)) z

theorem mergeFun_of_mem (g : ∀ j : Fin 2, SmoothField (fixedPatch 1)) (j : Fin 2) {z : ℝ}
    (hz : z ∈ piece n j) : mergeFun n g z = (g j).toFun (z - xn n j) := by
  have hd := piece_disjoint n
  unfold mergeFun
  rw [Fin.sum_univ_two]
  fin_cases j
  · have h1 : z ∉ piece n 1 := fun h => Set.disjoint_left.mp hd hz h
    simp only [Fin.zero_eta, Fin.isValue] at hz ⊢
    rw [Set.indicator_of_mem hz, Set.indicator_of_notMem h1, add_zero]
  · have h0 : z ∉ piece n 0 := fun h => Set.disjoint_left.mp hd h hz
    simp only [Fin.mk_one, Fin.isValue] at hz ⊢
    rw [Set.indicator_of_mem hz, Set.indicator_of_notMem h0, zero_add]

theorem mergeFun_of_not_mem (g : ∀ j : Fin 2, SmoothField (fixedPatch 1)) {z : ℝ}
    (hz : z ∉ ((colP F n : TopologicalSpace.Opens ℝ) : Set ℝ)) : mergeFun n g z = 0 := by
  have h0 : z ∉ piece n 0 := fun h => hz (piece_subset F n 0 h)
  have h1 : z ∉ piece n 1 := fun h => hz (piece_subset F n 1 h)
  unfold mergeFun
  rw [Fin.sum_univ_two, Set.indicator_of_notMem h0, Set.indicator_of_notMem h1, add_zero]

/-- `g ↦` the field on the collar patch whose `j`-th piece is `g j` translated back by `x_j`. -/
noncomputable def mergeField (g : ∀ j : Fin 2, SmoothField (fixedPatch 1)) : SmoothField (colP F n) where
  toFun := mergeFun n g
  contDiffOn := by
    refine contDiffOn_of_locally_contDiffOn fun z hz => ?_
    have hz' := hz
    rw [colP_eq_pieces] at hz'
    rcases hz' with hz0 | hz1
    · refine ⟨piece n 0, isOpen_Ioo, hz0, ?_⟩
      have hmaps : Set.MapsTo (fun y : ℝ => y - xn n 0) (piece n 0) (Set.Ioo (0 : ℝ) 1) :=
        fun y hy => (mem_piece_iff n 0 y).1 hy
      have hcd : ContDiffOn ℝ ∞ (fun y : ℝ => (g 0).toFun (y - xn n 0)) (piece n 0) :=
        (g 0).contDiffOn.comp (contDiff_id.sub contDiff_const).contDiffOn hmaps
      refine (hcd.mono Set.inter_subset_right).congr fun y hy => ?_
      exact mergeFun_of_mem n g 0 hy.2
    · refine ⟨piece n 1, isOpen_Ioo, hz1, ?_⟩
      have hmaps : Set.MapsTo (fun y : ℝ => y - xn n 1) (piece n 1) (Set.Ioo (0 : ℝ) 1) :=
        fun y hy => (mem_piece_iff n 1 y).1 hy
      have hcd : ContDiffOn ℝ ∞ (fun y : ℝ => (g 1).toFun (y - xn n 1)) (piece n 1) :=
        (g 1).contDiffOn.comp (contDiff_id.sub contDiff_const).contDiffOn hmaps
      refine (hcd.mono Set.inter_subset_right).congr fun y hy => ?_
      exact mergeFun_of_mem n g 1 hy.2
  zero_off z hz := mergeFun_of_not_mem F n g hz

end Split

end NlsGge.Specification.SP02Cond

/-! ## section 10: the measurable equivalence and its compatibility with `Yn` and `targetTuple` -/
namespace NlsGge.Specification.SP02Cond

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ContDiff
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.PositiveEnergy NlsGge.Signed
open NlsGge.Specification NlsGge.Specification.SonnetBR3 NlsGge.Specification.SP05R1

section Equiv

variable {additional : ℕ → ExteriorChoice} (F : ExteriorFamily additional) (n : ℕ)

theorem splitField_apply_of_mem (v : SmoothField (colP F n)) (j : Fin 2) {y : ℝ}
    (hy : y ∈ Set.Ioo (0 : ℝ) 1) : (splitField F n v j).toFun y = v.toFun (y + xn n j) := by
  show (Set.Ioo (0 : ℝ) 1).indicator (fun y => v.toFun (y + xn n j)) y = _
  exact Set.indicator_of_mem hy _

theorem splitField_apply_of_not_mem (v : SmoothField (colP F n)) (j : Fin 2) {y : ℝ}
    (hy : y ∉ Set.Ioo (0 : ℝ) 1) : (splitField F n v j).toFun y = 0 := by
  show (Set.Ioo (0 : ℝ) 1).indicator (fun y => v.toFun (y + xn n j)) y = _
  exact Set.indicator_of_notMem hy _

theorem merge_split (v : SmoothField (colP F n)) : mergeField F n (splitField F n v) = v := by
  apply SmoothField.ext
  funext z
  show mergeFun n (splitField F n v) z = v.toFun z
  by_cases hz : z ∈ ((colP F n : TopologicalSpace.Opens ℝ) : Set ℝ)
  · have hz' := hz
    rw [colP_eq_pieces] at hz'
    rcases hz' with h0 | h1
    · rw [mergeFun_of_mem n _ 0 h0, splitField_apply_of_mem F n v 0 ((mem_piece_iff n 0 z).1 h0)]
      congr 1; ring
    · rw [mergeFun_of_mem n _ 1 h1, splitField_apply_of_mem F n v 1 ((mem_piece_iff n 1 z).1 h1)]
      congr 1; ring
  · rw [mergeFun_of_not_mem F n _ hz, v.zero_off z hz]

theorem split_merge (g : ∀ j : Fin 2, SmoothField (fixedPatch 1)) :
    splitField F n (mergeField F n g) = g := by
  funext j
  apply SmoothField.ext
  funext y
  by_cases hy : y ∈ Set.Ioo (0 : ℝ) 1
  · rw [splitField_apply_of_mem F n _ j hy]
    show mergeFun n g (y + xn n j) = (g j).toFun y
    have hp : y + xn n j ∈ piece n j := (mem_piece_iff n j _).2 (by simpa using hy)
    rw [mergeFun_of_mem n g j hp]
    congr 1; ring
  · rw [splitField_apply_of_not_mem F n _ j hy]
    exact ((g j).zero_off y hy).symm

theorem measurable_splitField : Measurable fun v : SmoothField (colP F n) => fun j => splitField F n v j := by
  refine measurable_pi_iff.2 fun j => ?_
  refine (measurable_into_smoothPatch_iff (fixedPatch 1) _).2 fun y hy => ?_
  have hy' : y ∈ Set.Ioo (0 : ℝ) 1 := hy
  have : (fun v : SmoothField (colP F n) => (splitField F n v j).toFun y) =
      fun v => v.toFun (y + xn n j) := funext fun v => splitField_apply_of_mem F n v j hy'
  rw [this]
  exact measurable_patch_eval (colP F n) _

theorem measurable_mergeField : Measurable (mergeField F n) := by
  refine (measurable_into_smoothPatch_iff (colP F n) _).2 fun z hz => ?_
  show Measurable fun g : (∀ j : Fin 2, SmoothField (fixedPatch 1)) => mergeFun n g z
  unfold mergeFun
  refine Finset.measurable_sum _ fun j _ => ?_
  by_cases hzj : z ∈ piece n j
  · have : (fun g : (∀ j : Fin 2, SmoothField (fixedPatch 1)) =>
        (piece n j).indicator (fun z => (g j).toFun (z - xn n j)) z) =
        fun g => (g j).toFun (z - xn n j) := funext fun g => Set.indicator_of_mem hzj _
    rw [this]
    exact (measurable_patch_eval (fixedPatch 1) _).comp (measurable_pi_apply j)
  · have : (fun g : (∀ j : Fin 2, SmoothField (fixedPatch 1)) =>
        (piece n j).indicator (fun z => (g j).toFun (z - xn n j)) z) = fun _ => 0 :=
        funext fun g => Set.indicator_of_notMem hzj _
    rw [this]; exact measurable_const

/-- the measurable equivalence of the collar space of step `n` with the two fixed unit patches -/
noncomputable def collarEquiv : SmoothField (colP F n) ≃ᵐ (∀ j : Fin 2, SmoothField (fixedPatch 1)) where
  toFun := fun v j => splitField F n v j
  invFun := mergeField F n
  left_inv := merge_split F n
  right_inv := split_merge F n
  measurable_toFun := measurable_splitField F n
  measurable_invFun := measurable_mergeField F n

theorem collarEquiv_comp (u : SmoothLocal) :
    collarEquiv F n (Yn F n u) = targetTuple (fun _ : Fin 2 => (1 : ℝ)) (xn n) u := by
  funext j
  apply SmoothField.ext
  funext y
  show (splitField F n (Yn F n u) j).toFun y = _
  by_cases hy : y ∈ Set.Ioo (0 : ℝ) 1
  · rw [splitField_apply_of_mem F n _ j hy]
    have hc : y + xn n j ∈ ((colP F n : TopologicalSpace.Opens ℝ) : Set ℝ) := piece_mem F n j hy
    show (Yn F n u).toFun (y + xn n j) = (targetTuple (fun _ : Fin 2 => (1 : ℝ)) (xn n) u j).toFun y
    have h1 : (Yn F n u).toFun (y + xn n j) = u.toFun (y + xn n j) := by
      simp only [Yn, SmoothField.restrict, Set.indicator_of_mem hc]
    have h2 : (targetTuple (fun _ : Fin 2 => (1 : ℝ)) (xn n) u j).toFun y = u.toFun (y + xn n j) := by
      simp only [targetTuple, SmoothField.restrict, SmoothField.translate]
      exact Set.indicator_of_mem (show y ∈ (fixedPatch 1 : Set ℝ) from hy) _
    rw [h1, h2]
  · rw [splitField_apply_of_not_mem F n _ j hy]
    simp only [targetTuple, SmoothField.restrict]
    exact (Set.indicator_of_notMem (show y ∉ (fixedPatch 1 : Set ℝ) from hy) _).symm

include F in
theorem measurable_targetTuple_xn : Measurable (targetTuple (fun _ : Fin 2 => (1 : ℝ)) (xn n)) := by
  have : targetTuple (fun _ : Fin 2 => (1 : ℝ)) (xn n) = fun u => collarEquiv F n (Yn F n u) :=
    funext fun u => (collarEquiv_comp F n u).symm
  rw [this]
  exact (collarEquiv F n).measurable.comp (measurable_Yn F n)

end Equiv

end NlsGge.Specification.SP02Cond

/-! ## section 11: `SP05Statement` (the approved SP-05 probe, sp05_probe, as a Prop), SP05 -> SP02 -/
namespace NlsGge.Specification.SP02Cond

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ContDiff
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.PositiveEnergy NlsGge.Signed
open NlsGge.Signed.Periodic
open NlsGge.Specification NlsGge.Specification.SonnetBR3 NlsGge.Specification.SP05R1
open scoped Classical

/-- SP-05 (`thm:SP-05`, `04_specification_uniqueness.tex:788-815`): binders and conclusion of the approved probe
`NlsGge.Specification.SP05R1.sp05_probe` (statement.lean sha256 698ab479...), as a `Prop`.  The type equality is
`SP02Cond.sp05_typeEq` in `sp02_from_sp05_typeeq_probe.lean`. -/
def SP05Statement : Prop :=
  ∀ {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    (β : ℕ → ℝ) (hβ : IsAdmissible p b β) {a₀ a₂ : ℝ} (ha₀ : 0 ≤ a₀) (ha₂ : 0 ≤ a₂)
    (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
    {additional : ℕ → ExteriorChoice} (F : ExteriorFamily additional)
    (A : AdmissibleExteriorFamily (sigmaStar p) F)
    (n : ℕ) (len : Fin n → ℚ) (hlen : ∀ j, 0 < len j) (δ : ℚ) (hδ : 0 < δ)
    (χ₀ : ∀ j, (componentRegion (shapeInterval 0 (len j) δ)).CutoffData (sigmaStar p))
    (cell₀ : ∀ j, (componentRegion (shapeInterval 0 (len j) δ)).AuxiliaryCellData (χ₀ j))
    (m : ℕ) (ℓ' : Fin m → ℝ) (hℓ' : ∀ j, 0 < ℓ' j) (δ' : ℝ) (hδ' : 0 < δ'),
    -- LINE LAWS
    (∀ (J : ℕ) (a : ℝ) (M : ℝ≥0), p / 2 < a → a < p - 1 →
      ∃ (ω₁ ω₂ : ℝ → ℝ) (K : ℝ → ℝ≥0),
        ∀ Fam : Set (Measure SmoothLocal),
          (∀ P ∈ Fam,
            IsProbabilityMeasure P ∧
            LocallyGaussianAC p b hp hb (physicalCorrection β a₀ a₂) hsc P ∧
            (∀ k : ℕ, ExteriorIdentity P (F.choice k)
              (physicalCollarKernel hp hb hsc (F.choice k).region (A.cutoff k) (A.cell k))) ∧
            (∀ q : ℤ, (∫⁻ u, specificationCellEnergy β a J q u ∂P) ≤ (M : ℝ≥0∞))) →
          SP05Conclusions hp hb hsc F n len δ χ₀ cell₀ m ℓ' δ'
            (convexSobolevWeight (lt_trans (by norm_num) hp) hsc (a / p))
            (fun r => r.exteriorPatch) (fun _ => True) ω₁ ω₂ K Fam) ∧
    -- CANONICAL LAWS
    (∀ s : ℝ, 1 / 2 < s → s < 1 - 1 / p →
      ∃ (L₀ : ℝ) (ω₁ ω₂ : ℝ → ℝ) (K : ℝ → ℝ≥0),
        ∀ (L : ℝ) (hL : 0 < L), L₀ ≤ L → ∀ o : ℝ,
          SP05Conclusions hp hb hsc F n len δ χ₀ cell₀ m ℓ' δ'
            (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s)
            (fun r => circleExteriorPatch r L o) (fun S => S ⊆ Set.Ioo o (o + L)) ω₁ ω₂ K
            {ν | ∃ μ : Measure (SmoothPeriodic L), IsProbabilityMeasure μ ∧
              CP7FP01Probe.IsFourierCanonicalLimit β L hL μ ∧
              ν = μ.map (fun u : SmoothPeriodic L => u.val)})

theorem isProbabilityMeasure_targetReference {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {β : ℕ → ℝ}
    {a₀ a₂ : ℝ} (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂)) {m : ℕ} (ℓ : Fin m → ℝ) :
    IsProbabilityMeasure (targetReference hp hb hsc ℓ) := by
  unfold targetReference
  infer_instance

section FromSP05

variable {additional : ℕ → ExteriorChoice} (F : ExteriorFamily additional)

theorem thick_disjoint (n : ℕ) (j k : Fin 2) (hjk : j ≠ k) :
    Disjoint (Metric.thickening (1 / 4 : ℝ) (Set.Ioo (xn n j) (xn n j + (fun _ : Fin 2 => (1 : ℝ)) j)))
      (Metric.thickening (1 / 4 : ℝ) (Set.Ioo (xn n k) (xn n k + (fun _ : Fin 2 => (1 : ℝ)) k))) := by
  have key : Disjoint (Metric.thickening (1 / 4 : ℝ) (Set.Ioo (xn n 0) (xn n 0 + 1)))
      (Metric.thickening (1 / 4 : ℝ) (Set.Ioo (xn n 1) (xn n 1 + 1))) := by
    rw [Set.disjoint_left]
    intro x hx0 hx1
    rw [Metric.mem_thickening_iff] at hx0 hx1
    obtain ⟨y0, hy0, hd0⟩ := hx0
    obtain ⟨y1, hy1, hd1⟩ := hx1
    simp only [xn, Set.mem_Ioo, Matrix.cons_val_zero, Matrix.cons_val_one] at hy0 hy1
    rw [Real.dist_eq, abs_lt] at hd0 hd1
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith [hy0.2, hy1.1, hd0.1, hd0.2, hd1.1, hd1.2]
  fin_cases j <;> fin_cases k
  · exact absurd rfl hjk
  · exact key
  · exact key.symm
  · exact absurd rfl hjk

theorem exists_modulus_delta {md : ℝ → ℝ} (h : NlsGge.Probability.IsMutualACModulus md) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : ℝ, 0 < u ∧ ∀ t : ℝ, 0 ≤ t → t < u → md t < ε := by
  have h1 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), md t < ε :=
    h.tendsto_zero.eventually (gt_mem_nhds hε)
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 h1
  refine ⟨u, by simpa using hu, fun t ht0 htu => ?_⟩
  rcases ht0.eq_or_lt with h0 | h0
  · rw [← h0, h.zero]; exact hε
  · exact hsub ⟨h0, htu⟩

/-- SP-05 (line laws, conclusion (iii), `Fam = {P}`, two unit targets at `x_n`) gives the common reference family
`R_n = (targetReference)∘(collarEquiv n)` with uniform moduli for every member of the class. -/
theorem sp05CollarReference (H : SP05Statement) {p b : ℝ} (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ)
    (hβ : IsAdmissible p b β) {a₀ a₂ : ℝ} (ha₀ : 0 ≤ a₀) (ha₂ : 0 ≤ a₂)
    (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
    (A : AdmissibleExteriorFamily (sigmaStar p) F) :
    SP05CollarReference hp hb hsc F A := by
  refine ⟨fun n => (targetReference hp hb hsc (fun _ : Fin 2 => (1 : ℝ))).map (collarEquiv F n).symm,
    fun P hP ε hε => ?_⟩
  haveI : IsProbabilityMeasure P := hP.1
  obtain ⟨J, a, M, h1, h2, hM⟩ := hP.2.2.2
  obtain ⟨ω₁, ω₂, K, hK⟩ := (H hp hb β hβ ha₀ ha₂ hsc F A 0 (fun j => j.elim0) (fun j => j.elim0) 1 one_pos
    (fun j => j.elim0) (fun j => j.elim0) 2 (fun _ => (1 : ℝ)) (fun _ => one_pos) (1 / 4)
    (by norm_num)).1 J a M h1 h2
  have hc := hK {P} (by
    intro Q hQ
    rw [Set.mem_singleton_iff] at hQ
    subst hQ
    exact ⟨hP.1, hP.2.1, hP.2.2.1, hM⟩)
  obtain ⟨hO, hR, hU⟩ := hc.2.2
  unfold NlsGge.Specification.SP05R1.uniformMutualACWithProbabilityProofs at hU
  obtain ⟨hmod, hbound⟩ := hU
  obtain ⟨u, hu, hω⟩ := exists_modulus_delta hmod hε
  refine ⟨u, hu, fun n S hS => ?_⟩
  set e := collarEquiv F n with he
  set ref := targetReference hp hb hsc (fun _ : Fin 2 => (1 : ℝ)) with href
  haveI : IsProbabilityMeasure ref := isProbabilityMeasure_targetReference hp hb hsc _
  have hD : MeasurableSet (e.symm ⁻¹' S) := e.symm.measurable hS
  have hspec := hbound ⟨(xn n, P), fun j k hjk => thick_disjoint n j k hjk, trivial,
    Set.mem_singleton P⟩ (e.symm ⁻¹' S) hD
  have htt : Measurable (targetTuple (fun _ : Fin 2 => (1 : ℝ)) (xn n)) :=
    measurable_targetTuple_xn F n
  have hpre : (targetTuple (fun _ : Fin 2 => (1 : ℝ)) (xn n)) ⁻¹' (e.symm ⁻¹' S) = (Yn F n) ⁻¹' S := by
    ext w
    simp only [Set.mem_preimage]
    rw [← collarEquiv_comp F n w]
    simp [he]
  have hPD : (P.map (targetTuple (fun _ : Fin 2 => (1 : ℝ)) (xn n))) (e.symm ⁻¹' S) =
      (P.map (Yn F n)) S := by
    rw [Measure.map_apply htt hD, hpre, Measure.map_apply (measurable_Yn F n) hS]
  have hRD : ((targetReference hp hb hsc (fun _ : Fin 2 => (1 : ℝ))).map (collarEquiv F n).symm) S =
      ref (e.symm ⁻¹' S) := Measure.map_apply e.symm.measurable hS
  rw [hRD]
  haveI : IsProbabilityMeasure (P.map (Yn F n)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_Yn F n).aemeasurable).2 inferInstance
  have hPr : (P.map (targetTuple (fun _ : Fin 2 => (1 : ℝ)) (xn n))).real (e.symm ⁻¹' S) =
      ((P.map (Yn F n)) S).toReal := by
    rw [Measure.real, hPD]
  have hrefreal : ref.real (e.symm ⁻¹' S) = (ref (e.symm ⁻¹' S)).toReal := rfl
  refine ⟨fun hRS => ?_, fun hPS => ?_⟩
  · have ht : ref.real (e.symm ⁻¹' S) < u := by
      rw [hrefreal]; exact ENNReal.toReal_lt_of_lt_ofReal hRS
    have h3 : ω₂ (ref.real (e.symm ⁻¹' S)) < ε := hω _ measureReal_nonneg ht
    have h4 : ((P.map (Yn F n)) S).toReal < ε := by
      rw [← hPr]; exact lt_of_le_of_lt hspec.1 h3
    exact (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).2 h4
  · have ht : (P.map (targetTuple (fun _ : Fin 2 => (1 : ℝ)) (xn n))).real (e.symm ⁻¹' S) < u := by
      rw [hPr]; exact ENNReal.toReal_lt_of_lt_ofReal hPS
    have h3 : ω₂ ((P.map (targetTuple (fun _ : Fin 2 => (1 : ℝ)) (xn n))).real (e.symm ⁻¹' S)) < ε :=
      hω _ measureReal_nonneg ht
    have h4 : ref.real (e.symm ⁻¹' S) < ε := lt_of_le_of_lt hspec.2 h3
    rw [hrefreal] at h4
    exact (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).2 h4

end FromSP05

/-- SP-05 implies the reference-family form of the SP-02 modulus hypothesis. -/
theorem sp05CollarReferenceHypothesis_of_sp05 (H : SP05Statement) : SP05CollarReferenceHypothesis :=
  fun {_ _} hp hb β hβ {_ _} ha₀ ha₂ hsc {_} F A => sp05CollarReference F H hp hb β hβ ha₀ ha₂ hsc A

/-- (c): SP-05 implies the approved SP-02 statement. -/
theorem sp02_of_sp05 (H : SP05Statement) : SP02Statement :=
  sp02_conditional_of_reference (sp05CollarReferenceHypothesis_of_sp05 H)

end NlsGge.Specification.SP02Cond




end
end SP02GrandBody

section SP02GrandFinal
set_option autoImplicit false
noncomputable section

namespace NlsGge.Specification.SP02GrandPin
open MeasureTheory
open scoped ENNReal NNReal
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.PositiveEnergy NlsGge.Signed
open NlsGge.Specification.SonnetBR3

/-- The approved sign-amended SP-02 statement (SIGN-RESTORE-20261120/SP02_signs.lean f12d5240, theorem `sp02_r4`):
its binders and conclusion verbatim (same opens), as a Prop. -/
def sp02ApprovedStatement : Prop :=
  ∀ {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    (β : ℕ → ℝ) (hβ : IsAdmissible p b β) {a₀ a₂ : ℝ} (ha₀ : 0 ≤ a₀) (ha₂ : 0 ≤ a₂)
    (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
    {additional : ℕ → ExteriorChoice} (F : ExteriorFamily additional)
    (A : AdmissibleExteriorFamily (sigmaStar p) F)
    (P Q : Measure SmoothLocal)
    (hP : InSpecificationEnergyClass hp hb hsc F A P)
    (hQ : InSpecificationEnergyClass hp hb hsc F A Q),
    P = Q

end NlsGge.Specification.SP02GrandPin

namespace NlsGge.Specification.SP02Grand

/-- The conditional file's copy of the SP-05 statement is the grand3 constant, definitionally. -/
theorem sp05_pin : NlsGge.Specification.SP02Cond.SP05Statement = NlsGge.Specification.SP05Cond.SP05Statement := rfl

/-- The conditional file's SP-02 statement is the approved sign-amended one, definitionally. -/
theorem sp02_pin :
    NlsGge.Specification.SP02Cond.SP02Statement = NlsGge.Specification.SP02GrandPin.sp02ApprovedStatement := rfl

/-- **SP-02**, with no hypotheses. -/
theorem sp02_unconditional : NlsGge.Specification.SP02GrandPin.sp02ApprovedStatement :=
  sp02_pin.mp (@NlsGge.Specification.SP02Cond.sp02_of_sp05
    (sp05_pin.mpr @NlsGge.Specification.SP05Grand.sp05_unconditional))

end NlsGge.Specification.SP02Grand

example : type_of% @NlsGge.Specification.SP02Grand.sp02_unconditional =
    NlsGge.Specification.SP02GrandPin.sp02ApprovedStatement := rfl
example : NlsGge.Specification.SP02GrandPin.sp02ApprovedStatement = NlsGge.Specification.SP02Cond.SP02Statement := rfl

end
end SP02GrandFinal

section P4ApprovedClose
set_option autoImplicit false
namespace NlsGge.Specification.SP02R4
open MeasureTheory
open scoped ENNReal NNReal
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.PositiveEnergy NlsGge.Signed
open NlsGge.Specification.SonnetBR3

/-- closes the approved statement (SP02_signs.lean f12d5240, theorem `sp02_r4`): binders and conclusion verbatim. -/
example
    {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    (β : ℕ → ℝ) (hβ : IsAdmissible p b β) {a₀ a₂ : ℝ} (ha₀ : 0 ≤ a₀) (ha₂ : 0 ≤ a₂)
    (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
    {additional : ℕ → ExteriorChoice} (F : ExteriorFamily additional)
    (A : AdmissibleExteriorFamily (sigmaStar p) F)
    (P Q : Measure SmoothLocal)
    (hP : InSpecificationEnergyClass hp hb hsc F A P)
    (hQ : InSpecificationEnergyClass hp hb hsc F A Q) :
    P = Q :=
  NlsGge.Specification.SP02Grand.sp02_unconditional hp hb β hβ ha₀ ha₂ hsc F A P Q hP hQ

end NlsGge.Specification.SP02R4
end P4ApprovedClose

end
-- ##### P3ST02 END SP02BODY #####
-- ##### P3ST02 BEGIN ST02 #####
section


/-!
# ST-02 conditional canonical-law root

The approved contracts are transcribed as propositions. Their original theorem
proofs are not included. The concrete specification class is copied verbatim.
-/

-- BEGIN VERBATIM DEF-SPEC-CLASS BODY (SHA-256 3bd4ea2bac6ec935005f5c202dd2a380441389baf45ba9b6f10086a434db8de2)
/-!
# DEF-SPEC-CLASS, round 3 (author sonnet-b, DRAFT, not reviewed)


`K_W` (`physicalCollarKernel`, from DEF-LOCAL-KERNEL round 3) on source-admissible family entries
(`AdmissibleExteriorFamily`), the reference is `S = physicalCorrection beta a0 a2`, and `ExteriorIdentity` requires

`-- END KERNEL BLOCK` is the VERBATIM text of `DEF-LOCAL-KERNEL/sonnetB_r3_localkernel.lean` (generated by script;
sha of that file recorded in `sonnetB_r3_definition.md`).  No `sorry`, no axiom.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

-- END VERBATIM DEF-SPEC-CLASS BODY

-- BEGIN DEF-EXTERIOR CONSTRUCTION (from DEF-EXTERIOR/sonnetB_Family.lean)
namespace NlsGge.Specification

open Set Filter Topology

namespace ExteriorExistence

/-- Construction device: the component with endpoints `ab` (normalised to `a<b`) and uniform
collar width `δ`. For `ab.1 < ab.2` it has exactly the endpoints `ab`. -/
def mkComponent (δ : ℚ) (hδ : 0 < δ) (ab : ℚ × ℚ) : RationalCollaredInterval where
  left := ab.1
  right := if ab.1 < ab.2 then ab.2 else ab.1 + 1
  leftWidth := δ
  rightWidth := δ
  left_lt_right := by
    split_ifs with h
    · exact h
    · linarith
  leftWidth_pos := hδ
  rightWidth_pos := hδ

lemma mkComponent_right (δ : ℚ) (hδ : 0 < δ) (ab : ℚ × ℚ) (h : ab.1 < ab.2) :
    (mkComponent δ hδ ab).right = ab.2 := by
  simp [mkComponent, h]

lemma lt_or_lt_of_disjoint_Icc {a b c d : ℚ} (hab : a < b) (hcd : c < d)
    (h : Disjoint (Set.Icc a b) (Set.Icc c d)) : b < c ∨ d < a := by
  by_contra hcon
  rw [not_or, not_lt, not_lt] at hcon
  exact Set.disjoint_left.mp h
    (show max a c ∈ Set.Icc a b from ⟨le_max_left _ _, max_le hab.le hcon.1⟩)
    (show max a c ∈ Set.Icc c d from ⟨le_max_right _ _, max_le hcon.2 hcd.le⟩)

/-- A uniform positive width separating all the padded neighbourhoods. -/
lemma exists_width (s : Finset (ℚ × ℚ)) (h1 : ∀ ab ∈ s, ab.1 < ab.2)
    (h2 : ∀ ab ∈ s, ∀ cd ∈ s, ab ≠ cd →
      Disjoint (Set.Icc ab.1 ab.2) (Set.Icc cd.1 cd.2)) :
    ∃ δ : ℚ, 0 < δ ∧ ∀ ab ∈ s, ∀ cd ∈ s, ab ≠ cd →
      (ab.2 + δ ≤ cd.1 - δ ∨ cd.2 + δ ≤ ab.1 - δ) := by
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℚ), 0 < δ ∧ ∀ ab ∈ s, ∀ cd ∈ s, ab ≠ cd →
      (ab.2 + δ ≤ cd.1 - δ ∨ cd.2 + δ ≤ ab.1 - δ) := by
    have h0 : ∀ᶠ δ in 𝓝[>] (0 : ℚ), 0 < δ := self_mem_nhdsWithin
    refine h0.and ?_
    refine (Filter.eventually_all_finset s).2 fun ab hab => ?_
    refine (Filter.eventually_all_finset s).2 fun cd hcd => ?_
    by_cases hne : ab = cd
    · exact Filter.Eventually.of_forall fun δ h => (h hne).elim
    · have hlt := lt_or_lt_of_disjoint_Icc (h1 ab hab) (h1 cd hcd) (h2 ab hab cd hcd hne)
      rcases hlt with hlt | hlt
      · have : ∀ᶠ δ in 𝓝[>] (0 : ℚ), δ ∈ Set.Ioo (0 : ℚ) ((cd.1 - ab.2) / 2) :=
          Ioo_mem_nhdsGT (by linarith)
        filter_upwards [this] with δ hδ _
        exact Or.inl (by linarith [hδ.2])
      · have : ∀ᶠ δ in 𝓝[>] (0 : ℚ), δ ∈ Set.Ioo (0 : ℚ) ((ab.1 - cd.2) / 2) :=
          Ioo_mem_nhdsGT (by linarith)
        filter_upwards [this] with δ hδ _
        exact Or.inr (by linarith [hδ.2])
  exact hev.exists

/-- Every finite rational union with disjoint closed component intervals is the interior of a
`CollaredRegion` (positive rational collars, disjoint padded neighbourhoods). -/
lemma exists_region_rational (s : Finset (ℚ × ℚ)) (h1 : ∀ ab ∈ s, ab.1 < ab.2)
    (h2 : ∀ ab ∈ s, ∀ cd ∈ s, ab ≠ cd →
      Disjoint (Set.Icc ab.1 ab.2) (Set.Icc cd.1 cd.2)) :
    ∃ r : CollaredRegion, r.interior = ⋃ ab ∈ s, Set.Ioo (ab.1 : ℝ) (ab.2 : ℝ) := by
  classical
  obtain ⟨δ, hδ, hsep⟩ := exists_width s h1 h2
  refine ⟨⟨s.image (mkComponent δ hδ), ?_⟩, ?_⟩
  · intro c hc d hd hcd
    obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨cd, hcd', rfl⟩ := Finset.mem_image.mp hd
    have hne : ab ≠ cd := fun h => hcd (by rw [h])
    have hs := hsep ab hab cd hcd' hne
    rw [Set.disjoint_left]
    intro x hx hx'
    have e1 := h1 ab hab
    have e2 := h1 cd hcd'
    simp only [RationalCollaredInterval.padded, mkComponent, Set.mem_Ioo, Rat.cast_sub,
      Rat.cast_add, e1, e2, ↓reduceIte] at hx hx'
    rcases hs with hs | hs
    · have : ((ab.2 : ℚ) : ℝ) + δ ≤ (cd.1 : ℝ) - δ := by exact_mod_cast hs
      linarith [hx.2, hx'.1]
    · have : ((cd.2 : ℚ) : ℝ) + δ ≤ (ab.1 : ℝ) - δ := by exact_mod_cast hs
      linarith [hx.1, hx'.2]
  · simp only [CollaredRegion.interior]
    rw [Finset.set_biUnion_finset_image]
    refine Set.iUnion₂_congr fun ab hab => ?_
    have e1 := h1 ab hab
    simp only [RationalCollaredInterval.interior, mkComponent, e1, ↓reduceIte]

/-- The exhaustion region `(-(n+1), n+1)` with exactly the unit collars. -/
lemma exists_region_exhaustion (n : ℕ) :
    ∃ r : CollaredRegion, r.interior = Set.Ioo (-(n + 1 : ℝ)) (n + 1 : ℝ) ∧
      r.collars = (Set.Ioo (-(n + 1 : ℝ) - 1) (-(n + 1 : ℝ)) ∪
        Set.Ioo (n + 1 : ℝ) ((n + 1 : ℝ) + 1)) := by
  classical
  let c : RationalCollaredInterval :=
    ⟨-((n : ℚ) + 1), (n : ℚ) + 1, 1, 1, by linarith [(Nat.cast_nonneg n : (0 : ℚ) ≤ n)],
      one_pos, one_pos⟩
  refine ⟨⟨{c}, ?_⟩, ?_, ?_⟩
  · intro a ha b hb hab
    rw [Finset.mem_singleton] at ha hb
    exact (hab (ha.trans hb.symm)).elim
  · simp only [CollaredRegion.interior, Finset.mem_singleton, Set.iUnion_iUnion_eq_left,
      RationalCollaredInterval.interior, c]
    push_cast
    rfl
  · simp only [CollaredRegion.collars, Finset.mem_singleton, Set.iUnion_iUnion_eq_left,
      RationalCollaredInterval.collars, c]
    push_cast
    ring_nf

/-- Generic existence: the choice data attached to the *new* regions is arbitrary (given by
`data`), the prescribed `additional` entries are kept verbatim. -/
theorem exists_exteriorFamily_with_data (additional : ℕ → ExteriorChoice)
    (data : CollaredRegion → (ℝ → ℝ) × ℝ × ℝ) :
    ∃ F : ExteriorFamily additional, ∀ k,
      (∃ j, F.choice k = additional j) ∨
        ∃ r : CollaredRegion,
          F.choice k = ⟨r, (data r).1, (data r).2.1, (data r).2.2⟩ := by
  classical
  let mk : CollaredRegion → ExteriorChoice := fun r =>
    ⟨r, (data r).1, (data r).2.1, (data r).2.2⟩
  let regionS : Finset (ℚ × ℚ) → CollaredRegion := fun s =>
    if h : (∀ ab ∈ s, ab.1 < ab.2) ∧ (∀ ab ∈ s, ∀ cd ∈ s, ab ≠ cd →
        Disjoint (Set.Icc ab.1 ab.2) (Set.Icc cd.1 cd.2)) then
      Classical.choose (exists_region_rational s h.1 h.2)
    else ⟨∅, by simp⟩
  have hregionS : ∀ s : Finset (ℚ × ℚ), ∀ h1 : (∀ ab ∈ s, ab.1 < ab.2),
      ∀ h2 : (∀ ab ∈ s, ∀ cd ∈ s, ab ≠ cd →
        Disjoint (Set.Icc ab.1 ab.2) (Set.Icc cd.1 cd.2)),
      (regionS s).interior = ⋃ ab ∈ s, Set.Ioo (ab.1 : ℝ) (ab.2 : ℝ) := by
    intro s h1 h2
    have h : (∀ ab ∈ s, ab.1 < ab.2) ∧ (∀ ab ∈ s, ∀ cd ∈ s, ab ≠ cd →
        Disjoint (Set.Icc ab.1 ab.2) (Set.Icc cd.1 cd.2)) := ⟨h1, h2⟩
    have hr : regionS s = Classical.choose (exists_region_rational s h.1 h.2) := dif_pos h
    rw [hr]
    exact Classical.choose_spec (exists_region_rational s h.1 h.2)
  let regionN : ℕ → CollaredRegion := fun n => Classical.choose (exists_region_exhaustion n)
  have hregionN := fun n => Classical.choose_spec (exists_region_exhaustion n)
  let G : (Finset (ℚ × ℚ) ⊕ (ℕ ⊕ ℕ)) → ExteriorChoice :=
    Sum.elim (fun s => mk (regionS s)) (Sum.elim (fun n => mk (regionN n)) additional)
  obtain ⟨f, hf⟩ := exists_surjective_nat (Finset (ℚ × ℚ) ⊕ (ℕ ⊕ ℕ))
  refine ⟨⟨fun k => G (f k), ?_, ?_, ?_⟩, ?_⟩
  · intro s h1 h2
    obtain ⟨k, hk⟩ := hf (Sum.inl s)
    refine ⟨k, ?_⟩
    simp only [hk, G, Sum.elim_inl, mk]
    exact hregionS s h1 h2
  · intro n
    obtain ⟨k, hk⟩ := hf (Sum.inr (Sum.inl n))
    refine ⟨k, ?_⟩
    simp only [hk, G, Sum.elim_inl, Sum.elim_inr, mk]
    exact hregionN n
  · intro j
    obtain ⟨k, hk⟩ := hf (Sum.inr (Sum.inr j))
    refine ⟨k, ?_⟩
    simp only [hk, G, Sum.elim_inr]
  · intro k
    rcases hfk : f k with s | n | j
    · right
      exact ⟨regionS s, by simp [G, hfk, mk]⟩
    · right
      exact ⟨regionN n, by simp [G, hfk, mk]⟩
    · left
      exact ⟨j, by simp [G, hfk]⟩

end ExteriorExistence

end NlsGge.Specification
-- END DEF-EXTERIOR CONSTRUCTION

-- BEGIN VERBATIM FP-07 FOURIER DEFINITIONS
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Hierarchy.Positive NlsGge.Signed
open scoped ENNReal ContDiff

-- END VERBATIM FP-07 FOURIER DEFINITIONS

set_option autoImplicit false

namespace NlsGge.Specification.SP06R4

open MeasureTheory
open scoped ENNReal NNReal
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.PositiveEnergy NlsGge.Signed
open NlsGge.Specification.SonnetBR3

/-- Literal approved SP-06/statement_r4.lean type. SHA-256 20572070f6a51fc2fc065c7994f18e6515126f694a4c3403aba88a8cf151e1f7. -/
def SP06Statement : Prop :=
  ∀ {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
      (β : ℕ → ℝ) (hβ : IsAdmissible p b β) {a₀ a₂ : ℝ} (ha₀ : 0 ≤ a₀) (ha₂ : 0 ≤ a₂)
      (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
      {additional : ℕ → ExteriorChoice} (F : ExteriorFamily additional)
      (A : AdmissibleExteriorFamily (sigmaStar p) F)
      (L : ℕ → ℝ) (hL : ∀ k, 0 < L k) (ν : ℕ → ProbabilityMeasure SmoothLocal)
      (P : ProbabilityMeasure SmoothLocal)
      (hconv : PeriodicExtensionsConverge β L hL ν P),
      (∀ U : TopologicalSpace.Opens ℝ, Bornology.IsBounded (U : Set ℝ) →
        patchRestriction (P : Measure SmoothLocal) U ≪
            LocalGaussianReference p b hp hb (physicalCorrection β a₀ a₂) hsc U
              (canonicalPatchPeriod U) (canonicalPatchPeriod_pos U) ∧
          LocalGaussianReference p b hp hb (physicalCorrection β a₀ a₂) hsc U
              (canonicalPatchPeriod U) (canonicalPatchPeriod_pos U) ≪
            patchRestriction (P : Measure SmoothLocal) U) ∧
      InSpecificationEnergyClass hp hb hsc F A (P : Measure SmoothLocal) ∧
      (∀ k : ℕ, ExteriorIdentity (P : Measure SmoothLocal) (F.choice k)
        (physicalCollarKernel hp hb hsc (F.choice k).region (A.cutoff k) (A.cell k))) ∧
      (∀ a : ℝ, p / 2 < a → a < p - 1 → ∃ M : ℝ≥0∞, M < ⊤ ∧
        ∀ n : ℤ, ∫⁻ u, (∫⁻ x in Set.Icc (n : ℝ) ((n : ℝ) + 1),
          ∑' j : ℕ, weight p a b j * ENNReal.ofReal
            (NlsGge.Hierarchy.Positive.density j u.toFun x)) ∂(P : Measure SmoothLocal) ≤ M)

theorem sp06_statement_eq_approved :
    SP06Statement =
    (∀ {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    (β : ℕ → ℝ) (hβ : IsAdmissible p b β) {a₀ a₂ : ℝ} (ha₀ : 0 ≤ a₀) (ha₂ : 0 ≤ a₂)
    (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
    {additional : ℕ → ExteriorChoice} (F : ExteriorFamily additional)
    (A : AdmissibleExteriorFamily (sigmaStar p) F)
    (L : ℕ → ℝ) (hL : ∀ k, 0 < L k) (ν : ℕ → ProbabilityMeasure SmoothLocal)
    (P : ProbabilityMeasure SmoothLocal)
    (hconv : PeriodicExtensionsConverge β L hL ν P),
    (∀ U : TopologicalSpace.Opens ℝ, Bornology.IsBounded (U : Set ℝ) →
      patchRestriction (P : Measure SmoothLocal) U ≪
          LocalGaussianReference p b hp hb (physicalCorrection β a₀ a₂) hsc U
            (canonicalPatchPeriod U) (canonicalPatchPeriod_pos U) ∧
        LocalGaussianReference p b hp hb (physicalCorrection β a₀ a₂) hsc U
            (canonicalPatchPeriod U) (canonicalPatchPeriod_pos U) ≪
          patchRestriction (P : Measure SmoothLocal) U) ∧
    InSpecificationEnergyClass hp hb hsc F A (P : Measure SmoothLocal) ∧
    (∀ k : ℕ, ExteriorIdentity (P : Measure SmoothLocal) (F.choice k)
      (physicalCollarKernel hp hb hsc (F.choice k).region (A.cutoff k) (A.cell k))) ∧
    (∀ a : ℝ, p / 2 < a → a < p - 1 → ∃ M : ℝ≥0∞, M < ⊤ ∧
      ∀ n : ℤ, ∫⁻ u, (∫⁻ x in Set.Icc (n : ℝ) ((n : ℝ) + 1),
        ∑' j : ℕ, weight p a b j * ENNReal.ofReal
          (NlsGge.Hierarchy.Positive.density j u.toFun x)) ∂(P : Measure SmoothLocal) ≤ M)) := rfl

end NlsGge.Specification.SP06R4

set_option autoImplicit false

namespace NlsGge.Specification.SP02R4

open MeasureTheory
open scoped ENNReal NNReal
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.PositiveEnergy NlsGge.Signed
open NlsGge.Specification.SonnetBR3

/-- Literal approved SP-02/statement_r4.lean type. SHA-256 2db080832c0efe208d9d7b632f51ece8c0525c7852f598be17e037898da150d4. -/
def SP02Statement : Prop :=
  ∀ {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
      (β : ℕ → ℝ) (hβ : IsAdmissible p b β) {a₀ a₂ : ℝ} (ha₀ : 0 ≤ a₀) (ha₂ : 0 ≤ a₂)
      (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
      {additional : ℕ → ExteriorChoice} (F : ExteriorFamily additional)
      (A : AdmissibleExteriorFamily (sigmaStar p) F)
      (P Q : Measure SmoothLocal)
      (hP : InSpecificationEnergyClass hp hb hsc F A P)
      (hQ : InSpecificationEnergyClass hp hb hsc F A Q),
      P = Q

theorem sp02_statement_eq_approved :
    SP02Statement =
    (∀ {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    (β : ℕ → ℝ) (hβ : IsAdmissible p b β) {a₀ a₂ : ℝ} (ha₀ : 0 ≤ a₀) (ha₂ : 0 ≤ a₂)
    (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
    {additional : ℕ → ExteriorChoice} (F : ExteriorFamily additional)
    (A : AdmissibleExteriorFamily (sigmaStar p) F)
    (P Q : Measure SmoothLocal)
    (hP : InSpecificationEnergyClass hp hb hsc F A P)
    (hQ : InSpecificationEnergyClass hp hb hsc F A Q),
    P = Q) := rfl

end NlsGge.Specification.SP02R4

namespace NlsGge.Signed.Periodic
open CP7FP07Probe

/-- Literal approved FP-07/statement.lean type. SHA-256 62080228833a49d642fe2de233b898fe97a4965608063303097f790ae780a69c. -/
def FP07Statement : Prop :=
    ∀ (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ), IsAdmissible p b β →
    ∀ (L : ℝ) (hL : 0 < L),
    ∀ (a₀₁ a₂₁ : ℝ) (ha₀₁ : 0 ≤ a₀₁) (ha₂₁ : 0 ≤ a₂₁) (hS₁ : IsConvexReference p b (physicalCorrection β a₀₁ a₂₁)),
    ∀ (a₀₂ a₂₂ : ℝ) (ha₀₂ : 0 ≤ a₀₂) (ha₂₂ : 0 ≤ a₂₂) (hS₂ : IsConvexReference p b (physicalCorrection β a₀₂ a₂₂)),
    let S₁ := physicalCorrection β a₀₁ a₂₁
    let S₂ := physicalCorrection β a₀₂ a₂₂
    let γ₁ := physicalGaussianLaw p b hp hb S₁ hS₁ L hL
    let γ₂ := physicalGaussianLaw p b hp hb S₂ hS₂ L hL
    ∃! μ : Measure (SmoothPeriodic L),
      IsProbabilityMeasure μ ∧ IsFourierCanonicalLimit β L hL μ ∧
      ∃ (hE : ∀ N : ℕ, FourierEnergySummable β L N)
        (f₁ f₂ : SmoothPeriodic L → ℝ),
        Measurable f₁ ∧ Measurable f₂ ∧
        (∀ u, 0 < f₁ u) ∧ (∀ u, 0 < f₂ u) ∧
        Integrable f₁ γ₁ ∧ Integrable f₂ γ₂ ∧
        0 < ∫ u, f₁ u ∂γ₁ ∧ 0 < ∫ u, f₂ u ∂γ₂ ∧
        (∀ N : ℕ, Integrable (fun u : SmoothPeriodic L =>
          liftedFourierDensity β S₁ L N (hE N) u.val) γ₁) ∧
        (∀ N : ℕ, Integrable (fun u : SmoothPeriodic L =>
          liftedFourierDensity β S₂ L N (hE N) u.val) γ₂) ∧
        Tendsto (fun N : ℕ => ∫ u,
          |liftedFourierDensity β S₁ L N (hE N) u.val - f₁ u| ∂γ₁) atTop (𝓝 0) ∧
        Tendsto (fun N : ℕ => ∫ u,
          |liftedFourierDensity β S₂ L N (hE N) u.val - f₂ u| ∂γ₂) atTop (𝓝 0) ∧
        let μ₁ := (ENNReal.ofReal (∫ u, f₁ u ∂γ₁))⁻¹ •
          γ₁.withDensity (fun u => ENNReal.ofReal (f₁ u))
        let μ₂ := (ENNReal.ofReal (∫ u, f₂ u ∂γ₂))⁻¹ •
          γ₂.withDensity (fun u => ENNReal.ofReal (f₂ u))
        IsProbabilityMeasure μ₁ ∧ IsProbabilityMeasure μ₂ ∧
        IsFourierCanonicalLimit β L hL μ₁ ∧ IsFourierCanonicalLimit β L hL μ₂ ∧
        μ₁ = μ ∧ μ₂ = μ ∧ μ₁ = μ₂

theorem fp07_statement_eq_approved :
    FP07Statement =
    (
    ∀ (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ), IsAdmissible p b β →
    ∀ (L : ℝ) (hL : 0 < L),
    ∀ (a₀₁ a₂₁ : ℝ) (ha₀₁ : 0 ≤ a₀₁) (ha₂₁ : 0 ≤ a₂₁) (hS₁ : IsConvexReference p b (physicalCorrection β a₀₁ a₂₁)),
    ∀ (a₀₂ a₂₂ : ℝ) (ha₀₂ : 0 ≤ a₀₂) (ha₂₂ : 0 ≤ a₂₂) (hS₂ : IsConvexReference p b (physicalCorrection β a₀₂ a₂₂)),
    let S₁ := physicalCorrection β a₀₁ a₂₁
    let S₂ := physicalCorrection β a₀₂ a₂₂
    let γ₁ := physicalGaussianLaw p b hp hb S₁ hS₁ L hL
    let γ₂ := physicalGaussianLaw p b hp hb S₂ hS₂ L hL
    ∃! μ : Measure (SmoothPeriodic L),
      IsProbabilityMeasure μ ∧ IsFourierCanonicalLimit β L hL μ ∧
      ∃ (hE : ∀ N : ℕ, FourierEnergySummable β L N)
        (f₁ f₂ : SmoothPeriodic L → ℝ),
        Measurable f₁ ∧ Measurable f₂ ∧
        (∀ u, 0 < f₁ u) ∧ (∀ u, 0 < f₂ u) ∧
        Integrable f₁ γ₁ ∧ Integrable f₂ γ₂ ∧
        0 < ∫ u, f₁ u ∂γ₁ ∧ 0 < ∫ u, f₂ u ∂γ₂ ∧
        (∀ N : ℕ, Integrable (fun u : SmoothPeriodic L =>
          liftedFourierDensity β S₁ L N (hE N) u.val) γ₁) ∧
        (∀ N : ℕ, Integrable (fun u : SmoothPeriodic L =>
          liftedFourierDensity β S₂ L N (hE N) u.val) γ₂) ∧
        Tendsto (fun N : ℕ => ∫ u,
          |liftedFourierDensity β S₁ L N (hE N) u.val - f₁ u| ∂γ₁) atTop (𝓝 0) ∧
        Tendsto (fun N : ℕ => ∫ u,
          |liftedFourierDensity β S₂ L N (hE N) u.val - f₂ u| ∂γ₂) atTop (𝓝 0) ∧
        let μ₁ := (ENNReal.ofReal (∫ u, f₁ u ∂γ₁))⁻¹ •
          γ₁.withDensity (fun u => ENNReal.ofReal (f₁ u))
        let μ₂ := (ENNReal.ofReal (∫ u, f₂ u ∂γ₂))⁻¹ •
          γ₂.withDensity (fun u => ENNReal.ofReal (f₂ u))
        IsProbabilityMeasure μ₁ ∧ IsProbabilityMeasure μ₂ ∧
        IsFourierCanonicalLimit β L hL μ₁ ∧ IsFourierCanonicalLimit β L hL μ₂ ∧
        μ₁ = μ ∧ μ₂ = μ ∧ μ₁ = μ₂) := rfl

theorem fp07_fourier_characterization_eq_fp01 (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L)
    (μ : Measure (SmoothPeriodic L)) :
    CP7FP07Probe.IsFourierCanonicalLimit β L hL μ =
      CP7FP01Probe.IsFourierCanonicalLimit β L hL μ := rfl

end NlsGge.Signed.Periodic

namespace NlsGge.Thermodynamic.ST02Conditional

open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Signed
open NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7FP01Probe
open scoped ENNReal ContDiff

/-- Literal approved ST-01/statement.lean type. SHA-256 33eeacaa7afde02d3dcc47e4afb95c23030428de8b7a0d22550ed2f0d1502051. -/
def ST01Statement : Prop :=
  ∀ (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ)
      (hβ : IsAdmissible p b β),
      (∀ L : {L : ℝ // 0 < L},
        ∃! ν : ProbabilityMeasure (SmoothPeriodic L.val),
          IsFourierCanonicalLimit β L.val L.property (ν : Measure (SmoothPeriodic L.val))) ∧
      ∀ (a₀ a₂ : ℝ), 0 ≤ a₀ → 0 ≤ a₂ →
      ∀ (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
        (σ : ℝ), 1 < σ → σ < p / 2 →
      ∀ (sys : GevreyCutoffSystem σ) (s : ℝ), 1 / 2 < s → s < 1 - 1 / p →
      let X := LocalWeighted (evenSeries (physicalCorrection β a₀ a₂))
        (IsConvexReference.evenSeries_pos (lt_trans two_pos hp) hsc) s sys
      (∀ (L : {L : ℝ // 0 < L}) (ν : ProbabilityMeasure (SmoothPeriodic L.val)),
        IsFourierCanonicalLimit β L.val L.property (ν : Measure (SmoothPeriodic L.val)) →
        ∃! lam : ProbabilityMeasure X,
          lam.map (fun u : X => u.val) = ν.map (fun u : SmoothPeriodic L.val => u.val)) ∧
      ∀ (L : ℕ → {L : ℝ // 0 < L}),
        Tendsto (fun n => (L n).val) atTop atTop →
      ∀ (ν : (n : ℕ) → ProbabilityMeasure (SmoothPeriodic (L n).val)),
        (∀ n, IsFourierCanonicalLimit β (L n).val (L n).property
          (ν n : Measure (SmoothPeriodic (L n).val))) →
      ∀ (lam : ℕ → ProbabilityMeasure X),
        (∀ n, (lam n).map (fun u : X => u.val) =
          (ν n).map (fun u : SmoothPeriodic (L n).val => u.val)) →
      (∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set X, IsCompact K ∧
        ∀ n, 1 - ε ≤ (lam n : Measure X) K) ∧
      (∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set SmoothLocal, IsCompact K ∧
        ∀ n, 1 - ε ≤ ((ν n).map (fun u : SmoothPeriodic (L n).val => u.val) :
          Measure SmoothLocal) K) ∧
      (∃ (φ : ℕ → ℕ) (μ : ProbabilityMeasure X), StrictMono φ ∧
        Tendsto (lam ∘ φ) atTop (𝓝 μ) ∧
        Tendsto (fun k => (ν (φ k)).map
          (fun u : SmoothPeriodic (L (φ k)).val => u.val)) atTop
          (𝓝 (μ.map (fun u : X => u.val)))) ∧
      (∀ (φ : ℕ → ℕ) (μ : ProbabilityMeasure X), StrictMono φ →
        Tendsto (lam ∘ φ) atTop (𝓝 μ) →
        Tendsto (fun k => (ν (φ k)).map
          (fun u : SmoothPeriodic (L (φ k)).val => u.val)) atTop
          (𝓝 (μ.map (fun u : X => u.val))))

theorem st01_statement_eq_approved :
    ST01Statement =
    (∀ (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ)
    (hβ : IsAdmissible p b β),
    (∀ L : {L : ℝ // 0 < L},
      ∃! ν : ProbabilityMeasure (SmoothPeriodic L.val),
        IsFourierCanonicalLimit β L.val L.property (ν : Measure (SmoothPeriodic L.val))) ∧
    ∀ (a₀ a₂ : ℝ), 0 ≤ a₀ → 0 ≤ a₂ →
    ∀ (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
      (σ : ℝ), 1 < σ → σ < p / 2 →
    ∀ (sys : GevreyCutoffSystem σ) (s : ℝ), 1 / 2 < s → s < 1 - 1 / p →
    let X := LocalWeighted (evenSeries (physicalCorrection β a₀ a₂))
      (IsConvexReference.evenSeries_pos (lt_trans two_pos hp) hsc) s sys
    (∀ (L : {L : ℝ // 0 < L}) (ν : ProbabilityMeasure (SmoothPeriodic L.val)),
      IsFourierCanonicalLimit β L.val L.property (ν : Measure (SmoothPeriodic L.val)) →
      ∃! lam : ProbabilityMeasure X,
        lam.map (fun u : X => u.val) = ν.map (fun u : SmoothPeriodic L.val => u.val)) ∧
    ∀ (L : ℕ → {L : ℝ // 0 < L}),
      Tendsto (fun n => (L n).val) atTop atTop →
    ∀ (ν : (n : ℕ) → ProbabilityMeasure (SmoothPeriodic (L n).val)),
      (∀ n, IsFourierCanonicalLimit β (L n).val (L n).property
        (ν n : Measure (SmoothPeriodic (L n).val))) →
    ∀ (lam : ℕ → ProbabilityMeasure X),
      (∀ n, (lam n).map (fun u : X => u.val) =
        (ν n).map (fun u : SmoothPeriodic (L n).val => u.val)) →
    (∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set X, IsCompact K ∧
      ∀ n, 1 - ε ≤ (lam n : Measure X) K) ∧
    (∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set SmoothLocal, IsCompact K ∧
      ∀ n, 1 - ε ≤ ((ν n).map (fun u : SmoothPeriodic (L n).val => u.val) :
        Measure SmoothLocal) K) ∧
    (∃ (φ : ℕ → ℕ) (μ : ProbabilityMeasure X), StrictMono φ ∧
      Tendsto (lam ∘ φ) atTop (𝓝 μ) ∧
      Tendsto (fun k => (ν (φ k)).map
        (fun u : SmoothPeriodic (L (φ k)).val => u.val)) atTop
        (𝓝 (μ.map (fun u : X => u.val)))) ∧
    (∀ (φ : ℕ → ℕ) (μ : ProbabilityMeasure X), StrictMono φ →
      Tendsto (lam ∘ φ) atTop (𝓝 μ) →
      Tendsto (fun k => (ν (φ k)).map
        (fun u : SmoothPeriodic (L (φ k)).val => u.val)) atTop
        (𝓝 (μ.map (fun u : X => u.val))))) := rfl

/-- Conclusion of the approved ST-02 probe. SHA-256 a6f3890d8af176a7b68cc5af058e3301d5ea046313e401c481c96065872ddf96. -/
def ST02ApprovedType : Prop :=
  ∀ (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ)
      (hβ : NlsGge.Signed.IsAdmissible p b β),
      (∀ L : {L : ℝ // 0 < L},
        ∃! ν : ProbabilityMeasure (SmoothPeriodic L.val),
          IsFourierCanonicalLimit β L.val L.property (ν : Measure (SmoothPeriodic L.val))) ∧
      ∃! μ : ProbabilityMeasure SmoothLocal,
        ∀ ν : (L : {L : ℝ // 0 < L}) → ProbabilityMeasure (SmoothPeriodic L.val),
          (∀ L : {L : ℝ // 0 < L},
            IsFourierCanonicalLimit β L.val L.property (ν L : Measure (SmoothPeriodic L.val))) →
          ∀ f : BoundedContinuousFunction SmoothLocal ℝ,
            Tendsto (fun L : {L : ℝ // 0 < L} =>
              ∫ u : SmoothPeriodic L.val, f u.val ∂(ν L : Measure (SmoothPeriodic L.val)))
              atTop (𝓝 (∫ u : SmoothLocal, f u ∂(μ : Measure SmoothLocal)))

open NlsGge.Specification NlsGge.Specification.SonnetBR3
open NlsGge.Specification.SP06R4 NlsGge.Specification.SP02R4

/-- The padded cutoffs and containing cells required for the ST-01 specialization. -/
private theorem nonempty_gevreyCutoffSystem {σ : ℝ} (hσ : 1 < σ) :
    Nonempty (GevreyCutoffSystem σ) := by
  classical
  let plateau (m : ℕ) := Set.Icc (-(m : ℝ)) (m : ℝ)
  let padded (m : ℕ) := Set.Ioo (-((m : ℝ) + 1)) ((m : ℝ) + 1)
  have hcut (m : ℕ) :=
    NlsGge.InfiniteVolume.Analysis.compact_gevrey_cutoffs.2 σ hσ |>.1
      (plateau m) (padded m) isCompact_Icc.isBounded (by
        rw [isClosed_Icc.closure_eq, isOpen_Ioo.interior_eq]
        intro x hx
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  choose ζ hsmooth hcompact hsupp _ hone hgevrey using hcut
  have hsupp' (m : ℕ) : tsupport (ζ m) ⊆ padded m := by
    exact (hsupp m).trans interior_subset
  refine ⟨⟨ζ, fun m => 2 * ((m : ℝ) + 1), hsmooth, hcompact, hgevrey, ?_, ?_, ?_, ?_⟩⟩
  · intro m x hx
    exact hone m x (abs_le.mp hx)
  · intro m
    refine ⟨padded m, isOpen_Ioo.mem_nhdsSet.mpr (hsupp' m), fun x hx => ?_⟩
    apply hone (m + 1) x
    simpa only [plateau, Nat.cast_add, Nat.cast_one] using
      (show x ∈ Set.Icc (-((m : ℝ) + 1)) ((m : ℝ) + 1) from ⟨hx.1.le, hx.2.le⟩)
  · intro m
    positivity
  · intro m
    refine ⟨-((m : ℝ) + 1), ?_⟩
    rw [show -((m : ℝ) + 1) + 2 * ((m : ℝ) + 1) = (m : ℝ) + 1 by ring]
    exact hsupp' m

/-- Fix an exterior family with admissible data before selecting any cluster law.
The additional list uses the unit-collar exhaustion with the same choice rule. -/
theorem exists_admissible_exteriorFamily {σ : ℝ} (hσ : 1 < σ) :
    ∃ (additional : ℕ → ExteriorChoice) (F : ExteriorFamily additional),
      Nonempty (AdmissibleExteriorFamily σ F) := by
  classical
  let χ (r : CollaredRegion) := Classical.choice (r.nonempty_cutoffData hσ)
  let cell (r : CollaredRegion) := Classical.choice (r.nonempty_auxiliaryCellData (χ r))
  let data (r : CollaredRegion) := ((χ r).toFun, (cell r).period, (cell r).origin)
  let region (n : ℕ) := Classical.choose (ExteriorExistence.exists_region_exhaustion n)
  let additional (n : ℕ) : ExteriorChoice :=
    ⟨region n, (data (region n)).1, (data (region n)).2.1, (data (region n)).2.2⟩
  obtain ⟨F, hF⟩ := ExteriorExistence.exists_exteriorFamily_with_data additional data
  have hentry (k : ℕ) : ∃ χk : (F.choice k).region.CutoffData σ,
      ∃ ck : (F.choice k).region.AuxiliaryCellData χk,
        χk.toFun = (F.choice k).cutoff ∧ ck.period = (F.choice k).auxiliaryPeriod ∧
          ck.origin = (F.choice k).auxiliaryOrigin := by
    rcases hF k with ⟨j, hj⟩ | ⟨r, hr⟩
    · rw [hj]
      exact ⟨χ (region j), cell (region j), rfl, rfl, rfl⟩
    · rw [hr]
      exact ⟨χ r, cell r, rfl, rfl, rfl⟩
  choose χk ck hχ hc ho using hentry
  exact ⟨additional, F, ⟨⟨χk, ck, hχ, hc, ho⟩⟩⟩

private theorem positivePeriod_val_tendsto :
    Tendsto (fun L : {L : ℝ // 0 < L} => L.val) atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun r => ?_
  refine ⟨⟨max r 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _)⟩, ?_⟩
  intro L hL
  exact (le_max_left r 1).trans hL

/-- The exact ST-02 conclusion, conditional on the four approved input types. -/
theorem canonical_smooth_weak_convergence_conditional
    (hST01 : ST01Statement) (hSP06 : SP06Statement)
    (hSP02 : SP02Statement) (hFP07 : FP07Statement) :
    ∀ (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ)
      (hβ : NlsGge.Signed.IsAdmissible p b β),
      (∀ L : {L : ℝ // 0 < L},
        ∃! ν : ProbabilityMeasure (SmoothPeriodic L.val),
          IsFourierCanonicalLimit β L.val L.property (ν : Measure (SmoothPeriodic L.val))) ∧
      ∃! μ : ProbabilityMeasure SmoothLocal,
        ∀ ν : (L : {L : ℝ // 0 < L}) → ProbabilityMeasure (SmoothPeriodic L.val),
          (∀ L : {L : ℝ // 0 < L},
            IsFourierCanonicalLimit β L.val L.property (ν L : Measure (SmoothPeriodic L.val))) →
          ∀ f : BoundedContinuousFunction SmoothLocal ℝ,
            Tendsto (fun L : {L : ℝ // 0 < L} =>
              ∫ u : SmoothPeriodic L.val, f u.val ∂(ν L : Measure (SmoothPeriodic L.val)))
              atTop (𝓝 (∫ u : SmoothLocal, f u ∂(μ : Measure SmoothLocal))) := by
  intro p b hp hb β hβ
  have hadmiss := hβ
  obtain ⟨B, κ, R, hadm⟩ := hadmiss
  obtain ⟨a₀, a₂, η, ha₀, ha₂, -, hscWith, -⟩ := exists_convex_reference hp hb hadm
  have hsc : IsConvexReference p b (physicalCorrection β a₀ a₂) := ⟨_, η, hscWith⟩
  obtain ⟨hσ, hσp⟩ := sigmaStar_bounds hp
  obtain ⟨hs, hsp⟩ := sStar_bounds hp
  obtain ⟨sys⟩ := nonempty_gevreyCutoffSystem hσ
  obtain ⟨_, F, ⟨A⟩⟩ := exists_admissible_exteriorFamily hσ
  obtain ⟨hfixed, hlocal⟩ := hST01 p b hp hb β hβ
  have hweighted := hlocal a₀ a₂ ha₀ ha₂ hsc (sigmaStar p) hσ hσp sys (sStar p) hs hsp
  let X := LocalWeighted (evenSeries (physicalCorrection β a₀ a₂))
    (IsConvexReference.evenSeries_pos (lt_trans two_pos hp) hsc) (sStar p) sys
  have hinc : Continuous (fun u : X => u.val) :=
    ((local_spaces_polish_borel p b hp hb (physicalCorrection β a₀ a₂) hsc
      (sigmaStar p) hσ hσp sys).2.1 (sStar p)).2.1

  -- FP-07 realizes the chosen reference law at each period. Its full Fourier
  -- characterization is definitionally the predicate used in ST-02.
  have hfamily : ∀ L : {L : ℝ // 0 < L},
      ∃ ν : ProbabilityMeasure (SmoothPeriodic L.val),
        IsFourierCanonicalLimit β L.val L.property (ν : Measure (SmoothPeriodic L.val)) := by
    intro L
    obtain ⟨μ, ⟨hprob, hfourier, -⟩, -⟩ :=
      hFP07 p b hp hb β hβ L.val L.property a₀ a₂ ha₀ ha₂ hsc a₀ a₂ ha₀ ha₂ hsc
    exact ⟨⟨μ, hprob⟩, (fp07_fourier_characterization_eq_fp01 β L.val L.property μ).mp hfourier⟩
  classical
  choose ν hν using hfamily
  have hlift (L : {L : ℝ // 0 < L}) :
      ∃ lam : ProbabilityMeasure X, lam.map (fun u : X => u.val) =
        (ν L).map (fun u : SmoothPeriodic L.val => u.val) :=
    (hweighted.1 L (ν L) (hν L)).exists
  choose lam hlam using hlift
  let νline (L : {L : ℝ // 0 < L}) : ProbabilityMeasure SmoothLocal :=
    (ν L).map (fun u : SmoothPeriodic L.val => u.val)

  -- SP-06 gives membership, including the energy condition, for every smooth
  -- cluster law with the very same F, A and convex reference.
  have hclass (Lseq : ℕ → {L : ℝ // 0 < L})
      (hLseq : Tendsto (fun k => (Lseq k).val) atTop atTop)
      (P : ProbabilityMeasure SmoothLocal)
      (hweak : Tendsto (νline ∘ Lseq) atTop (𝓝 P)) :
      InSpecificationEnergyClass hp hb hsc F A (P : Measure SmoothLocal) := by
    have hperiodic : PeriodicExtensionsConverge β (fun k => (Lseq k).val)
        (fun k => (Lseq k).property) (νline ∘ Lseq) P :=
      ⟨hLseq, fun k => ⟨ν (Lseq k), (ν (Lseq k)).2, hν (Lseq k), rfl⟩, hweak⟩
    exact (hSP06 hp hb β hβ ha₀ ha₂ hsc F A (fun k => (Lseq k).val)
      (fun k => (Lseq k).property) (νline ∘ Lseq) P hperiodic).2.1

  -- Seed the limit with a weighted subsequence of positive integer periods.
  let seed (n : ℕ) : {L : ℝ // 0 < L} := ⟨(n : ℝ) + 1, by positivity⟩
  have hseed : Tendsto (fun n => (seed n).val) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  obtain ⟨φ, Pweighted, hφ, hφweak, -⟩ :=
    (hweighted.2 seed hseed (fun n => ν (seed n)) (fun n => hν (seed n))
      (lam ∘ seed) (fun n => hlam (seed n))).2.2.1
  let P := Pweighted.map (fun u : X => u.val)
  have hseedWeak : Tendsto (νline ∘ (seed ∘ φ)) atTop (𝓝 P) := by
    apply (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
      _ _ hφweak hinc).congr
    intro k
    exact hlam (seed (φ k))
  have hP := hclass (seed ∘ φ) (hseed.comp hφ.tendsto_atTop) P hseedWeak

  -- PB-23 (using PB-12) promotes unique cluster identification to convergence
  -- along the full positive-real filter.
  have hweak : Tendsto νline atTop (𝓝 P) := by
    apply ST02Assembly.real_period_tendsto_of_tightness_of_cluster_eq
    · intro Lseq hLseq
      exact (hweighted.2 Lseq (positivePeriod_val_tendsto.comp hLseq)
        (fun n => ν (Lseq n)) (fun n => hν (Lseq n)) (lam ∘ Lseq)
        (fun n => hlam (Lseq n))).2.1
    · intro Lseq hLseq Q hQweak
      have hQ := hclass Lseq (positivePeriod_val_tendsto.comp hLseq) Q hQweak
      exact ProbabilityMeasure.toMeasure_injective (hSP02 hp hb β hβ ha₀ ha₂ hsc F A _ _ hQ hP)

  have htests := ST02Assembly.all_characterized_families_tendsto_of_one β ν hν P hweak
  refine ⟨hfixed, P, htests, ?_⟩
  intro Q hQ
  exact ST02Assembly.smooth_limit_unique_of_family ν Q P (hQ ν hν) (htests ν hν)

/-- Project the actual result type from the conditional proof. It is the literal
approved ST-02 type, including every binder and both uniqueness conclusions. -/
theorem st02_conclusion_type_eq_approved :
    ((fun {P Q R S T : Prop} (_ : P → Q → R → S → T) => T)
      @canonical_smooth_weak_convergence_conditional) = ST02ApprovedType := rfl


end NlsGge.Thermodynamic.ST02Conditional

end
end
-- ##### P3ST02 END ST02 #####
-- ##### P3ST02 BEGIN P3 #####
section
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Signed
open scoped ENNReal ContDiff
namespace NlsGge.Thermodynamic.ST02Conditional

/-- The conditional's ST-01 Prop is the one proved by `st01_holds_P3` (PART1). -/
theorem P3_ST01_pin : ST01Statement = NlsGge.Thermodynamic.ST01Statement := rfl
/-- The conditional's SP-02 Prop is the type of `SP02Grand.sp02_unconditional` (SP02_signs.lean f12d5240). -/
theorem P3_SP02_pin : NlsGge.Specification.SP02R4.SP02Statement =
    NlsGge.Specification.SP02GrandPin.sp02ApprovedStatement := rfl
/-- The conditional's FP-07 Prop is the type of T's `reference_independent_law` (FP07_signs.lean 0f08a688). -/
theorem P3_FP07_pin : NlsGge.Signed.Periodic.FP07Statement =
    type_of% @NlsGge.Signed.Periodic.reference_independent_law := rfl

/-- ST-02, conditional ONLY on the approved SP-06 statement. -/
theorem st02_of_sp06 (h6 : NlsGge.Specification.SP06R4.SP06Statement) : ST02ApprovedType :=
  canonical_smooth_weak_convergence_conditional (P3_ST01_pin.mpr NlsGge.Thermodynamic.st01_holds_P3) h6
    (P3_SP02_pin.mpr @NlsGge.Specification.SP02Grand.sp02_unconditional)
    (P3_FP07_pin.mpr NlsGge.Signed.Periodic.reference_independent_law)

end NlsGge.Thermodynamic.ST02Conditional
end
end

--
-- header binders turned into `∀ … ,` (first and last binder line edited), conclusion lines copied mechanically.
section
set_option autoImplicit false
namespace NlsGge.Specification.SP06R4
open MeasureTheory
open scoped ENNReal NNReal
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.PositiveEnergy NlsGge.Signed
open NlsGge.Specification.SonnetBR3
theorem P3_SP06Statement_eq_signed : SP06Statement =
    (∀ {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    (β : ℕ → ℝ) (hβ : IsAdmissible p b β) {a₀ a₂ : ℝ} (ha₀ : 0 ≤ a₀) (ha₂ : 0 ≤ a₂)
    (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
    {additional : ℕ → ExteriorChoice} (F : ExteriorFamily additional)
    (A : AdmissibleExteriorFamily (sigmaStar p) F)
    (L : ℕ → ℝ) (hL : ∀ k, 0 < L k) (ν : ℕ → ProbabilityMeasure SmoothLocal)
    (P : ProbabilityMeasure SmoothLocal)
    (hconv : PeriodicExtensionsConverge β L hL ν P),
    (∀ U : TopologicalSpace.Opens ℝ, Bornology.IsBounded (U : Set ℝ) →
      patchRestriction (P : Measure SmoothLocal) U ≪
          LocalGaussianReference p b hp hb (physicalCorrection β a₀ a₂) hsc U
            (canonicalPatchPeriod U) (canonicalPatchPeriod_pos U) ∧
        LocalGaussianReference p b hp hb (physicalCorrection β a₀ a₂) hsc U
            (canonicalPatchPeriod U) (canonicalPatchPeriod_pos U) ≪
          patchRestriction (P : Measure SmoothLocal) U) ∧
    InSpecificationEnergyClass hp hb hsc F A (P : Measure SmoothLocal) ∧
    (∀ k : ℕ, ExteriorIdentity (P : Measure SmoothLocal) (F.choice k)
      (physicalCollarKernel hp hb hsc (F.choice k).region (A.cutoff k) (A.cell k))) ∧
    (∀ a : ℝ, p / 2 < a → a < p - 1 → ∃ M : ℝ≥0∞, M < ⊤ ∧
      ∀ n : ℤ, ∫⁻ u, (∫⁻ x in Set.Icc (n : ℝ) ((n : ℝ) + 1),
        ∑' j : ℕ, weight p a b j * ENNReal.ofReal
          (NlsGge.Hierarchy.Positive.density j u.toFun x)) ∂(P : Measure SmoothLocal) ≤ M)) := rfl
end NlsGge.Specification.SP06R4
end

--
-- `∀ … ,`, conclusion lines copied mechanically; and the approved header with the single extra binder `h6`.
section
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology NlsGge.InfiniteVolume
open NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7FP01Probe
namespace NlsGge.Thermodynamic
theorem P3_ST02ApprovedType_eq_approved : NlsGge.Thermodynamic.ST02Conditional.ST02ApprovedType =
    (∀ (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (hβ : NlsGge.Signed.IsAdmissible p b β),
    (∀ L : {L : ℝ // 0 < L},
      ∃! ν : ProbabilityMeasure (SmoothPeriodic L.val),
        IsFourierCanonicalLimit β L.val L.property (ν : Measure (SmoothPeriodic L.val))) ∧
    ∃! μ : ProbabilityMeasure SmoothLocal,
      ∀ ν : (L : {L : ℝ // 0 < L}) → ProbabilityMeasure (SmoothPeriodic L.val),
        (∀ L : {L : ℝ // 0 < L},
          IsFourierCanonicalLimit β L.val L.property (ν L : Measure (SmoothPeriodic L.val))) →
        ∀ f : BoundedContinuousFunction SmoothLocal ℝ,
          Tendsto (fun L : {L : ℝ // 0 < L} =>
            ∫ u : SmoothPeriodic L.val, f u.val ∂(ν L : Measure (SmoothPeriodic L.val)))
            atTop (𝓝 (∫ u : SmoothLocal, f u ∂(μ : Measure SmoothLocal)))) := rfl

/-- The approved ST-02 header (lines copied mechanically) with the single extra binder `h6`. -/
theorem canonical_smooth_weak_convergence_of_sp06_P3 (h6 : NlsGge.Specification.SP06R4.SP06Statement)
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ)
    (hβ : NlsGge.Signed.IsAdmissible p b β) :
    (∀ L : {L : ℝ // 0 < L},
      ∃! ν : ProbabilityMeasure (SmoothPeriodic L.val),
        IsFourierCanonicalLimit β L.val L.property (ν : Measure (SmoothPeriodic L.val))) ∧
    ∃! μ : ProbabilityMeasure SmoothLocal,
      ∀ ν : (L : {L : ℝ // 0 < L}) → ProbabilityMeasure (SmoothPeriodic L.val),
        (∀ L : {L : ℝ // 0 < L},
          IsFourierCanonicalLimit β L.val L.property (ν L : Measure (SmoothPeriodic L.val))) →
        ∀ f : BoundedContinuousFunction SmoothLocal ℝ,
          Tendsto (fun L : {L : ℝ // 0 < L} =>
            ∫ u : SmoothPeriodic L.val, f u.val ∂(ν L : Measure (SmoothPeriodic L.val)))
            atTop (𝓝 (∫ u : SmoothLocal, f u ∂(μ : Measure SmoothLocal))) :=
  NlsGge.Thermodynamic.ST02Conditional.st02_of_sp06 h6 p b hp hb β hβ
end NlsGge.Thermodynamic
end
end

-- ##### P3ST02 END P3 #####

end
-- ##### ST02HOLDS END SEG1 #####
-- ##### ST02HOLDS BEGIN SEG2A #####
section

/-!

  (= the approved r4 statement SP06_signs.lean feb9348e as a ∀-Prop; that file pins it by `rfl`).
* `EnergyComponent`: SP-06's binders (verbatim, SP06_signs.lean 696-703) ⊢ `HasUniformExpectedCellEnergy p β P` = the exact
  type of P4's `sp06_clause2_energy` (p4-sp06e/Clause2EnergyStatement.lean), i.e. the last conjunct of
  `InSpecificationEnergyClass` (SP01FullAssembly.lean SonnetBR3 block, EnergyClass.lean:32-34).
* `sp06_clause2_of_energy`: SP-06 binders + that energy conclusion as a hypothesis ⊢ SP-06 conjunct 2 verbatim.
  Source: DEF-SPEC-CLASS 04:563-587 (the class's four parts), thm:SP-06 "In particular P ∈ C_W" (04:946).
* `sp06_of_energy`: `EnergyComponent → SP06Statement`. -/
/-! Part A: P1 clause-1 file body (p1-sp06b/Clause1Proof.lean 3b186b78; contains the B1-B3 block) and the S6-c part of
p1-sp06c/Clause3Proof.lean (8f51a9e2; its duplicate B1-B3 block dropped), inside a section. -/
section P1Part
noncomputable section
open MeasureTheory

/-!
Route (DIFFERS from the source's PB-08/weak-L¹ route, recorded for separate review): for clause 1 alone the source's
density argument is replaced by portmanteau + regularity.  SP-05 (iii) (`sp05_unconditional`, canonical laws, one
target window `(x, x+ℓ) ⊇ U`) gives, for all large `k`, the two-sided modulus inequalities between the target marginal
`g_*ν_k` and the fixed reference `Γ = LocalGaussianReference((0,ℓ))` (via B3).  Then
* `Γ(D) = 0` ⇒ open `O ⊇ D` with `Γ(O)` small ⇒ `P(g⁻¹O) ≤ liminf ν_k(g⁻¹O) ≤ ω(Γ(O))` (portmanteau, open sets);
* `g_*P(D) = 0` ⇒ for closed `F ⊆ D`, `limsup ν_k(g⁻¹F) ≤ P(g⁻¹F) = 0`, so `Γ(F) ≤ ω(ν_k(g⁻¹F)) → 0`; closed inner
  regularity of `Γ` gives `Γ(D) = 0`.
This is exactly the source's conclusion "the limiting marginal is equivalent to Γ_m" (04:977-985); the source's
setwise patch convergence (used for clause 3, not clause 1) is not produced here.  Transport to `U` by B2/B1. -/
namespace NlsGge.Specification.P1SP06b
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.PositiveEnergy NlsGge.Signed NlsGge.Signed.Periodic
open NlsGge.Specification NlsGge.Specification.SonnetBR3 NlsGge.Specification.SP05R1
open Filter Topology

/-- a mutual-AC modulus tends to `0` along nonnegative sequences tending to `0`. -/
theorem modulus_tendsto {ω : ℝ → ℝ} (hω : NlsGge.Probability.IsMutualACModulus ω) {t : ℕ → ℝ}
    (ht0 : ∀ k, 0 ≤ t k) (ht : Tendsto t atTop (𝓝 0)) : Tendsto (fun k => ω (t k)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.1 hω.tendsto_zero ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 ht δ hδ
  refine ⟨N, fun k hk => ?_⟩
  rcases (ht0 k).eq_or_lt with h | h
  · rw [← h, hω.zero, dist_self]
    exact hε
  · exact hball (Set.mem_Ioi.2 h) (hN k hk)

/-- **portmanteau transfer of an eventual two-sided modulus to the weak limit.** -/
theorem ac_of_eventual_modulus {X W : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace.PseudoMetrizableSpace X]
    [TopologicalSpace W] [MeasurableSpace W] [BorelSpace W] [TopologicalSpace.PseudoMetrizableSpace W]
    {νs : ℕ → ProbabilityMeasure X} {P : ProbabilityMeasure X} (hlim : Tendsto νs atTop (𝓝 P))
    {g : X → W} (hg : Continuous g) (Γ : Measure W) [IsProbabilityMeasure Γ]
    {ω : ℝ → ℝ} (hω : NlsGge.Probability.IsMutualACModulus ω)
    (h : ∀ᶠ k in atTop, ∀ D : Set W, MeasurableSet D →
      ((νs k : Measure X).map g).real D ≤ ω (Γ.real D) ∧
        Γ.real D ≤ ω (((νs k : Measure X).map g).real D)) :
    (P : Measure X).map g ≪ Γ ∧ Γ ≪ (P : Measure X).map g := by
  have hgm : Measurable g := hg.measurable
  have hj : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨Measure.AbsolutelyContinuous.mk fun D hD hΓD => ?_, Measure.AbsolutelyContinuous.mk fun D hD hPD => ?_⟩
  · rw [Measure.map_apply hgm hD]
    have hO : ∀ j : ℕ, ∃ O, O ⊇ D ∧ IsOpen O ∧ Γ O < ENNReal.ofReal (1 / ((j : ℝ) + 1)) := fun j =>
      Set.exists_isOpen_lt_of_lt D _ (by rw [hΓD]; exact ENNReal.ofReal_pos.2 (by positivity))
    choose O hDO hOo hOlt using hO
    have hb : ∀ j, (P : Measure X) (g ⁻¹' D) ≤ ENNReal.ofReal (ω (Γ.real (O j))) := by
      intro j
      have h1 := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim ((hOo j).preimage hg)
      have h2 : ∀ᶠ k in atTop, (νs k : Measure X) (g ⁻¹' O j) ≤ ENNReal.ofReal (ω (Γ.real (O j))) := by
        filter_upwards [h] with k hk
        have h3 := (hk (O j) (hOo j).measurableSet).1
        rw [measureReal_def, Measure.map_apply hgm (hOo j).measurableSet] at h3
        rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
        exact ENNReal.ofReal_le_ofReal h3
      calc (P : Measure X) (g ⁻¹' D) ≤ (P : Measure X) (g ⁻¹' O j) :=
            measure_mono (Set.preimage_mono (hDO j))
        _ ≤ atTop.liminf fun k => (νs k : Measure X) (g ⁻¹' O j) := h1
        _ ≤ ENNReal.ofReal (ω (Γ.real (O j))) := liminf_le_of_frequently_le' h2.frequently
    have hreal : Tendsto (fun j => Γ.real (O j)) atTop (𝓝 0) :=
      squeeze_zero (fun j => measureReal_nonneg) (fun j =>
        ENNReal.toReal_le_of_le_ofReal (by positivity) (hOlt j).le) hj
    have hω0 := ENNReal.tendsto_ofReal (modulus_tendsto hω (fun j => measureReal_nonneg) hreal)
    rw [ENNReal.ofReal_zero] at hω0
    exact le_antisymm (ge_of_tendsto' hω0 hb) bot_le
  · rw [Measure.map_apply hgm hD] at hPD
    have hF0 : ∀ F, F ⊆ D → IsClosed F → Γ F = 0 := by
      intro F hFD hFc
      have hcl : IsClosed (g ⁻¹' F) := hFc.preimage hg
      have hls := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim hcl
      have hP0 : (P : Measure X) (g ⁻¹' F) = 0 :=
        le_antisymm (hPD ▸ measure_mono (Set.preimage_mono hFD)) bot_le
      rw [hP0] at hls
      have hE : Tendsto (fun k => (νs k : Measure X) (g ⁻¹' F)) atTop (𝓝 0) :=
        tendsto_of_le_liminf_of_limsup_le (by simp) hls
      have hR : Tendsto (fun k => ((νs k : Measure X).map g).real F) atTop (𝓝 0) := by
        have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hE
        refine this.congr fun k => ?_
        simp only [Function.comp, measureReal_def, Measure.map_apply hgm hFc.measurableSet]
      have hle : Γ.real F ≤ 0 := ge_of_tendsto (modulus_tendsto hω (fun k => measureReal_nonneg) hR)
        (h.mono fun k hk => (hk F hFc.measurableSet).2)
      have h0 : Γ.real F = 0 := le_antisymm hle measureReal_nonneg
      rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at h0
      exact h0.resolve_right (measure_ne_top _ _)
    have hb : ∀ j : ℕ, Γ D ≤ ENNReal.ofReal (1 / ((j : ℝ) + 1)) := by
      intro j
      obtain ⟨F, hFD, hFc, hlt⟩ := hD.exists_isClosed_lt_add (measure_ne_top Γ D)
        (ε := ENNReal.ofReal (1 / ((j : ℝ) + 1))) (ENNReal.ofReal_pos.2 (by positivity)).ne'
      rw [hF0 F hFD hFc, zero_add] at hlt
      exact hlt.le
    have hlimj := ENNReal.tendsto_ofReal hj
    rw [ENNReal.ofReal_zero] at hlimj
    exact le_antisymm (ge_of_tendsto' hlimj hb) bot_le

theorem sp06_clause1
    {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    (β : ℕ → ℝ) (hβ : IsAdmissible p b β) {a₀ a₂ : ℝ} (ha₀ : 0 ≤ a₀) (ha₂ : 0 ≤ a₂)
    (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
    {additional : ℕ → ExteriorChoice} (F : ExteriorFamily additional)
    (A : AdmissibleExteriorFamily (sigmaStar p) F)
    (L : ℕ → ℝ) (hL : ∀ k, 0 < L k) (ν : ℕ → ProbabilityMeasure SmoothLocal)
    (P : ProbabilityMeasure SmoothLocal)
    (hconv : PeriodicExtensionsConverge β L hL ν P) :
    ∀ U : TopologicalSpace.Opens ℝ, Bornology.IsBounded (U : Set ℝ) →
      patchRestriction (P : Measure SmoothLocal) U ≪
          LocalGaussianReference p b hp hb (physicalCorrection β a₀ a₂) hsc U
            (canonicalPatchPeriod U) (canonicalPatchPeriod_pos U) ∧
        LocalGaussianReference p b hp hb (physicalCorrection β a₀ a₂) hsc U
            (canonicalPatchPeriod U) (canonicalPatchPeriod_pos U) ≪
          patchRestriction (P : Measure SmoothLocal) U := by
  intro U hU
  obtain ⟨hLtop, hlaw, hlim⟩ := hconv
  obtain ⟨C, hC⟩ := (isBounded_iff_forall_norm_le).mp hU
  set c : ℝ := |C| + 1 with hc
  have hc0 : 0 < c := by positivity
  have hℓ : 0 < 2 * c := by positivity
  have hsub : shiftedOpen U (-(-c)) ≤ fixedPatch (2 * c) := by
    intro z hz
    have hz' : z - c ∈ (U : Set ℝ) := by
      have : z - -(-c) ∈ (U : Set ℝ) := hz
      simpa using this
    have h1 := hC _ hz'
    rw [Real.norm_eq_abs] at h1
    have h2 := abs_le.1 (h1.trans (le_abs_self C))
    show z ∈ Set.Ioo (0 : ℝ) (2 * c)
    constructor <;> linarith [h2.1, h2.2]
  have hs := sStar_bounds hp
  obtain ⟨L₀, ω₁, ω₂, K, hS⟩ := (SP05Grand.sp05_unconditional hp hb β hβ ha₀ ha₂ hsc F A 0
    (fun j => j.elim0) (fun j => j.elim0) 1 one_pos (fun j => j.elim0) (fun j => j.elim0)
    1 (fun _ => 2 * c) (fun _ => hℓ) 1 one_pos).2 (sStar p) hs.1 hs.2
  set Γ := LocalGaussianReference p b hp hb (physicalCorrection β a₀ a₂) hsc (fixedPatch (2 * c))
    (canonicalPatchPeriod (fixedPatch (2 * c))) (canonicalPatchPeriod_pos (fixedPatch (2 * c))) with hΓ
  set g : SmoothLocal → SmoothField (fixedPatch (2 * c)) := fun u =>
    SmoothField.restrict (le_top : fixedPatch (2 * c) ≤ ⊤) (SmoothField.translate (-c) u) with hgdef
  have hgc : Continuous g :=
    (smooth_structure_maps_continuous.1 (le_top : fixedPatch (2 * c) ≤ ⊤)).comp
      (smooth_structure_maps_continuous.2.2.comp (Continuous.prodMk continuous_const continuous_id))
  have hgm : Measurable g := hgc.measurable
  have hT : Measurable (targetTuple (fun _ : Fin 1 => 2 * c) (fun _ => -c)) :=
    measurable_pi_iff.2 fun _ => hgm
  have hB3 := P1SP06a.sp06a_target_one hp hb hsc (2 * c)
  have hev : ∀ᶠ k in atTop, NlsGge.Probability.IsMutualACModulus ω₂ ∧ ∀ D : Set (SmoothField (fixedPatch (2 * c))),
      MeasurableSet D →
      ((ν k : Measure SmoothLocal).map g).real D ≤ ω₂ (Γ.real D) ∧
        Γ.real D ≤ ω₂ (((ν k : Measure SmoothLocal).map g).real D) := by
    filter_upwards [hLtop.eventually_ge_atTop (max L₀ (2 * c + 4))] with k hk
    have hk0 : L₀ ≤ L k := le_trans (le_max_left _ _) hk
    have hk1 : 2 * c + 4 ≤ L k := le_trans (le_max_right _ _) hk
    obtain ⟨-, -, hO, hR, hU3⟩ := hS (L k) (hL k) hk0 (-c - 2)
    unfold SP05R1.uniformMutualACWithProbabilityProofs at hU3
    obtain ⟨hmod, hall⟩ := hU3
    refine ⟨hmod, fun D hD => ?_⟩
    have hD0 : MeasurableSet ((fun f : ∀ j : Fin 1, SmoothField (fixedPatch ((fun _ : Fin 1 => 2 * c) j)) => f 0) ⁻¹' D) :=
      measurable_pi_apply 0 hD
    have hadm : (⋃ j : Fin 1, Metric.thickening 1 (Set.Ioo ((fun _ : Fin 1 => -c) j)
        ((fun _ : Fin 1 => -c) j + (fun _ : Fin 1 => 2 * c) j))) ⊆ Set.Ioo (-c - 2) (-c - 2 + L k) := by
      intro y hy
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hy
      obtain ⟨z, hz, hyz⟩ := Metric.mem_thickening_iff.1 hj
      rw [Real.dist_eq] at hyz
      have h1 := abs_lt.1 hyz
      have h2 : -c < z ∧ z < -c + 2 * c := hz
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have key := hall ⟨((fun _ : Fin 1 => -c), (ν k : Measure SmoothLocal)),
      fun j k' hjk => absurd (Subsingleton.elim j k') hjk, hadm, hlaw k⟩ _ hD0
    have e1 : ((ν k : Measure SmoothLocal).map (targetTuple (fun _ : Fin 1 => 2 * c) (fun _ => -c)))
        ((fun f : ∀ j : Fin 1, SmoothField (fixedPatch ((fun _ : Fin 1 => 2 * c) j)) => f 0) ⁻¹' D) =
        ((ν k : Measure SmoothLocal).map g) D := by
      rw [Measure.map_apply hT hD0, Measure.map_apply hgm hD]
      rfl
    have e2 : (targetReference hp hb hsc (fun _ : Fin 1 => 2 * c))
        ((fun f : ∀ j : Fin 1, SmoothField (fixedPatch ((fun _ : Fin 1 => 2 * c) j)) => f 0) ⁻¹' D) = Γ D := by
      rw [← Measure.map_apply (measurable_pi_apply 0) hD, hB3]
    simp only [measureReal_def] at key ⊢
    rw [e1, e2] at key
    exact key
  obtain ⟨k₀, hk₀⟩ := hev.exists
  haveI : PolishSpace (SmoothField (fixedPatch (2 * c))) := SmoothField.polishSpace_smoothField _
  have hev' := hev.mono fun k hk => hk.2
  obtain ⟨hPΓ, hΓP⟩ := ac_of_eventual_modulus hlim hgc Γ hk₀.1 hev'
  have hRm := SP05CanonP4b.measurable_translateSmoothField (-(-c)) hsub
  have hB1 := P1SP06a.sp06a_reference_bridge hp hb (physicalCorrection β a₀ a₂) hsc U (-c) (2 * c) hℓ hsub
  have hB2 := P1SP06a.sp06a_patch_factor U (-c) (2 * c) hsub (P : Measure SmoothLocal)
  rw [hB2]
  exact ⟨(hPΓ.map hRm).trans hB1.1, hB1.2.trans (hΓP.map hRm)⟩

end NlsGge.Specification.P1SP06b


/-!
ROUTE DEVIATION (rule 4; recorded for separate review): the source's setwise patch convergence (04:982-985) comes from
PB-08 weak-L¹ convergence of densities along a diagonal subsequence.  Here it is obtained for the FULL sequence from
weak convergence + the SP-05 uniform modulus + closed inner regularity of the fixed reference (cf. R21's suggestion):
`m_k(D) ≤ m_k(F) + ω(Γ(D∖F))` with `F ⊆ D` closed, `limsup m_k(F) ≤ m(F)`; the same for `Dᶜ`.  Integrals of bounded
Borel functions then converge by the layer-cake formula and dominated convergence.  PB-08 is NOT used or discharged.
The source's monotone-class step (04:1001-1007) is done as the π-λ uniqueness of the two finite measures
`E ↦ ∫_E (f∘r_A + C) dP`, `E ↦ ∫_E (K_W f∘r_{C_A} + C) dP` on the exterior σ-field (generated by the finite-point
evaluation cylinders, `generateFrom_piiUnionInter_measurableSet`), then integration of bounded exterior-measurable `g`. -/
namespace NlsGge.Specification.P1SP06c
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.PositiveEnergy NlsGge.Signed NlsGge.Signed.Periodic
open NlsGge.Specification NlsGge.Specification.SonnetBR3 NlsGge.Specification.SP05R1
open Filter Topology

/-- eventual upper bound from the modulus, closed inner regularity and the portmanteau limsup. -/
theorem s6c_eventually_upper {X W : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace.PseudoMetrizableSpace X]
    [TopologicalSpace W] [MeasurableSpace W] [BorelSpace W] [TopologicalSpace.PseudoMetrizableSpace W]
    {νs : ℕ → ProbabilityMeasure X} {P : ProbabilityMeasure X} (hlim : Tendsto νs atTop (𝓝 P))
    {g : X → W} (hg : Continuous g) (Γ : Measure W) [IsProbabilityMeasure Γ]
    {ω : ℝ → ℝ} (hω : NlsGge.Probability.IsMutualACModulus ω)
    (h : ∀ᶠ k in atTop, ∀ D : Set W, MeasurableSet D →
      ((νs k : Measure X).map g).real D ≤ ω (Γ.real D))
    {D : Set W} (hD : MeasurableSet D) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ((νs k : Measure X).map g).real D ≤ ((P : Measure X).map g).real D + ε := by
  have hgm : Measurable g := hg.measurable
  obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.1 hω.tendsto_zero (ε / 2) (by linarith)
  have hsmall : ∀ t, 0 ≤ t → t < δ → ω t < ε / 2 := by
    intro t ht0 htδ
    rcases ht0.eq_or_lt with h0 | h0
    · rw [← h0, hω.zero]; linarith
    · have h1 := hball (Set.mem_Ioi.2 h0) (by rw [Real.dist_eq, sub_zero, abs_of_pos h0]; exact htδ)
      rw [Real.dist_eq, sub_zero] at h1
      exact lt_of_le_of_lt (le_abs_self _) h1
  obtain ⟨F, hFD, hFc, hlt⟩ := hD.exists_isClosed_lt_add (μ := Γ) (measure_ne_top Γ D)
    (ε := ENNReal.ofReal δ) (ENNReal.ofReal_pos.2 hδ).ne'
  have hDF : Γ.real (D \ F) < δ := by
    have h1 : Γ (D \ F) = Γ D - Γ F :=
      measure_diff hFD hFc.measurableSet.nullMeasurableSet (measure_ne_top Γ F)
    have h2 : Γ (D \ F) < ENNReal.ofReal δ := by
      rw [h1]; exact ENNReal.sub_lt_of_lt_add (measure_mono hFD) (by rwa [add_comm])
    rw [measureReal_def]
    exact ENNReal.toReal_lt_of_lt_ofReal h2
  have hls := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim (hFc.preimage hg)
  have hfin : (P : Measure X) (g ⁻¹' F) ≠ ⊤ := measure_ne_top _ _
  have hev1 : ∀ᶠ k in atTop, (νs k : Measure X) (g ⁻¹' F) <
      (P : Measure X) (g ⁻¹' F) + ENNReal.ofReal (ε / 2) :=
    eventually_lt_of_limsup_lt (lt_of_le_of_lt hls
      (ENNReal.lt_add_right hfin (ENNReal.ofReal_pos.2 (by linarith)).ne'))
  filter_upwards [hev1, h] with k hk1 hk2
  have e1 := hk2 (D \ F) (hD.diff hFc.measurableSet)
  have e1' : ((νs k : Measure X).map g).real (D \ F) < ε / 2 :=
    lt_of_le_of_lt e1 (hsmall _ measureReal_nonneg hDF)
  have e2 : ((νs k : Measure X).map g).real F < ((P : Measure X).map g).real F + ε / 2 := by
    rw [measureReal_def, measureReal_def, Measure.map_apply hgm hFc.measurableSet,
      Measure.map_apply hgm hFc.measurableSet]
    have h3 := (ENNReal.toReal_lt_toReal (measure_ne_top _ _)
      (ENNReal.add_ne_top.2 ⟨hfin, ENNReal.ofReal_ne_top⟩)).2 hk1
    rwa [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by linarith)] at h3
  have e3 : ((νs k : Measure X).map g).real D ≤
      ((νs k : Measure X).map g).real F + ((νs k : Measure X).map g).real (D \ F) :=
    le_trans (measureReal_mono (fun y hy => by
      by_cases hyF : y ∈ F
      · exact Or.inl hyF
      · exact Or.inr ⟨hy, hyF⟩)) (measureReal_union_le _ _)
  have e4 : ((P : Measure X).map g).real F ≤ ((P : Measure X).map g).real D := measureReal_mono hFD
  linarith

/-- setwise convergence of the target marginals, full sequence. -/
theorem s6c_tendsto_setwise {X W : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace.PseudoMetrizableSpace X]
    [TopologicalSpace W] [MeasurableSpace W] [BorelSpace W] [TopologicalSpace.PseudoMetrizableSpace W]
    {νs : ℕ → ProbabilityMeasure X} {P : ProbabilityMeasure X} (hlim : Tendsto νs atTop (𝓝 P))
    {g : X → W} (hg : Continuous g) (Γ : Measure W) [IsProbabilityMeasure Γ]
    {ω : ℝ → ℝ} (hω : NlsGge.Probability.IsMutualACModulus ω)
    (h : ∀ᶠ k in atTop, ∀ D : Set W, MeasurableSet D →
      ((νs k : Measure X).map g).real D ≤ ω (Γ.real D))
    {D : Set W} (hD : MeasurableSet D) :
    Tendsto (fun k => ((νs k : Measure X).map g).real D) atTop (𝓝 (((P : Measure X).map g).real D)) := by
  have hgm : Measurable g := hg.measurable
  have hc : ∀ μ : ProbabilityMeasure X, ((μ : Measure X).map g).real Dᶜ = 1 - ((μ : Measure X).map g).real D := by
    intro μ
    haveI : IsProbabilityMeasure ((μ : Measure X).map g) :=
      (Measure.isProbabilityMeasure_map_iff hgm.aemeasurable).2 inferInstance
    exact probReal_compl_eq_one_sub hD
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((s6c_eventually_upper hlim hg Γ hω h hD (half_pos hε)).and
    (s6c_eventually_upper hlim hg Γ hω h hD.compl (half_pos hε)))
  refine ⟨N, fun k hk => ?_⟩
  obtain ⟨h1, h2⟩ := hN k hk
  rw [hc, hc] at h2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- setwise convergence of probability measures gives convergence of integrals of bounded Borel functions
(layer cake + dominated convergence). -/
theorem s6c_tendsto_integral_of_setwise {W : Type*} [MeasurableSpace W] (m : ℕ → Measure W) (μ : Measure W)
    (hm : ∀ k, IsProbabilityMeasure (m k)) (hμ : IsProbabilityMeasure μ)
    (hset : ∀ D, MeasurableSet D → Tendsto (fun k => (m k).real D) atTop (𝓝 (μ.real D)))
    {φ : W → ℝ} (hφ : Measurable φ) {C : ℝ} (hC : ∀ w, |φ w| ≤ C) :
    Tendsto (fun k => ∫ w, φ w ∂(m k)) atTop (𝓝 (∫ w, φ w ∂μ)) := by
  set ψ : W → ℝ := fun w => φ w + C with hψ
  have hψm : Measurable ψ := hφ.add_const C
  have hψ0 : ∀ w, 0 ≤ ψ w := fun w => by
    have := (abs_le.1 (hC w)).1
    simp only [hψ]; linarith
  have hψC : ∀ w, ψ w ≤ 2 * C := fun w => by
    have := (abs_le.1 (hC w)).2
    simp only [hψ]; linarith
  have hlayer : ∀ ν : Measure W, IsProbabilityMeasure ν →
      ∫ w, φ w ∂ν = (∫ t in Set.Ioi 0, ν.real {a | t < ψ a}) - C := by
    intro ν hν
    have hφi : Integrable φ ν := (integrable_const C).mono' hφ.aestronglyMeasurable
      (Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hC w)
    have hψi : Integrable ψ ν := hφi.add (integrable_const C)
    rw [← Integrable.integral_eq_integral_meas_lt hψi (Eventually.of_forall hψ0)]
    have e : ∫ w, ψ w ∂ν = ∫ w, φ w ∂ν + C := by
      simp only [hψ]
      rw [integral_add hφi (integrable_const C), integral_const]
      simp
    linarith
  have e1 : (fun k => ∫ w, φ w ∂(m k)) = fun k => (∫ t in Set.Ioi 0, (m k).real {a | t < ψ a}) - C :=
    funext fun k => hlayer (m k) (hm k)
  rw [e1, hlayer μ hμ]
  refine Tendsto.sub_const ?_ C
  have hfin : (volume.restrict (Set.Ioi (0 : ℝ))) (Set.Iic (2 * C)) ≠ ⊤ := by
    rw [Measure.restrict_apply measurableSet_Iic]
    exact ne_top_of_le_ne_top (measure_Icc_lt_top (a := (0 : ℝ)) (b := 2 * C)).ne
      (measure_mono fun t ht => ⟨le_of_lt ht.2, ht.1⟩)
  refine tendsto_integral_of_dominated_convergence (Set.indicator (Set.Iic (2 * C)) (fun _ => (1 : ℝ)))
    (fun k => ?_) ((integrable_indicator_iff measurableSet_Iic).2 (integrableOn_const hfin))
    (fun k => Eventually.of_forall fun t => ?_)
    (Eventually.of_forall fun t => hset _ (measurableSet_lt measurable_const hψm))
  · have hanti : Antitone (fun t : ℝ => (m k).real {a | t < ψ a}) := fun s t hst =>
      measureReal_mono (fun a (ha : t < ψ a) => (lt_of_le_of_lt hst ha : s < ψ a))
    exact hanti.measurable.aestronglyMeasurable
  · haveI := hm k
    by_cases ht : t ≤ 2 * C
    · rw [Set.indicator_of_mem (Set.mem_Iic.2 ht), Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
    · have hE : {a | t < ψ a} = ∅ := Set.eq_empty_of_forall_notMem fun a (ha : t < ψ a) => by
        have := hψC a
        exact ht (by linarith)
      rw [hE, Set.indicator_of_notMem (by simpa using ht)]
      simp

theorem sp06_patch_setwise
    {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    (β : ℕ → ℝ) (hβ : IsAdmissible p b β) {a₀ a₂ : ℝ} (ha₀ : 0 ≤ a₀) (ha₂ : 0 ≤ a₂)
    (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
    {additional : ℕ → ExteriorChoice} (F : ExteriorFamily additional)
    (A : AdmissibleExteriorFamily (sigmaStar p) F)
    (L : ℕ → ℝ) (hL : ∀ k, 0 < L k) (ν : ℕ → ProbabilityMeasure SmoothLocal)
    (P : ProbabilityMeasure SmoothLocal)
    (hconv : PeriodicExtensionsConverge β L hL ν P)
    (U : TopologicalSpace.Opens ℝ) (hU : Bornology.IsBounded (U : Set ℝ))
    (ψ : SmoothField U → ℝ) (hψ : Measurable ψ) (hψb : ∃ C : ℝ, ∀ v, |ψ v| ≤ C) :
    Filter.Tendsto (fun k => ∫ u, ψ (SmoothField.restrict (le_top : U ≤ ⊤) u) ∂(ν k : Measure SmoothLocal))
      Filter.atTop (nhds (∫ u, ψ (SmoothField.restrict (le_top : U ≤ ⊤) u) ∂(P : Measure SmoothLocal))) := by
  obtain ⟨Cψ, hCψ⟩ := hψb
  obtain ⟨hLtop, hlaw, hlim⟩ := hconv
  obtain ⟨C, hC⟩ := (isBounded_iff_forall_norm_le).mp hU
  set c : ℝ := |C| + 1 with hc
  have hc0 : 0 < c := by positivity
  have hℓ : 0 < 2 * c := by positivity
  have hsub : shiftedOpen U (-(-c)) ≤ fixedPatch (2 * c) := by
    intro z hz
    have hz' : z - c ∈ (U : Set ℝ) := by
      have : z - -(-c) ∈ (U : Set ℝ) := hz
      simpa using this
    have h1 := hC _ hz'
    rw [Real.norm_eq_abs] at h1
    have h2 := abs_le.1 (h1.trans (le_abs_self C))
    show z ∈ Set.Ioo (0 : ℝ) (2 * c)
    constructor <;> linarith [h2.1, h2.2]
  have hs := sStar_bounds hp
  obtain ⟨L₀, ω₁, ω₂, K, hS⟩ := (SP05Grand.sp05_unconditional hp hb β hβ ha₀ ha₂ hsc F A 0
    (fun j => j.elim0) (fun j => j.elim0) 1 one_pos (fun j => j.elim0) (fun j => j.elim0)
    1 (fun _ => 2 * c) (fun _ => hℓ) 1 one_pos).2 (sStar p) hs.1 hs.2
  set Γ := LocalGaussianReference p b hp hb (physicalCorrection β a₀ a₂) hsc (fixedPatch (2 * c))
    (canonicalPatchPeriod (fixedPatch (2 * c))) (canonicalPatchPeriod_pos (fixedPatch (2 * c))) with hΓ
  set g : SmoothLocal → SmoothField (fixedPatch (2 * c)) := fun u =>
    SmoothField.restrict (le_top : fixedPatch (2 * c) ≤ ⊤) (SmoothField.translate (-c) u) with hgdef
  have hgc : Continuous g :=
    (smooth_structure_maps_continuous.1 (le_top : fixedPatch (2 * c) ≤ ⊤)).comp
      (smooth_structure_maps_continuous.2.2.comp (Continuous.prodMk continuous_const continuous_id))
  have hgm : Measurable g := hgc.measurable
  have hT : Measurable (targetTuple (fun _ : Fin 1 => 2 * c) (fun _ => -c)) :=
    measurable_pi_iff.2 fun _ => hgm
  have hB3 := P1SP06a.sp06a_target_one hp hb hsc (2 * c)
  have hev : ∀ᶠ k in atTop, NlsGge.Probability.IsMutualACModulus ω₂ ∧ ∀ D : Set (SmoothField (fixedPatch (2 * c))),
      MeasurableSet D →
      ((ν k : Measure SmoothLocal).map g).real D ≤ ω₂ (Γ.real D) := by
    filter_upwards [hLtop.eventually_ge_atTop (max L₀ (2 * c + 4))] with k hk
    have hk0 : L₀ ≤ L k := le_trans (le_max_left _ _) hk
    have hk1 : 2 * c + 4 ≤ L k := le_trans (le_max_right _ _) hk
    obtain ⟨-, -, hO, hR, hU3⟩ := hS (L k) (hL k) hk0 (-c - 2)
    unfold SP05R1.uniformMutualACWithProbabilityProofs at hU3
    obtain ⟨hmod, hall⟩ := hU3
    refine ⟨hmod, fun D hD => ?_⟩
    have hD0 : MeasurableSet ((fun f : ∀ j : Fin 1, SmoothField (fixedPatch ((fun _ : Fin 1 => 2 * c) j)) => f 0) ⁻¹' D) :=
      measurable_pi_apply 0 hD
    have hadm : (⋃ j : Fin 1, Metric.thickening 1 (Set.Ioo ((fun _ : Fin 1 => -c) j)
        ((fun _ : Fin 1 => -c) j + (fun _ : Fin 1 => 2 * c) j))) ⊆ Set.Ioo (-c - 2) (-c - 2 + L k) := by
      intro y hy
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hy
      obtain ⟨z, hz, hyz⟩ := Metric.mem_thickening_iff.1 hj
      rw [Real.dist_eq] at hyz
      have h1 := abs_lt.1 hyz
      have h2 : -c < z ∧ z < -c + 2 * c := hz
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have key := (hall ⟨((fun _ : Fin 1 => -c), (ν k : Measure SmoothLocal)),
      fun j k' hjk => absurd (Subsingleton.elim j k') hjk, hadm, hlaw k⟩ _ hD0).1
    have e1 : ((ν k : Measure SmoothLocal).map (targetTuple (fun _ : Fin 1 => 2 * c) (fun _ => -c)))
        ((fun f : ∀ j : Fin 1, SmoothField (fixedPatch ((fun _ : Fin 1 => 2 * c) j)) => f 0) ⁻¹' D) =
        ((ν k : Measure SmoothLocal).map g) D := by
      rw [Measure.map_apply hT hD0, Measure.map_apply hgm hD]
      rfl
    have e2 : (targetReference hp hb hsc (fun _ : Fin 1 => 2 * c))
        ((fun f : ∀ j : Fin 1, SmoothField (fixedPatch ((fun _ : Fin 1 => 2 * c) j)) => f 0) ⁻¹' D) = Γ D := by
      rw [← Measure.map_apply (measurable_pi_apply 0) hD, hB3]
    simp only [measureReal_def] at key ⊢
    rw [e1, e2] at key
    exact key
  obtain ⟨k₀, hk₀⟩ := hev.exists
  haveI : PolishSpace (SmoothField (fixedPatch (2 * c))) := SmoothField.polishSpace_smoothField _
  have hup := hev.mono fun k hk => hk.2
  have hset : ∀ D, MeasurableSet D → Tendsto (fun k => ((ν k : Measure SmoothLocal).map g).real D) atTop
      (𝓝 (((P : Measure SmoothLocal).map g).real D)) :=
    fun D hD => s6c_tendsto_setwise hlim hgc Γ hk₀.1 hup hD
  have hRm := SP05CanonP4b.measurable_translateSmoothField (-(-c)) hsub
  have hφ : Measurable (fun w => ψ (translateSmoothField (-(-c)) hsub w)) := hψ.comp hRm
  have hint := s6c_tendsto_integral_of_setwise (fun k => (ν k : Measure SmoothLocal).map g)
    ((P : Measure SmoothLocal).map g) (fun k => (Measure.isProbabilityMeasure_map_iff hgm.aemeasurable).2 inferInstance)
    ((Measure.isProbabilityMeasure_map_iff hgm.aemeasurable).2 inferInstance) hset hφ (C := Cψ) (fun w => hCψ _)
  have hpt : ∀ u : SmoothLocal, ψ (translateSmoothField (-(-c)) hsub (g u)) =
      ψ (SmoothField.restrict (le_top : U ≤ ⊤) u) := fun u =>
    congrArg ψ (P1SP06a.transport_target hsub u)
  have hmap : ∀ μ : Measure SmoothLocal, ∫ w, ψ (translateSmoothField (-(-c)) hsub w) ∂(μ.map g) =
      ∫ u, ψ (SmoothField.restrict (le_top : U ≤ ⊤) u) ∂μ := fun μ => by
    rw [integral_map hgm.aemeasurable hφ.aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun u => hpt u)
  simp only [hmap] at hint
  exact hint

theorem sp06_clause3
    {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    (β : ℕ → ℝ) (hβ : IsAdmissible p b β) {a₀ a₂ : ℝ} (ha₀ : 0 ≤ a₀) (ha₂ : 0 ≤ a₂)
    (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
    {additional : ℕ → ExteriorChoice} (F : ExteriorFamily additional)
    (A : AdmissibleExteriorFamily (sigmaStar p) F)
    (L : ℕ → ℝ) (hL : ∀ k, 0 < L k) (ν : ℕ → ProbabilityMeasure SmoothLocal)
    (P : ProbabilityMeasure SmoothLocal)
    (hconv : PeriodicExtensionsConverge β L hL ν P) :
    ∀ k : ℕ, ExteriorIdentity (P : Measure SmoothLocal) (F.choice k)
      (physicalCollarKernel hp hb hsc (F.choice k).region (A.cutoff k) (A.cell k)) := by
  intro j
  have hconv0 := hconv
  obtain ⟨hLtop, hlaw, hlim⟩ := hconv0
  unfold SonnetBR3.ExteriorIdentity
  intro f hf hfb g hg hgb
  obtain ⟨Cf, hCf⟩ := hfb
  obtain ⟨Cg, hCg⟩ := hgb
  have hC0 : 0 ≤ Cf := le_trans (norm_nonneg _) (hCf (zeroSmoothField _))
  have hCg0 : 0 ≤ Cg := le_trans (norm_nonneg _) (hCg (zeroSmoothField _))
  have hrI : Measurable (restrictInterior (F.choice j)) :=
    smooth_structure_maps_measurable.1 (le_top : (F.choice j).region.interiorPatch ≤ ⊤)
  have hrC : Measurable (restrictCollar (F.choice j)) :=
    smooth_structure_maps_measurable.1 (le_top : (F.choice j).region.collarPatch ≤ ⊤)
  have hKf : Measurable (fun w => ∫ v, f v ∂((physicalCollarKernel hp hb hsc (F.choice j).region (A.cutoff j) (A.cell j)) w)) :=
    (hf.stronglyMeasurable.integral_kernel (κ := (physicalCollarKernel hp hb hsc (F.choice j).region (A.cutoff j) (A.cell j)))).measurable
  have hKb : ∀ w, |∫ v, f v ∂((physicalCollarKernel hp hb hsc (F.choice j).region (A.cutoff j) (A.cell j)) w)| ≤ Cf := fun w => by
    simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (μ := (physicalCollarKernel hp hb hsc (F.choice j).region (A.cutoff j) (A.cell j)) w)
      (Eventually.of_forall fun v => hCf v)
  set F1 : SmoothLocal → ℝ := fun u => f (restrictInterior (F.choice j) u) with hF1
  set F2 : SmoothLocal → ℝ := fun u => ∫ v, f v ∂((physicalCollarKernel hp hb hsc (F.choice j).region (A.cutoff j) (A.cell j)) (restrictCollar (F.choice j) u)) with hF2
  have hF1m : Measurable F1 := hf.comp hrI
  have hF2m : Measurable F2 := hKf.comp hrC
  have hF1b : ∀ u, |F1 u| ≤ Cf := fun u => by simpa [Real.norm_eq_abs] using hCf _
  have hF2b : ∀ u, |F2 u| ≤ Cf := fun u => hKb _
  have hm := exteriorSigma_le_borel (F.choice j).region.interior
  have hgen : exteriorSigma (F.choice j).region.interior = MeasurableSpace.generateFrom (piiUnionInter (fun x : {x : ℝ // x ∉ (F.choice j).region.interior} => {s : Set SmoothLocal | MeasurableSet[MeasurableSpace.comap (fun u : SmoothLocal => u.toFun x.1) (borel ℂ)] s}) Set.univ) := by
    rw [generateFrom_piiUnionInter_measurableSet (fun x : {x : ℝ // x ∉ (F.choice j).region.interior} =>
      MeasurableSpace.comap (fun u : SmoothLocal => u.toFun x.1) (borel ℂ)) Set.univ]
    unfold exteriorSigma
    exact le_antisymm (iSup_le fun i => le_iSup₂_of_le i (Set.mem_univ i) le_rfl)
      (iSup₂_le fun i _ => le_iSup (fun i : {x : ℝ // x ∉ (F.choice j).region.interior} =>
        MeasurableSpace.comap (fun u : SmoothLocal => u.toFun i.1) (borel ℂ)) i)
  have hpi : IsPiSystem (piiUnionInter (fun x : {x : ℝ // x ∉ (F.choice j).region.interior} => {s : Set SmoothLocal | MeasurableSet[MeasurableSpace.comap (fun u : SmoothLocal => u.toFun x.1) (borel ℂ)] s}) Set.univ) :=
    isPiSystem_piiUnionInter _ (fun x : {x : ℝ // x ∉ (F.choice j).region.interior} => @MeasurableSpace.isPiSystem_measurableSet SmoothLocal
      (MeasurableSpace.comap (fun u : SmoothLocal => u.toFun x.1) (borel ℂ))) _
  have hF1i : Integrable F1 (P : Measure SmoothLocal) := (integrable_const Cf).mono' hF1m.aestronglyMeasurable
    (Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact hF1b u)
  have hF2i : Integrable F2 (P : Measure SmoothLocal) := (integrable_const Cf).mono' hF2m.aestronglyMeasurable
    (Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact hF2b u)
  -- step 1: the identity on exterior cylinder events
  have hstep1 : ∀ E ∈ piiUnionInter (fun x : {x : ℝ // x ∉ (F.choice j).region.interior} => {s : Set SmoothLocal | MeasurableSet[MeasurableSpace.comap (fun u : SmoothLocal => u.toFun x.1) (borel ℂ)] s}) Set.univ,
      ∫ u in E, F1 u ∂(P : Measure SmoothLocal) = ∫ u in E, F2 u ∂(P : Measure SmoothLocal) := by
    rintro E ⟨S, -, t, ht, rfl⟩
    have ht' : ∀ x ∈ S, ∃ B : Set ℂ, MeasurableSet B ∧ (fun u : SmoothLocal => u.toFun x.1) ⁻¹' B = t x :=
      fun x hx => ht x hx
    choose! B hB hBt using ht'
    have hEB : ∀ u : SmoothLocal, u ∈ (⋂ x ∈ S, t x) ↔ ∀ x ∈ S, u.toFun x.1 ∈ B x := fun u => by
      simp only [Set.mem_iInter]
      constructor
      · intro h x hx
        have h1 := h x hx
        rw [← hBt x hx] at h1
        exact h1
      · intro h x hx
        rw [← hBt x hx]
        exact h x hx
    have hEm : MeasurableSet (⋂ x ∈ S, t x) := Finset.measurableSet_biInter S fun x hx => by
      rw [← hBt x hx]
      exact measurable_patch_eval (⊤ : TopologicalSpace.Opens ℝ) x.1 (hB x hx)
    obtain ⟨R0, hR0⟩ := (isBounded_iff_forall_norm_le).1 (SP05M2.isBounded_padded (F.choice j).region)
    set R : ℝ := |R0| + ∑ x ∈ S, |x.1| + 1 with hR
    have hsum0 : 0 ≤ ∑ x ∈ S, |x.1| := Finset.sum_nonneg fun x _ => abs_nonneg _
    have hxR : ∀ x ∈ S, |x.1| < R := fun x hx => by
      have h1 := Finset.single_le_sum (f := fun x : {x : ℝ // x ∉ (F.choice j).region.interior} => |x.1|)
        (fun y _ => abs_nonneg _) hx
      have h2 := abs_nonneg R0
      simp only [hR]
      linarith
    have hpR : ∀ y ∈ ((F.choice j).region.paddedPatch : Set ℝ), |y| < R := fun y hy => by
      have h1 := hR0 y hy
      rw [Real.norm_eq_abs] at h1
      have h2 := le_abs_self R0
      simp only [hR]
      linarith
    set U : TopologicalSpace.Opens ℝ := ⟨Set.Ioo (-R) R, isOpen_Ioo⟩ with hUdef
    have hUb : Bornology.IsBounded (U : Set ℝ) := Metric.isBounded_Ioo _ _
    have hPU : (F.choice j).region.paddedPatch ≤ U := fun y hy => abs_lt.1 (hpR y hy)
    have hIU : (F.choice j).region.interiorPatch ≤ U := le_trans (F.choice j).region.interior_subset_padded hPU
    have hCU : (F.choice j).region.collarPatch ≤ U := le_trans (F.choice j).region.collars_subset_padded hPU
    have hrr : ∀ {V : TopologicalSpace.Opens ℝ} (hVU : V ≤ U) (u : SmoothLocal),
        SmoothField.restrict hVU (SmoothField.restrict (le_top : U ≤ ⊤) u) =
          SmoothField.restrict (le_top : V ≤ ⊤) u := by
      intro V hVU u
      ext y
      show (V : Set ℝ).indicator ((U : Set ℝ).indicator u.toFun) y = (V : Set ℝ).indicator u.toFun y
      by_cases hy : y ∈ (V : Set ℝ)
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, Set.indicator_of_mem (hVU hy)]
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]
    have hevx : ∀ x ∈ S, ∀ u : SmoothLocal,
        (SmoothField.restrict (le_top : U ≤ ⊤) u).toFun x.1 = u.toFun x.1 := fun x hx u => by
      show (U : Set ℝ).indicator u.toFun x.1 = u.toFun x.1
      exact Set.indicator_of_mem (show x.1 ∈ (U : Set ℝ) from abs_lt.1 (hxR x hx)) _
    set Et : Set (SmoothField U) := ⋂ x ∈ S, (fun v : SmoothField U => v.toFun x.1) ⁻¹' B x with hEt
    have hEtm : MeasurableSet Et :=
      Finset.measurableSet_biInter S fun x hx => measurable_patch_eval U x.1 (hB x hx)
    have hEtE : ∀ u : SmoothLocal, SmoothField.restrict (le_top : U ≤ ⊤) u ∈ Et ↔ u ∈ (⋂ x ∈ S, t x) := fun u => by
      rw [hEB]
      simp only [hEt, Set.mem_iInter, Set.mem_preimage]
      constructor
      · intro h x hx
        rw [← hevx x hx u]
        exact h x hx
      · intro h x hx
        rw [hevx x hx u]
        exact h x hx
    set ψ1 : SmoothField U → ℝ := Et.indicator (fun v => f (SmoothField.restrict hIU v)) with hψ1
    set ψ2 : SmoothField U → ℝ := Et.indicator (fun v => ∫ w, f w ∂((physicalCollarKernel hp hb hsc (F.choice j).region (A.cutoff j) (A.cell j)) (SmoothField.restrict hCU v))) with hψ2
    have hψ1m : Measurable ψ1 := (hf.comp (smooth_structure_maps_measurable.1 hIU)).indicator hEtm
    have hψ2m : Measurable ψ2 := (hKf.comp (smooth_structure_maps_measurable.1 hCU)).indicator hEtm
    have hψ1b : ∃ C : ℝ, ∀ v, |ψ1 v| ≤ C := ⟨Cf, fun v => by
      by_cases hv : v ∈ Et
      · rw [hψ1, Set.indicator_of_mem hv]
        simpa [Real.norm_eq_abs] using hCf _
      · rw [hψ1, Set.indicator_of_notMem hv, abs_zero]
        exact hC0⟩
    have hψ2b : ∃ C : ℝ, ∀ v, |ψ2 v| ≤ C := ⟨Cf, fun v => by
      by_cases hv : v ∈ Et
      · rw [hψ2, Set.indicator_of_mem hv]
        exact hKb _
      · rw [hψ2, Set.indicator_of_notMem hv, abs_zero]
        exact hC0⟩
    have hp1 : ∀ u, ψ1 (SmoothField.restrict (le_top : U ≤ ⊤) u) = (⋂ x ∈ S, t x).indicator F1 u := fun u => by
      by_cases hu : u ∈ (⋂ x ∈ S, t x)
      · rw [Set.indicator_of_mem hu, hψ1, Set.indicator_of_mem ((hEtE u).2 hu)]
        exact congrArg f (hrr hIU u)
      · rw [Set.indicator_of_notMem hu, hψ1, Set.indicator_of_notMem (fun h => hu ((hEtE u).1 h))]
    have hp2 : ∀ u, ψ2 (SmoothField.restrict (le_top : U ≤ ⊤) u) = (⋂ x ∈ S, t x).indicator F2 u := fun u => by
      by_cases hu : u ∈ (⋂ x ∈ S, t x)
      · rw [Set.indicator_of_mem hu, hψ2, Set.indicator_of_mem ((hEtE u).2 hu)]
        exact congrArg (fun w => ∫ v, f v ∂((physicalCollarKernel hp hb hsc (F.choice j).region (A.cutoff j) (A.cell j)) w)) (hrr hCU u)
      · rw [Set.indicator_of_notMem hu, hψ2, Set.indicator_of_notMem (fun h => hu ((hEtE u).1 h))]
    have hl1 := sp06_patch_setwise hp hb β hβ ha₀ ha₂ hsc F A L hL ν P hconv U hUb ψ1 hψ1m hψ1b
    have hl2 := sp06_patch_setwise hp hb β hβ ha₀ ha₂ hsc F A L hL ν P hconv U hUb ψ2 hψ2m hψ2b
    simp only [hp1, hp2] at hl1 hl2
    obtain ⟨L₀, hL₀⟩ := (SP05Grand.sp01_holds hp hb β hβ ha₀ ha₂ hsc F A).2.1 j
    have heq : ∀ᶠ k in atTop, ∫ u, (⋂ x ∈ S, t x).indicator F1 u ∂(ν k : Measure SmoothLocal) =
        ∫ u, (⋂ x ∈ S, t x).indicator F2 u ∂(ν k : Measure SmoothLocal) := by
      filter_upwards [hLtop.eventually_ge_atTop (max L₀ (2 * R))] with k hk
      have hk0 : L₀ ≤ L k := le_trans (le_max_left _ _) hk
      have hk1 : 2 * R ≤ L k := le_trans (le_max_right _ _) hk
      obtain ⟨μ, hμp, hμc, hνeq⟩ := hlaw k
      have hpad : ((F.choice j).region.paddedPatch : Set ℝ) ⊆ Set.Ioo (-R) (-R + L k) := fun y hy => by
        have h1 := abs_lt.1 (hpR y hy)
        constructor <;> linarith [h1.1, h1.2]
      have hcm : ∀ x ∈ S, MeasurableSet[SP01R4.circleExteriorSigma (F.choice j) (L k) (-R)]
          {u : SmoothPeriodic (L k) | u.val.toFun x.1 ∈ B x} := by
        intro x hx
        have hxI : x.1 ∈ Set.Ico (-R) (-R + L k) ∧ x.1 ∉ (F.choice j).region.interior := by
          have h1 := abs_lt.1 (hxR x hx)
          exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, x.2⟩
        unfold SP01R4.circleExteriorSigma
        exact (le_iSup (fun y : {y : ℝ // y ∈ Set.Ico (-R) (-R + L k) ∧ y ∉ (F.choice j).region.interior} =>
          MeasurableSpace.comap (fun u : SmoothPeriodic (L k) => u.val.toFun y.1) (borel ℂ)) ⟨x.1, hxI⟩) _
          ⟨B x, hB x hx, rfl⟩
      have hEc : MeasurableSet[SP01R4.circleExteriorSigma (F.choice j) (L k) (-R)]
          {u : SmoothPeriodic (L k) | u.val ∈ (⋂ x ∈ S, t x)} := by
        have hset : {u : SmoothPeriodic (L k) | u.val ∈ (⋂ x ∈ S, t x)} =
            ⋂ x ∈ S, {u : SmoothPeriodic (L k) | u.val.toFun x.1 ∈ B x} := by
          ext u
          simp only [Set.mem_setOf_eq, Set.mem_iInter]
          rw [← Set.mem_iInter₂ (s := fun x (_ : x ∈ S) => t x)]
          exact hEB u.val
        rw [hset]
        exact Finset.measurableSet_biInter S hcm
      have hgcm : Measurable[SP01R4.circleExteriorSigma (F.choice j) (L k) (-R)]
          (fun u : SmoothPeriodic (L k) =>
            ({u : SmoothPeriodic (L k) | u.val ∈ (⋂ x ∈ S, t x)}).indicator (fun _ => (1 : ℝ)) u) :=
        measurable_const.indicator hEc
      have hid := hL₀ (L k) (hL k) hk0 (-R) hpad μ hμp hμc f hf ⟨Cf, hCf⟩ _ hgcm ⟨1, fun u => by
        by_cases h : u ∈ {u : SmoothPeriodic (L k) | u.val ∈ (⋂ x ∈ S, t x)}
        · rw [Set.indicator_of_mem h]; simp
        · rw [Set.indicator_of_notMem h]; simp⟩
      have hval : Measurable (fun u : SmoothPeriodic (L k) => u.val) := measurable_subtype_coe
      have hc1 : ∀ u : SmoothPeriodic (L k), (⋂ x ∈ S, t x).indicator F1 u.val =
          ({u : SmoothPeriodic (L k) | u.val ∈ (⋂ x ∈ S, t x)}).indicator (fun _ => (1 : ℝ)) u *
            f (restrictInterior (F.choice j) u.val) := fun u => by
        by_cases hu : u.val ∈ (⋂ x ∈ S, t x)
        · rw [Set.indicator_of_mem hu,
            Set.indicator_of_mem (show u ∈ {u : SmoothPeriodic (L k) | u.val ∈ (⋂ x ∈ S, t x)} from hu), one_mul]
        · rw [Set.indicator_of_notMem hu,
            Set.indicator_of_notMem (show u ∉ {u : SmoothPeriodic (L k) | u.val ∈ (⋂ x ∈ S, t x)} from hu), zero_mul]
      have hc2 : ∀ u : SmoothPeriodic (L k), (⋂ x ∈ S, t x).indicator F2 u.val =
          ({u : SmoothPeriodic (L k) | u.val ∈ (⋂ x ∈ S, t x)}).indicator (fun _ => (1 : ℝ)) u *
            (∫ v, f v ∂((physicalCollarKernel hp hb hsc (F.choice j).region (A.cutoff j) (A.cell j)) (restrictCollar (F.choice j) u.val))) := fun u => by
        by_cases hu : u.val ∈ (⋂ x ∈ S, t x)
        · rw [Set.indicator_of_mem hu,
            Set.indicator_of_mem (show u ∈ {u : SmoothPeriodic (L k) | u.val ∈ (⋂ x ∈ S, t x)} from hu), one_mul]
        · rw [Set.indicator_of_notMem hu,
            Set.indicator_of_notMem (show u ∉ {u : SmoothPeriodic (L k) | u.val ∈ (⋂ x ∈ S, t x)} from hu), zero_mul]
      rw [hνeq, integral_map hval.aemeasurable (hF1m.indicator hEm).aestronglyMeasurable,
        integral_map hval.aemeasurable (hF2m.indicator hEm).aestronglyMeasurable]
      exact (integral_congr_ae (Eventually.of_forall hc1)).trans
        (hid.trans (integral_congr_ae (Eventually.of_forall hc2)).symm)
    have hlimeq := tendsto_nhds_unique (hl1.congr' heq) hl2
    rw [← integral_indicator hEm, ← integral_indicator hEm]
    exact hlimeq
  -- step 2: π-λ extension to every bounded exterior-measurable `g`
  have hG1 : ∀ u, 0 ≤ F1 u + Cf := fun u => by linarith [(abs_le.1 (hF1b u)).1]
  have hG2 : ∀ u, 0 ≤ F2 u + Cf := fun u => by linarith [(abs_le.1 (hF2b u)).1]
  have hint1 : Integrable (fun u => F1 u + Cf) (P : Measure SmoothLocal) := hF1i.add (integrable_const Cf)
  have hint2 : Integrable (fun u => F2 u + Cf) (P : Measure SmoothLocal) := hF2i.add (integrable_const Cf)
  set μ1 := (P : Measure SmoothLocal).withDensity (fun u => ENNReal.ofReal (F1 u + Cf)) with hμ1
  set μ2 := (P : Measure SmoothLocal).withDensity (fun u => ENNReal.ofReal (F2 u + Cf)) with hμ2
  haveI : IsFiniteMeasure μ1 := isFiniteMeasure_withDensity_ofReal hint1.2
  haveI : IsFiniteMeasure μ2 := isFiniteMeasure_withDensity_ofReal hint2.2
  have hμE : ∀ E ∈ piiUnionInter (fun x : {x : ℝ // x ∉ (F.choice j).region.interior} => {s : Set SmoothLocal | MeasurableSet[MeasurableSpace.comap (fun u : SmoothLocal => u.toFun x.1) (borel ℂ)] s}) Set.univ, μ1 E = μ2 E := by
    intro E hE
    have hEx : MeasurableSet[exteriorSigma (F.choice j).region.interior] E := by
      rw [hgen]; exact MeasurableSpace.measurableSet_generateFrom hE
    have hEm : MeasurableSet E := hm _ hEx
    rw [hμ1, hμ2, withDensity_apply _ hEm, withDensity_apply _ hEm,
      ← ofReal_integral_eq_lintegral_ofReal hint1.integrableOn (Eventually.of_forall fun u => hG1 u),
      ← ofReal_integral_eq_lintegral_ofReal hint2.integrableOn (Eventually.of_forall fun u => hG2 u),
      integral_add hF1i.integrableOn (integrable_const Cf), integral_add hF2i.integrableOn (integrable_const Cf),
      hstep1 E hE]
  have huniv : Set.univ ∈ piiUnionInter (fun x : {x : ℝ // x ∉ (F.choice j).region.interior} => {s : Set SmoothLocal | MeasurableSet[MeasurableSpace.comap (fun u : SmoothLocal => u.toFun x.1) (borel ℂ)] s}) Set.univ :=
    ⟨∅, by simp, fun _ => Set.univ, by simp, by simp⟩
  haveI : IsFiniteMeasure (μ1.trim hm) := by infer_instance
  have htrim : μ1.trim hm = μ2.trim hm := by
    refine ext_of_generate_finite (piiUnionInter (fun x : {x : ℝ // x ∉ (F.choice j).region.interior} => {s : Set SmoothLocal | MeasurableSet[MeasurableSpace.comap (fun u : SmoothLocal => u.toFun x.1) (borel ℂ)] s}) Set.univ) hgen hpi (fun E hE => ?_) ?_
    · have hEx : MeasurableSet[exteriorSigma (F.choice j).region.interior] E := by
        rw [hgen]; exact MeasurableSpace.measurableSet_generateFrom hE
      rw [trim_measurableSet_eq hm hEx, trim_measurableSet_eq hm hEx]
      exact hμE E hE
    · rw [trim_measurableSet_eq hm MeasurableSet.univ, trim_measurableSet_eq hm MeasurableSet.univ]
      exact hμE _ huniv
  have hgB : Measurable g := hg.mono hm le_rfl
  have hgI : Integrable g (P : Measure SmoothLocal) :=
    (integrable_const Cg).mono' hgB.aestronglyMeasurable (Eventually.of_forall fun u => hCg u)
  have hwd : ∀ (G : SmoothLocal → ℝ), Measurable G → (∀ u, 0 ≤ G u) →
      ∫ u, g u * G u ∂(P : Measure SmoothLocal) =
        ∫ u, g u ∂((P : Measure SmoothLocal).withDensity (fun u => ENNReal.ofReal (G u))) := by
    intro G hGm hG0
    rw [integral_withDensity_eq_integral_toReal_smul (f := fun u => ENNReal.ofReal (G u))
      (ENNReal.measurable_ofReal.comp hGm) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (hG0 u)]
    ring
  have hmain : ∫ u, g u * (F1 u + Cf) ∂(P : Measure SmoothLocal) =
      ∫ u, g u * (F2 u + Cf) ∂(P : Measure SmoothLocal) := by
    rw [hwd _ (hF1m.add_const Cf) hG1, hwd _ (hF2m.add_const Cf) hG2, ← hμ1, ← hμ2,
      integral_trim hm hg.stronglyMeasurable, integral_trim hm hg.stronglyMeasurable, htrim]
  have hb1 : Integrable (fun u => g u * F1 u) (P : Measure SmoothLocal) :=
    (integrable_const (Cg * Cf)).mono' (hgB.mul hF1m).aestronglyMeasurable (Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (by simpa [Real.norm_eq_abs] using hCg u) (hF1b u) (abs_nonneg _) hCg0)
  have hb2 : Integrable (fun u => g u * F2 u) (P : Measure SmoothLocal) :=
    (integrable_const (Cg * Cf)).mono' (hgB.mul hF2m).aestronglyMeasurable (Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (by simpa [Real.norm_eq_abs] using hCg u) (hF2b u) (abs_nonneg _) hCg0)
  have hsplit : ∀ G : SmoothLocal → ℝ, Integrable (fun u => g u * G u) (P : Measure SmoothLocal) →
      ∫ u, g u * (G u + Cf) ∂(P : Measure SmoothLocal) =
        ∫ u, g u * G u ∂(P : Measure SmoothLocal) + ∫ u, g u * Cf ∂(P : Measure SmoothLocal) := by
    intro G hG
    rw [← integral_add hG (hgI.mul_const Cf)]
    exact integral_congr_ae (Eventually.of_forall fun u => by ring)
  rw [hsplit F1 hb1, hsplit F2 hb2] at hmain
  linarith

end NlsGge.Specification.P1SP06c
end


end P1Part

/-! Part B: P4 clause-4 file body (p4-sp06d/Clause4Proof.lean e0498ce6), verbatim. -/
end
-- ##### ST02HOLDS END SEG2A #####
-- ##### ST02HOLDS BEGIN SEG2B #####
section

--
-- (1b6b0051…) with ONE added import line (SP05GrandAssembly, for the frozen SonnetBR3 definitions); asserted by
-- build_clause4.py.  ROUTE: periodic cell bound = ST-01's `static_expected_cell_bound` (MO-01 at every j incl. j=0,
-- FP-08 translation invariance via `canonical_nls_invariant`, Tonelli); passage to the weak limit P by finite-J,
-- continuous real truncations (portmanteau for continuous nonnegative functions) and monotone convergence.
-- The source passes MO-03-type bounds to the limit; this is the same lower-semicontinuity argument, written with
-- truncations.  Separate route review requested. =====
section P4SP06dPart
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace NlsGge.Specification.P4SP06d
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.PositiveEnergy NlsGge.Signed

/-- real weight `b^{2j}/((j!)^p (j+1)^a)`; `weight p a b j = ofReal (realWeight p a b j)` by definition. -/
def realWeight (p a b : ℝ) (j : ℕ) : ℝ := b ^ (2 * j) / ((j.factorial : ℝ) ^ p * ((j : ℝ) + 1) ^ a)

lemma realWeight_nonneg {b : ℝ} (hb : 0 < b) (p a : ℝ) (j : ℕ) : 0 ≤ realWeight p a b j := by
  unfold realWeight
  exact div_nonneg (pow_nonneg hb.le _) (mul_nonneg (Real.rpow_nonneg (by positivity) _)
    (Real.rpow_nonneg (by positivity) _))

/-- finite truncation of the energy density (real, continuous, nonnegative). -/
def truncDensity (p a b : ℝ) (J : ℕ) (u : SmoothLocal) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range J, realWeight p a b j * NlsGge.Hierarchy.Positive.density j u.toFun x

lemma continuous_truncDensity (p a b : ℝ) (J : ℕ) :
    Continuous (fun z : SmoothLocal × ℝ => truncDensity p a b J z.1 z.2) := by
  unfold truncDensity
  exact continuous_finset_sum _ fun j _ =>
    continuous_const.mul (NlsGge.Thermodynamic.LocalizedTightness.continuous_density_eval j)

lemma truncDensity_nonneg {b : ℝ} (hb : 0 < b) (p a : ℝ) (J : ℕ) (u : SmoothLocal) (x : ℝ) :
    0 ≤ truncDensity p a b J u x :=
  Finset.sum_nonneg fun j _ => mul_nonneg (realWeight_nonneg hb p a j)
    (NlsGge.Hierarchy.Positive.density_nonneg j u.toFun x)

/-- the truncated cell energy (real). -/
def truncCell (p a b : ℝ) (J : ℕ) (n : ℤ) (u : SmoothLocal) : ℝ :=
  ∫ x in (n : ℝ)..((n : ℝ) + 1), truncDensity p a b J u x

lemma continuous_truncCell (p a b : ℝ) (J : ℕ) (n : ℤ) : Continuous (truncCell p a b J n) := by
  unfold truncCell
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun u x => truncDensity p a b J u x) (continuous_truncDensity p a b J) _ _

/-- the truncated cell energy, as an extended real, is the finite sum of the cell integrals of the energy terms. -/
lemma ofReal_truncCell {b : ℝ} (hb : 0 < b) (p a : ℝ) (J : ℕ) (n : ℤ) (u : SmoothLocal) :
    ENNReal.ofReal (truncCell p a b J n u) =
      ∑ j ∈ Finset.range J, ∫⁻ x in Set.Icc (n : ℝ) ((n : ℝ) + 1),
        weight p a b j * ENNReal.ofReal (NlsGge.Hierarchy.Positive.density j u.toFun x) := by
  have h1 : Continuous (fun x : ℝ => ((u, x) : SmoothLocal × ℝ)) := Continuous.prodMk_right u
  have h2 := (continuous_truncDensity p a b J).comp h1
  have hcx : Continuous (fun x : ℝ => truncDensity p a b J u x) := h2
  have hle : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
  unfold truncCell
  rw [intervalIntegral.integral_of_le hle, ← integral_Icc_eq_integral_Ioc,
    ofReal_integral_eq_lintegral_ofReal (hcx.integrableOn_Icc)
      (Filter.Eventually.of_forall fun x => truncDensity_nonneg hb p a J u x)]
  have hpt : ∀ x : ℝ, ENNReal.ofReal (truncDensity p a b J u x) =
      ∑ j ∈ Finset.range J,
        weight p a b j * ENNReal.ofReal (NlsGge.Hierarchy.Positive.density j u.toFun x) := by
    intro x
    unfold truncDensity
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (realWeight_nonneg hb p a j)
      (NlsGge.Hierarchy.Positive.density_nonneg j u.toFun x)]
    refine Finset.sum_congr rfl fun j _ => ?_
    show ENNReal.ofReal (realWeight p a b j * NlsGge.Hierarchy.Positive.density j u.toFun x) =
      ENNReal.ofReal (realWeight p a b j) * ENNReal.ofReal (NlsGge.Hierarchy.Positive.density j u.toFun x)
    exact ENNReal.ofReal_mul (realWeight_nonneg hb p a j)
  simp_rw [hpt]
  rw [lintegral_finset_sum]
  intro j _
  exact measurable_const.mul ((NlsGge.Thermodynamic.LocalizedTightness.continuous_density_eval j).comp
    (continuous_const.prodMk continuous_id)).measurable.ennreal_ofReal

/-- the cell energy is the supremum of its finite truncations. -/
lemma cellEnergy_eq_iSup {b : ℝ} (hb : 0 < b) (p a : ℝ) (n : ℤ) (u : SmoothLocal) :
    (∫⁻ x in Set.Icc (n : ℝ) ((n : ℝ) + 1), energy p a b u x) =
      ⨆ J : ℕ, ENNReal.ofReal (truncCell p a b J n u) := by
  unfold energy
  rw [lintegral_tsum]
  · rw [ENNReal.tsum_eq_iSup_nat]
    simp_rw [ofReal_truncCell hb p a _ n u]
  · intro j
    exact (measurable_const.mul ((NlsGge.Thermodynamic.LocalizedTightness.continuous_density_eval j).comp
      (continuous_const.prodMk continuous_id)).measurable.ennreal_ofReal).aemeasurable

lemma monotone_truncCell {b : ℝ} (hb : 0 < b) (p a : ℝ) (n : ℤ) :
    Monotone (fun J : ℕ => fun u : SmoothLocal => ENNReal.ofReal (truncCell p a b J n u)) := by
  intro J J' hJ u
  simp only [ofReal_truncCell hb p a _ n u]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hJ)

/-- Passage of a cell-energy bound to a weak limit (portmanteau on continuous truncations + monotone convergence). -/
theorem cellEnergy_le_of_tendsto {b : ℝ} (hb : 0 < b) (p a : ℝ) (n : ℤ) (M : ℝ≥0∞)
    (ν : ℕ → ProbabilityMeasure SmoothLocal) (P : ProbabilityMeasure SmoothLocal)
    (hlim : Tendsto ν atTop (𝓝 P))
    (hbd : ∀ᶠ k in atTop, (∫⁻ u, (∫⁻ x in Set.Icc (n : ℝ) ((n : ℝ) + 1), energy p a b u x)
      ∂(ν k : Measure SmoothLocal)) ≤ M) :
    (∫⁻ u, (∫⁻ x in Set.Icc (n : ℝ) ((n : ℝ) + 1), energy p a b u x)
      ∂(P : Measure SmoothLocal)) ≤ M := by
  simp_rw [cellEnergy_eq_iSup hb p a n]
  rw [lintegral_iSup (fun J => (continuous_truncCell p a b J n).measurable.ennreal_ofReal)
    (monotone_truncCell hb p a n)]
  refine iSup_le fun J => ?_
  have hopen : ∀ G : Set SmoothLocal, IsOpen G →
      (P : Measure SmoothLocal) G ≤ atTop.liminf (fun k => (ν k : Measure SmoothLocal) G) :=
    fun G hG => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hG
  refine (lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (continuous_truncCell p a b J n) (fun u => by
      unfold truncCell
      exact intervalIntegral.integral_nonneg (by linarith) fun x _ => truncDensity_nonneg hb p a J u x)
    hopen).trans ?_
  refine liminf_le_of_frequently_le' (Filter.Eventually.frequently ?_)
  filter_upwards [hbd] with k hk
  refine le_trans (lintegral_mono fun u => ?_) hk
  rw [cellEnergy_eq_iSup hb p a n u]
  exact le_iSup (fun J : ℕ => ENNReal.ofReal (truncCell p a b J n u)) J

end NlsGge.Specification.P4SP06d

namespace NlsGge.Specification.P4SP06d
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.PositiveEnergy NlsGge.Signed
open NlsGge.Specification NlsGge.Specification.SonnetBR3

-- (statement text: Clause4Statement.lean, asserted identical by build_clause4.py)
theorem sp06_clause4
    {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    (β : ℕ → ℝ) (hβ : IsAdmissible p b β) {a₀ a₂ : ℝ} (ha₀ : 0 ≤ a₀) (ha₂ : 0 ≤ a₂)
    (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
    {additional : ℕ → ExteriorChoice} (F : ExteriorFamily additional)
    (A : AdmissibleExteriorFamily (sigmaStar p) F)
    (L : ℕ → ℝ) (hL : ∀ k, 0 < L k) (ν : ℕ → ProbabilityMeasure SmoothLocal)
    (P : ProbabilityMeasure SmoothLocal)
    (hconv : PeriodicExtensionsConverge β L hL ν P) :
    ∀ a : ℝ, p / 2 < a → a < p - 1 → ∃ M : ℝ≥0∞, M < ⊤ ∧
      ∀ n : ℤ, ∫⁻ u, (∫⁻ x in Set.Icc (n : ℝ) ((n : ℝ) + 1),
        ∑' j : ℕ, weight p a b j * ENNReal.ofReal
          (NlsGge.Hierarchy.Positive.density j u.toFun x)) ∂(P : Measure SmoothLocal) ≤ M := by
  intro a ha _
  obtain ⟨M, hM⟩ := NlsGge.Thermodynamic.ST01Static.static_expected_cell_bound
    NlsGge.Signed.Periodic.canonical_nls_invariant NlsGge.Signed.Periodic.FP06ChainD1.mo01_holds
    p a b hp hb ha β hβ
  refine ⟨(M : ℝ≥0∞), ENNReal.coe_lt_top, fun n => ?_⟩
  obtain ⟨hLtop, hper, hlim⟩ := hconv
  have hev : ∀ᶠ k in atTop, 1 ≤ L k := hLtop.eventually_ge_atTop 1
  refine cellEnergy_le_of_tendsto hb p a n (M : ℝ≥0∞) ν P hlim ?_
  filter_upwards [hev] with k hk
  obtain ⟨μ, hμprob, hμ, hνk⟩ := hper k
  let μP : ProbabilityMeasure (NlsGge.Signed.Periodic.SmoothPeriodic (L k)) := ⟨μ, hμprob⟩
  have hb' := hM (L k) hk μP hμ n
  rw [hνk, lintegral_map (NlsGge.Thermodynamic.LocalizedTightness.measurable_integrated_energy p a b _)
    measurable_subtype_coe]
  exact hb'

end NlsGge.Specification.P4SP06d
end
end P4SP06dPart


--
-- p4-sp06d/Clause4Proof.lean (e0498ce6…), unchanged (asserted by build_clause2e.py).  ROUTE: J = 0, a = 3p/4 - 1/2,
-- admissibility |β_j| ≤ B ω_j gives |β_j|/(j+1)^a ≤ B · weight p a b j termwise, then clause 4 (sp06_clause4). The
-- source's remark (04_specification_uniqueness.tex:584-586, MO-07 replacement by the completed sum) is this comparison
-- in the opposite direction; separate review requested. =====
section P4SP06ePart
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace NlsGge.Specification.P4SP06e
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.PositiveEnergy NlsGge.Signed

/-- termwise comparison of the absolute-coefficient weight with `B · weight`. -/
lemma abs_weight_le {p b B : ℝ} (hb : 0 < b) (hB : 0 < B) (β : ℕ → ℝ)
    (hβB : ∀ j : ℕ, |β j| ≤ B * factorialWeight p b j) (a : ℝ) (j : ℕ) :
    ENNReal.ofReal (|β j| / ((j : ℝ) + 1) ^ a) ≤ ENNReal.ofReal B * weight p a b j := by
  have hpos : 0 < ((j : ℝ) + 1) ^ a := Real.rpow_pos_of_pos (by positivity) a
  unfold weight
  rw [← ENNReal.ofReal_mul hB.le]
  apply ENNReal.ofReal_le_ofReal
  have h1 : |β j| / ((j : ℝ) + 1) ^ a ≤ B * factorialWeight p b j / ((j : ℝ) + 1) ^ a :=
    div_le_div_of_nonneg_right (hβB j) hpos.le
  refine h1.trans (le_of_eq ?_)
  unfold factorialWeight
  rw [mul_div_assoc, div_div]

/-- pointwise: the J = 0 absolute energy is at most `B` times the energy. -/
lemma absoluteEnergy_le {p b B : ℝ} (hb : 0 < b) (hB : 0 < B) (β : ℕ → ℝ)
    (hβB : ∀ j : ℕ, |β j| ≤ B * factorialWeight p b j) (a : ℝ) (u : SmoothLocal) (x : ℝ) :
    absoluteEnergy β a 0 u x ≤ ENNReal.ofReal B * energy p a b u x := by
  unfold absoluteEnergy energy
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun j => ?_
  try simp only [add_zero, Nat.cast_add, Nat.cast_zero]
  rw [← mul_assoc]
  exact mul_le_mul_left (abs_weight_le hb hB β hβB a j) _

end NlsGge.Specification.P4SP06e

namespace NlsGge.Specification.P4SP06e
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.PositiveEnergy NlsGge.Signed
open NlsGge.Specification NlsGge.Specification.SonnetBR3

-- (statement text: Clause2EnergyStatement.lean, asserted identical by build_clause2e.py)
theorem sp06_clause2_energy
    {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    (β : ℕ → ℝ) (hβ : IsAdmissible p b β) {a₀ a₂ : ℝ} (ha₀ : 0 ≤ a₀) (ha₂ : 0 ≤ a₂)
    (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
    {additional : ℕ → ExteriorChoice} (F : ExteriorFamily additional)
    (A : AdmissibleExteriorFamily (sigmaStar p) F)
    (L : ℕ → ℝ) (hL : ∀ k, 0 < L k) (ν : ℕ → ProbabilityMeasure SmoothLocal)
    (P : ProbabilityMeasure SmoothLocal)
    (hconv : PeriodicExtensionsConverge β L hL ν P) :
    HasUniformExpectedCellEnergy p β (P : Measure SmoothLocal) := by
  have hβ' := hβ
  obtain ⟨B, κ, R, hB, -, -, hβB, -⟩ := hβ'
  have ha1 : p / 2 < 3 * p / 4 - 1 / 2 := by linarith
  have ha2 : 3 * p / 4 - 1 / 2 < p - 1 := by linarith
  obtain ⟨M, hMtop, hM⟩ := NlsGge.Specification.P4SP06d.sp06_clause4 hp hb β hβ ha₀ ha₂ hsc F A L hL ν P hconv
    (3 * p / 4 - 1 / 2) ha1 ha2
  refine ⟨0, 3 * p / 4 - 1 / 2, (ENNReal.ofReal B * M).toNNReal, ha1, ha2, fun n => ?_⟩
  rw [ENNReal.coe_toNNReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hMtop.ne)]
  calc (∫⁻ u, specificationCellEnergy β (3 * p / 4 - 1 / 2) 0 n u ∂(P : Measure SmoothLocal))
      ≤ ∫⁻ u, ENNReal.ofReal B * (∫⁻ x in Set.Icc (n : ℝ) ((n : ℝ) + 1),
          energy p (3 * p / 4 - 1 / 2) b u x) ∂(P : Measure SmoothLocal) := by
        refine lintegral_mono fun u => ?_
        unfold specificationCellEnergy
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_mono fun x => absoluteEnergy_le hb hB β hβB _ u x
    _ = ENNReal.ofReal B * ∫⁻ u, (∫⁻ x in Set.Icc (n : ℝ) ((n : ℝ) + 1),
          energy p (3 * p / 4 - 1 / 2) b u x) ∂(P : Measure SmoothLocal) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal B * M := mul_le_mul_right (hM n) _
end NlsGge.Specification.P4SP06e
end
end P4SP06ePart


/-! Part C: the frame. -/
section P1Frame
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal NNReal
namespace NlsGge.Specification.SP06R4Frame

open MeasureTheory
open scoped ENNReal NNReal
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.PositiveEnergy NlsGge.Signed
open NlsGge.Specification.SonnetBR3

def SP06Statement : Prop :=
  ∀
    {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    (β : ℕ → ℝ) (hβ : IsAdmissible p b β) {a₀ a₂ : ℝ} (ha₀ : 0 ≤ a₀) (ha₂ : 0 ≤ a₂)
    (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
    {additional : ℕ → ExteriorChoice} (F : ExteriorFamily additional)
    (A : AdmissibleExteriorFamily (sigmaStar p) F)
    (L : ℕ → ℝ) (hL : ∀ k, 0 < L k) (ν : ℕ → ProbabilityMeasure SmoothLocal)
    (P : ProbabilityMeasure SmoothLocal)
    (hconv : PeriodicExtensionsConverge β L hL ν P),
    (∀ U : TopologicalSpace.Opens ℝ, Bornology.IsBounded (U : Set ℝ) →
      patchRestriction (P : Measure SmoothLocal) U ≪
          LocalGaussianReference p b hp hb (physicalCorrection β a₀ a₂) hsc U
            (canonicalPatchPeriod U) (canonicalPatchPeriod_pos U) ∧
        LocalGaussianReference p b hp hb (physicalCorrection β a₀ a₂) hsc U
            (canonicalPatchPeriod U) (canonicalPatchPeriod_pos U) ≪
          patchRestriction (P : Measure SmoothLocal) U) ∧
    InSpecificationEnergyClass hp hb hsc F A (P : Measure SmoothLocal) ∧
    (∀ k : ℕ, ExteriorIdentity (P : Measure SmoothLocal) (F.choice k)
      (physicalCollarKernel hp hb hsc (F.choice k).region (A.cutoff k) (A.cell k))) ∧
    (∀ a : ℝ, p / 2 < a → a < p - 1 → ∃ M : ℝ≥0∞, M < ⊤ ∧
      ∀ n : ℤ, ∫⁻ u, (∫⁻ x in Set.Icc (n : ℝ) ((n : ℝ) + 1),
        ∑' j : ℕ, weight p a b j * ENNReal.ofReal
          (NlsGge.Hierarchy.Positive.density j u.toFun x)) ∂(P : Measure SmoothLocal) ≤ M)
end NlsGge.Specification.SP06R4Frame

namespace NlsGge.Specification.P1SP06f
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.PositiveEnergy NlsGge.Signed
open NlsGge.Specification NlsGge.Specification.SonnetBR3

/-- The energy component of SP-06 conjunct 2 (exact type of P4's `P4SP06e.sp06_clause2_energy`, binders as a `∀`):
`HasUniformExpectedCellEnergy p β P` under SP-06's hypothesis.  NOT proved here; the only hypothesis of the frame. -/
def EnergyComponent : Prop :=
  ∀
    {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    (β : ℕ → ℝ) (hβ : IsAdmissible p b β) {a₀ a₂ : ℝ} (ha₀ : 0 ≤ a₀) (ha₂ : 0 ≤ a₂)
    (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
    {additional : ℕ → ExteriorChoice} (F : ExteriorFamily additional)
    (A : AdmissibleExteriorFamily (sigmaStar p) F)
    (L : ℕ → ℝ) (hL : ∀ k, 0 < L k) (ν : ℕ → ProbabilityMeasure SmoothLocal)
    (P : ProbabilityMeasure SmoothLocal)
    (hconv : PeriodicExtensionsConverge β L hL ν P),
    HasUniformExpectedCellEnergy p β (P : Measure SmoothLocal)

/-- SP-06 conjunct 2 from clause 1, clause 3 and the energy component. -/
theorem sp06_clause2_of_energy
    {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    (β : ℕ → ℝ) (hβ : IsAdmissible p b β) {a₀ a₂ : ℝ} (ha₀ : 0 ≤ a₀) (ha₂ : 0 ≤ a₂)
    (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
    {additional : ℕ → ExteriorChoice} (F : ExteriorFamily additional)
    (A : AdmissibleExteriorFamily (sigmaStar p) F)
    (L : ℕ → ℝ) (hL : ∀ k, 0 < L k) (ν : ℕ → ProbabilityMeasure SmoothLocal)
    (P : ProbabilityMeasure SmoothLocal)
    (hconv : PeriodicExtensionsConverge β L hL ν P)
    (hEP : HasUniformExpectedCellEnergy p β (P : Measure SmoothLocal)) :
    InSpecificationEnergyClass hp hb hsc F A (P : Measure SmoothLocal) := by
  unfold SonnetBR3.InSpecificationEnergyClass
  refine ⟨inferInstance, ?_, ?_, hEP⟩
  · intro U hU
    exact (P1SP06b.sp06_clause1 hp hb β hβ ha₀ ha₂ hsc F A L hL ν P hconv U hU).1
  · exact P1SP06c.sp06_clause3 hp hb β hβ ha₀ ha₂ hsc F A L hL ν P hconv

/-- **SP-06 assembly frame**: the energy component implies the full approved SP-06 statement. -/
theorem sp06_of_energy (hE : EnergyComponent) : SP06R4.SP06Statement := by
  unfold SP06R4.SP06Statement
  intro p b hp hb β hβ a₀ a₂ ha₀ ha₂ hsc additional F A L hL ν P hconv
  exact ⟨P1SP06b.sp06_clause1 hp hb β hβ ha₀ ha₂ hsc F A L hL ν P hconv,
    sp06_clause2_of_energy hp hb β hβ ha₀ ha₂ hsc F A L hL ν P hconv (hE hp hb β hβ ha₀ ha₂ hsc F A L hL ν P hconv),
    P1SP06c.sp06_clause3 hp hb β hβ ha₀ ha₂ hsc F A L hL ν P hconv,
    P4SP06d.sp06_clause4 hp hb β hβ ha₀ ha₂ hsc F A L hL ν P hconv⟩

/-- **SP-06, unconditional**: the frame applied to P4's energy component. -/
theorem sp06_holds : SP06R4.SP06Statement :=
  sp06_of_energy (by
    unfold EnergyComponent
    intro p b hp hb β hβ a₀ a₂ ha₀ ha₂ hsc additional F A L hL ν P hconv
    exact P4SP06e.sp06_clause2_energy hp hb β hβ ha₀ ha₂ hsc F A L hL ν P hconv)

end NlsGge.Specification.P1SP06f

/-! pin: the approved SP-06 statement (SP06_signs.lean feb9348e, namespace block 684-720) VERBATIM, `theorem sp06_r4` ->
`example (hE : EnergyComponent)`, `sorry` -> the frame. -/
set_option autoImplicit false
namespace NlsGge.Specification.SP06R4

open MeasureTheory
open scoped ENNReal NNReal
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.PositiveEnergy NlsGge.Signed
open NlsGge.Specification.SonnetBR3

/-- SP-06 (thm:SP-06), round 4, over the CONCRETE approved r3 class.  Conclusions: local equivalence with the common
`S`-Gaussian class (`S = physicalCorrection β a₀ a₂`), membership in `InSpecificationEnergyClass` (with the concrete
`physicalCollarKernel`), the whole-line exterior identities for every family entry, and the completed expected
-/
example (hE : NlsGge.Specification.P1SP06f.EnergyComponent)
    {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    (β : ℕ → ℝ) (hβ : IsAdmissible p b β) {a₀ a₂ : ℝ} (ha₀ : 0 ≤ a₀) (ha₂ : 0 ≤ a₂)
    (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
    {additional : ℕ → ExteriorChoice} (F : ExteriorFamily additional)
    (A : AdmissibleExteriorFamily (sigmaStar p) F)
    (L : ℕ → ℝ) (hL : ∀ k, 0 < L k) (ν : ℕ → ProbabilityMeasure SmoothLocal)
    (P : ProbabilityMeasure SmoothLocal)
    (hconv : PeriodicExtensionsConverge β L hL ν P) :
    (∀ U : TopologicalSpace.Opens ℝ, Bornology.IsBounded (U : Set ℝ) →
      patchRestriction (P : Measure SmoothLocal) U ≪
          LocalGaussianReference p b hp hb (physicalCorrection β a₀ a₂) hsc U
            (canonicalPatchPeriod U) (canonicalPatchPeriod_pos U) ∧
        LocalGaussianReference p b hp hb (physicalCorrection β a₀ a₂) hsc U
            (canonicalPatchPeriod U) (canonicalPatchPeriod_pos U) ≪
          patchRestriction (P : Measure SmoothLocal) U) ∧
    InSpecificationEnergyClass hp hb hsc F A (P : Measure SmoothLocal) ∧
    (∀ k : ℕ, ExteriorIdentity (P : Measure SmoothLocal) (F.choice k)
      (physicalCollarKernel hp hb hsc (F.choice k).region (A.cutoff k) (A.cell k))) ∧
    (∀ a : ℝ, p / 2 < a → a < p - 1 → ∃ M : ℝ≥0∞, M < ⊤ ∧
      ∀ n : ℤ, ∫⁻ u, (∫⁻ x in Set.Icc (n : ℝ) ((n : ℝ) + 1),
        ∑' j : ℕ, weight p a b j * ENNReal.ofReal
          (NlsGge.Hierarchy.Positive.density j u.toFun x)) ∂(P : Measure SmoothLocal) ≤ M) :=
  NlsGge.Specification.P1SP06f.sp06_of_energy hE hp hb β hβ ha₀ ha₂ hsc F A L hL ν P hconv

end NlsGge.Specification.SP06R4
namespace NlsGge.Specification.SP06R4

open MeasureTheory
open scoped ENNReal NNReal
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.PositiveEnergy NlsGge.Signed
open NlsGge.Specification.SonnetBR3

/-- SP-06 (thm:SP-06), round 4, over the CONCRETE approved r3 class.  Conclusions: local equivalence with the common
`S`-Gaussian class (`S = physicalCorrection β a₀ a₂`), membership in `InSpecificationEnergyClass` (with the concrete
`physicalCollarKernel`), the whole-line exterior identities for every family entry, and the completed expected
-/
example
    {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    (β : ℕ → ℝ) (hβ : IsAdmissible p b β) {a₀ a₂ : ℝ} (ha₀ : 0 ≤ a₀) (ha₂ : 0 ≤ a₂)
    (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
    {additional : ℕ → ExteriorChoice} (F : ExteriorFamily additional)
    (A : AdmissibleExteriorFamily (sigmaStar p) F)
    (L : ℕ → ℝ) (hL : ∀ k, 0 < L k) (ν : ℕ → ProbabilityMeasure SmoothLocal)
    (P : ProbabilityMeasure SmoothLocal)
    (hconv : PeriodicExtensionsConverge β L hL ν P) :
    (∀ U : TopologicalSpace.Opens ℝ, Bornology.IsBounded (U : Set ℝ) →
      patchRestriction (P : Measure SmoothLocal) U ≪
          LocalGaussianReference p b hp hb (physicalCorrection β a₀ a₂) hsc U
            (canonicalPatchPeriod U) (canonicalPatchPeriod_pos U) ∧
        LocalGaussianReference p b hp hb (physicalCorrection β a₀ a₂) hsc U
            (canonicalPatchPeriod U) (canonicalPatchPeriod_pos U) ≪
          patchRestriction (P : Measure SmoothLocal) U) ∧
    InSpecificationEnergyClass hp hb hsc F A (P : Measure SmoothLocal) ∧
    (∀ k : ℕ, ExteriorIdentity (P : Measure SmoothLocal) (F.choice k)
      (physicalCollarKernel hp hb hsc (F.choice k).region (A.cutoff k) (A.cell k))) ∧
    (∀ a : ℝ, p / 2 < a → a < p - 1 → ∃ M : ℝ≥0∞, M < ⊤ ∧
      ∀ n : ℤ, ∫⁻ u, (∫⁻ x in Set.Icc (n : ℝ) ((n : ℝ) + 1),
        ∑' j : ℕ, weight p a b j * ENNReal.ofReal
          (NlsGge.Hierarchy.Positive.density j u.toFun x)) ∂(P : Measure SmoothLocal) ≤ M) :=
  NlsGge.Specification.P1SP06f.sp06_holds hp hb β hβ ha₀ ha₂ hsc F A L hL ν P hconv

end NlsGge.Specification.SP06R4
end
end P1Frame


end
-- ##### ST02HOLDS END SEG2B #####
-- ##### ST02HOLDS BEGIN SEG3 #####
section
set_option autoImplicit false
namespace NlsGge.Specification.SP06R4Frame
/-- The frame copy (862621f5) and the ST-02 conditional's copy (e821dbef) of the SP-06 Prop agree definitionally. -/
theorem P3_SP06Statement_frame_eq : SP06Statement = NlsGge.Specification.SP06R4.SP06Statement := rfl
end NlsGge.Specification.SP06R4Frame
namespace NlsGge.Thermodynamic.ST02Conditional
/-- ST-02, unconditional. -/
theorem st02_holds : ST02ApprovedType := st02_of_sp06 NlsGge.Specification.P1SP06f.sp06_holds
end NlsGge.Thermodynamic.ST02Conditional
end
section
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology NlsGge.InfiniteVolume
open NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7FP01Probe

namespace NlsGge.Thermodynamic

theorem canonical_smooth_weak_convergence
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ)
    (hβ : NlsGge.Signed.IsAdmissible p b β) :
    (∀ L : {L : ℝ // 0 < L},
      ∃! ν : ProbabilityMeasure (SmoothPeriodic L.val),
        IsFourierCanonicalLimit β L.val L.property (ν : Measure (SmoothPeriodic L.val))) ∧
    ∃! μ : ProbabilityMeasure SmoothLocal,
      ∀ ν : (L : {L : ℝ // 0 < L}) → ProbabilityMeasure (SmoothPeriodic L.val),
        (∀ L : {L : ℝ // 0 < L},
          IsFourierCanonicalLimit β L.val L.property (ν L : Measure (SmoothPeriodic L.val))) →
        ∀ f : BoundedContinuousFunction SmoothLocal ℝ,
          Tendsto (fun L : {L : ℝ // 0 < L} =>
            ∫ u : SmoothPeriodic L.val, f u.val ∂(ν L : Measure (SmoothPeriodic L.val)))
            atTop (𝓝 (∫ u : SmoothLocal, f u ∂(μ : Measure SmoothLocal))) :=
  NlsGge.Thermodynamic.ST02Conditional.st02_holds p b hp hb β hβ

end NlsGge.Thermodynamic
end
end
-- ##### ST02HOLDS END SEG3 #####
