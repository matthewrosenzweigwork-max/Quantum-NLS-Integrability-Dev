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
import NlsGge.Signed.ScalarLikelihoodFP09Root
import NlsGge.Signed.ScalarLikelihoodFP09LaneBridges
import NlsGge.Probability.TotalVariationDefinitions
import NlsGge.InfiniteVolume.Fields.Smooth
import NlsGge.Hierarchy.Positive.Coercivity
import NlsGge.InfiniteVolume.Fields.SmoothTopology
import NlsGge.InfiniteVolume.Specification.RelativePotentialLocalIncrement
import NlsGge.InfiniteVolume.Fields.GaussianLocalizationLiftObserved
import NlsGge.InfiniteVolume.Specification.CommonGaussianCollarKernels
import NlsGge.InfiniteVolume.Fields.GaussianLocalizationMean
import NlsGge.Signed.GaussianSupport
import NlsGge.Probability.FourierCameronMartin
import NlsGge.InfiniteVolume.Fields.SmoothMetric
import NlsGge.InfiniteVolume.Analysis.GevreyCutoffs
import NlsGge.InfiniteVolume.Fields.SupportedCMRealization
import NlsGge.InfiniteVolume.Fields.SupportedCameronMartin
import NlsGge.InfiniteVolume.Fields.GaussianLocalizationDefinitions
import NlsGge.InfiniteVolume.Fields.LocalSpacesFourierHelpers
import NlsGge.Signed.FinitePerturbation
import NlsGge.Measure.ActualCountableGaussianFiniteRestriction
import NlsGge.Signed.ScalarRemainderTails
import NlsGge.Signed.ScalarLikelihoodFP09Limits
import NlsGge.Signed.IdentificationNormalizers
import NlsGge.Signed.IdentificationFP05Clauses
import NlsGge.Signed.FourierPartitionBoundPlane
import NlsGge.Signed.FourierPartitionBoundSchurFinal
import NlsGge.Hierarchy.Positive.Densities
import NlsGge.Hierarchy.Positive.TopGrades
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
import NlsGge.InfiniteVolume.Pressure.Definitions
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
import NlsGge.Final.Spine
import NlsGge.Final.CanonicalStaticLaw
import NlsGge.Final.Moments.MO02
import NlsGge.Final.PR.D29Support

section P9WrapP12
-- ===== p4-tilt/TiltProof.lean 488a7739 (#print lines dropped), import lines removed =====

/-!
byte-identical to TiltStatement.lean (asserted).

Definition checked (frozen T, NlsGge/Signed/SymbolDefinitions.lean:44-52): `IsAdmissible p b β` ⟺ ∃ B κ R,
0 < B ∧ 0 < κ ∧ 0 ≤ R ∧ (∀ j, |β j| ≤ B ω_j) ∧ (∀ r, R ≤ |r| → κ F_{p,b}(r) ≤ Σ' β_j r^{2j}), with
ω_j = b^{2j}/(j!)^p and F_{p,b}(r) = Σ' ω_j r^{2j}.  No sign, positivity, convexity or gap condition on β itself.
A finite even polynomial changes finitely many coefficients; it keeps the coefficient majorant (larger B) and, since
F_{p,b} grows faster than every polynomial for |r| → ∞, the lower bound (κ/2, larger R).  No clause can be violated.


for EVERY real θ ∈ ℝ^d ("Every real parameter vector is allowed"), and S + P with P a finite real even polynomial;
consumers PR-01..PR-10 and DEF-CHARGE-DENSITY use μ_{W_θ}^∞ / μ_{S+tP}^∞, i.e. canonicalStaticLaw at the tilted


(1) `isAdmissible_add_finsupp`: binders `p b` the exponent and radius with `hp : 2 < p`, `hb : 0 < b`; `β` a
coefficient sequence with `hβ : IsAdmissible p b β`; `P : ℕ →₀ ℝ` ANY finitely supported real coefficient vector
(the finite even polynomial Σ_j P_j r^{2j}; no sign or size condition).  Conclusion: the coefficient sequence
j ↦ β_j + P_j (the symbol W + P) is admissible for the SAME p, b.
(2) `isAdmissible_finiteTilt`: the DEF-FINITE-TILT form: `d`, indices `jj : Fin d → ℕ`, EVERY `θ : Fin d → ℝ`;
conclusion: j ↦ β_j + Σ_ℓ (single (jj ℓ) (θ ℓ)) j, the coefficients of W_θ, is admissible for the same p, b.
(Distinctness of the indices is not needed.) -/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Signed.P4Tilt

theorem isAdmissible_add_finsupp {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {β : ℕ → ℝ}
    (hβ : IsAdmissible p b β) (P : ℕ →₀ ℝ) :
    IsAdmissible p b (fun j => β j + P j) := by
  obtain ⟨B, κ, R, hB, hκ, hR, hβB, hW⟩ := hβ
  have hp0 : 0 < p := by linarith
  have hω : ∀ j, 0 < factorialWeight p b j := factorialWeight_pos hb
  have hP0 : ∀ j, j ∉ P.support → P j = 0 := fun j hj => Finsupp.notMem_support_iff.mp hj
  -- coefficient majorant for the finite part
  set C : ℝ := ∑ j ∈ P.support, |P j| / factorialWeight p b j with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun j _ => div_nonneg (abs_nonneg _) (hω j).le
  have hPC : ∀ j, |P j| ≤ C * factorialWeight p b j := by
    intro j
    by_cases hj : j ∈ P.support
    · have h1 : |P j| / factorialWeight p b j ≤ C :=
        Finset.single_le_sum (f := fun j => |P j| / factorialWeight p b j)
          (fun i _ => div_nonneg (abs_nonneg _) (hω i).le) hj
      calc |P j| = |P j| / factorialWeight p b j * factorialWeight p b j :=
            (div_mul_cancel₀ _ (hω j).ne').symm
        _ ≤ C * factorialWeight p b j := mul_le_mul_of_nonneg_right h1 (hω j).le
    · rw [hP0 j hj, abs_zero]
      exact mul_nonneg hC0 (hω j).le
  -- growth constants
  set A : ℝ := ∑ j ∈ P.support, |P j| with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun j _ => abs_nonneg _
  set d : ℕ := P.support.sup id with hd
  have hjd : ∀ j ∈ P.support, j ≤ d := fun j hj => Finset.le_sup (f := id) hj
  set ωd : ℝ := factorialWeight p b (d + 1) with hωd_def
  have hωd : 0 < ωd := hω _
  have hκωd : 0 < κ * ωd := mul_pos hκ hωd
  refine ⟨B + C, κ / 2, max (max R 1) (2 * A / (κ * ωd) + 1), by linarith, by linarith,
    le_trans hR (le_trans (le_max_left _ _) (le_max_left _ _)), ?_, ?_⟩
  · intro j
    have h1 := abs_le.mp (hβB j)
    have h2 := abs_le.mp (hPC j)
    refine abs_le.mpr ⟨?_, ?_⟩
    · nlinarith [h1.1, h2.1]
    · nlinarith [h1.2, h2.2]
  · intro r hr
    have hrR : R ≤ |r| := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hr
    have hr1 : 1 ≤ |r| := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hr
    have hrbig : 2 * A / (κ * ωd) + 1 ≤ |r| := le_trans (le_max_right _ _) hr
    set x : ℝ := r ^ 2 with hx
    have hxr : |r| ≤ x := by
      rw [hx, ← sq_abs]; nlinarith [hr1]
    have hx1 : 1 ≤ x := le_trans hr1 hxr
    have hx0 : 0 ≤ x := by linarith
    have hpow : ∀ j : ℕ, r ^ (2 * j) = x ^ j := fun j => by rw [hx, pow_mul]
    -- split the series
    have hsβ := evenSeries_summable_of_bound hp0 hβB r
    have hsP : Summable (fun j => P j * r ^ (2 * j)) :=
      summable_of_ne_finset_zero (s := P.support) fun j hj => by rw [hP0 j hj, zero_mul]
    have hsplit : evenSeries (fun j => β j + P j) r =
        evenSeries β r + ∑ j ∈ P.support, P j * r ^ (2 * j) := by
      unfold evenSeries
      have hfun : (fun j => (β j + P j) * r ^ (2 * j)) =
          fun j => β j * r ^ (2 * j) + P j * r ^ (2 * j) := funext fun j => add_mul _ _ _
      rw [hfun, hsβ.tsum_add hsP, tsum_eq_sum (f := fun j => P j * r ^ (2 * j)) (s := P.support)
        fun j hj => by rw [hP0 j hj, zero_mul]]
    -- lower bound of the finite part
    have hPlow : -(A * x ^ d) ≤ ∑ j ∈ P.support, P j * r ^ (2 * j) := by
      have hterm : ∀ j ∈ P.support, -(|P j| * x ^ d) ≤ P j * r ^ (2 * j) := by
        intro j hj
        have hxj : x ^ j ≤ x ^ d := pow_le_pow_right₀ hx1 (hjd j hj)
        have habs : |P j * r ^ (2 * j)| ≤ |P j| * x ^ d := by
          rw [abs_mul, hpow j, abs_of_nonneg (pow_nonneg hx0 j)]
          exact mul_le_mul_of_nonneg_left hxj (abs_nonneg _)
        have := neg_abs_le (P j * r ^ (2 * j))
        linarith
      calc -(A * x ^ d) = ∑ j ∈ P.support, -(|P j| * x ^ d) := by
            rw [hA, Finset.sum_mul, ← Finset.sum_neg_distrib]
        _ ≤ ∑ j ∈ P.support, P j * r ^ (2 * j) := Finset.sum_le_sum hterm
    -- factorial symbol dominates one high term
    have hsF := factorialSymbol_summable hp0 b r
    have hFlow : ωd * (x ^ d * x) ≤ factorialSymbol p b r := by
      have h := hsF.le_tsum (d + 1) fun j _ => mul_nonneg (factorialWeight_nonneg p b j)
        (by rw [hpow j]; exact pow_nonneg hx0 j)
      have heq : factorialWeight p b (d + 1) * r ^ (2 * (d + 1)) = ωd * (x ^ d * x) := by
        rw [hpow (d + 1), pow_succ]
      unfold factorialSymbol evenSeries
      linarith
    have h2A : 2 * A ≤ κ * ωd * x := by
      have h3 : 2 * A / (κ * ωd) ≤ x := by linarith
      rw [div_le_iff₀ hκωd] at h3
      linarith
    have hkey : A * x ^ d ≤ κ / 2 * (ωd * (x ^ d * x)) := by
      have hxd : 0 ≤ x ^ d := pow_nonneg hx0 d
      have := mul_le_mul_of_nonneg_right h2A hxd
      nlinarith [this]
    have hWr := hW r hrR
    have hFhalf : κ / 2 * (ωd * (x ^ d * x)) ≤ κ / 2 * factorialSymbol p b r :=
      mul_le_mul_of_nonneg_left hFlow (by linarith)
    rw [hsplit]
    linarith

theorem isAdmissible_finiteTilt {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {β : ℕ → ℝ}
    (hβ : IsAdmissible p b β) (d : ℕ) (jj : Fin d → ℕ) (θ : Fin d → ℝ) :
    IsAdmissible p b (fun j => β j + (∑ ℓ : Fin d, Finsupp.single (jj ℓ) (θ ℓ)) j) := by
  exact isAdmissible_add_finsupp hp hb hβ (∑ ℓ : Fin d, Finsupp.single (jj ℓ) (θ ℓ))

end NlsGge.Signed.P4Tilt


end

-- ===== wt/q2 Pressure/Definitions.lean 0e16c5fd (approved), import lines removed =====



-- ===== FiniteTiltLaws.lean (draft), import lines removed =====

/-!

spec/DEFINITION_REGISTRY.md:354-362.  The approved parts (`FiniteTiltParameters`, `finiteTiltCoefficients`,
`finiteTiltSymbol`, `finiteTiltCharge`, `hasSum_finiteTiltCoefficients`, `evenSeries_finiteTiltCoefficients`;



  proved ST-02 ∃!) at the tilted coefficients, whose admissibility is `finiteTiltCoefficients_admissible`.
* V_{θ,L}, Z^S_{θ,L}, μ_{θ,L}, p^S_L(θ) are LITERAL formulas (source :14-30) over the fixed reference Gaussian γ_{S,L}
  (`physicalGaussianLaw` at S = `referenceCoefficients`) and the approved scalar V_{W|S,L} (`relativeScalarTotal`,
  DEF-LOCAL-KERNEL r3).  The law and the pressure take the positivity/finiteness of Z as explicit arguments
  (registry: "use a real logarithm only after recording positivity"); the theorem that Z^S_{θ,L} ∈ (0,∞) for every
  real θ is NOT yet proved (open input, see OWNER_PACKET.md). -/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Pressure

open MeasureTheory Filter Topology NlsGge.Signed NlsGge.Hierarchy.Positive NlsGge.InfiniteVolume
open NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7FP01Probe
open scoped ENNReal

/-- The tilted coefficients `W_θ` are admissible for the same `(p, b)`, for every real `θ`. -/
theorem finiteTiltCoefficients_admissible (t : FiniteTiltParameters) (θ : Fin t.d → ℝ) :
    IsAdmissible t.p t.b (finiteTiltCoefficients t θ) := by
  have h := NlsGge.Signed.P4Tilt.isAdmissible_finiteTilt t.p_gt_two t.b_pos t.physical_admissible
    t.d t.indices θ
  have heq : finiteTiltCoefficients t θ = fun j => t.physicalCoefficients j +
      (∑ ℓ : Fin t.d, Finsupp.single (t.indices ℓ) (θ ℓ)) j := by
    funext j
    simp only [finiteTiltCoefficients, Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [heq]
  exact h

/-- `μ_{W_θ}^∞`: the infinite-volume canonical law of the tilted symbol `W_θ`. -/
def finiteTiltLineLaw (t : FiniteTiltParameters) (θ : Fin t.d → ℝ) : ProbabilityMeasure SmoothLocal :=
  NlsGge.Thermodynamic.canonicalStaticLaw t.p t.b t.p_gt_two t.b_pos (finiteTiltCoefficients t θ)
    (finiteTiltCoefficients_admissible t θ)

/-- Characterization of `μ_{W_θ}^∞` (ST-02 at the tilted symbol): the unique probability on Ω to which every
FP-01-characterized family of fixed-period laws of `W_θ` converges against every bounded continuous test. -/
theorem finiteTiltLineLaw_spec (t : FiniteTiltParameters) (θ : Fin t.d → ℝ) :
    (∀ ν : (L : {L : ℝ // 0 < L}) → ProbabilityMeasure (SmoothPeriodic L.val),
      (∀ L : {L : ℝ // 0 < L}, IsFourierCanonicalLimit (finiteTiltCoefficients t θ) L.val L.property
        (ν L : Measure (SmoothPeriodic L.val))) →
      ∀ f : BoundedContinuousFunction SmoothLocal ℝ,
        Tendsto (fun L : {L : ℝ // 0 < L} =>
          ∫ u : SmoothPeriodic L.val, f u.val ∂(ν L : Measure (SmoothPeriodic L.val)))
          atTop (𝓝 (∫ u : SmoothLocal, f u ∂(finiteTiltLineLaw t θ : Measure SmoothLocal)))) ∧
    ∀ μ : ProbabilityMeasure SmoothLocal,
      (∀ ν : (L : {L : ℝ // 0 < L}) → ProbabilityMeasure (SmoothPeriodic L.val),
        (∀ L : {L : ℝ // 0 < L}, IsFourierCanonicalLimit (finiteTiltCoefficients t θ) L.val L.property
          (ν L : Measure (SmoothPeriodic L.val))) →
        ∀ f : BoundedContinuousFunction SmoothLocal ℝ,
          Tendsto (fun L : {L : ℝ // 0 < L} =>
            ∫ u : SmoothPeriodic L.val, f u.val ∂(ν L : Measure (SmoothPeriodic L.val)))
            atTop (𝓝 (∫ u : SmoothLocal, f u ∂(μ : Measure SmoothLocal)))) →
      μ = finiteTiltLineLaw t θ :=
  NlsGge.Thermodynamic.canonicalStaticLaw_spec t.p t.b t.p_gt_two t.b_pos (finiteTiltCoefficients t θ)
    (finiteTiltCoefficients_admissible t θ)

namespace Internal
/-- `V_{θ,L} = V_{W|S,L} + Σ_ℓ θ_ℓ Q_{2j_ℓ,L}` on the smooth L-periodic fields (source :14-18). -/
def finiteTiltPotential (t : FiniteTiltParameters) (θ : Fin t.d → ℝ) (L : ℝ) (u : SmoothPeriodic L) : ℝ :=
  NlsGge.Specification.SonnetBR3.relativeScalarTotal t.physicalCoefficients t.a₀ t.a₂ L u.val.toFun +
    finiteTiltCharge t θ L u.val.toFun
end Internal
open NlsGge.Pressure.Internal

/-- `γ_{S,L}`: the fixed reference Gaussian of `S = W + a₀ + a₂ r²`, independent of `θ`. -/
def referenceGaussian (t : FiniteTiltParameters) (L : ℝ) (hL : 0 < L) : Measure (SmoothPeriodic L) :=
  physicalGaussianLaw t.p t.b t.p_gt_two t.b_pos t.referenceCoefficients t.reference_convex L hL

/-- `Z^S_{θ,L} = ∫ e^{-V_{θ,L}} dγ_{S,L}`, as an extended nonnegative real (source :24-25). -/
def fixedReferencePartition (t : FiniteTiltParameters) (θ : Fin t.d → ℝ) (L : ℝ) (hL : 0 < L) : ℝ≥0∞ :=
  ∫⁻ u, ENNReal.ofReal (Real.exp (-finiteTiltPotential t θ L u)) ∂(referenceGaussian t L hL)

/-- `μ_{θ,L} = (Z^S_{θ,L})^{-1} e^{-V_{θ,L}} γ_{S,L}` (source :27-28), given `0 < Z < ∞`. -/
def finiteTiltLaw (t : FiniteTiltParameters) (θ : Fin t.d → ℝ) (L : ℝ) (hL : 0 < L)
    (_hpos : 0 < fixedReferencePartition t θ L hL) (_hfin : fixedReferencePartition t θ L hL < ⊤) :
    Measure (SmoothPeriodic L) :=
  (fixedReferencePartition t θ L hL)⁻¹ •
    (referenceGaussian t L hL).withDensity (fun u => ENNReal.ofReal (Real.exp (-finiteTiltPotential t θ L u)))

theorem finiteTiltLaw_isProbability (t : FiniteTiltParameters) (θ : Fin t.d → ℝ) (L : ℝ) (hL : 0 < L)
    (hpos : 0 < fixedReferencePartition t θ L hL) (hfin : fixedReferencePartition t θ L hL < ⊤) :
    IsProbabilityMeasure (finiteTiltLaw t θ L hL hpos hfin) := by
  constructor
  rw [finiteTiltLaw, Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    smul_eq_mul]
  exact ENNReal.inv_mul_cancel hpos.ne' hfin.ne

/-- `p^S_L(θ) = L^{-1} log Z^S_{θ,L}` (source :30), given `0 < Z < ∞`. -/
def finitePeriodPressure (t : FiniteTiltParameters) (θ : Fin t.d → ℝ) (L : ℝ) (hL : 0 < L)
    (_hpos : 0 < fixedReferencePartition t θ L hL) (_hfin : fixedReferencePartition t θ L hL < ⊤) : ℝ :=
  L⁻¹ * Real.log (fixedReferencePartition t θ L hL).toReal

end NlsGge.Pressure

end


-- ===== p4-tiltZ/TiltZStatement.lean, import removed =====

/-!
can be re-targeted if review R33 changes the draft definitions (p4-tiltdef/FiniteTiltLaws.lean 8c458c61).

spec/DEFINITION_REGISTRY.md:360 ("finite real tilts have positive finite normalization").

`fixedReferencePartition_pos`: PROVED below (positive integrand, probability reference Gaussian).

Binders: `t` the approved fixed data (p>2, b>0, admissible W, convex S = W + a₀ + a₂ r², distinct indices); `θ` EVERY
real tilt vector; `L > 0` the period.  Conclusion: Z^S_{θ,L} = ∫ e^{-V_{θ,L}} dγ_{S,L} is > 0 (resp. < ∞). -/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Pressure

open MeasureTheory NlsGge.Signed NlsGge.Hierarchy.Positive NlsGge.InfiniteVolume NlsGge.Signed.Periodic
open scoped ENNReal
open NlsGge.Pressure.Internal

theorem measurable_finiteTiltPotential (t : FiniteTiltParameters) (θ : Fin t.d → ℝ) (L : ℝ) :
    Measurable (finiteTiltPotential t θ L) := by
  have hv : Measurable (fun u : SmoothPeriodic L => (u.val : SmoothLocal)) := measurable_subtype_coe
  have h1 := (NlsGge.Specification.SonnetBR3.measurable_relativeScalarTotal t.physicalCoefficients t.a₀ t.a₂ L).comp hv
  have h2 : Measurable (fun u : SmoothPeriodic L => finiteTiltCharge t θ L u.val.toFun) := by
    unfold finiteTiltCharge
    exact Finset.measurable_sum _ fun ℓ _ =>
      measurable_const.mul ((NlsGge.Specification.measurable_periodCharge L (t.indices ℓ)).comp hv)
  exact h1.add h2

theorem fixedReferencePartition_pos (t : FiniteTiltParameters) (θ : Fin t.d → ℝ) (L : ℝ) (hL : 0 < L) :
    0 < fixedReferencePartition t θ L hL := by
  haveI : IsProbabilityMeasure (referenceGaussian t L hL) :=
    (physicalGaussianLaw_characterization t.p t.b t.p_gt_two t.b_pos t.referenceCoefficients
      t.reference_convex L hL).1
  have hm : Measurable (fun u : SmoothPeriodic L =>
      ENNReal.ofReal (Real.exp (-finiteTiltPotential t θ L u))) :=
    (Real.measurable_exp.comp (measurable_finiteTiltPotential t θ L).neg).ennreal_ofReal
  unfold fixedReferencePartition
  rw [lintegral_pos_iff_support hm]
  have hsupp : Function.support (fun u : SmoothPeriodic L =>
      ENNReal.ofReal (Real.exp (-finiteTiltPotential t θ L u))) = Set.univ := by
    ext u
    simp only [Function.mem_support, Set.mem_univ, iff_true, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact Real.exp_pos _
  rw [hsupp, measure_univ]
  exact one_pos

end NlsGge.Pressure

end

-- ===== p4-tiltZ/DStar.lean, imports removed =====

/-!

DEF-LOCAL-KERNEL r3 obligation (i) plus Gaussian a.e. admissibility).  Source: thm:FP-09

γ-a.s. on weighted representatives).  Route: FP-09 (`scalar_likelihood_identity`, proved, built in T) applied to the
convex reference S itself with a₀ = a₂ = 0 (S is admissible by `IsConvexReferenceWith.le_evenSeries`), then the
production bridge `relScalar_bridge`.  This avoids needing 0 ≤ a₀, 0 ≤ a₂ (not fields of `FiniteTiltParameters`). -/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Pressure

open MeasureTheory NlsGge.Signed NlsGge.Hierarchy.Positive NlsGge.InfiniteVolume NlsGge.Signed.Periodic
open scoped ENNReal

/-- FP-09 at a coefficient sequence with zero compensation: γ-a.e. field has a summable relative scalar series. -/
theorem fp09_ae_hasRelativeScalar {p b : ℝ} (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (hβ : IsAdmissible p b β)
    (L : ℝ) (hL : 0 < L) (hσ : IsConvexReference p b (physicalCorrection β 0 0)) :
    ∀ᵐ u ∂ physicalGaussianLaw p b hp hb (physicalCorrection β 0 0) hσ L hL,
      NlsGge.Specification.HasRelativeScalar (physicalCorrection β 0 0) L u.val.toFun := by
  have h12 : 1 / 2 < 1 - 1 / p := by
    have := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 2) hp
    linarith
  obtain ⟨hV, -, -, hE, f, -, -, -, -, -, hae, -⟩ :=
    NlsGge.Signed.Periodic.scalar_likelihood_identity p b hp hb β hβ L hL 0 0 le_rfl le_rfl hσ
      ((1 / 2 + (1 - 1 / p)) / 2) (by linarith) (by linarith)
  filter_upwards [hae] with u hu
  obtain ⟨c, hc, -⟩ := hu
  obtain ⟨h, -⟩ := NlsGge.Signed.Periodic.relScalar_bridge β 0 0 _ L hV c
  rw [← hc]
  exact h

theorem ae_hasRelativeScalar_congr {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {σ₁ σ₂ : ℕ → ℝ} (h : σ₁ = σ₂)
    (h₁ : IsConvexReference p b σ₁) (h₂ : IsConvexReference p b σ₂) (L : ℝ) (hL : 0 < L)
    (H : ∀ᵐ u ∂ physicalGaussianLaw p b hp hb σ₁ h₁ L hL,
      NlsGge.Specification.HasRelativeScalar σ₁ L u.val.toFun) :
    ∀ᵐ u ∂ physicalGaussianLaw p b hp hb σ₂ h₂ L hL,
      NlsGge.Specification.HasRelativeScalar σ₂ L u.val.toFun := by
  subst h
  exact H

/-- The fixed convex reference `S` is itself admissible (coefficient majorant and `S ≥ η F`). -/
theorem referenceCoefficients_admissible (t : FiniteTiltParameters) :
    IsAdmissible t.p t.b t.referenceCoefficients := by
  have hp0 : 0 < t.p := by linarith [t.p_gt_two]
  obtain ⟨BS, η, hS⟩ := t.reference_convex
  exact ⟨BS, η, 0, hS.1, hS.2.1, le_rfl, hS.2.2.1,
    fun r _ => IsConvexReferenceWith.le_evenSeries hp0 hS r⟩

/-- (D*): γ_{S,L}-a.e. field lies in the convergence locus of V_{W|S,L}. -/
theorem referenceGaussian_ae_hasRelativeScalar (t : FiniteTiltParameters) (L : ℝ) (hL : 0 < L) :
    ∀ᵐ u ∂ referenceGaussian t L hL,
      NlsGge.Specification.HasRelativeScalar t.referenceCoefficients L u.val.toFun := by
  have h0 : physicalCorrection t.referenceCoefficients 0 0 = t.referenceCoefficients := by
    funext j
    simp [physicalCorrection]
  have hσ' : IsConvexReference t.p t.b (physicalCorrection t.referenceCoefficients 0 0) := by
    rw [h0]
    exact t.reference_convex
  exact ae_hasRelativeScalar_congr t.p_gt_two t.b_pos h0 hσ' t.reference_convex L hL
    (fp09_ae_hasRelativeScalar t.p_gt_two t.b_pos t.referenceCoefficients
      (referenceCoefficients_admissible t) L hL hσ')

end NlsGge.Pressure

end

-- ===== p4-tiltZ/TiltZFinite.lean, imports removed =====

/-!
EVERY real θ.  Source: 06_pressure.tex:24-33; registry :360 ("finite real tilts have positive finite normalization").
Route (all inputs proved and built in T):
* the fixed reference S is a convex reference; MO-13 (`FP06ChainD1.mo13_holds`) at σ = S gives its fixed-period law
  μ0 = μ_{S,L} and, for EVERY finite P, integrability of exp(tilt P) under μ0;
* MO13Bridge identifies μ0 as an FP-01 canonical law of S; FP-01 + FP-09 (`fp09_density_form`, SP-05 c2 part P9) give
  μ0 = Z_S⁻¹ γ_{S,L}.withDensity f with f = exp(-V_{S|S,L}) γ-a.e. and 0 < Z_S = ∫ f < ∞;
* algebra: V_{θ,L} = V_{W|S,L} + Σθ_ℓQ_{2j_ℓ} = V_{S|S,L} - tilt P_θ with P_θ = -a₀e₀ - a₂e₁ + Σ_ℓ θ_ℓ e_{j_ℓ};
  hence Z^S_{θ,L} = Z_S · E_{μ0}[exp(tilt P_θ)] < ∞.
The source proof of finiteness (06_pressure / MO-04 "absorb the finite physical tilt") uses the same absorption of the
finite tilt into the reference law; MO-13 replaces MO-04 here (MO-04 is not yet proved).  Separate route review asked. -/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Pressure

open MeasureTheory NlsGge.Signed NlsGge.Hierarchy.Positive NlsGge.InfiniteVolume NlsGge.Signed.Periodic
open scoped ENNReal
open NlsGge.Pressure.Internal

theorem physicalGaussianLaw_congr {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {σ₁ σ₂ : ℕ → ℝ} (h : σ₁ = σ₂)
    (h₁ : IsConvexReference p b σ₁) (h₂ : IsConvexReference p b σ₂) (L : ℝ) (hL : 0 < L) :
    physicalGaussianLaw p b hp hb σ₁ h₁ L hL = physicalGaussianLaw p b hp hb σ₂ h₂ L hL := by
  subst h
  rfl

theorem fixedReferencePartition_lt_top (t : FiniteTiltParameters) (θ : Fin t.d → ℝ) (L : ℝ) (hL : 0 < L) :
    fixedReferencePartition t θ L hL < ⊤ := by
  obtain ⟨BS, η, hσW⟩ := t.reference_convex
  have hσW' : IsConvexReferenceWith t.p t.b t.referenceCoefficients BS η := hσW
  have h13 := NlsGge.Signed.Periodic.FP06ChainD1.mo13_holds t.p t.b t.p_gt_two t.b_pos
    t.referenceCoefficients BS η hσW'
  dsimp only at h13
  obtain ⟨B', hSj, hEF, hPF, hFF, hEG, hPG, hFG, μ0, Z, Zsub, hμ, hZs, hTilt, -⟩ := h13
  -- μ0 L hL 0 is an FP-01 canonical law of S
  have hc0 : CP7MO13Probe.coefficients t.referenceCoefficients 0 = t.referenceCoefficients := by
    funext j
    simp [CP7MO13Probe.coefficients]
  haveI hμp : IsProbabilityMeasure (μ0 L hL 0) := (hμ L hL 0).1
  have hcan0 : CP7FP01Probe.IsFourierCanonicalLimit (CP7MO13Probe.coefficients t.referenceCoefficients 0)
      L hL (μ0 L hL 0) :=
    NlsGge.InfiniteVolume.Moments.MO13Bridge.isFourierCanonicalLimit_of_mo13 _ L hL (hEF L hL 0)
      (hPF L hL 0) (hFF L hL 0) _ (fun m H => ((hμ L hL 0).2.2.2.2.2.2 m H).1)
  have hcan : CP7FP01Probe.IsFourierCanonicalLimit t.referenceCoefficients L hL (μ0 L hL 0) := by
    rw [← hc0]
    exact hcan0
  -- FP-01 + FP-09 density form of μ0 relative to γ_{S,L}
  have h0 : physicalCorrection t.referenceCoefficients 0 0 = t.referenceCoefficients := by
    funext j
    simp [physicalCorrection]
  have hσ' : IsConvexReference t.p t.b (physicalCorrection t.referenceCoefficients 0 0) := by
    rw [h0]
    exact t.reference_convex
  have h12 : 1 / 2 < 1 - 1 / t.p := by
    have := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 2) t.p_gt_two
    linarith
  obtain ⟨f, hfm, hfpos, hfint, hfZ, hfae, hμeq⟩ :=
    NlsGge.Signed.Periodic.fp09_density_form NlsGge.Specification.SP05Grand.fp01_signed_holds
      t.p t.b t.p_gt_two t.b_pos t.referenceCoefficients (referenceCoefficients_admissible t) L hL 0 0
      le_rfl le_rfl hσ' ((1 / 2 + (1 - 1 / t.p)) / 2) (by linarith) (by linarith) (μ0 L hL 0) hμp hcan
  set γ' := physicalGaussianLaw t.p t.b t.p_gt_two t.b_pos (physicalCorrection t.referenceCoefficients 0 0)
    hσ' L hL with hγ'
  have hγ : referenceGaussian t L hL = γ' :=
    (physicalGaussianLaw_congr t.p_gt_two t.b_pos h0 hσ' t.reference_convex L hL).symm
  -- the finite tilt P_θ and its exponential moment under μ0 (MO-13)
  set P : ℕ →₀ ℝ := Finsupp.single 0 (-t.a₀) + Finsupp.single 1 (-t.a₂) +
    ∑ ℓ : Fin t.d, Finsupp.single (t.indices ℓ) (θ ℓ) with hPdef
  have hT := hTilt L hL P
  try dsimp only at hT
  obtain ⟨hFm, hFint, -⟩ := hT
  have htilt : ∀ u : SmoothPeriodic L, CP7MO13Probe.tilt P L u =
      t.a₀ * periodCharge 0 L u.val.toFun + t.a₂ * periodCharge 1 L u.val.toFun -
        finiteTiltCharge t θ L u.val.toFun := by
    intro u
    have key : (∑ j ∈ P.support, P j * periodCharge j L u.val.toFun) =
        -t.a₀ * periodCharge 0 L u.val.toFun + -t.a₂ * periodCharge 1 L u.val.toFun +
          ∑ ℓ : Fin t.d, θ ℓ * periodCharge (t.indices ℓ) L u.val.toFun := by
      change P.sum (fun (i : ℕ) (c : ℝ) => c * periodCharge i L u.val.toFun) = _
      rw [hPdef,
        Finsupp.sum_add_index' (h := fun (i : ℕ) (c : ℝ) => c * periodCharge i L u.val.toFun)
          (fun i => zero_mul _) (fun i b₁ b₂ => add_mul _ _ _),
        Finsupp.sum_add_index' (h := fun (i : ℕ) (c : ℝ) => c * periodCharge i L u.val.toFun)
          (fun i => zero_mul _) (fun i b₁ b₂ => add_mul _ _ _),
        Finsupp.sum_single_index (h := fun (i : ℕ) (c : ℝ) => c * periodCharge i L u.val.toFun) (zero_mul _),
        Finsupp.sum_single_index (h := fun (i : ℕ) (c : ℝ) => c * periodCharge i L u.val.toFun) (zero_mul _),
        ← Finsupp.sum_finsetSum_index (h := fun (i : ℕ) (c : ℝ) => c * periodCharge i L u.val.toFun)
          (fun i => zero_mul _) (fun i b₁ b₂ => add_mul _ _ _)]
      congr 1
      exact Finset.sum_congr rfl fun ℓ _ =>
        Finsupp.sum_single_index (h := fun (i : ℕ) (c : ℝ) => c * periodCharge i L u.val.toFun) (zero_mul _)
    unfold CP7MO13Probe.tilt finiteTiltCharge
    rw [key]
    ring
  -- pointwise γ-a.e. factorization of the integrand
  have hpt : ∀ᵐ u ∂γ', ENNReal.ofReal (Real.exp (-finiteTiltPotential t θ L u)) =
      ENNReal.ofReal (f u) * ENNReal.ofReal (Real.exp (CP7MO13Probe.tilt P L u)) := by
    filter_upwards [hfae] with u hu
    obtain ⟨h, hfu⟩ := hu
    rw [← ENNReal.ofReal_mul (hfpos u).le, hfu, ← Real.exp_add, htilt u]
    congr 2
    have e1 : NlsGge.Specification.relativeScalarOnDomain t.referenceCoefficients 0 0 L u.val.toFun h =
        ∑' j : ℕ, NlsGge.Specification.relativeNonlinearTerm t.referenceCoefficients L u.val.toFun j := by
      show (∑' j : ℕ, NlsGge.Specification.relativeNonlinearTerm
          (physicalCorrection t.referenceCoefficients 0 0) L u.val.toFun j) -
          0 * periodCharge 0 L u.val.toFun - 0 * periodCharge 1 L u.val.toFun = _
      rw [h0]
      ring
    rw [e1]
    show -((∑' j : ℕ, NlsGge.Specification.relativeNonlinearTerm t.referenceCoefficients L u.val.toFun j) -
        t.a₀ * periodCharge 0 L u.val.toFun - t.a₂ * periodCharge 1 L u.val.toFun +
        finiteTiltCharge t θ L u.val.toFun) = _
    ring
  -- integral identity through the density form of μ0
  have hgm : Measurable (fun u : SmoothPeriodic L => ENNReal.ofReal (Real.exp (CP7MO13Probe.tilt P L u))) :=
    (Real.measurable_exp.comp hFm).ennreal_ofReal
  have hμint : ∫⁻ u, ENNReal.ofReal (Real.exp (CP7MO13Probe.tilt P L u)) ∂(μ0 L hL 0) =
      (ENNReal.ofReal (∫ u, f u ∂γ'))⁻¹ *
        ∫⁻ u, ENNReal.ofReal (f u) * ENNReal.ofReal (Real.exp (CP7MO13Probe.tilt P L u)) ∂γ' := by
    rw [hμeq, lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul _ hfm.ennreal_ofReal hgm]
    first
      | rfl
      | simp [smul_eq_mul, Pi.mul_apply]
  have hZ0 : ENNReal.ofReal (∫ u, f u ∂γ') ≠ 0 := (ENNReal.ofReal_pos.mpr hfZ).ne'
  have hA : ∫⁻ u, ENNReal.ofReal (f u) * ENNReal.ofReal (Real.exp (CP7MO13Probe.tilt P L u)) ∂γ' =
      ENNReal.ofReal (∫ u, f u ∂γ') *
        ∫⁻ u, ENNReal.ofReal (Real.exp (CP7MO13Probe.tilt P L u)) ∂(μ0 L hL 0) := by
    rw [hμint, ← mul_assoc, ENNReal.mul_inv_cancel hZ0 ENNReal.ofReal_ne_top, one_mul]
  have hlt : ∫⁻ u, ENNReal.ofReal (Real.exp (CP7MO13Probe.tilt P L u)) ∂(μ0 L hL 0) < ⊤ :=
    hFint.lintegral_lt_top
  show ∫⁻ u, ENNReal.ofReal (Real.exp (-finiteTiltPotential t θ L u)) ∂(referenceGaussian t L hL) < ⊤
  rw [hγ, lintegral_congr_ae hpt, hA]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlt

end NlsGge.Pressure

end

-- ===== p4-tiltB/TiltB.lean, imports removed =====

/-!
Source: 06_pressure.tex:27-28 (μ_{θ,L} = Z^{-1} e^{-V_{θ,L}} γ_{S,L}) and :14 (W_θ); consumers PR-07/PR-09 use the
periodic laws μ_{θ,L} as the fixed-period canonical laws of W_θ (FP-01) converging to μ_{W_θ}^∞.
Statement: `finiteTiltLaw t θ L hL hpos hfin` satisfies the FP-01 characterization `IsFourierCanonicalLimit` of the
tilted symbol `finiteTiltCoefficients t θ` (hence is THE FP-01 law of W_θ at period L, by FP-01 uniqueness).
Route (no FP-09 at W_θ, so no sign condition on the compensation of W_θ relative to S is needed): W_θ = S + P_θ with
P_θ finite; MO-13 at σ = S gives the Fourier-limit law μ0(P_θ) of S + P_θ as the exact tilt of μ0(0); μ0(0) has the FP-09
density form relative to γ_{S,L} (as in (A)); composing the two densities gives exactly Z_θ⁻¹ e^{-V_θ} γ_{S,L}.
The setup block of the proof is the verified block of p4-tiltZ/TiltZFinite.lean (3495eb04), with one destructuring
pattern extended (hMpos, hμP). -/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Pressure

open MeasureTheory Filter Topology NlsGge.Signed NlsGge.Hierarchy.Positive NlsGge.InfiniteVolume NlsGge.Signed.Periodic
open scoped ENNReal
open NlsGge.Pressure.Internal

/-- (B): the literal fixed-reference law μ_{θ,L} is an FP-01 canonical law of the tilted symbol W_θ. -/
theorem finiteTiltLaw_isFourierCanonicalLimit (t : FiniteTiltParameters) (θ : Fin t.d → ℝ) (L : ℝ) (hL : 0 < L)
    (hpos : 0 < fixedReferencePartition t θ L hL) (hfin : fixedReferencePartition t θ L hL < ⊤) :
    CP7FP01Probe.IsFourierCanonicalLimit (finiteTiltCoefficients t θ) L hL
      (finiteTiltLaw t θ L hL hpos hfin) := by
  obtain ⟨BS, η, hσW⟩ := t.reference_convex
  have hσW' : IsConvexReferenceWith t.p t.b t.referenceCoefficients BS η := hσW
  have h13 := NlsGge.Signed.Periodic.FP06ChainD1.mo13_holds t.p t.b t.p_gt_two t.b_pos
    t.referenceCoefficients BS η hσW'
  dsimp only at h13
  obtain ⟨B', hSj, hEF, hPF, hFF, hEG, hPG, hFG, μ0, Z, Zsub, hμ, hZs, hTilt, -⟩ := h13
  -- μ0 L hL 0 is an FP-01 canonical law of S
  have hc0 : CP7MO13Probe.coefficients t.referenceCoefficients 0 = t.referenceCoefficients := by
    funext j
    simp [CP7MO13Probe.coefficients]
  haveI hμp : IsProbabilityMeasure (μ0 L hL 0) := (hμ L hL 0).1
  have hcan0 : CP7FP01Probe.IsFourierCanonicalLimit (CP7MO13Probe.coefficients t.referenceCoefficients 0)
      L hL (μ0 L hL 0) :=
    NlsGge.InfiniteVolume.Moments.MO13Bridge.isFourierCanonicalLimit_of_mo13 _ L hL (hEF L hL 0)
      (hPF L hL 0) (hFF L hL 0) _ (fun m H => ((hμ L hL 0).2.2.2.2.2.2 m H).1)
  have hcan : CP7FP01Probe.IsFourierCanonicalLimit t.referenceCoefficients L hL (μ0 L hL 0) := by
    rw [← hc0]
    exact hcan0
  -- FP-01 + FP-09 density form of μ0 relative to γ_{S,L}
  have h0 : physicalCorrection t.referenceCoefficients 0 0 = t.referenceCoefficients := by
    funext j
    simp [physicalCorrection]
  have hσ' : IsConvexReference t.p t.b (physicalCorrection t.referenceCoefficients 0 0) := by
    rw [h0]
    exact t.reference_convex
  have h12 : 1 / 2 < 1 - 1 / t.p := by
    have := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 2) t.p_gt_two
    linarith
  obtain ⟨f, hfm, hfpos, hfint, hfZ, hfae, hμeq⟩ :=
    NlsGge.Signed.Periodic.fp09_density_form NlsGge.Specification.SP05Grand.fp01_signed_holds
      t.p t.b t.p_gt_two t.b_pos t.referenceCoefficients (referenceCoefficients_admissible t) L hL 0 0
      le_rfl le_rfl hσ' ((1 / 2 + (1 - 1 / t.p)) / 2) (by linarith) (by linarith) (μ0 L hL 0) hμp hcan
  set γ' := physicalGaussianLaw t.p t.b t.p_gt_two t.b_pos (physicalCorrection t.referenceCoefficients 0 0)
    hσ' L hL with hγ'
  have hγ : referenceGaussian t L hL = γ' :=
    (physicalGaussianLaw_congr t.p_gt_two t.b_pos h0 hσ' t.reference_convex L hL).symm
  -- the finite tilt P_θ and its exponential moment under μ0 (MO-13)
  set P : ℕ →₀ ℝ := Finsupp.single 0 (-t.a₀) + Finsupp.single 1 (-t.a₂) +
    ∑ ℓ : Fin t.d, Finsupp.single (t.indices ℓ) (θ ℓ) with hPdef
  have hT := hTilt L hL P
  try dsimp only at hT
  obtain ⟨hFm, hFint, hMpos, hμP, -⟩ := hT
  have htilt : ∀ u : SmoothPeriodic L, CP7MO13Probe.tilt P L u =
      t.a₀ * periodCharge 0 L u.val.toFun + t.a₂ * periodCharge 1 L u.val.toFun -
        finiteTiltCharge t θ L u.val.toFun := by
    intro u
    have key : (∑ j ∈ P.support, P j * periodCharge j L u.val.toFun) =
        -t.a₀ * periodCharge 0 L u.val.toFun + -t.a₂ * periodCharge 1 L u.val.toFun +
          ∑ ℓ : Fin t.d, θ ℓ * periodCharge (t.indices ℓ) L u.val.toFun := by
      change P.sum (fun (i : ℕ) (c : ℝ) => c * periodCharge i L u.val.toFun) = _
      rw [hPdef,
        Finsupp.sum_add_index' (h := fun (i : ℕ) (c : ℝ) => c * periodCharge i L u.val.toFun)
          (fun i => zero_mul _) (fun i b₁ b₂ => add_mul _ _ _),
        Finsupp.sum_add_index' (h := fun (i : ℕ) (c : ℝ) => c * periodCharge i L u.val.toFun)
          (fun i => zero_mul _) (fun i b₁ b₂ => add_mul _ _ _),
        Finsupp.sum_single_index (h := fun (i : ℕ) (c : ℝ) => c * periodCharge i L u.val.toFun) (zero_mul _),
        Finsupp.sum_single_index (h := fun (i : ℕ) (c : ℝ) => c * periodCharge i L u.val.toFun) (zero_mul _),
        ← Finsupp.sum_finsetSum_index (h := fun (i : ℕ) (c : ℝ) => c * periodCharge i L u.val.toFun)
          (fun i => zero_mul _) (fun i b₁ b₂ => add_mul _ _ _)]
      congr 1
      exact Finset.sum_congr rfl fun ℓ _ =>
        Finsupp.sum_single_index (h := fun (i : ℕ) (c : ℝ) => c * periodCharge i L u.val.toFun) (zero_mul _)
    unfold CP7MO13Probe.tilt finiteTiltCharge
    rw [key]
    ring
  -- pointwise γ-a.e. factorization of the integrand
  have hpt : ∀ᵐ u ∂γ', ENNReal.ofReal (Real.exp (-finiteTiltPotential t θ L u)) =
      ENNReal.ofReal (f u) * ENNReal.ofReal (Real.exp (CP7MO13Probe.tilt P L u)) := by
    filter_upwards [hfae] with u hu
    obtain ⟨h, hfu⟩ := hu
    rw [← ENNReal.ofReal_mul (hfpos u).le, hfu, ← Real.exp_add, htilt u]
    congr 2
    have e1 : NlsGge.Specification.relativeScalarOnDomain t.referenceCoefficients 0 0 L u.val.toFun h =
        ∑' j : ℕ, NlsGge.Specification.relativeNonlinearTerm t.referenceCoefficients L u.val.toFun j := by
      show (∑' j : ℕ, NlsGge.Specification.relativeNonlinearTerm
          (physicalCorrection t.referenceCoefficients 0 0) L u.val.toFun j) -
          0 * periodCharge 0 L u.val.toFun - 0 * periodCharge 1 L u.val.toFun = _
      rw [h0]
      ring
    rw [e1]
    show -((∑' j : ℕ, NlsGge.Specification.relativeNonlinearTerm t.referenceCoefficients L u.val.toFun j) -
        t.a₀ * periodCharge 0 L u.val.toFun - t.a₂ * periodCharge 1 L u.val.toFun +
        finiteTiltCharge t θ L u.val.toFun) = _
    ring
  -- integral identity through the density form of μ0
  have hgm : Measurable (fun u : SmoothPeriodic L => ENNReal.ofReal (Real.exp (CP7MO13Probe.tilt P L u))) :=
    (Real.measurable_exp.comp hFm).ennreal_ofReal
  have hμint : ∫⁻ u, ENNReal.ofReal (Real.exp (CP7MO13Probe.tilt P L u)) ∂(μ0 L hL 0) =
      (ENNReal.ofReal (∫ u, f u ∂γ'))⁻¹ *
        ∫⁻ u, ENNReal.ofReal (f u) * ENNReal.ofReal (Real.exp (CP7MO13Probe.tilt P L u)) ∂γ' := by
    rw [hμeq, lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul _ hfm.ennreal_ofReal hgm]
    first
      | rfl
      | simp [smul_eq_mul, Pi.mul_apply]
  have hZ0 : ENNReal.ofReal (∫ u, f u ∂γ') ≠ 0 := (ENNReal.ofReal_pos.mpr hfZ).ne'
  have hA : ∫⁻ u, ENNReal.ofReal (f u) * ENNReal.ofReal (Real.exp (CP7MO13Probe.tilt P L u)) ∂γ' =
      ENNReal.ofReal (∫ u, f u ∂γ') *
        ∫⁻ u, ENNReal.ofReal (Real.exp (CP7MO13Probe.tilt P L u)) ∂(μ0 L hL 0) := by
    rw [hμint, ← mul_assoc, ENNReal.mul_inv_cancel hZ0 ENNReal.ofReal_ne_top, one_mul]
  have hlt : ∫⁻ u, ENNReal.ofReal (Real.exp (CP7MO13Probe.tilt P L u)) ∂(μ0 L hL 0) < ⊤ :=
    hFint.lintegral_lt_top
  set M : ℝ := ∫ u, Real.exp (CP7MO13Probe.tilt P L u) ∂(μ0 L hL 0) with hMdef
  -- the MO-13 law at P_θ is an FP-01 canonical law of S + P_θ = W_θ
  have hcanP : CP7FP01Probe.IsFourierCanonicalLimit (CP7MO13Probe.coefficients t.referenceCoefficients P)
      L hL (μ0 L hL P) :=
    NlsGge.InfiniteVolume.Moments.MO13Bridge.isFourierCanonicalLimit_of_mo13 _ L hL (hEF L hL P)
      (hPF L hL P) (hFF L hL P) _ (fun m H => ((hμ L hL P).2.2.2.2.2.2 m H).1)
  have hcoefP : CP7MO13Probe.coefficients t.referenceCoefficients P = finiteTiltCoefficients t θ := by
    funext j
    simp only [CP7MO13Probe.coefficients, hPdef, Finsupp.add_apply, Finsupp.finsetSum_apply,
      Finsupp.single_apply, finiteTiltCoefficients, FiniteTiltParameters.referenceCoefficients,
      physicalCorrection]
    rcases j with _ | _ | j <;> norm_num <;> ring
  -- Z_θ = Z_S · M
  have hZθ : fixedReferencePartition t θ L hL = ENNReal.ofReal (∫ u, f u ∂γ') * ENNReal.ofReal M := by
    show ∫⁻ u, ENNReal.ofReal (Real.exp (-finiteTiltPotential t θ L u)) ∂(referenceGaussian t L hL) = _
    rw [hγ, lintegral_congr_ae hpt, hA, hMdef, ofReal_integral_eq_lintegral_ofReal hFint
      (Filter.Eventually.of_forall fun u => (Real.exp_pos _).le)]
  have hpt' : (fun u => ENNReal.ofReal (f u)) * (fun u => ENNReal.ofReal (Real.exp (CP7MO13Probe.tilt P L u)))
      =ᵐ[γ'] fun u => ENNReal.ofReal (Real.exp (-finiteTiltPotential t θ L u)) := by
    filter_upwards [hpt] with u hu
    simp only [Pi.mul_apply]
    exact hu.symm
  -- the two densities compose to Z_θ⁻¹ e^{-V_θ} γ_{S,L}
  have hμPeq : μ0 L hL P = finiteTiltLaw t θ L hL hpos hfin := by
    rw [hμP, hμeq, withDensity_smul_measure, ← withDensity_mul _ hfm.ennreal_ofReal hgm, smul_smul,
      withDensity_congr_ae hpt']
    unfold finiteTiltLaw
    rw [hZθ, hγ]
    congr 1
    rw [ENNReal.mul_inv (Or.inl hZ0) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  rw [← hμPeq, ← hcoefP]
  exact hcanP

/-- μ_{θ,L} without witness arguments (positivity/finiteness of Z from (A)). -/
def finiteTiltLaw' (t : FiniteTiltParameters) (θ : Fin t.d → ℝ) (L : ℝ) (hL : 0 < L) :
    Measure (SmoothPeriodic L) :=
  finiteTiltLaw t θ L hL (fixedReferencePartition_pos t θ L hL) (fixedReferencePartition_lt_top t θ L hL)

/-- p^S_L(θ) without witness arguments. -/
def finitePeriodPressure' (t : FiniteTiltParameters) (θ : Fin t.d → ℝ) (L : ℝ) (hL : 0 < L) : ℝ :=
  finitePeriodPressure t θ L hL (fixedReferencePartition_pos t θ L hL) (fixedReferencePartition_lt_top t θ L hL)

theorem finiteTiltLaw'_isProbability (t : FiniteTiltParameters) (θ : Fin t.d → ℝ) (L : ℝ) (hL : 0 < L) :
    IsProbabilityMeasure (finiteTiltLaw' t θ L hL) :=
  finiteTiltLaw_isProbability t θ L hL _ _

theorem finiteTiltLaw'_isFourierCanonicalLimit (t : FiniteTiltParameters) (θ : Fin t.d → ℝ) (L : ℝ) (hL : 0 < L) :
    CP7FP01Probe.IsFourierCanonicalLimit (finiteTiltCoefficients t θ) L hL (finiteTiltLaw' t θ L hL) :=
  finiteTiltLaw_isFourierCanonicalLimit t θ L hL _ _

/-- Consumer bridge (PR-09 first alternative at fixed θ): the periodic laws μ_{θ,L}, extended periodically, converge
against every bounded continuous test to μ_{W_θ}^∞ as L → ∞. -/
theorem finiteTiltLaw'_tendsto_lineLaw (t : FiniteTiltParameters) (θ : Fin t.d → ℝ)
    (f : BoundedContinuousFunction SmoothLocal ℝ) :
    Tendsto (fun L : {L : ℝ // 0 < L} =>
      ∫ u : SmoothPeriodic L.val, f u.val ∂(finiteTiltLaw' t θ L.val L.property))
      atTop (𝓝 (∫ u : SmoothLocal, f u ∂(finiteTiltLineLaw t θ : Measure SmoothLocal))) :=
  (finiteTiltLineLaw_spec t θ).1
    (fun L => ⟨finiteTiltLaw' t θ L.val L.property, finiteTiltLaw'_isProbability t θ L.val L.property⟩)
    (fun L => finiteTiltLaw'_isFourierCanonicalLimit t θ L.val L.property) f

end NlsGge.Pressure

end
open scoped ContDiff
noncomputable section
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Hierarchy.Positive NlsGge.Signed
open scoped ENNReal ContDiff
open scoped ContDiff
open NlsGge.InfiniteVolume


-- ===== p4-pr07 INLINE p4-pr07/s1/PR07Moments.lean 4f85786f016ad3e80a88e8a66db7883d2e1705a32ef97aae9811fbb39decad04 =====

/-!
differential-polynomial moments, uniformly for θ ∈ K, L ≥ 1 and the line laws.
Source proof 06_pressure_parameters.tex:22-55.  W_θ = S + P_θ with S = `referenceCoefficients` FIXED and the finite
correction vector `corrVec t θ` (degree `corrDeg t`), continuous in θ, so its image of K is compact; the coefficient
identity `corrected_eq` is exact.  Then MO-02 clause (4) (fixed reference, compact correction set; constants chosen
before c, L) gives the bounds for q ≥ 1, both periodic and under every weak limit along periods; the line law
μ_{W_θ}^∞ is such a limit along L_k = k+1 (`finiteTiltLaw'_tendsto_lineLaw`).  Powers 0 < q < 1 are reduced to
q' = max q 1 by `X^q ≤ 1 + X^{q'}` on probability spaces (constant 1 + M). -/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Pressure.PR07

open MeasureTheory Filter Topology NlsGge.Signed NlsGge.Hierarchy.Positive NlsGge.InfiniteVolume
open NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7FP01Probe
open scoped ENNReal

/-- degree of the finite correction `W_θ - S` -/
def corrDeg (t : FiniteTiltParameters) : ℕ := 1 + ∑ ℓ : Fin t.d, t.indices ℓ

/-- coefficient vector of `W_θ - S` on `0..corrDeg t` -/
def corrVec (t : FiniteTiltParameters) (θ : Fin t.d → ℝ) : Fin (corrDeg t + 1) → ℝ :=
  fun i => -(if (i : ℕ) = 0 then t.a₀ else 0) - (if (i : ℕ) = 1 then t.a₂ else 0) +
    ∑ ℓ : Fin t.d, if t.indices ℓ = (i : ℕ) then θ ℓ else 0

theorem index_le_corrDeg (t : FiniteTiltParameters) (ℓ : Fin t.d) : t.indices ℓ ≤ corrDeg t := by
  unfold corrDeg
  have := Finset.single_le_sum (f := fun ℓ => t.indices ℓ) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ ℓ)
  omega

theorem corrected_eq (t : FiniteTiltParameters) (θ : Fin t.d → ℝ) :
    CP7MO02Probe.correctedCoefficients t.referenceCoefficients (corrDeg t) (corrVec t θ) =
      finiteTiltCoefficients t θ := by
  funext j
  by_cases hj : j < corrDeg t + 1
  · simp only [CP7MO02Probe.correctedCoefficients, dif_pos hj, corrVec,
      FiniteTiltParameters.referenceCoefficients, physicalCorrection, finiteTiltCoefficients]
    ring
  · have hdeg : 1 ≤ corrDeg t := by unfold corrDeg; omega
    have h0 : j ≠ 0 := by omega
    have h1 : j ≠ 1 := by omega
    have hidx : ∀ ℓ, t.indices ℓ ≠ j := fun ℓ => by have := index_le_corrDeg t ℓ; omega
    simp only [CP7MO02Probe.correctedCoefficients]
    rw [dif_neg hj]
    simp [FiniteTiltParameters.referenceCoefficients, physicalCorrection, finiteTiltCoefficients, h0, h1, hidx]

theorem continuous_corrVec (t : FiniteTiltParameters) : Continuous (corrVec t) := by
  refine continuous_pi fun i => ?_
  simp only [corrVec]
  refine continuous_const.add (continuous_finset_sum _ fun ℓ _ => ?_)
  by_cases hc : t.indices ℓ = (i : ℕ)
  · simp only [hc, if_true]; exact continuous_apply ℓ
  · simp only [hc, if_false]; exact continuous_const

theorem isCompact_corrVec_image (t : FiniteTiltParameters) (K : Set (Fin t.d → ℝ)) (hK : IsCompact K) :
    IsCompact (corrVec t '' K) := hK.image (continuous_corrVec t)

/-- the periodic law at period `k+1`, extended periodically -/
def seqView (t : FiniteTiltParameters) (θ : Fin t.d → ℝ) (k : ℕ) : ProbabilityMeasure SmoothLocal :=
  ProbabilityMeasure.map ⟨finiteTiltLaw' t θ ((k : ℝ) + 1) (by positivity),
    finiteTiltLaw'_isProbability t θ _ _⟩ (fun u : SmoothPeriodic ((k : ℝ) + 1) => u.val)

theorem seqView_coe (t : FiniteTiltParameters) (θ : Fin t.d → ℝ) (k : ℕ) :
    (seqView t θ k : Measure SmoothLocal) =
      (finiteTiltLaw' t θ ((k : ℝ) + 1) (by positivity)).map
        (fun u : SmoothPeriodic ((k : ℝ) + 1) => u.val) :=
  rfl

theorem seqView_tendsto (t : FiniteTiltParameters) (θ : Fin t.d → ℝ) :
    Tendsto (seqView t θ) atTop (𝓝 (finiteTiltLineLaw t θ)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  let sub : ℕ → {L : ℝ // 0 < L} := fun k => ⟨(k : ℝ) + 1, by positivity⟩
  have hsub : Tendsto sub atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    refine ⟨⌈B.val⌉₊, fun k hk => ?_⟩
    show B.val ≤ (k : ℝ) + 1
    have h1 := Nat.le_ceil B.val
    have h2 : (⌈B.val⌉₊ : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have h1 := (finiteTiltLaw'_tendsto_lineLaw t θ f).comp hsub
  refine h1.congr fun k => ?_
  show ∫ u : SmoothPeriodic ((k : ℝ) + 1), f u.val ∂(finiteTiltLaw' t θ ((k : ℝ) + 1) _) =
    ∫ x, f x ∂(seqView t θ k : Measure SmoothLocal)
  rw [seqView_coe, integral_map measurable_subtype_coe.aemeasurable f.continuous.aestronglyMeasurable]

theorem rpow_le_one_add (X Y : ℝ≥0∞) (q : ℝ) (hq : 0 < q) (hXY : X ≤ Y) :
    X ^ q ≤ 1 + Y ^ (max q 1) := by
  rcases le_total X 1 with hX | hX
  · exact (ENNReal.rpow_le_one hX hq.le).trans le_self_add
  · calc X ^ q ≤ X ^ (max q 1) := ENNReal.rpow_le_rpow_of_exponent_le hX (le_max_left _ _)
      _ ≤ Y ^ (max q 1) := ENNReal.rpow_le_rpow hXY (by positivity)
      _ ≤ 1 + Y ^ (max q 1) := le_add_self

theorem lintegral_one_add_le {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (F G : X → ℝ≥0∞) (hFG : ∀ u, F u ≤ 1 + G u) (M : ℝ≥0∞) (hG : ∫⁻ u, G u ∂μ ≤ M) :
    ∫⁻ u, F u ∂μ ≤ 1 + M := by
  calc ∫⁻ u, F u ∂μ ≤ ∫⁻ u, (1 + G u) ∂μ := lintegral_mono hFG
    _ = 1 + ∫⁻ u, G u ∂μ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ 1 + M := add_le_add (le_refl 1) hG

/-- generic transfer: a pointwise `F ≤ 1 + G` and the MO-02 bounds for `G` give PR-07-shaped bounds for `F` -/
theorem transfer (t : FiniteTiltParameters) (θ : Fin t.d → ℝ) (F G : SmoothLocal → ℝ≥0∞)
    (hFG : ∀ u, F u ≤ 1 + G u) (M : ℝ≥0∞)
    (hper : ∀ (L : ℝ) (hL : 1 ≤ L) (μ : Measure (SmoothPeriodic L)),
      IsFourierCanonicalLimit (finiteTiltCoefficients t θ) L (lt_of_lt_of_le one_pos hL) μ →
      ∫⁻ u, G u.val ∂μ ≤ M)
    (hline : ∫⁻ u, G u ∂(finiteTiltLineLaw t θ : Measure SmoothLocal) ≤ M) :
    (∀ (L : ℝ) (hL : 0 < L), 1 ≤ L →
      ∫⁻ u, F u ∂((finiteTiltLaw' t θ L hL).map (fun u : SmoothPeriodic L => u.val)) ≤ 1 + M) ∧
    ∫⁻ u, F u ∂(finiteTiltLineLaw t θ : Measure SmoothLocal) ≤ 1 + M := by
  refine ⟨fun L hL hL1 => ?_, lintegral_one_add_le _ F G hFG M hline⟩
  have := finiteTiltLaw'_isProbability t θ L hL
  calc ∫⁻ u, F u ∂((finiteTiltLaw' t θ L hL).map (fun u : SmoothPeriodic L => u.val))
      ≤ ∫⁻ u, F u.val ∂(finiteTiltLaw' t θ L hL) := lintegral_map_le _ measurable_subtype_coe.aemeasurable
    _ ≤ 1 + M := lintegral_one_add_le _ (fun u : SmoothPeriodic L => F u.val)
        (fun u => G u.val) (fun u => hFG u.val) M
        (hper L hL1 _ (finiteTiltLaw'_isFourierCanonicalLimit t θ L hL))

theorem smooth_sup_le_cmNorm (m : ℕ) (R : ℝ) (u : SmoothLocal) :
    (⨆ k ∈ Finset.range (m + 1), ⨆ x ∈ Set.Icc (-R) R, (‖iteratedDeriv k u.toFun x‖₊ : ℝ≥0∞)) ≤
      CP7MO02Probe.cmNorm m (-|R|) |R| u := by
  unfold CP7MO02Probe.cmNorm
  refine iSup₂_le fun k hk => iSup₂_le fun x hx => ?_
  have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hx' : x ∈ Set.Icc (-|R|) |R| :=
    ⟨by linarith [le_abs_self R, hx.1], by linarith [le_abs_self R, hx.2]⟩
  exact le_iSup_of_le k (le_iSup_of_le hk' (le_iSup_of_le x (le_iSup_of_le hx' le_rfl)))

/-- PR-07 conjunct (1), with the periodic views written as pushforwards -/
theorem pr07_smooth_moments (t : FiniteTiltParameters) (K : Set (Fin t.d → ℝ)) (hK : IsCompact K) :
    ∀ (m : ℕ) (R q : ℝ), 0 < q → ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ θ ∈ K,
      (∀ (L : ℝ) (hL : 0 < L), 1 ≤ L →
        ∫⁻ u, (⨆ k ∈ Finset.range (m + 1), ⨆ x ∈ Set.Icc (-R) R, (‖iteratedDeriv k u.toFun x‖₊ : ℝ≥0∞)) ^ q
          ∂((finiteTiltLaw' t θ L hL).map (fun u : SmoothPeriodic L => u.val)) ≤ C) ∧
      ∫⁻ u, (⨆ k ∈ Finset.range (m + 1), ⨆ x ∈ Set.Icc (-R) R, (‖iteratedDeriv k u.toFun x‖₊ : ℝ≥0∞)) ^ q
          ∂(finiteTiltLineLaw t θ : Measure SmoothLocal) ≤ C := by
  intro m R q hq
  obtain ⟨BS, η, hσ⟩ := t.reference_convex
  obtain ⟨M, hMtop, hM⟩ := ((NlsGge.InfiniteVolume.Moments.local_polynomial_moments).2 t.p t.b t.p_gt_two
    t.b_pos t.referenceCoefficients BS η hσ (corrDeg t) _ (isCompact_corrVec_image t K hK)).1
    (-|R|) |R| (by linarith [abs_nonneg R]) m (max q 1) (le_max_right _ _)
  refine ⟨1 + M, ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hMtop⟩, fun θ hθ => ?_⟩
  obtain ⟨hper, hlin⟩ := hM (corrVec t θ) ⟨θ, hθ, rfl⟩
  rw [corrected_eq] at hper hlin
  have hline := hlin (fun k => (k : ℝ) + 1) (fun k => by have := k.cast_nonneg (α := ℝ); linarith)
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    (fun k => finiteTiltLaw' t θ ((k : ℝ) + 1) (by positivity))
    (fun k => finiteTiltLaw'_isFourierCanonicalLimit t θ _ _) (seqView t θ) (seqView_coe t θ)
    (finiteTiltLineLaw t θ) (seqView_tendsto t θ)
  exact transfer t θ _ _ (fun u => rpow_le_one_add _ _ q hq (smooth_sup_le_cmNorm m R u)) M
    hper hline

/-- PR-07 conjunct (2), with the periodic views written as pushforwards -/
theorem pr07_polynomial_moments (t : FiniteTiltParameters) (K : Set (Fin t.d → ℝ)) (hK : IsCompact K) :
    ∀ (O : LocalPolynomialObservable) (q : ℝ), 0 < q → ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ θ ∈ K,
      (∀ (L : ℝ) (hL : 0 < L), 1 ≤ L →
        ∫⁻ u, (‖O.eval u‖₊ : ℝ≥0∞) ^ q
          ∂((finiteTiltLaw' t θ L hL).map (fun u : SmoothPeriodic L => u.val)) ≤ C) ∧
      ∫⁻ u, (‖O.eval u‖₊ : ℝ≥0∞) ^ q ∂(finiteTiltLineLaw t θ : Measure SmoothLocal) ≤ C := by
  intro O q hq
  obtain ⟨BS, η, hσ⟩ := t.reference_convex
  obtain ⟨M, hMtop, hM⟩ := ((NlsGge.InfiniteVolume.Moments.local_polynomial_moments).2 t.p t.b t.p_gt_two
    t.b_pos t.referenceCoefficients BS η hσ (corrDeg t) _ (isCompact_corrVec_image t K hK)).2
    O (max q 1) (le_max_right _ _)
  refine ⟨1 + M, ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hMtop⟩, fun θ hθ => ?_⟩
  obtain ⟨hper, hlin⟩ := hM (corrVec t θ) ⟨θ, hθ, rfl⟩
  rw [corrected_eq] at hper hlin
  have hline := hlin (fun k => (k : ℝ) + 1) (fun k => by have := k.cast_nonneg (α := ℝ); linarith)
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    (fun k => finiteTiltLaw' t θ ((k : ℝ) + 1) (by positivity))
    (fun k => finiteTiltLaw'_isFourierCanonicalLimit t θ _ _) (seqView t θ) (seqView_coe t θ)
    (finiteTiltLineLaw t θ) (seqView_tendsto t θ)
  exact transfer t θ _ _ (fun u => rpow_le_one_add _ _ q hq le_rfl) M hper hline

end NlsGge.Pressure.PR07


-- ===== p4-pr07 INLINE p4-pr07/s2/PR07Energy.lean 944fa7a36b68d103f5995c7d462d822c4a8b0a369210a530b5d7a47ecda3169c =====

/-!
energy bound for every a > p/2, uniformly for θ ∈ K, L ≥ 1 and the line laws.
Route = source 06_pressure_parameters.tex:41-50: the compact-coefficient MO-01 bound (clause 2 of `mo01_holds`,
fixed S, correction vectors `corrVec t '' K`) gives ONE charge constant C_K; FP-08 translation invariance
(`canonical_nls_invariant`) and the density-mean identity, Tonelli, and Σ_j (j+1)^{p/2-1-a} < ∞ give the periodic
bound B(C_K) — the proof of ST-01's `static_weighted_density_mean_le`/`static_expected_cell_bound`, re-run with the
constant made explicit (the ST-01 statements only assert ∃ CW, ∃ M); the line law by the P4 SP-06(d)
truncation/portmanteau lemma `cellEnergy_le_of_tendsto` along L_k = k+1. -/

set_option autoImplicit false
noncomputable section
open scoped NNReal ENNReal ContDiff
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Signed
open NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7FP08Probe
open NlsGge.Hierarchy.Positive NlsGge.InfiniteVolume.Nls

namespace NlsGge.Thermodynamic.ST01Static.PR07U

/-- `static_weighted_density_mean_le` with the charge constant explicit -/
theorem density_mean_le_of_charge (p a b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ)
    (hβ : IsAdmissible p b β) (CW : ℝ) (hCW : 0 ≤ CW)
    (hbound : ∀ (j : ℕ) (L : ℝ) (hL : 1 ≤ L) (μ : Measure (SmoothPeriodic L)),
      CP7FP01Probe.IsFourierCanonicalLimit β L (lt_of_lt_of_le one_pos hL) μ →
      (∫⁻ u, ENNReal.ofReal (NlsGge.Hierarchy.Positive.periodCharge j L u.val.toFun) ∂μ) < ⊤ ∧
      factorialWeight p b j / L *
        (∫⁻ u, ENNReal.ofReal (NlsGge.Hierarchy.Positive.periodCharge j L u.val.toFun) ∂μ).toReal ≤
          CW * ((j : ℝ) + 1) ^ (p / 2 - 1)) :
    ∀ (j : ℕ) (L : ℝ) (hL : 1 ≤ L) (ν : ProbabilityMeasure (SmoothPeriodic L)),
      IsFourierCanonicalLimit β L (lt_of_lt_of_le one_pos hL)
        (ν : Measure (SmoothPeriodic L)) → ∀ x : ℝ,
      (∫⁻ u, ENNReal.ofReal
        ((b ^ (2 * j) / ((j.factorial : ℝ) ^ p * ((j : ℝ) + 1) ^ a)) *
          density j u.val.toFun x)
        ∂(ν : Measure (SmoothPeriodic L))) ≤
        ENNReal.ofReal CW * ENNReal.ofReal (((j : ℝ) + 1) ^ (p / 2 - 1 - a)) := by
  have hFP08 := NlsGge.Signed.Periodic.canonical_nls_invariant
  intro j L hL ν hν x
  let w := b ^ (2 * j) / ((j.factorial : ℝ) ^ p * ((j : ℝ) + 1) ^ a)
  have hw : 0 ≤ w := div_nonneg (pow_nonneg hb.le _) (mul_nonneg
    (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _))
  let P : Measure (SmoothPeriodic L) := ν
  let Q : ℝ≥0∞ := ∫⁻ u, ENNReal.ofReal (periodCharge j L u.val.toFun)
    ∂(ν : Measure (SmoothPeriodic L))
  have hcharge : Q < ⊤ ∧ factorialWeight p b j / L * Q.toReal ≤
      CW * ((j : ℝ) + 1) ^ (p / 2 - 1) := hbound j L hL ν hν
  have hFlow : PeriodicLawsConditional.FlowStatement := actual_nls_flow_interface
  have hmean : (∫⁻ u, ENNReal.ofReal (density j u.val.toFun x) ∂P) =
      ENNReal.ofReal (Q.toReal / L) := by
    have hm := periodic_density_mean_eq_of_charge_finite hFP08 hFlow p b hp hb β hβ
      L (lt_of_lt_of_le one_pos hL) ν hν j hcharge.1 0 x
    dsimp only at hm
    rw [periodic_density_lintegral_of_FP08 hFP08 hFlow p b hp hb β hβ L
      (lt_of_lt_of_le one_pos hL) ν hν] at hm
    exact hm
  have hnum := weighted_charge_mean_damping_le p a b L CW j Q.toReal hcharge.2
  change (∫⁻ u, ENNReal.ofReal (w * density j u.val.toFun x) ∂P) ≤ _
  calc
    _ = ENNReal.ofReal w * (∫⁻ u, ENNReal.ofReal (density j u.val.toFun x) ∂P) := by
      simp_rw [ENNReal.ofReal_mul hw]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (w * (Q.toReal / L)) := by
      rw [hmean, ENNReal.ofReal_mul hw]
    _ ≤ ENNReal.ofReal (CW * ((j : ℝ) + 1) ^ (p / 2 - 1 - a)) :=
      ENNReal.ofReal_le_ofReal hnum
    _ = _ := ENNReal.ofReal_mul hCW

/-- the explicit cell bound `B(CW) = CW · Σ_j (j+1)^{p/2-1-a}` -/
def cellBound (p a CW : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal CW * ∑' j : ℕ, ENNReal.ofReal (((j : ℝ) + 1) ^ (p / 2 - 1 - a))

theorem cellBound_lt_top (p a CW : ℝ) (ha : p / 2 < a) : cellBound p a CW < ⊤ := by
  have hsum : Summable (fun j : ℕ => ((j : ℝ) + 1) ^ (p / 2 - 1 - a)) := by
    have hh := Real.summable_nat_rpow.mpr (show p / 2 - 1 - a < -1 by linarith only [ha])
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hh
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hsum.tsum_ofReal_lt_top

/-- `static_expected_cell_bound` with the bound explicit -/
theorem cell_bound_of_charge (p a b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (β : ℕ → ℝ) (hβ : IsAdmissible p b β) (CW : ℝ) (hCW : 0 ≤ CW)
    (hbound : ∀ (j : ℕ) (L : ℝ) (hL : 1 ≤ L) (μ : Measure (SmoothPeriodic L)),
      CP7FP01Probe.IsFourierCanonicalLimit β L (lt_of_lt_of_le one_pos hL) μ →
      (∫⁻ u, ENNReal.ofReal (NlsGge.Hierarchy.Positive.periodCharge j L u.val.toFun) ∂μ) < ⊤ ∧
      factorialWeight p b j / L *
        (∫⁻ u, ENNReal.ofReal (NlsGge.Hierarchy.Positive.periodCharge j L u.val.toFun) ∂μ).toReal ≤
          CW * ((j : ℝ) + 1) ^ (p / 2 - 1)) :
    ∀ (L : ℝ) (hL : 1 ≤ L) (ν : ProbabilityMeasure (SmoothPeriodic L)),
      IsFourierCanonicalLimit β L (lt_of_lt_of_le one_pos hL)
        (ν : Measure (SmoothPeriodic L)) → ∀ n : ℤ,
      (∫⁻ u, (∫⁻ x in Set.Icc (n : ℝ) ((n : ℝ) + 1),
        PositiveEnergy.energy p a b u.val x) ∂(ν : Measure (SmoothPeriodic L))) ≤ cellBound p a CW := by
  have hdens := density_mean_le_of_charge p a b hp hb β hβ CW hCW hbound
  intro L hL ν hν n
  have hpoint (x : ℝ) : (∫⁻ u, PositiveEnergy.energy p a b u.val x
      ∂(ν : Measure (SmoothPeriodic L))) ≤ cellBound p a CW := by
    unfold PositiveEnergy.energy
    rw [lintegral_tsum]
    · change _ ≤ ENNReal.ofReal CW * ∑' j : ℕ,
        ENNReal.ofReal (((j : ℝ) + 1) ^ (p / 2 - 1 - a))
      rw [← ENNReal.tsum_mul_left]
      exact ENNReal.tsum_le_tsum fun j => by
        simpa only [PositiveEnergy.weight, ENNReal.ofReal_mul (show 0 ≤ b ^ (2 * j) /
          ((j.factorial : ℝ) ^ p * ((j : ℝ) + 1) ^ a) by positivity)] using hdens j L hL ν hν x
    · intro j
      exact (measurable_const.mul (((LocalizedTightness.continuous_density_eval j).comp
        (continuous_subtype_val.prodMk continuous_const)).measurable.ennreal_ofReal)).aemeasurable
  have hc : Measurable (fun u : SmoothPeriodic L => (u.val : SmoothLocal)) := measurable_subtype_coe
  have h1 : Measurable (fun q : SmoothPeriodic L × ℝ => ((q.1.val : SmoothLocal), q.2)) :=
    (hc.comp measurable_fst).prodMk measurable_snd
  have hm0 := (LocalizedTightness.measurable_energy_eval p a b).comp h1
  have hm : Measurable (fun q : SmoothPeriodic L × ℝ =>
      PositiveEnergy.energy p a b q.1.val q.2) := hm0
  calc
    _ = ∫⁻ x in Set.Icc (n : ℝ) ((n : ℝ) + 1), ∫⁻ u,
        PositiveEnergy.energy p a b u.val x ∂(ν : Measure (SmoothPeriodic L)) :=
      lintegral_lintegral_swap hm.aemeasurable
    _ ≤ ∫⁻ x in Set.Icc (n : ℝ) ((n : ℝ) + 1), cellBound p a CW := lintegral_mono hpoint
    _ = cellBound p a CW := by simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc,
      add_sub_cancel_left, ENNReal.ofReal_one, mul_one]

end NlsGge.Thermodynamic.ST01Static.PR07U

namespace NlsGge.Pressure.PR07
open NlsGge.Signed.Periodic.CP7FP01Probe

/-- PR-07 conjunct (3), with the periodic views written as pushforwards -/
theorem pr07_cell_energy (t : FiniteTiltParameters) (K : Set (Fin t.d → ℝ)) (hK : IsCompact K) :
    ∀ a : ℝ, t.p / 2 < a → ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ θ ∈ K, ∀ n : ℤ,
      (∀ (L : ℝ) (hL : 0 < L), 1 ≤ L →
        ∫⁻ u, (∫⁻ x in Set.Icc (n : ℝ) ((n : ℝ) + 1), ∑' j : ℕ,
            NlsGge.InfiniteVolume.PositiveEnergy.weight t.p a t.b j * ENNReal.ofReal (density j u.toFun x))
          ∂((finiteTiltLaw' t θ L hL).map (fun u : SmoothPeriodic L => u.val)) ≤ C) ∧
      ∫⁻ u, (∫⁻ x in Set.Icc (n : ℝ) ((n : ℝ) + 1), ∑' j : ℕ,
            NlsGge.InfiniteVolume.PositiveEnergy.weight t.p a t.b j * ENNReal.ofReal (density j u.toFun x))
          ∂(finiteTiltLineLaw t θ : Measure SmoothLocal) ≤ C := by
  intro a ha
  obtain ⟨BS, η, hσ⟩ := t.reference_convex
  obtain ⟨CW, hCW, hb⟩ := NlsGge.Signed.Periodic.FP06ChainD1.mo01_holds.2 t.p t.b t.p_gt_two t.b_pos
    t.referenceCoefficients BS η hσ (corrDeg t) _ (isCompact_corrVec_image t K hK)
  refine ⟨NlsGge.Thermodynamic.ST01Static.PR07U.cellBound t.p a CW,
    NlsGge.Thermodynamic.ST01Static.PR07U.cellBound_lt_top t.p a CW ha, fun θ hθ n => ?_⟩
  have hbθ : ∀ (j : ℕ) (L : ℝ) (hL : 1 ≤ L) (μ : Measure (SmoothPeriodic L)),
      CP7FP01Probe.IsFourierCanonicalLimit (finiteTiltCoefficients t θ) L (lt_of_lt_of_le one_pos hL) μ →
      (∫⁻ u, ENNReal.ofReal (NlsGge.Hierarchy.Positive.periodCharge j L u.val.toFun) ∂μ) < ⊤ ∧
      factorialWeight t.p t.b j / L *
        (∫⁻ u, ENNReal.ofReal (NlsGge.Hierarchy.Positive.periodCharge j L u.val.toFun) ∂μ).toReal ≤
          CW * ((j : ℝ) + 1) ^ (t.p / 2 - 1) := by
    intro j L hL μ hμ
    exact hb (corrVec t θ) ⟨θ, hθ, rfl⟩ j L hL μ (by convert hμ using 2; exact corrected_eq t θ)
  have hper := NlsGge.Thermodynamic.ST01Static.PR07U.cell_bound_of_charge t.p a t.b t.p_gt_two t.b_pos
    (finiteTiltCoefficients t θ) (finiteTiltCoefficients_admissible t θ) CW hCW hbθ
  have hperL : ∀ (L : ℝ) (hL : 0 < L), 1 ≤ L →
      ∫⁻ u, (∫⁻ x in Set.Icc (n : ℝ) ((n : ℝ) + 1), PositiveEnergy.energy t.p a t.b u x)
        ∂((finiteTiltLaw' t θ L hL).map (fun u : SmoothPeriodic L => u.val)) ≤
        NlsGge.Thermodynamic.ST01Static.PR07U.cellBound t.p a CW := by
    intro L hL hL1
    rw [lintegral_map (NlsGge.Thermodynamic.LocalizedTightness.measurable_integrated_energy t.p a t.b _) measurable_subtype_coe]
    exact hper L hL1 ⟨finiteTiltLaw' t θ L hL, finiteTiltLaw'_isProbability t θ L hL⟩
      (finiteTiltLaw'_isFourierCanonicalLimit t θ L hL) n
  refine ⟨hperL, ?_⟩
  refine NlsGge.Specification.P4SP06d.cellEnergy_le_of_tendsto t.b_pos t.p a n _ (seqView t θ)
    (finiteTiltLineLaw t θ) (seqView_tendsto t θ) (Eventually.of_forall fun k => ?_)
  rw [seqView_coe]
  exact hperL _ _ (by have := k.cast_nonneg (α := ℝ); linarith)

end NlsGge.Pressure.PR07



-- ===== p4-pr07 INLINE p4-pr07/s3/PR07Tight.lean 360f877b8a5910b1b2ffb51f54355b0fab96f3e03beca6e538f9b416b880974c =====

/-!
C^∞(ℝ;ℂ), periodic fields extended periodically.  Source route (06_pressure_parameters.tex:56-68):
(i) choose thresholds r_N from the common moment bound of conjunct (1) (m = N, R = N, q = 1) and Markov, with
budgets δ 2^{-(N+1)}; (ii) the set where all derivatives of order ≤ N are bounded by r_N on [-N,N] for every N lies
in a compact set: each jet lies in a pointwise-bounded, equicontinuous (next-derivative Lipschitz bound, mean value
theorem) closed family, compact by Arzelà–Ascoli (`ArzelaAscoli.isCompact_of_equicontinuous`), the product is
compact (Tychonoff), and the jet map is a closed embedding (T's `isClosed_range_localJetMap`; the smooth topology is
induced by the jets) — this replaces the source's explicit diagonal subsequence by the same Arzelà–Ascoli content;
(iii) the union bound gives mass ≤ δ < ε outside. Single index N enumerates the (n, m) pairs of the source. -/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Pressure.PR07

open MeasureTheory Filter Topology NlsGge.Signed NlsGge.InfiniteVolume NlsGge.Signed.Periodic
open scoped ENNReal NNReal

/-- the whole line as the domain subtype of the jets -/
abbrev Xℝ : Set ℝ := ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ)

/-- the bound/Lipschitz family for jet order `k` with thresholds `ρ` -/
def jetFam (ρ : ℕ → ℝ) (k : ℕ) : Set (Xℝ → ℂ) :=
  {g | ∀ N : ℕ, k + 1 ≤ N → ∀ x y : Xℝ, |x.1| ≤ N → |y.1| ≤ N →
    ‖g x‖ ≤ ρ N ∧ ‖g x - g y‖ ≤ ρ N * |x.1 - y.1|}

/-- the threshold index used at a point -/
def idxAt (k : ℕ) (x : ℝ) : ℕ := ⌈|x|⌉₊ + k + 2

theorem le_idxAt (k : ℕ) (x : ℝ) : |x| + 1 ≤ (idxAt k x : ℝ) := by
  unfold idxAt
  have := Nat.le_ceil |x|
  push_cast
  have hk := k.cast_nonneg (α := ℝ)
  linarith

/-- uniform modulus of continuity on `jetFam` -/
theorem jetFam_modulus (ρ : ℕ → ℝ) (k : ℕ) (x₀ : Xℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g ∈ jetFam ρ k, ∀ x : Xℝ, dist x x₀ < δ → dist (g x₀) (g x) < ε := by
  set N := idxAt k x₀.1
  refine ⟨min 1 (ε / (|ρ N| + 1)), lt_min one_pos (by positivity), fun g hg x hx => ?_⟩
  have hN := le_idxAt k x₀.1
  have hkN : k + 1 ≤ N := by unfold N idxAt; omega
  rw [Subtype.dist_eq, Real.dist_eq] at hx
  have hx1 : |x.1 - x₀.1| < 1 := lt_of_lt_of_le hx (min_le_left _ _)
  have hx2 : |x.1 - x₀.1| < ε / (|ρ N| + 1) := lt_of_lt_of_le hx (min_le_right _ _)
  have habs0 : |x₀.1| ≤ N := by linarith
  have habs1 : |x.1| ≤ N := by
    have := abs_sub_abs_le_abs_sub x.1 x₀.1
    linarith
  have hb := (hg N hkN x₀ x habs0 habs1).2
  rw [dist_eq_norm]
  calc ‖g x₀ - g x‖ ≤ ρ N * |x₀.1 - x.1| := hb
    _ ≤ |ρ N| * |x.1 - x₀.1| := by
        rw [abs_sub_comm]
        exact mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)
    _ ≤ |ρ N| * (ε / (|ρ N| + 1)) := mul_le_mul_of_nonneg_left hx2.le (abs_nonneg _)
    _ < ε := by
        rw [mul_div_assoc']
        rw [div_lt_iff₀ (by positivity)]
        nlinarith [abs_nonneg (ρ N)]

theorem continuous_of_jetFam (ρ : ℕ → ℝ) (k : ℕ) (g : Xℝ → ℂ) (hg : g ∈ jetFam ρ k) : Continuous g := by
  rw [Metric.continuous_iff]
  intro x₀ ε hε
  obtain ⟨δ, hδ, hmod⟩ := jetFam_modulus ρ k x₀ ε hε
  exact ⟨δ, hδ, fun x hx => by rw [dist_comm]; exact hmod g hg x hx⟩

theorem isClosed_jetFam (ρ : ℕ → ℝ) (k : ℕ) : IsClosed (jetFam ρ k) := by
  have : jetFam ρ k = ⋂ N : ℕ, ⋂ (_ : k + 1 ≤ N), ⋂ x : Xℝ, ⋂ y : Xℝ, ⋂ (_ : |x.1| ≤ N),
      ⋂ (_ : |y.1| ≤ N), ({g : Xℝ → ℂ | ‖g x‖ ≤ ρ N} ∩ {g | ‖g x - g y‖ ≤ ρ N * |x.1 - y.1|}) := by
    ext g
    simp only [jetFam, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_inter_iff]
  rw [this]
  refine isClosed_iInter fun N => isClosed_iInter fun _ => isClosed_iInter fun x =>
    isClosed_iInter fun y => isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
  exact (isClosed_le (continuous_apply x).norm continuous_const).inter
    (isClosed_le ((continuous_apply x).sub (continuous_apply y)).norm continuous_const)

theorem isCompact_jetFam (ρ : ℕ → ℝ) (k : ℕ) : IsCompact (jetFam ρ k) := by
  refine (isCompact_univ_pi fun x : Xℝ => isCompact_closedBall (0 : ℂ) (ρ (idxAt k x.1))).of_isClosed_subset
    (isClosed_jetFam ρ k) fun g hg x _ => ?_
  have hN := le_idxAt k x.1
  have hkN : k + 1 ≤ idxAt k x.1 := by unfold idxAt; omega
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (hg _ hkN x x (by linarith [abs_nonneg x.1]) (by linarith [abs_nonneg x.1])).1

/-- the continuous jets in `jetFam`, compact in the compact-open topology (Arzelà–Ascoli) -/
def jetFamC (ρ : ℕ → ℝ) (k : ℕ) : Set C(Xℝ, ℂ) := {f | (f : Xℝ → ℂ) ∈ jetFam ρ k}

theorem isCompact_jetFamC (ρ : ℕ → ℝ) (k : ℕ) : IsCompact (jetFamC ρ k) := by
  apply ArzelaAscoli.isCompact_of_equicontinuous
  · have himg : ContinuousMap.toFun '' jetFamC ρ k = jetFam ρ k := by
      ext g
      constructor
      · rintro ⟨f, hf, rfl⟩
        exact hf
      · intro hg
        exact ⟨⟨g, continuous_of_jetFam ρ k g hg⟩, hg, rfl⟩
    rw [himg]
    exact isCompact_jetFam ρ k
  · intro x₀
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    obtain ⟨δ, hδ, hmod⟩ := jetFam_modulus ρ k x₀ ε hε
    filter_upwards [Metric.ball_mem_nhds x₀ hδ] with x hx
    intro f
    exact hmod _ f.2 x hx

/-- the compact set of fields whose jets all lie in the families -/
def tightSet (ρ : ℕ → ℝ) : Set SmoothLocal :=
  SmoothField.localJetMap ⊤ ⁻¹' Set.pi Set.univ (jetFamC ρ)

theorem isCompact_tightSet (ρ : ℕ → ℝ) : IsCompact (tightSet ρ) := by
  have hind : Topology.IsInducing (SmoothField.localJetMap (⊤ : TopologicalSpace.Opens ℝ)) := ⟨rfl⟩
  exact hind.isCompact_preimage (SmoothField.isClosed_range_localJetMap ⊤)
    (isCompact_univ_pi fun k => isCompact_jetFamC ρ k)

/-- every field with the derivative bounds lies in `tightSet` (mean value theorem for the Lipschitz part) -/
theorem mem_tightSet (ρ : ℕ → ℝ) (u : SmoothLocal)
    (hu : ∀ N : ℕ, ∀ m ≤ N, ∀ x ∈ Set.Icc (-(N : ℝ)) N, ‖iteratedDeriv m u.toFun x‖ ≤ ρ N) :
    u ∈ tightSet ρ := by
  intro k _
  intro N hN x y hx hy
  have hxI : x.1 ∈ Set.Icc (-(N : ℝ)) N := abs_le.mp hx
  have hyI : y.1 ∈ Set.Icc (-(N : ℝ)) N := abs_le.mp hy
  refine ⟨hu N k (by omega) x.1 hxI, ?_⟩
  have hder : ∀ z ∈ Set.Icc (-(N : ℝ)) N, HasDerivWithinAt (iteratedDeriv k u.toFun)
      (iteratedDeriv (k + 1) u.toFun z) (Set.Icc (-(N : ℝ)) N) z := fun z _ =>
    (SmoothField.hasDerivAt_localJet ⊤ u k (by simp)).hasDerivWithinAt
  have hbd : ∀ z ∈ Set.Icc (-(N : ℝ)) N, ‖iteratedDeriv (k + 1) u.toFun z‖ ≤ ρ N := fun z hz =>
    hu N (k + 1) hN z hz
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hbd (convex_Icc _ _) hyI hxI
  rw [Real.norm_eq_abs] at h
  exact h

theorem nnnorm_le_toReal {z : ℂ} {r : ℝ≥0∞} (hr : r ≠ ⊤) (h : (‖z‖₊ : ℝ≥0∞) ≤ r) : ‖z‖ ≤ r.toReal := by
  have := (ENNReal.toReal_le_toReal ENNReal.coe_ne_top hr).mpr h
  simpa using this

theorem continuous_deriv_eval (k : ℕ) (x : ℝ) :
    Continuous (fun u : SmoothLocal => iteratedDeriv k u.toFun x) := by
  have h : Continuous (fun v : SmoothLocal => (v.jet k) ⟨x, by simp⟩) :=
    (continuous_eval_const (⟨x, by simp⟩ : Xℝ)).comp (SmoothField.continuous_jet k)
  simpa [SmoothField.jet] using h

/-- PR-07 conjunct (4), with the periodic views written as pushforwards -/
theorem pr07_tight (t : FiniteTiltParameters) (K : Set (Fin t.d → ℝ)) (hK : IsCompact K) :
    IsTightMeasureSet ({ν : Measure SmoothLocal | ∃ θ ∈ K, ∃ (L : ℝ) (hL : 0 < L), 1 ≤ L ∧
        ν = (finiteTiltLaw' t θ L hL).map (fun u : SmoothPeriodic L => u.val)} ∪
      {ν : Measure SmoothLocal | ∃ θ ∈ K, ν = (finiteTiltLineLaw t θ : Measure SmoothLocal)}) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨δ, hδ0, hδε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
  choose C hCtop hC using fun N : ℕ => pr07_smooth_moments t K hK N (N : ℝ) 1 one_pos
  let b : ℕ → ℝ≥0∞ := fun N => (δ : ℝ≥0∞) * 2⁻¹ ^ (N + 1)
  have hb0 : ∀ N, b N ≠ 0 := fun N =>
    mul_ne_zero (by exact_mod_cast hδ0.ne') (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top))
  have hbtop : ∀ N, b N ≠ ⊤ := fun N =>
    ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr two_ne_zero))
  let r : ℕ → ℝ≥0∞ := fun N => (C N + 1) / b N
  have hC1top : ∀ N, C N + 1 ≠ ⊤ := fun N => ENNReal.add_ne_top.mpr ⟨(hCtop N).ne, ENNReal.one_ne_top⟩
  have hC10 : ∀ N, C N + 1 ≠ 0 := fun N => by simp
  have hrtop : ∀ N, r N ≠ ⊤ := fun N => (ENNReal.div_lt_top (hC1top N) (hb0 N)).ne
  have hr0 : ∀ N, r N ≠ 0 := fun N => (ENNReal.div_pos_iff.mpr ⟨hC10 N, hbtop N⟩).ne'
  let Sup : ℕ → SmoothLocal → ℝ≥0∞ := fun N u =>
    ⨆ k ∈ Finset.range (N + 1), ⨆ x ∈ Set.Icc (-(N : ℝ)) N, (‖iteratedDeriv k u.toFun x‖₊ : ℝ≥0∞)
  let E : ℕ → Set SmoothLocal := fun N => {u | r N < Sup N u}
  have hEopen : ∀ N, IsOpen (E N) := by
    intro N
    have : E N = ⋃ k ∈ Finset.range (N + 1), ⋃ x ∈ Set.Icc (-(N : ℝ)) N,
        {u : SmoothLocal | r N < (‖iteratedDeriv k u.toFun x‖₊ : ℝ≥0∞)} := by
      ext u
      simp only [E, Sup, Set.mem_setOf_eq, Set.mem_iUnion, lt_iSup_iff, exists_prop]
    rw [this]
    refine isOpen_biUnion fun k _ => isOpen_biUnion fun x _ => ?_
    exact isOpen_lt continuous_const
      (ENNReal.continuous_coe.comp (continuous_deriv_eval k x).nnnorm)
  -- the compact set
  let ρ : ℕ → ℝ := fun N => (r N).toReal
  refine ⟨tightSet ρ, isCompact_tightSet ρ, fun ν hν => ?_⟩
  have hsub : (tightSet ρ)ᶜ ⊆ ⋃ N, E N := by
    intro u hu
    by_contra hnot
    apply hu
    refine mem_tightSet ρ u fun N m hm x hx => ?_
    have hnE : ¬ (r N < Sup N u) := fun h => hnot (Set.mem_iUnion.mpr ⟨N, h⟩)
    have h1 : (‖iteratedDeriv m u.toFun x‖₊ : ℝ≥0∞) ≤
        ⨆ y ∈ Set.Icc (-(N : ℝ)) N, (‖iteratedDeriv m u.toFun y‖₊ : ℝ≥0∞) :=
      le_iSup₂ (f := fun y (_ : y ∈ Set.Icc (-(N : ℝ)) (N : ℝ)) =>
        (‖iteratedDeriv m u.toFun y‖₊ : ℝ≥0∞)) x hx
    have h2 : (⨆ y ∈ Set.Icc (-(N : ℝ)) N, (‖iteratedDeriv m u.toFun y‖₊ : ℝ≥0∞)) ≤ Sup N u :=
      le_iSup₂ (f := fun k (_ : k ∈ Finset.range (N + 1)) =>
        ⨆ y ∈ Set.Icc (-(N : ℝ)) N, (‖iteratedDeriv k u.toFun y‖₊ : ℝ≥0∞)) m
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
    have hle : (‖iteratedDeriv m u.toFun x‖₊ : ℝ≥0∞) ≤ r N := (h1.trans h2).trans (not_lt.mp hnE)
    exact nnnorm_le_toReal (hrtop N) hle
  have hEb : ∀ N, ν (E N) ≤ b N := by
    intro N
    have hint : ∫⁻ u, Sup N u ∂ν ≤ C N := by
      rcases hν with ⟨θ, hθ, L, hL, hL1, rfl⟩ | ⟨θ, hθ, rfl⟩
      · simpa only [ENNReal.rpow_one] using (hC N θ hθ).1 L hL hL1
      · simpa only [ENNReal.rpow_one] using (hC N θ hθ).2
    have hmark : ν (E N) * r N ≤ C N + 1 := by
      calc ν (E N) * r N = ∫⁻ u, (E N).indicator (fun _ => r N) u ∂ν := by
            rw [lintegral_indicator_const (hEopen N).measurableSet, mul_comm]
        _ ≤ ∫⁻ u, Sup N u ∂ν := lintegral_mono fun u => by
            by_cases hu : u ∈ E N
            · rw [Set.indicator_of_mem hu]; exact le_of_lt hu
            · rw [Set.indicator_of_notMem hu]; exact bot_le
        _ ≤ C N := hint
        _ ≤ C N + 1 := le_self_add
    have h := (ENNReal.le_div_iff_mul_le (Or.inl (hr0 N)) (Or.inl (hrtop N))).mpr hmark
    rwa [ENNReal.div_div_cancel (hC10 N) (hC1top N)] at h
  have hsum : ∑' N : ℕ, b N = δ := by
    have hg : ∑' N : ℕ, (2⁻¹ : ℝ≥0∞) ^ (N + 1) = 1 := by
      simp_rw [pow_succ']
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv,
        ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
    simp only [b]
    rw [ENNReal.tsum_mul_left, hg, mul_one]
  calc ν (tightSet ρ)ᶜ ≤ ν (⋃ N, E N) := measure_mono hsub
    _ ≤ ∑' N, ν (E N) := measure_iUnion_le _
    _ ≤ ∑' N, b N := ENNReal.tsum_le_tsum hEb
    _ = δ := hsum
    _ ≤ ε := hδε.le

end NlsGge.Pressure.PR07

-- ===== p12-pr07/PR07Defs.lean.txt =====
set_option autoImplicit false
noncomputable section

namespace NlsGge.Pressure

open MeasureTheory Filter Topology NlsGge.Signed NlsGge.Hierarchy.Positive NlsGge.InfiniteVolume NlsGge.Signed.Periodic
open scoped ENNReal

/-- `μ_{θ,L}` extended periodically: its law on the local smooth field space `C^∞(ℝ;ℂ)` (probe helper; `u ↦ u.val` is measurable, so the pushforward is genuine). -/
def periodicTiltLineView (t : FiniteTiltParameters) (θ : Fin t.d → ℝ) (L : ℝ) (hL : 0 < L) :
    ProbabilityMeasure SmoothLocal :=
  ProbabilityMeasure.map ⟨finiteTiltLaw' t θ L hL, finiteTiltLaw'_isProbability t θ L hL⟩
    (fun u : SmoothPeriodic L => u.val)

/-- The marginal of a law on `C^∞(ℝ;ℂ)` on a patch `U` (`(r_U)_* P`; same measure as `patchRestriction P U`; restriction is continuous, hence Borel). -/
def patchMarginal (P : ProbabilityMeasure SmoothLocal) (U : TopologicalSpace.Opens ℝ) :
    ProbabilityMeasure (SmoothField U) :=
  P.map (SmoothField.restrict (le_top : U ≤ ⊤))

/-- R41 N2: `patchMarginal` is the frozen `patchRestriction` (same measure, definitionally). -/
theorem patchMarginal_eq_patchRestriction (P : ProbabilityMeasure SmoothLocal) (U : TopologicalSpace.Opens ℝ) :
    (patchMarginal P U : Measure (SmoothField U)) = NlsGge.Specification.patchRestriction (P : Measure SmoothLocal) U :=
  rfl

end NlsGge.Pressure

end

-- ===== p12-pr07/PR07AsmTail.lean.txt (clause (5) inserted verbatim) =====
/-!
review required.  No source statement is changed and no hypothesis is added: every input of the D-29 chain is
realized here by the concrete objects of DEF-FINITE-TILT (exported API only: `fixedReferencePartition`,
`finiteTiltLaw'`, `finiteTiltLineLaw`; `finiteTiltPotential` is not named).
* `hFfin_of_tilt`: the D-29/M2 finiteness hypothesis is `fixedReferencePartition_lt_top` (definitional bridge;
  P2 PR-08 B1/B2').
* `tiltLaw_finiteTiltLaw'`: `finiteTiltLaw' t θ L hL` satisfies the D-29 predicate `TiltLaw` (probability; finite
  Gaussian integral; density form with `c = Z⁻¹`; FP-01 law of the admissible `β' = finiteTiltCoefficients t θ`).
* `tiltLaw_eq`: by `tiltLaw_unique`, every `TiltLaw` law at `(θ, L)` IS `finiteTiltLaw' t θ L hL`.
* `pr07_hcell`: the D-29 hypothesis `hcell` for `a = s·p` (`s > 1/2`), from PR-07 conjunct (3) (`pr07_cell_energy`).
* `pr07_patch_modulus`: PR-07 conjunct (5), statement text verbatim from the v2 PR-07 block, witness `dblMod md`
  (periodic laws via `le_dblMod`; line laws via `modulus_of_eventual_modulus` along `seqView`, ST-02 weak
  convergence `seqView_tendsto` from `finiteTiltLineLaw_spec`). ===== -/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Pressure

namespace PR07Asm

open MeasureTheory Filter Topology Set NlsGge.Signed NlsGge.Hierarchy.Positive NlsGge.InfiniteVolume NlsGge.Signed.Periodic
open scoped ENNReal

/-- the D-29/M2 finiteness input (`hFfin`) at the fixed reference is the TiltZ finiteness of `Z^S_{θ,L}` -/
theorem hFfin_of_tilt (t : FiniteTiltParameters) (θ : Fin t.d → ℝ) (L : ℝ) (hL : 0 < L) :
    ∫⁻ u, NlsGge.Specification.PR08Support.tiltedDensity t.physicalCoefficients t.a₀ t.a₂ t.indices θ L u
      ∂(physicalGaussianLaw t.p t.b t.p_gt_two t.b_pos (physicalCorrection t.physicalCoefficients t.a₀ t.a₂)
        t.reference_convex L hL) < ⊤ :=
  fixedReferencePartition_lt_top t θ L hL

/-- `μ_{θ,L} = finiteTiltLaw' t θ L hL` is a tilted circle law in the sense of D-29 -/
theorem tiltLaw_finiteTiltLaw' (t : FiniteTiltParameters) (θ : Fin t.d → ℝ) (L : ℝ) (hL : 0 < L) :
    NlsGge.Specification.PR07Support.TiltLaw t.p_gt_two t.b_pos t.physicalCoefficients t.reference_convex
      t.indices θ L hL (finiteTiltLaw' t θ L hL) :=
  ⟨finiteTiltLaw'_isProbability t θ L hL, hFfin_of_tilt t θ L hL,
    ⟨(fixedReferencePartition t θ L hL)⁻¹, rfl⟩,
    ⟨finiteTiltCoefficients t θ, finiteTiltCoefficients_admissible t θ,
      finiteTiltLaw'_isFourierCanonicalLimit t θ L hL⟩⟩

/-- every tilted circle law at `(θ, L)` is `finiteTiltLaw' t θ L hL` -/
theorem tiltLaw_eq (t : FiniteTiltParameters) (θ : Fin t.d → ℝ) (L : ℝ) (hL : 0 < L)
    (μ : Measure (SmoothPeriodic L))
    (hμ : NlsGge.Specification.PR07Support.TiltLaw t.p_gt_two t.b_pos t.physicalCoefficients t.reference_convex
      t.indices θ L hL μ) : μ = finiteTiltLaw' t θ L hL :=
  NlsGge.Specification.PR07Support.tiltLaw_unique t.p_gt_two t.b_pos t.physicalCoefficients t.reference_convex
    t.indices θ L hL μ _ hμ (tiltLaw_finiteTiltLaw' t θ L hL)

/-- the D-29 cell-energy hypothesis `hcell` at `a = s·p`, uniformly for `θ ∈ K` (PR-07 conjunct (3)) -/
theorem pr07_hcell (t : FiniteTiltParameters) (K : Set (Fin t.d → ℝ)) (hK : IsCompact K) (s : ℝ)
    (hs : 1 / 2 < s) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ θ ∈ K, ∀ (L : ℝ) (hL : 0 < L), 1 ≤ L → ∀ μ : Measure (SmoothPeriodic L),
      NlsGge.Specification.PR07Support.TiltLaw t.p_gt_two t.b_pos t.physicalCoefficients t.reference_convex
        t.indices θ L hL μ → ∀ q : ℤ,
        (∫⁻ u, (∫⁻ x in Set.Icc (q : ℝ) ((q : ℝ) + 1), PositiveEnergy.energy t.p (s * t.p) t.b u x)
          ∂(μ.map (fun u : SmoothPeriodic L => u.val))) ≤ C := by
  have hp := t.p_gt_two
  have ha : t.p / 2 < s * t.p := by nlinarith
  obtain ⟨C, hC, h⟩ := PR07.pr07_cell_energy t K hK (s * t.p) ha
  refine ⟨C, hC, fun θ hθ L hL hL1 μ hμ q => ?_⟩
  rw [tiltLaw_eq t θ L hL μ hμ]
  exact (h θ hθ q).1 L hL hL1

/-- the fixed local S-Gaussian of the patch is a probability (the proof term of the v2 statement) -/
theorem isProbability_patchReference (t : FiniteTiltParameters) (U : TopologicalSpace.Opens ℝ) :
    IsProbabilityMeasure (NlsGge.Specification.LocalGaussianReference t.p t.b t.p_gt_two t.b_pos
      t.referenceCoefficients t.reference_convex U (NlsGge.Specification.canonicalPatchPeriod U)
      (NlsGge.Specification.canonicalPatchPeriod_pos U)) := by
  unfold NlsGge.Specification.LocalGaussianReference
  exact (Measure.isProbabilityMeasure_map_iff
    ((SmoothField.continuous_restrict (le_top : U ≤ ⊤)).measurable.comp measurable_subtype_coe).aemeasurable).2
    (NlsGge.Specification.SonnetBR3.isProbabilityMeasure_physicalGaussianLaw _ _ _ _ _ _ _ _)

/-- a coordinate bound on the compact parameter set -/
theorem exists_coord_bound (t : FiniteTiltParameters) (K : Set (Fin t.d → ℝ)) (hK : IsCompact K) :
    ∃ Θ : ℝ, ∀ θ ∈ K, ∀ ℓ, |θ ℓ| ≤ Θ := by
  obtain ⟨Θ, hΘ⟩ := hK.isBounded.exists_norm_le
  refine ⟨Θ, fun θ hθ ℓ => ?_⟩
  have h := norm_le_pi_norm θ ℓ
  rw [Real.norm_eq_abs] at h
  exact h.trans (hΘ θ hθ)

/-- **PR-07 conjunct (5)** (statement text verbatim from the v2 PR-07 block). -/
theorem pr07_patch_modulus (t : FiniteTiltParameters) (K : Set (Fin t.d → ℝ)) (hK : IsCompact K) :
    (∀ U : TopologicalSpace.Opens ℝ, Bornology.IsBounded (U : Set ℝ) →
      ∃ (md : ℝ → ℝ) (L₀ : ℝ), NlsGge.Probability.IsMutualACModulus md ∧ ∀ θ ∈ K,
        (∀ (L : ℝ) (hL : 0 < L), L₀ ≤ L →
          @NlsGge.Probability.MutualACModulus _ _ (patchMarginal (periodicTiltLineView t θ L hL) U : Measure (SmoothField U))
            (NlsGge.Specification.LocalGaussianReference t.p t.b t.p_gt_two t.b_pos t.referenceCoefficients
              t.reference_convex U (NlsGge.Specification.canonicalPatchPeriod U)
              (NlsGge.Specification.canonicalPatchPeriod_pos U)) _ (by
              unfold NlsGge.Specification.LocalGaussianReference
              exact (Measure.isProbabilityMeasure_map_iff
                ((SmoothField.continuous_restrict (le_top : U ≤ ⊤)).measurable.comp measurable_subtype_coe).aemeasurable).2
                (NlsGge.Specification.SonnetBR3.isProbabilityMeasure_physicalGaussianLaw _ _ _ _ _ _ _ _)) md) ∧
        @NlsGge.Probability.MutualACModulus _ _ (patchMarginal (finiteTiltLineLaw t θ) U : Measure (SmoothField U))
          (NlsGge.Specification.LocalGaussianReference t.p t.b t.p_gt_two t.b_pos t.referenceCoefficients
              t.reference_convex U (NlsGge.Specification.canonicalPatchPeriod U)
              (NlsGge.Specification.canonicalPatchPeriod_pos U)) _ (by
              unfold NlsGge.Specification.LocalGaussianReference
              exact (Measure.isProbabilityMeasure_map_iff
                ((SmoothField.continuous_restrict (le_top : U ≤ ⊤)).measurable.comp measurable_subtype_coe).aemeasurable).2
                (NlsGge.Specification.SonnetBR3.isProbabilityMeasure_physicalGaussianLaw _ _ _ _ _ _ _ _)) md) := by
  intro U hU
  obtain ⟨Θ, hKθ⟩ := exists_coord_bound t K hK
  have hσ : 1 < NlsGge.Specification.SonnetBR3.sigmaStar t.p :=
    (NlsGge.Specification.SonnetBR3.sigmaStar_bounds t.p_gt_two).1
  obtain ⟨additional, F, ⟨A⟩⟩ := NlsGge.Thermodynamic.ST02Conditional.exists_admissible_exteriorFamily hσ
  have hp := t.p_gt_two
  have hp0 : (0 : ℝ) < t.p := by linarith
  have hinv : 1 / t.p < 1 / 2 := by
    rw [div_lt_div_iff₀ hp0 (by norm_num)]
    linarith
  set s : ℝ := (1 / 2 + (1 - 1 / t.p)) / 2 with hs
  have hs₁ : 1 / 2 < s := by rw [hs]; linarith
  have hs₂ : s < 1 - 1 / t.p := by rw [hs]; linarith
  obtain ⟨md, L₀, hmd, h⟩ := NlsGge.Specification.PR07Support.tilted_patch_modulus
    NlsGge.Specification.SP05Final.sp09_lane t.p_gt_two t.b_pos t.physicalCoefficients t.reference_convex
    t.indices Θ K hKθ F A s hs₁ hs₂ (pr07_hcell t K hK s hs₁) U hU
  haveI hΓ := isProbability_patchReference t U
  refine ⟨NlsGge.Specification.PR07Support.dblMod md, L₀,
    NlsGge.Specification.PR07Support.isMutualACModulus_dblMod hmd, fun θ hθ => ⟨fun L hL hLL => ?_, ?_⟩⟩
  · -- periodic laws: `μ_{θ,L}` is the unique tilted law; `md ≤ dblMod md`
    unfold NlsGge.Probability.MutualACModulus NlsGge.Probability.UniformMutualAC
    refine ⟨NlsGge.Specification.PR07Support.isMutualACModulus_dblMod hmd, fun _ D hD => ?_⟩
    obtain ⟨h1, h2⟩ := h θ hθ L hL hLL (finiteTiltLaw' t θ L hL) (tiltLaw_finiteTiltLaw' t θ L hL) D hD
    have i2 : (NlsGge.Specification.LocalGaussianReference t.p t.b t.p_gt_two t.b_pos t.referenceCoefficients
        t.reference_convex U (NlsGge.Specification.canonicalPatchPeriod U)
        (NlsGge.Specification.canonicalPatchPeriod_pos U)).real D ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨measureReal_nonneg, measureReal_le_one⟩
    have i3 : (patchMarginal (periodicTiltLineView t θ L hL) U : Measure (SmoothField U)).real D ∈
        Set.Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
    exact ⟨h1.trans (NlsGge.Specification.PR07Support.le_dblMod hmd i2),
      h2.trans (NlsGge.Specification.PR07Support.le_dblMod hmd i3)⟩
  · -- line law: weak-limit passage along `L_k = k + 1` (ST-02), quantitative portmanteau
    unfold NlsGge.Probability.MutualACModulus NlsGge.Probability.UniformMutualAC
    refine ⟨NlsGge.Specification.PR07Support.isMutualACModulus_dblMod hmd, fun _ D hD => ?_⟩
    have hev : ∀ᶠ k in atTop, ∀ D : Set (SmoothField U), MeasurableSet D →
        (((PR07.seqView t θ k : ProbabilityMeasure SmoothLocal) : Measure SmoothLocal).map
            (SmoothField.restrict (le_top : U ≤ ⊤))).real D ≤
          md ((NlsGge.Specification.LocalGaussianReference t.p t.b t.p_gt_two t.b_pos t.referenceCoefficients
            t.reference_convex U (NlsGge.Specification.canonicalPatchPeriod U)
            (NlsGge.Specification.canonicalPatchPeriod_pos U)).real D) ∧
        (NlsGge.Specification.LocalGaussianReference t.p t.b t.p_gt_two t.b_pos t.referenceCoefficients
            t.reference_convex U (NlsGge.Specification.canonicalPatchPeriod U)
            (NlsGge.Specification.canonicalPatchPeriod_pos U)).real D ≤
          md ((((PR07.seqView t θ k : ProbabilityMeasure SmoothLocal) : Measure SmoothLocal).map
            (SmoothField.restrict (le_top : U ≤ ⊤))).real D) := by
      refine Filter.eventually_atTop.2 ⟨⌈L₀⌉₊, fun k hk D' hD' => ?_⟩
      have hLk : L₀ ≤ (k : ℝ) + 1 := by
        have h1 := Nat.le_ceil L₀
        have h2 : (⌈L₀⌉₊ : ℝ) ≤ k := by exact_mod_cast hk
        linarith
      exact h θ hθ ((k : ℝ) + 1) (by positivity) hLk _ (tiltLaw_finiteTiltLaw' t θ _ _) D' hD'
    exact NlsGge.Specification.PR07Support.modulus_of_eventual_modulus (PR07.seqView_tendsto t θ)
      (SmoothField.continuous_restrict (le_top : U ≤ ⊤)) _ hmd hev D hD

end PR07Asm

end NlsGge.Pressure

end

-- ===== PR0723Statements_v2.lean 10cbd3a0 header + PR-07 block, `sorry` replaced by asm_proof.lean.txt =====
set_option autoImplicit false
noncomputable section

namespace NlsGge.Pressure

open MeasureTheory Filter Topology Set NlsGge.Signed NlsGge.Hierarchy.Positive NlsGge.InfiniteVolume NlsGge.Signed.Periodic
open scoped ENNReal

/-- Formal statement. -/
theorem compact_parameter_static_bounds (t : FiniteTiltParameters) (K : Set (Fin t.d → ℝ)) (hK : IsCompact K) :
    -- common local smooth moments (every order m, radius R, power q)
    (∀ (m : ℕ) (R q : ℝ), 0 < q → ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ θ ∈ K,
      (∀ (L : ℝ) (hL : 0 < L), 1 ≤ L →
        ∫⁻ u, (⨆ k ∈ Finset.range (m + 1), ⨆ x ∈ Set.Icc (-R) R, (‖iteratedDeriv k u.toFun x‖₊ : ℝ≥0∞)) ^ q
          ∂(periodicTiltLineView t θ L hL : Measure SmoothLocal) ≤ C) ∧
      ∫⁻ u, (⨆ k ∈ Finset.range (m + 1), ⨆ x ∈ Set.Icc (-R) R, (‖iteratedDeriv k u.toFun x‖₊ : ℝ≥0∞)) ^ q
          ∂(finiteTiltLineLaw t θ : Measure SmoothLocal) ≤ C) ∧
    -- common local differential-polynomial moments (every fixed test, every power)
    (∀ (O : LocalPolynomialObservable) (q : ℝ), 0 < q → ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ θ ∈ K,
      (∀ (L : ℝ) (hL : 0 < L), 1 ≤ L →
        ∫⁻ u, (‖O.eval u‖₊ : ℝ≥0∞) ^ q ∂(periodicTiltLineView t θ L hL : Measure SmoothLocal) ≤ C) ∧
      ∫⁻ u, (‖O.eval u‖₊ : ℝ≥0∞) ^ q ∂(finiteTiltLineLaw t θ : Measure SmoothLocal) ≤ C) ∧
    -- one common completed positive expected-cell energy bound, weights ω_j/(j+1)^a, for each a > p/2
    (∀ a : ℝ, t.p / 2 < a → ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ θ ∈ K, ∀ n : ℤ,
      (∀ (L : ℝ) (hL : 0 < L), 1 ≤ L →
        ∫⁻ u, (∫⁻ x in Set.Icc (n : ℝ) ((n : ℝ) + 1), ∑' j : ℕ,
            NlsGge.InfiniteVolume.PositiveEnergy.weight t.p a t.b j * ENNReal.ofReal (density j u.toFun x))
          ∂(periodicTiltLineView t θ L hL : Measure SmoothLocal) ≤ C) ∧
      ∫⁻ u, (∫⁻ x in Set.Icc (n : ℝ) ((n : ℝ) + 1), ∑' j : ℕ,
            NlsGge.InfiniteVolume.PositiveEnergy.weight t.p a t.b j * ENNReal.ofReal (density j u.toFun x))
          ∂(finiteTiltLineLaw t θ : Measure SmoothLocal) ≤ C) ∧
    -- tightness on C^∞(ℝ;ℂ) (periodic fields extended periodically)
    IsTightMeasureSet ({ν : Measure SmoothLocal | ∃ θ ∈ K, ∃ (L : ℝ) (hL : 0 < L), 1 ≤ L ∧
        ν = (periodicTiltLineView t θ L hL : Measure SmoothLocal)} ∪
      {ν : Measure SmoothLocal | ∃ θ ∈ K, ν = (finiteTiltLineLaw t θ : Measure SmoothLocal)}) ∧
    -- each fixed bounded patch: one common mutual AC modulus with the fixed local S-Gaussian, for the line laws and
    -- all sufficiently large periods
    (∀ U : TopologicalSpace.Opens ℝ, Bornology.IsBounded (U : Set ℝ) →
      ∃ (md : ℝ → ℝ) (L₀ : ℝ), NlsGge.Probability.IsMutualACModulus md ∧ ∀ θ ∈ K,
        (∀ (L : ℝ) (hL : 0 < L), L₀ ≤ L →
          @NlsGge.Probability.MutualACModulus _ _ (patchMarginal (periodicTiltLineView t θ L hL) U : Measure (SmoothField U))
            (NlsGge.Specification.LocalGaussianReference t.p t.b t.p_gt_two t.b_pos t.referenceCoefficients
              t.reference_convex U (NlsGge.Specification.canonicalPatchPeriod U)
              (NlsGge.Specification.canonicalPatchPeriod_pos U)) _ (by
              unfold NlsGge.Specification.LocalGaussianReference
              exact (Measure.isProbabilityMeasure_map_iff
                ((SmoothField.continuous_restrict (le_top : U ≤ ⊤)).measurable.comp measurable_subtype_coe).aemeasurable).2
                (NlsGge.Specification.SonnetBR3.isProbabilityMeasure_physicalGaussianLaw _ _ _ _ _ _ _ _)) md) ∧
        @NlsGge.Probability.MutualACModulus _ _ (patchMarginal (finiteTiltLineLaw t θ) U : Measure (SmoothField U))
          (NlsGge.Specification.LocalGaussianReference t.p t.b t.p_gt_two t.b_pos t.referenceCoefficients
              t.reference_convex U (NlsGge.Specification.canonicalPatchPeriod U)
              (NlsGge.Specification.canonicalPatchPeriod_pos U)) _ (by
              unfold NlsGge.Specification.LocalGaussianReference
              exact (Measure.isProbabilityMeasure_map_iff
                ((SmoothField.continuous_restrict (le_top : U ≤ ⊤)).measurable.comp measurable_subtype_coe).aemeasurable).2
                (NlsGge.Specification.SonnetBR3.isProbabilityMeasure_physicalGaussianLaw _ _ _ _ _ _ _ _)) md) := by
  exact ⟨PR07.pr07_smooth_moments t K hK, PR07.pr07_polynomial_moments t K hK, PR07.pr07_cell_energy t K hK,
    PR07.pr07_tight t K hK, PR07Asm.pr07_patch_modulus t K hK⟩

/-- p12-pr07 pin: the clause-(5) text of the v2 PR-07 block (verbatim) is the fifth conjunct of the final theorem. -/
example (t : FiniteTiltParameters) (K : Set (Fin t.d → ℝ)) (hK : IsCompact K) :
    (∀ U : TopologicalSpace.Opens ℝ, Bornology.IsBounded (U : Set ℝ) →
      ∃ (md : ℝ → ℝ) (L₀ : ℝ), NlsGge.Probability.IsMutualACModulus md ∧ ∀ θ ∈ K,
        (∀ (L : ℝ) (hL : 0 < L), L₀ ≤ L →
          @NlsGge.Probability.MutualACModulus _ _ (patchMarginal (periodicTiltLineView t θ L hL) U : Measure (SmoothField U))
            (NlsGge.Specification.LocalGaussianReference t.p t.b t.p_gt_two t.b_pos t.referenceCoefficients
              t.reference_convex U (NlsGge.Specification.canonicalPatchPeriod U)
              (NlsGge.Specification.canonicalPatchPeriod_pos U)) _ (by
              unfold NlsGge.Specification.LocalGaussianReference
              exact (Measure.isProbabilityMeasure_map_iff
                ((SmoothField.continuous_restrict (le_top : U ≤ ⊤)).measurable.comp measurable_subtype_coe).aemeasurable).2
                (NlsGge.Specification.SonnetBR3.isProbabilityMeasure_physicalGaussianLaw _ _ _ _ _ _ _ _)) md) ∧
        @NlsGge.Probability.MutualACModulus _ _ (patchMarginal (finiteTiltLineLaw t θ) U : Measure (SmoothField U))
          (NlsGge.Specification.LocalGaussianReference t.p t.b t.p_gt_two t.b_pos t.referenceCoefficients
              t.reference_convex U (NlsGge.Specification.canonicalPatchPeriod U)
              (NlsGge.Specification.canonicalPatchPeriod_pos U)) _ (by
              unfold NlsGge.Specification.LocalGaussianReference
              exact (Measure.isProbabilityMeasure_map_iff
                ((SmoothField.continuous_restrict (le_top : U ≤ ⊤)).measurable.comp measurable_subtype_coe).aemeasurable).2
                (NlsGge.Specification.SonnetBR3.isProbabilityMeasure_physicalGaussianLaw _ _ _ _ _ _ _ _)) md)
  := (compact_parameter_static_bounds t K hK).2.2.2.2

end NlsGge.Pressure

end
end
end
end
