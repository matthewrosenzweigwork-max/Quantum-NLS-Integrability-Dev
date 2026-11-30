import Mathlib
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Data.Finset.Preimage
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Topology.MetricSpace.Polish
import NlsGge.Analysis.RegularizedDeterminant.Det2
import NlsGge.Analysis.RegularizedDeterminant.Det2Product
import NlsGge.Analysis.RegularizedDeterminant.RealHilbertSchmidt
import NlsGge.Atomic.G1.G1034
import NlsGge.Atomic.G6.G6024Sup2Core
import NlsGge.Atomic.G6.G6026SupCore
import NlsGge.Atomic.KST.KST065
import NlsGge.Atomic.LIB.LIB002
import NlsGge.Atomic.PhysicalSobolev
import NlsGge.Atomic.X.X006
import NlsGge.Birkhoff.BirkhoffAPI38
import NlsGge.Birkhoff.BirkhoffInput38
import NlsGge.Birkhoff.F01Determinant38c
import NlsGge.Birkhoff.F01Determinant38d
import NlsGge.Birkhoff.S01Equivariance38
import NlsGge.Birkhoff.S01Translation38
import NlsGge.Birkhoff.S04Moments38
import NlsGge.Birkhoff.W08Compact38b
import NlsGge.Birkhoff.W09Approx38b
import NlsGge.Bootstrap
import NlsGge.Definitions.PilotInterfaces
import NlsGge.Final.CanonicalStaticLaw
import NlsGge.Final.HI.Final
import NlsGge.Final.HI.HI0506
import NlsGge.Final.HI.PathLaw
import NlsGge.Final.HI.PeriodicConstruction
import NlsGge.Final.Moments.MO02
import NlsGge.Final.Moments.MO04
import NlsGge.Final.NS.PathLaw
import NlsGge.Final.PR.Chain
import NlsGge.Final.PR.PR07
import NlsGge.Final.PR.PR08
import NlsGge.Final.Roots.FP14Root
import NlsGge.Hierarchy.A01Spectral38
import NlsGge.Hierarchy.Positive.Coercivity
import NlsGge.Hierarchy.Positive.Definitions
import NlsGge.Hierarchy.Positive.Densities
import NlsGge.Hierarchy.Positive.DerivativePlacements
import NlsGge.Hierarchy.Positive.JacobiIdentity
import NlsGge.Hierarchy.Positive.WordMajorant
import NlsGge.Hierarchy.RiccatiSmoothPeriodicSobolevCarrierFromFourierDecayRecovery30Third
import NlsGge.InfiniteVolume.Analysis.GevreyCutoffs
import NlsGge.InfiniteVolume.Fields.GaussianLocalizationDefinitions
import NlsGge.InfiniteVolume.Fields.LocalObservables
import NlsGge.InfiniteVolume.Fields.LocalSpaces
import NlsGge.InfiniteVolume.Fields.LocalSpacesFourierHelpers
import NlsGge.InfiniteVolume.Fields.LocalSpacesPolishHelpers
import NlsGge.InfiniteVolume.Fields.LocalSpacesWeightedPolishCircle
import NlsGge.InfiniteVolume.Fields.LogGaussianSupportLocalization
import NlsGge.InfiniteVolume.Fields.LogWeighted
import NlsGge.InfiniteVolume.Fields.Smooth
import NlsGge.InfiniteVolume.Fields.SmoothMetric
import NlsGge.InfiniteVolume.Fields.SmoothTopology
import NlsGge.InfiniteVolume.Fields.Weighted
import NlsGge.InfiniteVolume.Hierarchy.Action
import NlsGge.InfiniteVolume.Hierarchy.Classes
import NlsGge.InfiniteVolume.Hierarchy.Domain
import NlsGge.InfiniteVolume.Hierarchy.DomainInverse
import NlsGge.InfiniteVolume.Hierarchy.Energy
import NlsGge.InfiniteVolume.Hierarchy.FiniteTimeUniqueness
import NlsGge.InfiniteVolume.Hierarchy.Generators
import NlsGge.InfiniteVolume.Hierarchy.GeneratorsAssembly
import NlsGge.InfiniteVolume.Hierarchy.GeneratorsVariationalPeriodic
import NlsGge.InfiniteVolume.Hierarchy.Interpolation
import NlsGge.InfiniteVolume.Hierarchy.LocalizationHamiltonian
import NlsGge.InfiniteVolume.Hierarchy.LocalizationSobolev
import NlsGge.InfiniteVolume.Hierarchy.LocalizationTail
import NlsGge.InfiniteVolume.Hierarchy.LocalizationTime2
import NlsGge.InfiniteVolume.Hierarchy.PathSpaces
import NlsGge.InfiniteVolume.Hierarchy.PeriodicNormalForm
import NlsGge.InfiniteVolume.Hierarchy.PeriodicNormalFormBridge
import NlsGge.InfiniteVolume.Hierarchy.SobolevEmbedCLM
import NlsGge.InfiniteVolume.Hierarchy.TemporalBoxAssembly
import NlsGge.InfiniteVolume.Hierarchy.TemporalEnergy
import NlsGge.InfiniteVolume.Hierarchy.TemporalEnergyEstimates
import NlsGge.InfiniteVolume.Hierarchy.TemporalJetBounds
import NlsGge.InfiniteVolume.Hierarchy.TemporalMixedRegularity
import NlsGge.InfiniteVolume.Hierarchy.TemporalPolynomialEvolution
import NlsGge.InfiniteVolume.Hierarchy.TemporalRiccatiEvolution
import NlsGge.InfiniteVolume.Hierarchy.Trajectory
import NlsGge.InfiniteVolume.Hierarchy.UniquenessHI01
import NlsGge.InfiniteVolume.Moments.MO01Root
import NlsGge.InfiniteVolume.Moments.MO13Interface
import NlsGge.InfiniteVolume.Nls.BorelClasses
import NlsGge.InfiniteVolume.Nls.Classes
import NlsGge.InfiniteVolume.Nls.Domain
import NlsGge.InfiniteVolume.Nls.Flow
import NlsGge.InfiniteVolume.Nls.LocalNorms
import NlsGge.InfiniteVolume.Nls.Localization
import NlsGge.InfiniteVolume.Nls.PathSpaces
import NlsGge.InfiniteVolume.Nls.PathSpacesTopology
import NlsGge.InfiniteVolume.Nls.PeriodicLawsFlowConditional
import NlsGge.InfiniteVolume.Nls.TrajectoryConvergenceReduction
import NlsGge.InfiniteVolume.PositiveEnergy.Comparison.FiniteDomain
import NlsGge.InfiniteVolume.PositiveEnergy.Comparison.Ratios
import NlsGge.InfiniteVolume.PositiveEnergy.Comparison.Spatial
import NlsGge.InfiniteVolume.PositiveEnergy.Definitions
import NlsGge.InfiniteVolume.PositiveEnergy.GaussianCovarianceDiagonalization
import NlsGge.InfiniteVolume.PositiveEnergy.InverseNorms
import NlsGge.InfiniteVolume.PositiveEnergy.LocalizedRemainders
import NlsGge.InfiniteVolume.PositiveEnergy.Windows
import NlsGge.InfiniteVolume.Pressure.ChargeDensity
import NlsGge.InfiniteVolume.Pressure.Definitions
import NlsGge.InfiniteVolume.Pressure.MassAnchor
import NlsGge.InfiniteVolume.Probability.LocalPositiveMeasuresAux
import NlsGge.InfiniteVolume.Specification.CellToCircleAdapter
import NlsGge.InfiniteVolume.Specification.CollarGaussianFragment
import NlsGge.InfiniteVolume.Specification.CommonGaussianCollarKernels
import NlsGge.InfiniteVolume.Specification.EnergyClass
import NlsGge.InfiniteVolume.Specification.Exterior
import NlsGge.InfiniteVolume.Specification.GaussianClass
import NlsGge.InfiniteVolume.Specification.GaussianShiftMixtureMeasurability
import NlsGge.InfiniteVolume.Specification.GaussianShiftMixtures
import NlsGge.InfiniteVolume.Specification.GevreyCore
import NlsGge.InfiniteVolume.Specification.HSACarrierEqualities
import NlsGge.InfiniteVolume.Specification.KernelDefinitions
import NlsGge.InfiniteVolume.Specification.SP01FullAssembly
import NlsGge.InfiniteVolume.Specification.Sp09Final
import NlsGge.Lane.MO03ProofData
import NlsGge.Measure.CountableGaussian
import NlsGge.Measure.FiniteGaussian
import NlsGge.NLS38.ClassicalSolution38
import NlsGge.NLS38.PhaseGroup38
import NlsGge.Probability.CameronMartin
import NlsGge.Probability.ConditionalExpectation
import NlsGge.Probability.Disintegration
import NlsGge.Probability.ForwardMartingale
import NlsGge.Probability.FourierCameronMartin
import NlsGge.Probability.LocalPositiveMeasures
import NlsGge.Probability.MeasureConvergence
import NlsGge.Probability.MeasureUniqueness
import NlsGge.Probability.ProductIntegration
import NlsGge.Probability.RadonNikodym
import NlsGge.Probability.RamerJacobiDivergence
import NlsGge.Probability.ReverseMartingale
import NlsGge.Probability.TotalVariation
import NlsGge.Probability.TotalVariationDefinitions
import NlsGge.Schur.ActualSchurCanonicalAndGapLocal38V1
import NlsGge.Schur.ActualSchurCenterContraction38V1
import NlsGge.Schur.ActualSchurF03Package38V1
import NlsGge.Schur.ActualSchurOwnModeDerivative38V1
import NlsGge.Schur.ActualSchurOwnModeVariation38V1
import NlsGge.Schur.ActualSchurQnRealDerivative38V1
import NlsGge.Schur.ActualSchurRealTypeSymmetry38V1
import NlsGge.Schur.FreeResolvent
import NlsGge.Schur.PhysicalH1ComplexCarrierSchurBridge
import NlsGge.Signed.CovarianceConvolution
import NlsGge.Signed.EnsembleTransportSpectral
import NlsGge.Signed.FiniteGapChart
import NlsGge.Signed.FiniteGapChartDensity
import NlsGge.Signed.FiniteGapLimitEnergy
import NlsGge.Signed.FinitePerturbation
import NlsGge.Signed.FixedChargeReservesConsequences
import NlsGge.Signed.FourierChartIdentification
import NlsGge.Signed.FourierLowChargeTailsProof
import NlsGge.Signed.FourierPartitionBoundPlane
import NlsGge.Signed.GaussianJacobian
import NlsGge.Signed.GaussianJacobianPhysical
import NlsGge.Signed.GaussianSupport
import NlsGge.Signed.GaussianWordDefinitions
import NlsGge.Signed.GaussianWords
import NlsGge.Signed.GaussianWordsContributions
import NlsGge.Signed.GaussianWordsEndpointSelection
import NlsGge.Signed.GaussianWordsIntegrated
import NlsGge.Signed.GaussianWordsJacobiWick
import NlsGge.Signed.GaussianWordsMomentTransport
import NlsGge.Signed.GeneralWeightGalerkin
import NlsGge.Signed.IdentificationDefinitions
import NlsGge.Signed.IdentificationFP05Statement
import NlsGge.Signed.LocalGalerkinFiniteSection
import NlsGge.Signed.PeriodicGaussian
import NlsGge.Signed.PeriodicInvarianceDefinitions
import NlsGge.Signed.PhysicalPeriodDefinitions
import NlsGge.Signed.PhysicalPeriodIdentities
import NlsGge.Signed.PhysicalPeriodScaling
import NlsGge.Signed.ReferenceDefinitions
import NlsGge.Signed.ReferenceIndependenceFP07Uniqueness
import NlsGge.Signed.Retained.Birkhoff
import NlsGge.Signed.Retained.GapGeometry
import NlsGge.Signed.Retained.MomentumTracePeriod
import NlsGge.Signed.Retained.PeriodicNlsFlow
import NlsGge.Signed.Retained.PeriodicNlsFlowUnit
import NlsGge.Signed.Retained.SpectralSourceIdentification
import NlsGge.Signed.ScalarLikelihoodFP09Limits
import NlsGge.Signed.ScalarLikelihoodFP09Weighted
import NlsGge.Signed.ScalarRemainderTails
import NlsGge.Signed.ScalarRemainderTailsCarrier
import NlsGge.Signed.SpectralConvexity
import NlsGge.Signed.StrongIndices
import NlsGge.Signed.SymbolDefinitions
import NlsGge.Signed.SymbolEstimates
import NlsGge.Signed.WeightedBirkhoff
import NlsGge.Sobolev.PhysicalProjection
import NlsGge.Sobolev.SourceEmbeddings
import NlsGge.Sobolev.WeightedHilbert
import NlsGge.Sobolev38.SobolevCarrier38
import NlsGge.Spectral.ActualComplexZsDysonProductHasSumV2
import NlsGge.Spectral.ActualComplexZsFiniteDysonIteratesContinuousV9
import NlsGge.Spectral.ActualFirstMomentE02_38
import NlsGge.Spectral.ActualGapActionContinuityE02_38
import NlsGge.Spectral.ActualGapLabelsAgreeE02_38
import NlsGge.Spectral.ActualLabelledGapActionAllNE02_38
import NlsGge.Spectral.ActualPhysicalUnitDiscriminantNonrealZeroFree32V1
import NlsGge.Spectral.ActualQuasimomentumE02_38
import NlsGge.Spectral.ActualSpectralRemainderE02_38
import NlsGge.Spectral.ActualTraceFormulaE02_38
import NlsGge.ThirdConsultation.G1.Round5
import NlsGge.ThirdConsultation.G6.BirkhoffBasic
import NlsGge.ThirdConsultation.G6.Round5
import NlsGge.ThirdConsultation.G6.SobolevBirkhoff
import NlsGge.ThirdConsultation.G6.SobolevBirkhoffCompat
import NlsGge.ThirdConsultation.G6.SobolevBirkhoffCompatCore
import NlsGge.ThirdConsultation.KO.Basic
import NlsGge.ThirdConsultation.PDE.BirkhoffRaw
import NlsGge.ThirdConsultation.PDE.BirkhoffRealization
import NlsGge.ThirdConsultation.PDE.OneSmoothing
import NlsGge.ThirdConsultation.Sobolev.Round5
import NlsGge.Final.RootsAll

/-! Verified statements for the infinite-volume NLS formalization. -/
set_option autoImplicit false
set_option linter.unusedVariables false

section CP7FT_FP_02
open MeasureTheory
open scoped ContDiff
noncomputable section
namespace NlsGge.Signed.Periodic
end NlsGge.Signed.Periodic
open NlsGge.Pilot NlsGge.GKDefinitionDesign NlsGge.SpectralFoundations
open NlsGge.Hierarchy.Positive NlsGge.Signed
open scoped ENNReal
namespace NlsGge.Signed.Periodic.CP7PhysicalPeriodProbe
end NlsGge.Signed.Periodic.CP7PhysicalPeriodProbe
namespace NlsGge.Signed.Periodic
open CP7PhysicalPeriodProbe
/--
`S = evenSeries σ` a convex reference at `p>2, b>0`, `P` a finitely supported even polynomial
(coefficients `P j` of `r^{2j}`), `L>0`.  Uncertified IN-BIRKHOFF / IN-SPECTRAL-TRACE /
IN-PHYSICAL-PERIOD conclusions are NOT hypotheses. -/
theorem _root_.CP7FinalTarget.FP_02 (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ)
    (hσ : IsConvexReference p b σ) (P : ℕ →₀ ℝ) (L : ℝ) (hL : 0 < L) :
    let β : ℕ → ℝ := fun j => σ j + P j
    -- (a) complete charge series: absolute, locally uniform convergence on every Fourier plane
    (∀ (N : ℕ) (R : ℝ), ∃ M : ℕ → ℝ, Summable M ∧
        ∀ z : Plane N, ∑ i, ‖z i‖ ≤ R → ∀ j : ℕ,
          |β j * periodCharge j L (planeField L N z)| ≤ M j) ∧
      (∀ (N : ℕ) (z : Plane N), Summable fun j : ℕ => β j * periodCharge j L (planeField L N z)) ∧
    -- (a') absolutely on every finite-gap field
      (∀ u : SmoothPeriodic L, NlsGge.ThirdConsultation.finiteGap (unitL2 L u) →
        Summable fun j : ℕ => |β j * periodCharge j L u.val.toFun|) ∧
    -- (b) spectral integral and the lower bound `E_S ≥ η Q_0`, on planes and finite-gap fields
      (∀ u : SmoothPeriodic L,
        ((∃ (N : ℕ) (z : Plane N), u.val.toFun = planeField L N z) ∨
          NlsGge.ThirdConsultation.finiteGap (unitL2 L u)) →
        (∀ j : ℕ, Integrable (fun r : ℝ => r ^ (2 * j)) (spectralMeasure L u) ∧
          ∫ r, r ^ (2 * j) ∂(spectralMeasure L u) = periodCharge j L u.val.toFun) ∧
        Integrable (evenSeries β) (spectralMeasure L u) ∧
        energyOf β L u = ∫ r, evenSeries β r ∂(spectralMeasure L u) ∧
        (∀ B η : ℝ, IsConvexReferenceWith p b σ B η →
          η * periodCharge 0 L u.val.toFun ≤ energyOf σ L u)) ∧
    -- (c) finite Fourier partition integrals: finite and strictly positive
      (∀ N : ℕ, ∃ hE : EnergySummable β L N,
        0 < rawCanonical β L N hE ∧ rawCanonical β L N hE < ⊤) ∧
    -- (c') finite-gap: the chart Φ_L⁻¹ (DEF-FINITE-ENSEMBLES, `FiniteGapChart`) maps active coordinates to smooth
    --      finite-gap fields; the full charge series converges at EVERY chart field (domain witness) BEFORE the
    --      partition integral is formed, and every finite-gap partition integral is finite and strictly positive
      (∀ (Λ : Finset ℤ) (z : Λ → ℂ),
        NlsGge.ThirdConsultation.finiteGap (unitL2 L (NlsGge.Signed.Periodic.FiniteGap.finiteGapChart L hL Λ z))) ∧
      (∀ Λ : Finset ℤ, ∃ hE : NlsGge.Signed.Periodic.FiniteGap.FiniteGapEnergySummable β L hL Λ,
        0 < NlsGge.Signed.Periodic.FiniteGap.finiteGapPartition β L hL Λ hE ∧
        NlsGge.Signed.Periodic.FiniteGap.finiteGapPartition β L hL Λ hE < ⊤)
    := @_root_.NlsGge.Signed.Periodic.full_energy_partitions p b hp hb σ hσ P L hL
end NlsGge.Signed.Periodic
end
end CP7FT_FP_02

section CP7FT_FP_04_2
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction ContDiff
namespace NlsGge.Signed.Periodic
open NlsGge.Signed NlsGge.Pilot NlsGge.GKDefinitionDesign NlsGge.SpectralFoundations NlsGge.Signed.Periodic.FiniteGap
/-- `thm:FP-04`.  `H` is the weighted Birkhoff/Fourier coordinate space `𝓔_s ≅ 𝓕⁻¹𝓔_s` in orthonormal physical
Fourier coefficients, `1/2 < s < 1 − 1/p`. -/
theorem _root_.CP7FinalTarget.FP_04_2 (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ)
    (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L) (s : ℝ) (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p) :
    letI : Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ) :=
      ⟨IsConvexReference.evenSeries_pos (by linarith) hσ⟩
    let coeff : GaussianHilbert (evenSeries σ) L s → ℤ → ℂ :=
      NlsGge.Probability.cmPhysicalCoefficients (evenSeries σ) L s
    ∃ (Γ : Measure (GaussianHilbert (evenSeries σ) L s))
      (ℓ : GaussianHilbert (evenSeries σ) L s →L[ℝ] lp (fun _ : ℤ => ℂ) 2)
      (Ψ : GaussianHilbert (evenSeries σ) L s → GaussianHilbert (evenSeries σ) L s),
      IsProbabilityMeasure Γ ∧ Γ.map coeff = fourierCoordinateLaw (evenSeries σ) L ∧
      (∀ x n, (ℓ x : ℤ → ℂ) n = coeff x n) ∧ Measurable Ψ ∧
      -- Ψ z = physical Fourier coefficients of the physical field Φ_L⁻¹ z (unit class Φ_1⁻¹(√L z))
      (∀ z n, coeff (Ψ z) n = -((Real.sqrt L : ℂ)⁻¹ *
        NlsGge.Birkhoff.fourierSeq38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) (-n))) ∧
      let Rz : GaussianHilbert (evenSeries σ) L s → ℝ := fun z =>
        remainderLFP (evenSeries σ) L (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z))
      let Z : ℝ := ∫ z, Real.exp (-Rz z) ∂Γ
      let μ : Measure (GaussianHilbert (evenSeries σ) L s) :=
        Measure.map Ψ ((ENNReal.ofReal Z)⁻¹ • Γ.withDensity fun z => ENNReal.ofReal (Real.exp (-Rz z)))
      -- the remainder is a genuine nonnegative absolutely convergent sum of interval-integrable gap terms on
      -- Γ-almost every input (established BEFORE its real `tsum` is consumed), and `e^{-Rz}` is integrable
      (∀ᵐ z ∂Γ, (∀ n : ℤ, IntervalIntegrable (fun x => (evenSeries σ (2 * x / L) - evenSeries σ (2 * Real.pi * n / L)) *
            actualGapHeightE02_38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) x) MeasureTheory.volume
          (actualGapLowerAllE02_38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) n)
          (actualGapUpperAllE02_38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) n)) ∧
        Summable (fun n : ℤ => |remainderTermFP (evenSeries σ) L
          (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) n|) ∧ 0 ≤ Rz z) ∧
      Integrable (fun z => Real.exp (-Rz z)) Γ ∧
      -- Z ∈ (0,1] and the integrand is measurable
      (AEMeasurable Rz Γ ∧ 0 < Z ∧ Z ≤ 1) ∧
      -- finite active sets: the embedding of active coordinates into H exists, is determined by its coefficients,
      -- and Ψ∘embedding is the actual finite-gap chart's physical Fourier coefficient sequence
      (∀ Λ : Finset ℤ, (∃ e : (Λ → ℂ) → GaussianHilbert (evenSeries σ) L s,
          ∀ z n, coeff (e z) n = extZeroFun Λ z n) ∧
        ∀ e : (Λ → ℂ) → GaussianHilbert (evenSeries σ) L s, (∀ z n, coeff (e z) n = extZeroFun Λ z n) →
          ∀ z n, coeff (Ψ (e z)) n = smoothFourierCoefficients L (finiteGapChart L hL Λ z) n) ∧
      -- finite normalizers identified with the guarded chart partition: for every finite Λ and every energy-summability
      -- witness, the remainder along the coordinate projection is summable at EVERY input, `e^{-R(Φ⁻¹P_Λ z)}` is
      -- integrable, and `Z^{fg}_{S;S,L,Λ} = ∫ e^{-R(Φ_L⁻¹ P_Λ z)} dΓ(z)` (the spec's rewriting by the energy identity)
      (∀ (Λ : Finset ℤ) (hE : FiniteGapEnergySummable σ L hL Λ),
        (∀ z : GaussianHilbert (evenSeries σ) L s,
          Summable (fun n : ℤ => |remainderTermFP (evenSeries σ) L (physicalInverseBirkhoff ((Real.sqrt L : ℂ) •
            ℓ (weightedRealProjectionContinuous (NlsGge.Probability.cmPhysicalAmbientWeight (evenSeries σ) L s) Λ z))) n|)) ∧
        Integrable (fun z => Real.exp (-Rz (weightedRealProjectionContinuous
          (NlsGge.Probability.cmPhysicalAmbientWeight (evenSeries σ) L s) Λ z))) Γ ∧
        finiteGapRelNorm σ L hL Λ hE = ∫ z, Real.exp (-Rz (weightedRealProjectionContinuous
          (NlsGge.Probability.cmPhysicalAmbientWeight (evenSeries σ) L s) Λ z)) ∂Γ) ∧
      -- every finite-gap energy-summability domain and partition integral is established (finite, positive)
      (∀ Λ : Finset ℤ, ∃ hE : FiniteGapEnergySummable σ L hL Λ,
        0 < finiteGapPartition σ L hL Λ hE ∧ finiteGapPartition σ L hL Λ hE < ⊤) ∧
      -- every increasing finite-gap exhaustion
      (∀ Λ : ℕ → Finset ℤ, Monotone Λ → (∀ n : ℤ, ∃ k, n ∈ Λ k) →
        ∀ (hE : ∀ k, FiniteGapEnergySummable σ L hL (Λ k))
          (hpos : ∀ k, 0 < finiteGapPartition σ L hL (Λ k) (hE k))
          (hfin : ∀ k, finiteGapPartition σ L hL (Λ k) (hE k) < ⊤)
          (e : ∀ k, (Λ k → ℂ) → GaussianHilbert (evenSeries σ) L s),
          (∀ k z n, coeff (e k z) n = extZeroFun (Λ k) z n) →
        Tendsto (fun k => finiteGapRelNorm σ L hL (Λ k) (hE k)) atTop (𝓝 Z) ∧
        (∀ G : BoundedContinuousFunction (GaussianHilbert (evenSeries σ) L s) ℝ,
          Tendsto (fun k => ∫ x, G x ∂(Measure.map (fun z => Ψ (e k z))
              (finiteGapCoordinateMeasure σ L hL (Λ k) (hE k) (hpos k) (hfin k))))
            atTop (𝓝 (∫ x, G x ∂μ))) ∧
        (∀ m : ℕ, 1 ≤ m → ∃ ιm : GaussianHilbert (evenSeries σ) L s →L[ℝ] PeriodicSobolev L m,
          (∀ x n, (show WeightedHilbert (physicalSobolevWeight L m) from ιm x) n = coeff x n) ∧
          ∀ G : BoundedContinuousFunction (PeriodicSobolev L m) ℝ,
            Tendsto (fun k => ∫ x, G (ιm x) ∂(Measure.map (fun z => Ψ (e k z))
                (finiteGapCoordinateMeasure σ L hL (Λ k) (hE k) (hpos k) (hfin k))))
              atTop (𝓝 (∫ x, G (ιm x) ∂μ)))) ∧
      -- uniform positive lower bound over ALL finite active sets
      (∃ c : ℝ, 0 < c ∧ ∀ (Λ : Finset ℤ) (hE : FiniteGapEnergySummable σ L hL Λ),
        c ≤ finiteGapRelNorm σ L hL Λ hE)
    := @_root_.NlsGge.Signed.Periodic.finite_gap_limit p b hp hb σ hσ L hL s hs1 hs2
end NlsGge.Signed.Periodic
end
end CP7FT_FP_04_2

section CP7FT_FP_05
noncomputable section
open MeasureTheory Filter Topology
open NlsGge.Hierarchy.Positive NlsGge.Signed
open scoped ENNReal
namespace NlsGge.Signed.Periodic.CP7FP05Probe
end NlsGge.Signed.Periodic.CP7FP05Probe
namespace NlsGge.Signed.Periodic
open CP7FP05Probe
/--
The reference law/density is characterized by its unperturbed finite approximants;
its existence and those characterizations are conclusions, never hypotheses. -/
theorem _root_.CP7FinalTarget.FP_05
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ)
    (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L) (P : ℕ →₀ ℝ) :
    let S : ℝ → ℝ := evenSeries σ
    let hS : ∀ r : ℝ, 0 < S r := IsConvexReference.evenSeries_pos (by linarith) hσ
    letI : Fact (∀ r : ℝ, 0 < S r) := ⟨hS⟩
    let β : ℕ → ℝ := fun j => σ j + P j
    let γF : Measure (ℤ → ℂ) := fourierCoordinateLaw S L
    let γ : Measure (SmoothPeriodic L) := physicalGaussianLaw p b hp hb σ hσ L hL
    let G : SmoothPeriodic L → ℝ := polynomialCharge P L
    ∃ (hES : ∀ N : ℕ, FourierEnergySummable σ L hL N)
      (hPS : ∀ N : ℕ, 0 < fourierPartition σ L hL N (hES N))
      (hFS : ∀ N : ℕ, fourierPartition σ L hL N (hES N) < ⊤)
      (hEP : ∀ N : ℕ, FourierEnergySummable β L hL N)
      (hPP : ∀ N : ℕ, 0 < fourierPartition β L hL N (hEP N))
      (hFP : ∀ N : ℕ, fourierPartition β L hL N (hEP N) < ⊤)
      (hGS : ∀ Λ : Finset ℤ, FiniteGap.FiniteGapEnergySummable σ L hL Λ)
      (hGPS : ∀ Λ : Finset ℤ, 0 < FiniteGap.finiteGapPartition σ L hL Λ (hGS Λ))
      (hGFS : ∀ Λ : Finset ℤ, FiniteGap.finiteGapPartition σ L hL Λ (hGS Λ) < ⊤)
      (hGP : ∀ Λ : Finset ℤ, FiniteGap.FiniteGapEnergySummable β L hL Λ)
      (hGPP : ∀ Λ : Finset ℤ, 0 < FiniteGap.finiteGapPartition β L hL Λ (hGP Λ))
      (hGFP : ∀ Λ : Finset ℤ, FiniteGap.finiteGapPartition β L hL Λ (hGP Λ) < ⊤),
    let νSF := fun N => fourierLaw σ L hL N (hES N) (hPS N) (hFS N)
    let νPF := fun N => fourierLaw β L hL N (hEP N) (hPP N) (hFP N)
    let νSG := fun Λ => FiniteGap.finiteGapLaw σ L hL Λ (hGS Λ) (hGPS Λ) (hGFS Λ)
    let νPG := fun Λ => FiniteGap.finiteGapLaw β L hL Λ (hGP Λ) (hGPP Λ) (hGFP Λ)
    let ZSF := fun N => (fourierPartition σ L hL N (hES N)).toReal /
      freePartition S hS L hL (modes N)
    let ZPF := fun N => (fourierPartition β L hL N (hEP N)).toReal /
      freePartition S hS L hL (modes N)
    let ZSG := fun Λ => (FiniteGap.finiteGapPartition σ L hL Λ (hGS Λ)).toReal /
      freePartition S hS L hL Λ
    let ZPG := fun Λ => (FiniteGap.finiteGapPartition β L hL Λ (hGP Λ)).toReal /
      freePartition S hS L hL Λ
    ∃ (μS μP : Measure (SmoothPeriodic L)) (fS fP : (ℤ → ℂ) → ℝ),
      IsProbabilityMeasure μS ∧ IsProbabilityMeasure μP ∧
      (∀ N, IsProbabilityMeasure (νSF N) ∧ IsProbabilityMeasure (νPF N)) ∧
      (∀ Λ, IsProbabilityMeasure (νSG Λ) ∧ IsProbabilityMeasure (νPG Λ)) ∧
      Measurable fS ∧ Measurable fP ∧
      (∀ᵐ x ∂γF, 0 < fS x ∧ 0 < fP x) ∧
      Integrable fS γF ∧ Integrable fP γF ∧
      let ZS : ℝ := ∫ x, fS x ∂γF
      let M : ℝ := ∫ u, Real.exp (-G u) ∂μS
      0 < ZS ∧ Integrable (fun u => Real.exp (-G u)) μS ∧ 0 < M ∧
      μS = (ENNReal.ofReal ZS)⁻¹ •
        γ.withDensity (fun u => ENNReal.ofReal (fS (smoothFourierCoefficients L u))) ∧
      μP = (ENNReal.ofReal M)⁻¹ •
        μS.withDensity (fun u => ENNReal.ofReal (Real.exp (-G u))) ∧
      -- This ae identity on actual fields defines the product density on the Gaussian
      -- coordinate law without inventing inverse Fourier behavior off its source domain.
      (∀ᵐ u ∂γ, fP (smoothFourierCoefficients L u) =
        Real.exp (-G u) * fS (smoothFourierCoefficients L u)) ∧
      (∫ x, fP x ∂γF) = ZS * M ∧
      μP.map (smoothFourierCoefficients L) = (ENNReal.ofReal (ZS * M))⁻¹ •
        γF.withDensity (fun x => ENNReal.ofReal (fP x)) ∧
      (∀ N, Integrable (likelihood σ σ L hL N (hES N)) γF ∧
        Integrable (likelihood β σ L hL N (hEP N)) γF) ∧
      Tendsto (fun N => ∫ x, |likelihood σ σ L hL N (hES N) x - fS x| ∂γF)
        atTop (𝓝 0) ∧
      Tendsto (fun N => ∫ x, |likelihood β σ L hL N (hEP N) x - fP x| ∂γF)
        atTop (𝓝 0) ∧
      Tendsto ZSF atTop (𝓝 ZS) ∧ Tendsto ZPF atTop (𝓝 (ZS * M)) ∧
      (∀ Λs : ℕ → Finset ℤ, Monotone Λs → (∀ n : ℤ, ∃ k, n ∈ Λs k) →
        Tendsto (fun k => ZSG (Λs k)) atTop (𝓝 ZS) ∧
        Tendsto (fun k => ZPG (Λs k)) atTop (𝓝 (ZS * M))) ∧
      -- All fixed Sobolev orders, with the genuine embedding of smooth fields.
      (∀ m : ℕ, ∀ H : BoundedContinuousFunction (PeriodicSobolev L m) ℝ,
        Tendsto (fun N => ∫ u, H (physicalSobolevEmbedding L hL m u) ∂νSF N)
          atTop (𝓝 (∫ u, H (physicalSobolevEmbedding L hL m u) ∂μS)) ∧
        Tendsto (fun N => ∫ u, H (physicalSobolevEmbedding L hL m u) ∂νPF N)
          atTop (𝓝 (∫ u, H (physicalSobolevEmbedding L hL m u) ∂μP)) ∧
        ∀ Λs : ℕ → Finset ℤ, Monotone Λs → (∀ n : ℤ, ∃ k, n ∈ Λs k) →
          Tendsto (fun k => ∫ u, H (physicalSobolevEmbedding L hL m u) ∂νSG (Λs k))
            atTop (𝓝 (∫ u, H (physicalSobolevEmbedding L hL m u) ∂μS)) ∧
          Tendsto (fun k => ∫ u, H (physicalSobolevEmbedding L hL m u) ∂νPG (Λs k))
            atTop (𝓝 (∫ u, H (physicalSobolevEmbedding L hL m u) ∂μP))) ∧
      -- Weighted laws live on the actual weighted space, and every pushforward is pinned.
      (∀ s : ℝ, 1 / 2 < s → s < 1 - 1 / p →
        ∃ (ρS ρP : Measure (GaussianHilbert S L s))
          (ρSF ρPF : ℕ → Measure (GaussianHilbert S L s))
          (ρSG ρPG : Finset ℤ → Measure (GaussianHilbert S L s)),
          IsProbabilityMeasure ρS ∧ IsProbabilityMeasure ρP ∧
          ρS.map (NlsGge.Probability.cmPhysicalCoefficients S L s) =
            μS.map (smoothFourierCoefficients L) ∧
          ρP.map (NlsGge.Probability.cmPhysicalCoefficients S L s) =
            μP.map (smoothFourierCoefficients L) ∧
          (∀ N, IsProbabilityMeasure (ρSF N) ∧ IsProbabilityMeasure (ρPF N) ∧
            (ρSF N).map (NlsGge.Probability.cmPhysicalCoefficients S L s) =
              (νSF N).map (smoothFourierCoefficients L) ∧
            (ρPF N).map (NlsGge.Probability.cmPhysicalCoefficients S L s) =
              (νPF N).map (smoothFourierCoefficients L)) ∧
          (∀ Λ, IsProbabilityMeasure (ρSG Λ) ∧ IsProbabilityMeasure (ρPG Λ) ∧
            (ρSG Λ).map (NlsGge.Probability.cmPhysicalCoefficients S L s) =
              (νSG Λ).map (smoothFourierCoefficients L) ∧
            (ρPG Λ).map (NlsGge.Probability.cmPhysicalCoefficients S L s) =
              (νPG Λ).map (smoothFourierCoefficients L)) ∧
          ∀ H : BoundedContinuousFunction (GaussianHilbert S L s) ℝ,
            Tendsto (fun N => ∫ x, H x ∂ρSF N) atTop (𝓝 (∫ x, H x ∂ρS)) ∧
            Tendsto (fun N => ∫ x, H x ∂ρPF N) atTop (𝓝 (∫ x, H x ∂ρP)) ∧
            ∀ Λs : ℕ → Finset ℤ, Monotone Λs → (∀ n : ℤ, ∃ k, n ∈ Λs k) →
              Tendsto (fun k => ∫ x, H x ∂ρSG (Λs k)) atTop (𝓝 (∫ x, H x ∂ρS)) ∧
              Tendsto (fun k => ∫ x, H x ∂ρPG (Λs k)) atTop (𝓝 (∫ x, H x ∂ρP))) ∧
      -- UI is a tail-integral statement because the reference measures vary with cutoff.
      (∀ q : ℝ, 0 < q →
        let w : SmoothPeriodic L → ℝ := fun u => Real.exp (q * |G u|)
        Integrable w μS ∧
        (∀ N, Integrable w (νSF N)) ∧ (∀ Λ, Integrable w (νSG Λ)) ∧
        (∃ C : ℝ, (∫ u, w u ∂μS) ≤ C ∧
          (∀ N, (∫ u, w u ∂νSF N) ≤ C) ∧ (∀ Λ, (∫ u, w u ∂νSG Λ) ≤ C)) ∧
        (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
          (∀ N, (∫ u in {u | R < w u}, w u ∂νSF N) ≤ ε) ∧
          (∀ Λ, (∫ u in {u | R < w u}, w u ∂νSG Λ) ≤ ε)))
    := @_root_.NlsGge.Signed.Periodic.finite_polynomial_tilt p b hp hb σ hσ L hL P
end NlsGge.Signed.Periodic
end
end CP7FT_FP_05

section CP7FT_FP_07
noncomputable section
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Hierarchy.Positive NlsGge.Signed
open scoped ENNReal ContDiff
namespace NlsGge.Signed.Periodic.CP7FP07Probe
end NlsGge.Signed.Periodic.CP7FP07Probe
namespace NlsGge.Signed.Periodic
open CP7FP07Probe
/-- FP-07 source target: both reference constructions exist, are full Fourier limits,
and agree with each other and with the unique law characterized by FP-01. -/
theorem _root_.CP7FinalTarget.FP_07 :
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
    := _root_.NlsGge.Signed.Periodic.reference_independent_law
end NlsGge.Signed.Periodic
end
end CP7FT_FP_07

section CP7FT_FP_08
noncomputable section
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Hierarchy.Positive NlsGge.Signed
open scoped ENNReal ContDiff
namespace NlsGge.Signed.Periodic.CP7FP08Probe
end NlsGge.Signed.Periodic.CP7FP08Probe
namespace NlsGge.Signed.Periodic
open CP7FP08Probe
/-- Formal statement. -/
theorem _root_.CP7FinalTarget.FP_08 :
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
      (∀ α : ℝ, Measurable (phaseRotate L α) ∧ μ.map (phaseRotate L α) = μ)
    := _root_.NlsGge.Signed.Periodic.canonical_nls_invariant
end NlsGge.Signed.Periodic
end
end CP7FT_FP_08

section CP7FT_FP_09_2
noncomputable section
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Hierarchy.Positive NlsGge.Signed
namespace NlsGge.Signed.Periodic.CP7FP09Probe
end NlsGge.Signed.Periodic.CP7FP09Probe
namespace NlsGge.Signed.Periodic
open CP7FP09Probe
/-- Formal statement. -/
theorem _root_.CP7FinalTarget.FP_09_2
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (β : ℕ → ℝ) (hβ : IsAdmissible p b β)
    (L : ℝ) (hL : 0 < L) (a₀ a₂ : ℝ) (ha₀ : 0 ≤ a₀) (ha₂ : 0 ≤ a₂)
    (hσ : IsConvexReference p b (physicalCorrection β a₀ a₂))
    (s : ℝ) (hs₁ : 1 / 2 < s) (hs₂ : s < 1 - 1 / p) :
    let σ := physicalCorrection β a₀ a₂
    let w := convexSobolevWeight (lt_trans two_pos hp) hσ s
    let γ := physicalGaussianLaw p b hp hb σ hσ L hL
    -- All scalar sums are formed only after this produced absolute-convergence witness.
    ∃ hV : ∀ c : WeightedCircle w L,
        Summable (fun j : ℕ => |σ j * remainderOn w L j c|),
      -- Genuine derivative integrals, before using their values in the remainder.
      (∀ (c : WeightedCircle w L) (j : ℕ),
        IntervalIntegrable (fun x => ‖iteratedDeriv j (fourierSeriesTsum L (c : ℤ → ℂ)) x‖ ^ 2)
          volume 0 L) ∧
      Continuous (scalarOnDomain w L σ hV) ∧
      -- Existence of the common-Gaussian L¹ limit is asserted, not assumed.
      ∃ (hE : ∀ N : ℕ, FourierEnergySummable β L hL N) (f : SmoothPeriodic L → ℝ),
        Measurable f ∧ (∀ u, 0 < f u) ∧ Integrable f γ ∧
        (∀ N : ℕ, Integrable (liftedFourierDensity β σ L hL N (hE N)) γ) ∧
        Tendsto (fun N : ℕ => ∫ u, |liftedFourierDensity β σ L hL N (hE N) u - f u| ∂γ)
          atTop (𝓝 0) ∧
        -- An actual weighted representative, with exact smooth realization; no off-domain scalar value.
        (∀ᵐ u ∂γ, ∃ c : WeightedCircle w L,
          smoothFromCoefficients (lt_trans two_pos hp) hb hσ s hL c = u ∧
          f u = Real.exp (-scalarOnDomain w L σ hV c +
            a₀ * periodCharge 0 L u.val.toFun + a₂ * periodCharge 1 L u.val.toFun)) ∧
        -- The identity identifies ANY L¹ representative with this same scalar likelihood.
        (∀ g : SmoothPeriodic L → ℝ, Integrable g γ →
          Tendsto (fun N : ℕ => ∫ u, |liftedFourierDensity β σ L hL N (hE N) u - g u| ∂γ)
            atTop (𝓝 0) → g =ᵐ[γ] f)
    := @_root_.NlsGge.Signed.Periodic.scalar_likelihood_identity p b hp hb β hβ L hL a₀ a₂ ha₀ ha₂ hσ s hs₁ hs₂
end NlsGge.Signed.Periodic
end
end CP7FT_FP_09_2

section CP7FT_FP_10
noncomputable section
open MeasureTheory NlsGge.InfiniteVolume NlsGge.Signed
open scoped ENNReal
namespace NlsGge.Signed.Periodic.CP7FP10Probe
end NlsGge.Signed.Periodic.CP7FP10Probe
namespace NlsGge.Signed.Periodic
open CP7FP10Probe
/-- Formal statement. -/
theorem _root_.CP7FinalTarget.FP_10 :
    ∀ (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (S : ℝ → ℝ) (cS CS : ℝ) (hcS : 0 < cS)
      (hlow : ∀ r, cS * factorialSymbol p b r ≤ S r) (hup : ∀ r, S r ≤ CS * factorialSymbol p b r)
      (B : ℝ) (a : ℕ → ℝ), (∀ j, 0 ≤ a j) → (∀ j, a j ≤ B * factorialWeight p b j) →
      ∀ s : ℝ, 1 / 2 < s → s < 1 - 1 / p →
      -- (1) absolute scalar tails, uniformly in L ≥ 1 and on norm balls, with all Fourier projections
      (∀ M : ℝ, ∀ ε : ℝ, 0 < ε → ∃ J₀ : ℕ, ∀ J : ℕ, J₀ ≤ J → ∀ L : ℝ, 1 ≤ L →
        ∀ c : WeightedCircle (sobolevWeight S (symbol_pos hp hcS hlow) s) L, ‖c‖ ≤ M →
          (∑' j : ℕ, (if J < j then ENNReal.ofReal
              (a j * |remainderOn (sobolevWeight S (symbol_pos hp hcS hlow) s) L j c|) else 0)
            ≤ ENNReal.ofReal ε) ∧
          ∀ N : ℕ, ∑' j : ℕ, (if J < j then ENNReal.ofReal
              (a j * |remainderOn (sobolevWeight S (symbol_pos hp hcS hlow) s) L j
                (NlsGge.Pilot.weightedProjection _ (NlsGge.Pilot.symmetricModes N) c)|) else 0)
            ≤ ENNReal.ofReal ε) ∧
      -- (2) every R_{j,L} is real Fréchet differentiable on X
      (∀ L : ℝ, 0 < L → ∀ (j : ℕ) (c : WeightedCircle (sobolevWeight S (symbol_pos hp hcS hlow) s) L),
        DifferentiableAt ℝ (remainderOn (sobolevWeight S (symbol_pos hp hcS hlow) s) L j) c) ∧
      -- (2') absolute common-direction derivative tails (same h in every summand), with all Fourier projections
      (∀ M : ℝ, ∀ ε : ℝ, 0 < ε → ∃ J₀ : ℕ, ∀ J : ℕ, J₀ ≤ J → ∀ L : ℝ, 1 ≤ L →
        ∀ c h : WeightedCircle (sobolevWeight S (symbol_pos hp hcS hlow) s) L, ‖c‖ ≤ M → ‖h‖ ≤ 1 →
          (∑' j : ℕ, (if J < j then ENNReal.ofReal
              (a j * |fderiv ℝ (remainderOn (sobolevWeight S (symbol_pos hp hcS hlow) s) L j) c h|) else 0)
            ≤ ENNReal.ofReal ε) ∧
          ∀ N : ℕ, ∑' j : ℕ, (if J < j then ENNReal.ofReal
              (a j * |fderiv ℝ (remainderOn (sobolevWeight S (symbol_pos hp hcS hlow) s) L j)
                (NlsGge.Pilot.weightedProjection _ (NlsGge.Pilot.symmetricModes N) c)
                (NlsGge.Pilot.weightedProjection _ (NlsGge.Pilot.symmetricModes N) h)|) else 0)
            ≤ ENNReal.ofReal ε) ∧
      -- (3) summed remainder: finite (summable), real entire, value and first derivative bounded on balls uniformly in L ≥ 1
      (∀ κ : ℕ → ℝ, (∀ j, |κ j| ≤ a j) →
        (∀ L : ℝ, 0 < L → ∀ c : WeightedCircle (sobolevWeight S (symbol_pos hp hcS hlow) s) L,
          Summable (fun j : ℕ => κ j * remainderOn (sobolevWeight S (symbol_pos hp hcS hlow) s) L j c)) ∧
        (∀ L : ℝ, 0 < L → ∃ P : FormalMultilinearSeries ℝ
            (WeightedCircle (sobolevWeight S (symbol_pos hp hcS hlow) s) L) ℝ,
          HasFPowerSeriesOnBall (summedRemainder (sobolevWeight S (symbol_pos hp hcS hlow) s) L κ) P 0 ⊤) ∧
        (∀ M : ℝ, ∃ K : ℝ, ∀ L : ℝ, 1 ≤ L →
          ∀ c : WeightedCircle (sobolevWeight S (symbol_pos hp hcS hlow) s) L, ‖c‖ ≤ M →
            |summedRemainder (sobolevWeight S (symbol_pos hp hcS hlow) s) L κ c| ≤ K ∧
            ‖fderiv ℝ (summedRemainder (sobolevWeight S (symbol_pos hp hcS hlow) s) L κ) c‖ ≤ K)) ∧
      -- (4) each fixed period L > 0 (in particular L < 1): the two tails at that period (period-dependent J₀)
      (∀ L : ℝ, 0 < L → ∀ M : ℝ, ∀ ε : ℝ, 0 < ε → ∃ J₀ : ℕ, ∀ J : ℕ, J₀ ≤ J →
        ∀ c h : WeightedCircle (sobolevWeight S (symbol_pos hp hcS hlow) s) L, ‖c‖ ≤ M → ‖h‖ ≤ 1 →
          (∑' j : ℕ, (if J < j then ENNReal.ofReal
              (a j * |remainderOn (sobolevWeight S (symbol_pos hp hcS hlow) s) L j c|) else 0)
            ≤ ENNReal.ofReal ε) ∧
          ∑' j : ℕ, (if J < j then ENNReal.ofReal
              (a j * |fderiv ℝ (remainderOn (sobolevWeight S (symbol_pos hp hcS hlow) s) L j) c h|) else 0)
            ≤ ENNReal.ofReal ε)
    := _root_.NlsGge.Signed.Periodic.scalar_remainder_tails
end NlsGge.Signed.Periodic
end
end CP7FT_FP_10

section CP7FT_FP_11
noncomputable section
open MeasureTheory Filter Topology
open NlsGge.Hierarchy.Positive NlsGge.Signed
open scoped ENNReal
namespace NlsGge.Signed.Periodic.CP7FP11Probe
end NlsGge.Signed.Periodic.CP7FP11Probe
namespace NlsGge.Signed.Periodic
open CP7FP11Probe
/-- thm:FP-11. The common canonical reference limit is characterized by
both actual approximation families. All energy and partition witnesses are
outputs. The bound includes every finite active set, including the empty set. -/
theorem _root_.CP7FinalTarget.FP_11
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ) (B η : ℝ)
    (hσ : IsConvexReferenceWith p b σ B η) (L : ℝ) (hL : 0 < L) (k : ℕ) :
    let d : ℝ := η * factorialWeight p b k / 4
    ∃ (hEF : ∀ N : ℕ, FourierEnergySummable σ L hL N)
      (hPF : ∀ N : ℕ, 0 < fourierPartition σ L hL N (hEF N))
      (hFF : ∀ N : ℕ, fourierPartition σ L hL N (hEF N) < ⊤)
      (hEG : ∀ Λ : Finset ℤ, FiniteGap.FiniteGapEnergySummable σ L hL Λ)
      (hPG : ∀ Λ : Finset ℤ, 0 < FiniteGap.finiteGapPartition σ L hL Λ (hEG Λ))
      (hFG : ∀ Λ : Finset ℤ, FiniteGap.finiteGapPartition σ L hL Λ (hEG Λ) < ⊤),
    let νF := fun N => fourierLaw σ L hL N (hEF N) (hPF N) (hFF N)
    let νG := fun Λ => FiniteGap.finiteGapLaw σ L hL Λ (hEG Λ) (hPG Λ) (hFG Λ)
    ∃ μ : Measure (SmoothPeriodic L),
      IsProbabilityMeasure μ ∧
      (∀ N, IsProbabilityMeasure (νF N)) ∧
      (∀ Λ, IsProbabilityMeasure (νG Λ)) ∧
      -- Canonical identification of μ, with no assumed convergence or arbitrary choice.
      (∀ m : ℕ, ∀ H : BoundedContinuousFunction (PeriodicSobolev L m) ℝ,
        Tendsto (fun N => ∫ u, H (physicalSobolevEmbedding L hL m u) ∂νF N)
          atTop (𝓝 (∫ u, H (physicalSobolevEmbedding L hL m u) ∂μ)) ∧
        ∀ Λs : ℕ → Finset ℤ, Monotone Λs → (∀ n : ℤ, ∃ j, n ∈ Λs j) →
          Tendsto (fun j => ∫ u, H (physicalSobolevEmbedding L hL m u) ∂νG (Λs j))
            atTop (𝓝 (∫ u, H (physicalSobolevEmbedding L hL m u) ∂μ))) ∧
      -- Nonnegative expectations remain extended-real until this finiteness conclusion.
      let w : SmoothPeriodic L → ℝ≥0∞ := fun u =>
        ENNReal.ofReal (Real.exp (d * periodCharge k L u.val.toFun))
      Measurable w ∧
      ((⨆ N : ℕ, ∫⁻ u, w u ∂νF N) +
        (⨆ Λ : Finset ℤ, ∫⁻ u, w u ∂νG Λ) + ∫⁻ u, w u ∂μ < ⊤)
    := @_root_.NlsGge.Signed.Periodic.fixed_charge_reference_reserve p b hp hb σ B η hσ L hL k
end NlsGge.Signed.Periodic
end
end CP7FT_FP_11

section CP7FT_FP_13
open MeasureTheory
open scoped ContDiff
noncomputable section
namespace NlsGge.Signed.Periodic
end NlsGge.Signed.Periodic
open NlsGge.Pilot NlsGge.GKDefinitionDesign NlsGge.SpectralFoundations
open NlsGge.Hierarchy.Positive NlsGge.Signed
open scoped ENNReal
namespace NlsGge.Signed.Periodic.CP7PhysicalPeriodProbe
end NlsGge.Signed.Periodic.CP7PhysicalPeriodProbe
namespace NlsGge.Signed.Periodic
open CP7PhysicalPeriodProbe
/--
reference `σ` (`S = evenSeries σ`) at `p > 2`, `b > 0`, fixed period `L > 0`.  The Schur coordinates of the
proof are auxiliary and are not a statement ingredient. -/
theorem _root_.CP7FinalTarget.FP_13 (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ)
    (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L) :
    -- (i) `sup_N Z^F_{S;S,L,N} < ∞` (with the finite-energy domain realized for every `N`)
    (∃ C : ℝ, ∀ N : ℕ, ∃ hE : EnergySummable σ L N, rawCanonical σ L N hE < ⊤ ∧
        relativeFourierPartition σ σ L N hE ≤ C) ∧
    -- (ii) the same after decreasing any one reference coefficient by `ε ω_k`, `0 < ε ≤ η/2`: bound for the
    --      decreased reference against its own Gaussian, and against the ORIGINAL reference's Gaussian
    (∀ (k : ℕ) (B η : ℝ), IsConvexReferenceWith p b σ B η → ∀ ε : ℝ, 0 < ε → ε ≤ η / 2 →
      (∃ C : ℝ, ∀ N : ℕ, ∃ hE : EnergySummable (decreaseCoeff p b σ k ε) L N,
        rawCanonical (decreaseCoeff p b σ k ε) L N hE < ⊤ ∧
        relativeFourierPartition (decreaseCoeff p b σ k ε) (decreaseCoeff p b σ k ε) L N hE ≤ C) ∧
      (∃ C : ℝ, ∀ N : ℕ, ∃ hE : EnergySummable (decreaseCoeff p b σ k ε) L N,
        rawCanonical (decreaseCoeff p b σ k ε) L N hE < ⊤ ∧
        relativeFourierPartition (decreaseCoeff p b σ k ε) σ L N hE ≤ C))
    := @_root_.NlsGge.Signed.Periodic.fourier_partition_upper_bound p b hp hb σ hσ L hL
end NlsGge.Signed.Periodic
end
end CP7FT_FP_13

section CP7FT_FP_15
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace NlsGge.Signed.Periodic
open NlsGge.Signed NlsGge.Hierarchy.Positive
/-- `thm:FP-15`: unnormalized fixed-period Sobolev tail. -/
theorem _root_.CP7FinalTarget.FP_15 (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ)
    (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L) :
    -- the full charge series converges on every Fourier plane (so `planeEnergy` is the genuine energy)
    (∀ (N : ℕ) (c : Fin (2 * N + 1) → ℂ),
      Summable fun j : ℕ => σ j * periodCharge j L (planeFieldFP L N c)) ∧
    ∃ (η₀ C : ℝ), 0 < η₀ ∧ 0 ≤ C ∧ ∀ N : ℕ,
      -- uniform exponential Sobolev moment
      (∫⁻ c, ENNReal.ofReal (liftedLikelihood σ L N c * Real.exp (η₀ * sobolevTwoSq L N c))
          ∂(fourierCoordinateLaw (evenSeries σ) L) ≤ ENNReal.ofReal C) ∧
      -- consequently the unnormalized tail beyond `‖P_N u‖_{H²} > R`
      (∀ R : ℝ, 0 ≤ R →
        ∫⁻ c, Set.indicator {c : ℤ → ℂ | R < Real.sqrt (sobolevTwoSq L N c)}
            (fun c => ENNReal.ofReal (liftedLikelihood σ L N c)) c
          ∂(fourierCoordinateLaw (evenSeries σ) L) ≤ ENNReal.ofReal (C * Real.exp (-(η₀ * R ^ 2))))
    := @_root_.NlsGge.Signed.Periodic.low_charge_uniform_tails p b hp hb σ hσ L hL
end NlsGge.Signed.Periodic
end
end CP7FT_FP_15

section CP7FT_FP_17
noncomputable section
open MeasureTheory NlsGge.Signed
open scoped ENNReal
namespace NlsGge.Signed.Periodic
namespace GaussianWordDraft
end GaussianWordDraft
theorem _root_.CP7FinalTarget.FP_17
    (p b B_S η : ℝ) (hp : 2 < p) (hb : 0 < b) (hB : 0 < B_S) (hη : 0 < η) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      (∀ (sc : ℕ → ℝ), (∀ j : ℕ, |sc j| ≤ B_S * factorialWeight p b j) →
        (∀ r : ℝ, η * factorialSymbol p b r ≤ evenSeries sc r) →
        ∀ (L : ℝ), 1 ≤ L → ∀ N : ℕ,
          -- all moments of b_L are finite
          (∀ d : ℕ, covarianceMoment (evenSeries sc) L d ≠ ∞) ∧
          -- b_L ∗ b_L ≤ C₀ b_L
          (halfLineCovarianceMeasure (evenSeries sc) L ∗ halfLineCovarianceMeasure (evenSeries sc) L ≤
              ENNReal.ofReal C₀ • halfLineCovarianceMeasure (evenSeries sc) L) ∧
          ∀ r : ℕ, 1 ≤ r →
            -- b_{L,N}^{*r} ≤ C₀^{r-1} b_L   (b^{*r} := image of the product measure under the sum)
            ((Measure.pi (fun _ : Fin r => absoluteCovarianceMeasure (evenSeries sc) L N)).map
                (fun x : Fin r → ℝ => ∑ i, x i) ≤
              ENNReal.ofReal (C₀ ^ (r - 1)) • halfLineCovarianceMeasure (evenSeries sc) L) ∧
            -- ∫ (x₁+…+x_r)^d ∏ db_{L,N}(x_ℓ) ≤ C₀^{r-1} M_{d,L}, a finite real integral
            (∀ d : ℕ, ∃ hfin : covarianceMoment (evenSeries sc) L d < ⊤,
              Integrable (fun x : Fin r → ℝ => (∑ i, x i) ^ d)
                  (Measure.pi (fun _ : Fin r => absoluteCovarianceMeasure (evenSeries sc) L N)) ∧
                ∫ x, (∑ i, x i) ^ d ∂(Measure.pi (fun _ : Fin r =>
                    absoluteCovarianceMeasure (evenSeries sc) L N)) ≤
                  C₀ ^ (r - 1) * covarianceMomentRealOf hfin)) ∧
    ∀ (sc : ℕ → ℝ), (∀ j : ℕ, |sc j| ≤ B_S * factorialWeight p b j) →
      (∀ r : ℝ, η * factorialSymbol p b r ≤ evenSeries sc r) →
      ∀ (L : ℝ), 1 ≤ L → ∀ (N n k : ℕ), 1 ≤ k → k ≤ n →
        ∃ hfin : covarianceMoment (evenSeries sc) L (2 * n - 2 * k) < ⊤,
          |wordSectorCoefficient (evenSeries sc) L N n k| ≤
              (32 * C₀) ^ k * ((k + 1).factorial : ℝ) * (n.choose k : ℝ) *
                covarianceMomentRealOf hfin ∧
          GaussianWordDraft.absoluteContributions (evenSeries sc) L N n k ≤
              (32 * C₀) ^ k * ((k + 1).factorial : ℝ) * (n.choose k : ℝ) *
                covarianceMomentRealOf hfin
    := @_root_.NlsGge.Signed.Periodic.gaussian_word_bound p b B_S η hp hb hB hη
end NlsGge.Signed.Periodic
end
end CP7FT_FP_17

section CP7FT_FP_18
open Filter Topology
open scoped ENNReal
namespace NlsGge.Signed.Periodic
theorem _root_.CP7FinalTarget.FP_18 (p b B_S η : ℝ) (hp : 2 < p) (hb : 0 < b)
    (hB : 0 < B_S) (hη : 0 < η) :
    ∃ C C₀ C₁ : ℝ, 0 < C ∧ 0 < C₀ ∧ 0 < C₁ ∧
      -- the displayed double majorant (j ≥ 0, k ≥ 1, written with k+1) has finite sum
      Summable (fun jk : ℕ × ℕ =>
        B_S * C₁ * (32 * C₀ * b ^ 2) ^ (jk.2 + 1) * (((jk.2 + 1 : ℕ) : ℝ) + 1) *
          (((jk.1 : ℝ) + 1) ^ (p / 2 - 1)) *
          ((jk.1.factorial : ℝ) / ((jk.1 + (jk.2 + 1)).factorial : ℝ)) ^ (p - 1)) ∧
      ∀ sc : ℕ → ℝ, (∀ j : ℕ, |sc j| ≤ B_S * factorialWeight p b j) →
        (∀ r : ℝ, η * factorialSymbol p b r ≤ evenSeries sc r) →
        ∀ L : ℝ, 1 ≤ L → ∀ N : ℕ,
          -- C₁ is a covariance-moment constant: M_{2j,L} ≤ C₁ b^{-2j} (j!)^p (j+1)^{p/2-1} (MO-16)
          (∀ j : ℕ, ∃ hfin : covarianceMoment (evenSeries sc) L (2 * j) < ⊤,
            covarianceMomentRealOf hfin ≤
              C₁ * (b ^ (2 * j))⁻¹ * ((j.factorial : ℝ) ^ p) * (((j : ℝ) + 1) ^ (p / 2 - 1))) ∧
          -- C₀ is the FP-16/FP-17 constant: |T_{n,k}| and the absolute contributions ≤ (32C₀)^k (k+1)! C(n,k) M_{2n-2k,L}
          (∀ n k : ℕ, 1 ≤ k → k ≤ n →
            ∃ hfin : covarianceMoment (evenSeries sc) L (2 * n - 2 * k) < ⊤,
              |wordSectorCoefficient (evenSeries sc) L N n k| ≤
                  (32 * C₀) ^ k * ((k + 1).factorial : ℝ) * (n.choose k : ℝ) *
                    covarianceMomentRealOf hfin ∧
              GaussianWordDraft.absoluteContributions (evenSeries sc) L N n k ≤
                  (32 * C₀) ^ k * ((k + 1).factorial : ℝ) * (n.choose k : ℝ) *
                    covarianceMomentRealOf hfin) ∧
          -- ∑_{n≥1} |s_n| ∑_{k=1}^n |T_{n,k}| ≤ C (absolutely summable)
          (Summable (fun n : ℕ => |sc (n + 1)| *
              ∑ k ∈ Finset.Icc 1 (n + 1), |wordSectorCoefficient (evenSeries sc) L N (n + 1) k|) ∧
            ∑' n : ℕ, |sc (n + 1)| *
              ∑ k ∈ Finset.Icc 1 (n + 1), |wordSectorCoefficient (evenSeries sc) L N (n + 1) k| ≤ C) ∧
          -- the same with the absolute contributions of words and Wick pairings summed before the sectors
          (Summable (fun n : ℕ => |sc (n + 1)| *
              ∑ k ∈ Finset.Icc 1 (n + 1), GaussianWordDraft.absoluteContributions (evenSeries sc) L N (n + 1) k) ∧
            ∑' n : ℕ, |sc (n + 1)| *
              ∑ k ∈ Finset.Icc 1 (n + 1), GaussianWordDraft.absoluteContributions (evenSeries sc) L N (n + 1) k ≤ C) ∧
          -- explicit majorant, j ≥ 0, k ≥ 1
          (∀ j k : ℕ, 1 ≤ k →
            |sc (j + k)| * GaussianWordDraft.absoluteContributions (evenSeries sc) L N (j + k) k ≤
              B_S * C₁ * (32 * C₀ * b ^ 2) ^ k * ((k : ℝ) + 1) * (((j : ℝ) + 1) ^ (p / 2 - 1)) *
                ((j.factorial : ℝ) / ((j + k).factorial : ℝ)) ^ (p - 1) ∧
            |sc (j + k)| * |wordSectorCoefficient (evenSeries sc) L N (j + k) k| ≤
              B_S * C₁ * (32 * C₀ * b ^ 2) ^ k * ((k : ℝ) + 1) * (((j : ℝ) + 1) ^ (p / 2 - 1)) *
                ((j.factorial : ℝ) / ((j + k).factorial : ℝ)) ^ (p - 1))
    := @_root_.NlsGge.Signed.Periodic.gaussian_nonlinear_expectation_summable p b B_S η hp hb hB hη
end NlsGge.Signed.Periodic
end CP7FT_FP_18

section CP7FT_HI_01
noncomputable section
open MeasureTheory
open scoped ENNReal NNReal ComplexConjugate ContDiff
namespace NlsGge.InfiniteVolume.Hierarchy.CP7HI01Probe
end NlsGge.InfiniteVolume.Hierarchy.CP7HI01Probe
namespace NlsGge.InfiniteVolume.Hierarchy
open CP7HI01Probe
/-- Formal statement. -/
theorem _root_.CP7FinalTarget.HI_01 :
    ∀ (c : ℕ → ℝ≥0) (cminus cplus : ℝ), 0 < cminus → (∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) →
    ∀ (aH : ℝ), 2 < aH →
    ∀ (j : ℕ) (u v : ℝ → ℝ → ℂ), IsHierarchySolution j u → IsHierarchySolution j v →
      -- growth: all fixed spatial derivatives, or (j ≥ 1) only through order 5j − 3
      ((∀ m : ℕ, SubpolynomialGrowth u m ∧ SubpolynomialGrowth v m) ∨
        (1 ≤ j ∧ ∀ m : ℕ, m ≤ 5 * j - 3 → SubpolynomialGrowth u m ∧ SubpolynomialGrowth v m)) →
      ComparisonEnergy c aH u v →
      ∀ t₀ : ℝ, u t₀ = v t₀ → ∀ t x : ℝ, u t x = v t x
    := _root_.NlsGge.InfiniteVolume.Hierarchy.eq_of_same_field_comparisonClass
end NlsGge.InfiniteVolume.Hierarchy
end
end CP7FT_HI_01

section CP7FT_HI_04
noncomputable section
open MeasureTheory Set
open scoped NNReal ContDiff
namespace NlsGge.InfiniteVolume.Hierarchy
open NlsGge.InfiniteVolume
variable (c : ℕ → ℝ≥0) (cminus cplus : ℝ) (hcm : 0 < cminus)
  (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) (aH : ℝ) (haH : 2 < aH)
/-- **`thm:HI-04`** -/
theorem _root_.CP7FinalTarget.HI_04 :
    -- jointly Borel
    Measurable (fun p : FiniteTimes × canonicalDomain c aH => action c cminus cplus hcm hc aH haH p.1 p.2) ∧
    -- identity, addition, and the trajectory identity
    (∀ v, action c cminus cplus hcm hc aH haH 0 v = v) ∧
    (∀ h k v, action c cminus cplus hcm hc aH haH (h + k) v =
      action c cminus cplus hcm hc aH haH h (action c cminus cplus hcm hc aH haH k v)) ∧
    (∀ h v, trajectory c cminus cplus hcm hc aH haH (action c cminus cplus hcm hc aH haH h v) =
      shift h 0 (trajectory c cminus cplus hcm hc aH haH v)) ∧
    -- each coordinate subgroup: Borel one-parameter group solving the normalized `j`-th equation
    (∀ j : ℕ,
      Measurable (fun p : ℝ × canonicalDomain c aH =>
        action c cminus cplus hcm hc aH haH (coordTime j p.1) p.2) ∧
      (∀ s t v, action c cminus cplus hcm hc aH haH (coordTime j (s + t)) v =
        action c cminus cplus hcm hc aH haH (coordTime j s) (action c cminus cplus hcm hc aH haH (coordTime j t) v)) ∧
      (∀ v t x, HasDerivAt (fun s => (action c cminus cplus hcm hc aH haH (coordTime j s) v).val.toFun x)
        (hiGenerator j (action c cminus cplus hcm hc aH haH (coordTime j t) v).val.toFun x) t)) ∧
    -- the coordinate groups commute pointwise
    (∀ i j s t v, action c cminus cplus hcm hc aH haH (coordTime i s)
        (action c cminus cplus hcm hc aH haH (coordTime j t) v) =
      action c cminus cplus hcm hc aH haH (coordTime j t) (action c cminus cplus hcm hc aH haH (coordTime i s) v)) ∧
    -- finite restrictions of orbits: smooth in time and space, solving every included equation
    (∀ v (n : ℕ),
      ContDiff ℝ ∞ (fun z : (Fin (n + 1) → ℝ) × ℝ =>
        (action c cminus cplus hcm hc aH haH (finTimes n z.1) v).val.toFun z.2) ∧
      ∀ (j : Fin (n + 1)) (t : Fin (n + 1) → ℝ) (x : ℝ),
        HasDerivAt (fun s => (action c cminus cplus hcm hc aH haH (finTimes n (Function.update t j s)) v).val.toFun x)
          (hiGenerator j.val (action c cminus cplus hcm hc aH haH (finTimes n t) v).val.toFun x) (t j)) ∧
    -- commutes with spatial translations
    (∀ h v y, (action c cminus cplus hcm hc aH haH h
        ⟨SmoothField.translate y v.val, translate_mem_canonicalDomain c aH y v.2⟩).val =
      SmoothField.translate y (action c cminus cplus hcm hc aH haH h v).val)
    := @_root_.NlsGge.InfiniteVolume.Hierarchy.action_group_commute_and_solve c cminus cplus hcm hc aH haH
end NlsGge.InfiniteVolume.Hierarchy
end
end CP7FT_HI_04

section CP7FT_HI_04_2
noncomputable section
open MeasureTheory Set
open scoped NNReal ContDiff
namespace NlsGge.InfiniteVolume.Hierarchy
open NlsGge.InfiniteVolume
variable (c : ℕ → ℝ≥0) (cminus cplus : ℝ) (hcm : 0 < cminus)
  (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) (aH : ℝ) (haH : 2 < aH)
/-- **`Φ_{s e_0} v = e^{-is} v`** (zeroth-subgroup corollary) -/
theorem _root_.CP7FinalTarget.HI_04_2 (c : ℕ → ℝ≥0) (cminus cplus : ℝ) (hcm : 0 < cminus)
    (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) (aH : ℝ) (haH : 2 < aH)
    (v : canonicalDomain c aH) (s x : ℝ) :
    (action c cminus cplus hcm hc aH haH (coordTime 0 s) v).val.toFun x =
      Complex.exp (-((s : ℂ) * Complex.I)) * v.val.toFun x
    := @_root_.NlsGge.InfiniteVolume.Hierarchy.action_coordTime_zero c cminus cplus hcm hc aH haH v s x
end NlsGge.InfiniteVolume.Hierarchy
end
end CP7FT_HI_04_2

section CP7FT_HI_07
open MeasureTheory
open scoped NNReal ENNReal
namespace NlsGge.InfiniteVolume.Hierarchy
theorem _root_.CP7FinalTarget.HI_07
    (aH : ℝ) (haH : 2 < aH) (cmin cmax : ℝ≥0)
    (hcmin : 0 < cmin) (hcmax : cmin ≤ cmax) :
    ∃ C : ℝ, 0 < C ∧
      ∀ c : ℕ → ℝ≥0, (∀ k, cmin ≤ c k ∧ c k ≤ cmax) →
      ∀ rH : ℝ, 0 < rH → rH ≤ 1 →
      ∀ I : Set ℝ, Set.OrdConnected I → (1 : ℝ≥0∞) ≤ volume I →
      ∀ u : SmoothLocal,
      let E := ∫⁻ x in I, positiveEnergy c aH rH u.toFun x
      E < ⊤ →
        factorialNormSq aH rH I u < ⊤ ∧
        factorialNormSq aH rH I u ≤
          ENNReal.ofReal (C * E.toReal * (1 + Real.sqrt (rH * E.toReal)) ^ 2 *
            Real.exp (C * Real.sqrt (rH * E.toReal)))
    := @_root_.NlsGge.InfiniteVolume.Hierarchy.scaled_factorialNorm_bound aH haH cmin cmax hcmin hcmax
end NlsGge.InfiniteVolume.Hierarchy
end CP7FT_HI_07

section CP7FT_HI_08
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal ContDiff
namespace NlsGge.InfiniteVolume.Hierarchy.CP7HI08Probe
end NlsGge.InfiniteVolume.Hierarchy.CP7HI08Probe
namespace NlsGge.InfiniteVolume.Hierarchy
open CP7HI08Probe
/-- `thm:HI-08`; no HI-01 hypothesis is added to this source-facing target. -/
theorem _root_.CP7FinalTarget.HI_08 :
    ∀ (c : ℕ → ℝ≥0) (cminus cplus : ℝ),
      0 < cminus → (∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) →
    ∀ aH : ℝ, 2 < aH →
    ∀ (J : Finset ℕ) (u v : (J → ℝ) → ℝ → ℂ),
      IsJointSolution (fun j : J => j.val) u →
      IsJointSolution (fun j : J => j.val) v →
      MixedSubpolynomial u → MixedSubpolynomial v →
      (∃ rH : ℝ, 0 < rH ∧
        ∀ a b : J → ℝ, a ≤ b → ∀ ε : ℝ, 0 < ε →
          ∃ Cu Cv : ℝ, ∀ L : ℝ, 1 ≤ L →
            boxEnergy c aH rH u a b L ≤ ENNReal.ofReal (Cu * L ^ (1 + ε)) ∧
            boxEnergy c aH rH v a b L ≤ ENNReal.ofReal (Cv * L ^ (1 + ε))) →
      (∀ x : ℝ, u 0 x = v 0 x) →
      ∀ (t : J → ℝ) (x : ℝ), u t x = v t x
    := _root_.NlsGge.InfiniteVolume.Hierarchy.eq_of_same_zero_finite_times
end NlsGge.InfiniteVolume.Hierarchy
end
end CP7FT_HI_08

section CP7FT_HI_09
noncomputable section
open scoped ContDiff ComplexConjugate
namespace NlsGge.InfiniteVolume.Hierarchy.CP7HI09Probe
end NlsGge.InfiniteVolume.Hierarchy.CP7HI09Probe
namespace NlsGge.InfiniteVolume.Hierarchy
open CP7HI09Probe
/-- Both assertions of thm:HI-09; all constants precede the solution and density grade. -/
theorem _root_.CP7FinalTarget.HI_09 :
    (∀ (j : ℕ) (u : ℝ → ℝ → ℂ), IsSolution j u →
      ∀ (n : ℕ) (m : ℤ) (t x : ℝ),
      deriv (fun s => NlsGge.InfiniteVolume.Hierarchy.CP7HI09Probe.coefficient n m (u s) x) t =
        (m : ℂ) * ∑ ℓ ∈ Finset.range (2 * j + 1),
          (-Complex.I) ^ ℓ *
            (matrixCoefficient j ℓ (u t) x 1 0 * NlsGge.InfiniteVolume.Hierarchy.CP7HI09Probe.coefficient (n + ℓ) (m - 1) (u t) x -
              2 * matrixCoefficient j ℓ (u t) x 0 0 * NlsGge.InfiniteVolume.Hierarchy.CP7HI09Probe.coefficient (n + ℓ) m (u t) x -
              matrixCoefficient j ℓ (u t) x 0 1 * NlsGge.InfiniteVolume.Hierarchy.CP7HI09Probe.coefficient (n + ℓ) (m + 1) (u t) x)) ∧
    (∀ (S : Finset ℕ) (α : S → ℕ), ∃ (A M : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ u : (S → ℝ) → ℝ → ℂ, IsJointSolution S u →
      ∀ (n : ℕ) (t : S → ℝ) (x : ℝ),
        (∑ m ∈ Finset.Icc 1 (n + 1),
          ‖mixedTimeDerivative α (fun s => NlsGge.InfiniteVolume.Hierarchy.CP7HI09Probe.coefficient n (m : ℤ) (u s) x) t‖ ^ 2) ≤
        C * (1 + ∑ a ∈ Finset.range (A + 1), ‖iteratedDeriv a (u t) x‖) ^ M *
          ((n : ℝ) + 1) ^ (2 * ∑ j : S, α j) *
          ∑ ℓ ∈ Finset.range ((∑ j : S, 2 * (j : ℕ) * α j) + 1),
            NlsGge.Hierarchy.Positive.density (n + ℓ) (u t) x)
    := _root_.NlsGge.InfiniteVolume.Hierarchy.temporal_positiveCoefficient_identities
end NlsGge.InfiniteVolume.Hierarchy
end
end CP7FT_HI_09

section CP7FT_HI_10
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal ContDiff
namespace NlsGge.InfiniteVolume.Hierarchy.CP7HI10Probe
end NlsGge.InfiniteVolume.Hierarchy.CP7HI10Probe
namespace NlsGge.InfiniteVolume.Hierarchy.CP7HI10Probe
end NlsGge.InfiniteVolume.Hierarchy.CP7HI10Probe
namespace NlsGge.InfiniteVolume.Hierarchy
open CP7HI10Probe
/-- Both assertions of `thm:HI-10`, with common uniform constants in the first. -/
theorem _root_.CP7FinalTarget.HI_10 :
    ∀ (aH cminus cplus : ℝ), 2 < aH → 0 < cminus → cminus ≤ cplus →
    ∀ (n : ℕ) (T : ℝ), 1 ≤ T →
    ∃ A M : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ c : ℕ → ℝ≥0, (∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) →
      ∀ u : (Fin (n + 1) → ℝ) → ℝ → ℂ,
        IsJointSolution (fun j : Fin (n + 1) => j.val) u →
        (∀ L : ℝ, 1 ≤ L →
          boxEnergy c aH (1 / 2) u (fun _ => -T) (fun _ => T) L ≤
            ENNReal.ofReal (C * (1 + jetSup A u (fun _ => -T - 1) (fun _ => T + 1) L) ^ M) *
              boxIntegral c aH 1 u (fun _ => -T - 1) (fun _ => T + 1) L) ∧
        (MixedSubpolynomial u →
          (∀ δ : ℝ, 0 < δ → ∃ D : ℝ, ∀ L : ℝ, 1 ≤ L →
            boxIntegral c aH 1 u (fun _ => -T - 1) (fun _ => T + 1) L ≤
              ENNReal.ofReal (D * L ^ (1 + δ))) →
          ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, ∀ L : ℝ, 1 ≤ L →
            boxEnergy c aH (1 / 2) u (fun _ => -T) (fun _ => T) L ≤
              ENNReal.ofReal (D * L ^ (1 + ε)))
    := _root_.NlsGge.InfiniteVolume.Hierarchy.timeBox_energy_controls_all_times
end NlsGge.InfiniteVolume.Hierarchy
end
end CP7FT_HI_10

section CP7FT_HI_11
noncomputable section
open scoped ContDiff Topology
open NlsGge.InfiniteVolume
namespace NlsGge.InfiniteVolume.Hierarchy
namespace LevelPath
end LevelPath
--
theorem _root_.CP7FinalTarget.HI_11 :
    (∀ n : ℕ, PolishSpace (LevelPath n)) ∧
    IsClosed {f : ∀ n, LevelPath n | IsCompatible f} ∧
    PolishSpace CompatiblePath ∧
    Continuous evaluateZero ∧
    ∃ shift : FiniteTimes → ℝ → CompatiblePath → CompatiblePath,
      (∀ h y f n t x, ((shift h y f).val n).toFun (t, x) = rawShift h y f n t x) ∧
      (∀ h y, ∃ H : CompatiblePath ≃ₜ CompatiblePath, ∀ f, H f = shift h y f) ∧
      (∀ h k y z f, shift h y (shift k z f) = shift (h + k) (y + z) f) ∧
      (∀ f, shift 0 0 f = f) ∧
      (∀ d : ℕ, Continuous (fun z :
        ({h : FiniteTimes // h ∈ FiniteTimes.piece d} × ℝ) × CompatiblePath =>
          shift z.1.1.val z.1.2 z.2)) ∧
      Measurable (fun z : (FiniteTimes × ℝ) × CompatiblePath => shift z.1.1 z.1.2 z.2)
    := _root_.NlsGge.InfiniteVolume.Hierarchy.polish_compatiblePath_and_finite_shifts
end NlsGge.InfiniteVolume.Hierarchy
end
end CP7FT_HI_11

section CP7FT_HI_12
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal ContDiff
namespace NlsGge.InfiniteVolume.Hierarchy
/-- Formal statement. -/
theorem _root_.CP7FinalTarget.HI_12 :
    ∀ (c : ℕ → ℝ≥0) (cminus cplus : ℝ), 0 < cminus → (∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) →
    ∀ (aH : ℝ), 2 < aH →
      MeasurableSet mixedJetClass ∧
      MeasurableSet (canonicalPathClass c aH) ∧
      (∀ (h : FiniteTimes) (y : ℝ), shift h y '' canonicalPathClass c aH = canonicalPathClass c aH) ∧
      (∀ f : CompatiblePath, f ∈ canonicalPathClass c aH ↔
        f ∈ mixedJetClass ∧
        ∀ (n : ℕ) (T : ℝ), 0 < T → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ L : ℝ, 1 ≤ L →
          (⨆ t ∈ {t : Fin (n + 1) → ℝ | ∀ i, t i ∈ Icc (-T) T},
            ∫⁻ x in Icc (-L) L, positiveEnergy c aH (1 / 2) (levelSlice f n t) x) ≤
            ENNReal.ofReal (C * L ^ (1 + ε))) ∧
      Set.InjOn evaluateZero (canonicalPathClass c aH)
    := _root_.NlsGge.InfiniteVolume.Hierarchy.measurableSet_canonicalPathClass_and_shift_invariant
end NlsGge.InfiniteVolume.Hierarchy
end
end CP7FT_HI_12

section CP7FT_HI_14
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace NlsGge.InfiniteVolume.Hierarchy.CP7HI14Probe
end NlsGge.InfiniteVolume.Hierarchy.CP7HI14Probe
namespace NlsGge.InfiniteVolume.Hierarchy
open CP7HI14Probe NlsGge.InfiniteVolume.Analysis
/-- Formal statement. -/
theorem _root_.CP7FinalTarget.HI_14 :
    ∀ j : ℕ, 1 ≤ j → ∃ cj : ℝ, 0 < cj ∧
    ∀ (a b : ℝ), a ≤ b → ∀ (u v : ℝ → ℝ → ℂ),
      -- smooth solutions of the normalized j-th equation on a neighborhood of J = [a, b]
      (∃ δ : ℝ, 0 < δ ∧
        ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => u p.1 p.2) (Set.Ioo (a - δ) (b + δ) ×ˢ Set.univ) ∧
        ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => v p.1 p.2) (Set.Ioo (a - δ) (b + δ) ×ˢ Set.univ) ∧
        ∀ t ∈ Set.Ioo (a - δ) (b + δ), ∀ x : ℝ,
          HasDerivAt (fun s => u s x) (hiGenerator j (u t) x) t ∧
          HasDerivAt (fun s => v s x) (hiGenerator j (v t) x) t) →
      -- spatial derivatives through order 5j − 3 subpolynomial on J
      (∀ m : ℕ, m ≤ 5 * j - 3 → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ t ∈ Set.Icc a b, ∀ x : ℝ,
        ‖iteratedDeriv m (u t) x‖ ≤ C * (1 + x ^ 2) ^ (ε / 2) ∧
        ‖iteratedDeriv m (v t) x‖ ≤ C * (1 + x ^ 2) ^ (ε / 2)) →
      -- real cutoffs (χ may be chosen Gevrey of order 3/2)
      ∃ χ ϑ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ ContDiff ℝ ∞ ϑ ∧ IsGevrey (3 / 2) χ ∧
        (∀ x, χ x ∈ Set.Icc 0 1) ∧ (∀ x, ϑ x ∈ Set.Icc 0 1) ∧
        (∀ x ∈ Set.Icc (-1) 1, χ x = 1) ∧ tsupport χ ⊆ Set.Icc (-2) 2 ∧
        (∀ x ∈ Set.Icc (-3) 3, ϑ x = 1) ∧ tsupport ϑ ⊆ Set.Icc (-4) 4 ∧
        -- C_L ≥ 1, independent of S, subpolynomial in L
        ∃ CL : ℕ → ℝ, (∀ L, 1 ≤ CL L) ∧
          (∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ L : ℕ, 1 ≤ L → CL L ≤ K * (L : ℝ) ^ ε) ∧
          ∀ L : ℕ, 1 ≤ L → ∀ S : ℝ, 1 ≤ S → S ≤ L →
            ∃ y : ℝ → ℝ, ContDiffOn ℝ 1 y (Set.Icc a b) ∧ ∀ t ∈ Set.Icc a b,
              let f := localizedDifference χ L S u v t
              0 ≤ y t ∧
              cj * lineSobolevNormSq j f ≤ y t ∧ y t ≤ CL L * lineSobolevNormSq j f ∧
              |derivWithin y (Set.Icc a b) t| ≤
                CL L * y t + CL L / S * Real.sqrt (y t) * Real.sqrt (lineSobolevNormSq (3 * j - 1) f) +
                  CL L * (L : ℝ)⁻¹ * Real.exp (-((L : ℝ) / S))
    := _root_.NlsGge.InfiniteVolume.Hierarchy.localized_hamiltonian_comparison
end NlsGge.InfiniteVolume.Hierarchy
end
end CP7FT_HI_14

section CP7FT_HI_15
open scoped NNReal ENNReal ContDiff
open MeasureTheory
namespace NlsGge.InfiniteVolume.Hierarchy
--
theorem _root_.CP7FinalTarget.HI_15
    (j d : ℕ) (hd : 1 ≤ d) (aH : ℝ) (haH : 2 < aH) :
    ∃ C : ℝ, 0 < C ∧
      ∀ rho : ℝ, 0 < rho → rho ≤ 1 →
      ∀ (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f), HasCompactSupport f →
      ∀ hM : shiftedFactorialNormSq j aH rho f hf < ⊤,
      let b := sobolevBaseline j f
      let M := finiteNormSqrt ⟨shiftedFactorialNormSq j aH rho f hf, hM⟩
      0 < b → b ≤ M →
        sobolevBaseline (j + d) f ≤
          C * rho ^ (-(d : ℤ)) * b * (1 + Real.log (M / b)) ^ (2 * d)
    := @_root_.NlsGge.InfiniteVolume.Hierarchy.factorial_interpolation_fixed_sobolev_baseline j d hd aH haH
end NlsGge.InfiniteVolume.Hierarchy
end CP7FT_HI_15

section CP7FT_HI_16
noncomputable section
namespace NlsGge.InfiniteVolume.Hierarchy.CP7HI16Draft
open MeasureTheory Set
open scoped ENNReal NNReal
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.Hierarchy NlsGge.Signed NlsGge.Signed.Periodic
open NlsGge.Signed.Periodic.CP7FP01Probe
open NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsR96 NlsGge.InfiniteVolume.Hierarchy.CP7HierarchyPeriodicR97
/-- `thm:HI-16` (uniform periodic mixed-jet moments).  `U_L = Ψ_L^n` is the actual periodic hierarchy path, identified by
the APPROVED raw stage (DEF-HI-PERIODIC-LAWS, block 082fb972): its slices are the smooth `L`-periodic representatives of
the raw `L²` path `rawPathL2 L n u t` (the packaging clause of the approved IN-HIERARCHY-PERIODIC statement r97, which fixes
`Ψ_L` uniquely by `rawOfPeriodicPath_injective`).  The initial law is the positive factorial-four canonical law
`μ_{β,L}` characterized by FP-01 (`IsFourierCanonicalLimit (positiveFactorialFour c)`), as in IN-HIERARCHY-PERIODIC. -/
theorem _root_.CP7FinalTarget.HI_16 :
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
    := _root_.NlsGge.InfiniteVolume.Hierarchy.CP7HI16Draft.periodic_mixedJet_moments
end NlsGge.InfiniteVolume.Hierarchy.CP7HI16Draft
end
end CP7FT_HI_16

section CP7FT_IN_BIRKHOFF
open NlsGge.Pilot NlsGge.Birkhoff NlsGge.GKDefinitionDesign NlsGge.ThirdConsultation
open NlsGge.Atomic.Common NlsGge.Sobolev38 NlsGge.SpectralFoundations
namespace NlsGge.Signed.Periodic
theorem _root_.CP7FinalTarget.IN_BIRKHOFF :
    -- one map Φ : L² → ℓ², a bijection with inverse Φ⁻¹ (order m = 0)
    (Function.LeftInverse physicalInverseBirkhoff physicalBirkhoff ∧
      Function.RightInverse physicalInverseBirkhoff physicalBirkhoff) ∧
    -- for every m ≥ 0: the restriction H^m → h^m is a real-analytic bijection with real-analytic
    -- inverse, and both restrictions are restrictions of the same Φ, Φ⁻¹ (orders agree)
    (∀ m : ℕ,
      AnalyticOnNhd ℝ (birkhoffSobolev m) Set.univ ∧
      AnalyticOnNhd ℝ (inverseBirkhoffSobolev m) Set.univ ∧
      Function.LeftInverse (inverseBirkhoffSobolev m) (birkhoffSobolev m) ∧
      Function.RightInverse (inverseBirkhoffSobolev m) (birkhoffSobolev m) ∧
      (∀ u : PhysicalSobolev38 (m : ℝ),
        sequenceSobolevEmbed m (birkhoffSobolev m u) =
          physicalBirkhoff (physicalSobolevEmbed m u)) ∧
      (∀ z : SobolevCarrier38 (m : ℝ),
        physicalSobolevEmbed m (inverseBirkhoffSobolev m z) =
          physicalInverseBirkhoff (sequenceSobolevEmbed m z))) ∧
    -- canonical: the real derivative preserves the symplectic form ω(ξ, η) = Im ⟪ξ, η⟫
    -- (the same convention on L² and ℓ²; Fourier/Parseval maps one to the other)
    (∀ u ξ η : PhysicalL2,
      (inner ℂ (fderiv ℝ physicalBirkhoff u ξ) (fderiv ℝ physicalBirkhoff u η)).im =
        (inner ℂ ξ η).im) ∧
    -- d₀Φ is the reflected signed Fourier map: (d₀Φ ξ)_n = -ξ̂(-n)
    (∀ (ξ : PhysicalL2) (n : ℤ),
      fderiv ℝ physicalBirkhoff 0 ξ n = -physicalFourier (ξ : PhysicalCircle → ℂ) (-n)) ∧
    -- Q₂ ∘ Φ⁻¹ depends only on (|z_n|²)_n (on h¹, where Q₂ is defined)
    (∀ z z' : SobolevCarrier38 ((1 : ℕ) : ℝ),
      (∀ n : ℤ, ‖sequenceSobolevEmbed 1 z n‖ = ‖sequenceSobolevEmbed 1 z' n‖) →
        nlsHamiltonian (inverseBirkhoffSobolev 1 z) = nlsHamiltonian (inverseBirkhoffSobolev 1 z')) ∧
    -- the mass is ∑ |z_n|²
    (∀ u : PhysicalL2,
      HasSum (fun n : ℤ => ‖physicalBirkhoff u n‖ ^ 2) (‖u‖ ^ 2)) ∧
    -- action normalization I_n = |Φ(u)_n|² (DEF-SPECTRAL-CONVENTION; consumed by IN-SPECTRAL-TRACE)
    (∀ (u : PhysicalL2) (n : ℤ),
      ‖physicalBirkhoff u n‖ ^ 2 = actualGapActionAllE02_38 u n) ∧
    -- a finitely supported sequence has a smooth finite-gap inverse image
    (∀ z : lp (fun _ : ℤ => ℂ) 2, (Function.support (z : ℤ → ℂ)).Finite →
      KO.SmoothPhysical (physicalInverseBirkhoff z) ∧ finiteGap (physicalInverseBirkhoff z))
    := _root_.NlsGge.Signed.Periodic.actual_birkhoff_interface
end NlsGge.Signed.Periodic
end CP7FT_IN_BIRKHOFF

section CP7FT_IN_CHARGE_INTERPOLATION
open NlsGge.Hierarchy.Positive
namespace NlsGge.Signed.Periodic
/-- Formal statement. -/
theorem _root_.CP7FinalTarget.IN_CHARGE_INTERPOLATION :
    (∀ (L : ℝ), 0 < L → ∀ (u : SmoothPeriodic L) (j k : ℕ), j < k →
      periodCharge j L u.val.toFun ≤
        (periodCharge 0 L u.val.toFun) ^ (1 - (j : ℝ) / k) *
          (periodCharge k L u.val.toFun) ^ ((j : ℝ) / k) ∧
      L ^ (-(k : ℤ)) * (periodCharge 0 L u.val.toFun) ^ (k + 1) ≤
        periodCharge k L u.val.toFun ∧
      periodCharge j L u.val.toFun / L ≤
        (periodCharge k L u.val.toFun / L) ^ (((j : ℝ) + 1) / ((k : ℝ) + 1))) ∧
    (∀ (m : ℕ) (t : Fin (m + 1) → ℝ), (∀ j, 0 ≤ t j) →
      ∀ (k : ℕ), m < k → ∀ (eps : ℝ), 0 < eps →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ), 0 < L → ∀ u : SmoothPeriodic L,
        (∑ j : Fin (m + 1), t j * periodCharge j.val L u.val.toFun) ≤
          eps * periodCharge k L u.val.toFun + C * L)
    := _root_.NlsGge.Signed.Periodic.charge_interpolation
end NlsGge.Signed.Periodic
end CP7FT_IN_CHARGE_INTERPOLATION

section CP7FT_IN_CONVEXIFICATION
open NlsGge.Signed
namespace NlsGge.Signed
/-- Target `thm:IN-CONVEXIFICATION` (crosswalk name `NlsGge.Signed.exists_convex_reference`),

constants `B κ R`, so the final comparison constant `B + a₀ + a₂/b²` is stated with the
admissibility constant `B` of `W`. -/
theorem _root_.CP7FinalTarget.IN_CONVEXIFICATION {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {β : ℕ → ℝ}
    {B κ R : ℝ} (hadm : IsAdmissibleWith p b β B κ R) :
    ∃ a₀ a₂ η : ℝ, 0 ≤ a₀ ∧ 0 ≤ a₂ ∧ 0 < η ∧
      -- S = W + a₀ + a₂ r² is a convex auxiliary reference with margin η
      IsConvexReferenceWith p b (physicalCorrection β a₀ a₂) (B + a₀ + a₂ / b ^ 2) η ∧
      (∀ r : ℝ, evenSeries (physicalCorrection β a₀ a₂) r = evenSeries β r + a₀ + a₂ * r ^ 2) ∧
      -- η F ≤ S ≤ ∑|s_j| r^{2j} ≤ (B + a₀ + a₂/b²) F on all of ℝ
      (∀ r : ℝ,
        η * factorialSymbol p b r ≤ evenSeries (physicalCorrection β a₀ a₂) r ∧
        evenSeries (physicalCorrection β a₀ a₂) r ≤
          ∑' j : ℕ, |physicalCorrection β a₀ a₂ j| * r ^ (2 * j) ∧
        (∑' j : ℕ, |physicalCorrection β a₀ a₂ j| * r ^ (2 * j)) ≤
          (B + a₀ + a₂ / b ^ 2) * factorialSymbol p b r) ∧
      -- exact compensation, for every charge sequence q = (Q_{2j}(u))_j whose W-energy is evaluated
      (∀ q : ℕ → ℝ, Summable (fun j : ℕ => β j * q j) →
        Summable (fun j : ℕ => physicalCorrection β a₀ a₂ j * q j) ∧
        chargeEnergy β q =
          chargeEnergy (physicalCorrection β a₀ a₂) q - a₀ * q 0 - a₂ * q 1)
    := @_root_.NlsGge.Signed.exists_convex_reference p b hp hb β B κ R hadm
end NlsGge.Signed
end CP7FT_IN_CONVEXIFICATION

section CP7FT_IN_DERIVATIVE_PLACEMENTS
open scoped ComplexConjugate
namespace NlsGge.Hierarchy.Positive
namespace DerivativePlacement
end DerivativePlacement
open DerivativePlacement
-- Full source node: actual raw words, their Fourier multiplier identity,
-- their composition sum, the coefficient identity, and both uniform bounds.
theorem _root_.CP7FinalTarget.IN_DERIVATIVE_PLACEMENTS
    (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (grade : ℕ → ℕ)
    (hstart : grade 0 = 0) (hend : grade (2 * k) = 0)
    (hstep : ∀ r : ℕ, r < 2 * k →
      grade (r + 1) = grade r + 1 ∨ grade r = grade (r + 1) + 1)
    (xi : ℕ → ℝ) :
    let d : ℕ := 2 * n - 2 * k
    let q : Fin (2 * k + 1) → ℝ := fun r => suffixFrequency xi r.val
    let w : Fin (2 * k + 1) → ℝ := fun r => |q r| / ((grade r.val : ℝ) + 1)
    let W : ℝ := ∑ a ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (2 * k + 1))) d,
      ∏ r : Fin (2 * k + 1), w r ^ a r
    let S : ℝ := ∑ v ∈ words n k, |multiplier grade xi v|
    (∀ v ∈ words n k, ∀ x : ℝ,
      wordAction grade xi v 0 x =
        (multiplier grade xi v : ℂ) * planeWave (suffixFrequency xi (2 * k)) x) ∧
    S = W ∧
    S = PowerSeries.coeff d
      (∏ r : Fin (2 * k + 1),
        (1 - PowerSeries.C (w r) * PowerSeries.X : PowerSeries ℝ)⁻¹) ∧
    ∀ R : ℝ, 0 ≤ R → (∀ r, |q r| ≤ R) →
      S ≤ (4 : ℝ) ^ k * ((d + k).choose k : ℝ) * R ^ d ∧
      (4 : ℝ) ^ k * ((d + k).choose k : ℝ) * R ^ d ≤
        (8 : ℝ) ^ k * (n.choose k : ℝ) * R ^ d
    := @_root_.NlsGge.Hierarchy.Positive.derivative_placement_identity n k hk hkn grade hstart hend hstep xi
end NlsGge.Hierarchy.Positive
end CP7FT_IN_DERIVATIVE_PLACEMENTS

section CP7FT_IN_FINITE_PERTURBATION
open NlsGge.Signed
namespace NlsGge.Signed
/-- Target `thm:IN-FINITE-PERTURBATION` (crosswalk `NlsGge.Signed.admissible_finite_perturbation`,

Part 1: a real even polynomial `P(r) = ∑_{j<N} c_j r^{2j}` is given by a finitely supported real
coefficient sequence `c` (exactly the real even polynomials); `W + P` has coefficients `β + c`.
Part 2: one-coefficient decrement of a convex reference. -/
theorem _root_.CP7FinalTarget.IN_FINITE_PERTURBATION {p b : ℝ} (hp : 2 < p) (hb : 0 < b) :
    -- Part 1: admissibility is preserved by adding a real even polynomial (same p, b)
    (∀ (β c : ℕ → ℝ) (N : ℕ), IsAdmissible p b β → (∀ j : ℕ, N ≤ j → c j = 0) →
      IsAdmissible p b (fun j => β j + c j) ∧
      ∀ r : ℝ, evenSeries (fun j => β j + c j) r =
        evenSeries β r + ∑ j ∈ Finset.range N, c j * r ^ (2 * j)) ∧
    -- Part 2: decrement of one coefficient of a convex reference, 0 < ε ≤ η/2
    (∀ (s : ℕ → ℝ) (B_S η : ℝ), IsConvexReferenceWith p b s B_S η →
      ∀ (k : ℕ) (ε : ℝ), 0 < ε → ε ≤ η / 2 →
        IsConvexReferenceWith p b
          (fun j => s j - (if j = k then ε * factorialWeight p b k else 0)) (B_S + ε) (η - ε) ∧
        ∀ r : ℝ,
          0 ≤ ε * factorialWeight p b k * r ^ (2 * k) / evenSeries s r ∧
          ε * factorialWeight p b k * r ^ (2 * k) / evenSeries s r ≤ ε / η ∧
          (1 - ε / η) * evenSeries s r ≤
            evenSeries (fun j => s j - (if j = k then ε * factorialWeight p b k else 0)) r)
    := @_root_.NlsGge.Signed.admissible_finite_perturbation p b hp hb
end NlsGge.Signed
end CP7FT_IN_FINITE_PERTURBATION

section CP7FT_IN_FIXED_CHARGE_COERCIVITY
open scoped ContDiff
namespace NlsGge.Hierarchy.Positive
theorem _root_.CP7FinalTarget.IN_FIXED_CHARGE_COERCIVITY :
    ∀ j : ℕ, ∃ C : ℝ,
      -- ∫₀ᴸ |u^{(k)}|^{2(j+1)/(k+1)} ≤ C_j Q_{2j,L}(u) for every L > 0, smooth L-periodic u, 0 ≤ k ≤ j
      (∀ (L : ℝ) (u : ℝ → ℂ), 0 < L → ContDiff ℝ ∞ u → Function.Periodic u L →
        ∀ k : ℕ, k ≤ j →
          ∫ x in (0 : ℝ)..L, ‖iteratedDeriv k u x‖ ^ ((2 * ((j : ℝ) + 1)) / ((k : ℝ) + 1)) ≤
            C * periodCharge j L u) ∧
      -- in particular ‖u^{(j)}‖₂² + ‖u‖_{2j+2}^{2j+2} ≤ C_j Q_{2j,L} (same constant after enlarging)
      (∀ (L : ℝ) (u : ℝ → ℂ), 0 < L → ContDiff ℝ ∞ u → Function.Periodic u L →
        (∫ x in (0 : ℝ)..L, ‖iteratedDeriv j u x‖ ^ 2) + (∫ x in (0 : ℝ)..L, ‖u x‖ ^ (2 * j + 2)) ≤
          C * periodCharge j L u)
    := _root_.NlsGge.Hierarchy.Positive.fixed_charge_coercivity
end NlsGge.Hierarchy.Positive
end CP7FT_IN_FIXED_CHARGE_COERCIVITY

section CP7FT_IN_FORMAL_RESOLVENT
open scoped ComplexConjugate ContDiff
namespace NlsGge.Hierarchy.Positive
theorem _root_.CP7FinalTarget.IN_FORMAL_RESOLVENT (u : ℝ → ℂ) (hu : ContDiff ℝ ∞ u) :
    -- r has no nonnegative powers of z and solves z r = u + i r_x + ū r²
    (PowerSeries.constantCoeff (riccatiSeries u) = 0 ∧
      riccatiSeries u = PowerSeries.X * (PowerSeries.C u
        + Complex.I • spatialSeriesDeriv (riccatiSeries u)
        + PowerSeries.C (fun x => conj (u x)) * riccatiSeries u ^ 2)) ∧
    -- it is the unique such formal series
    (∀ s : PowerSeries (ℝ → ℂ), PowerSeries.constantCoeff s = 0 →
      s = PowerSeries.X * (PowerSeries.C u + Complex.I • spatialSeriesDeriv s
        + PowerSeries.C (fun x => conj (u x)) * s ^ 2) →
      s = riccatiSeries u) ∧
    -- f_k = r^{k+1} has no nonnegative powers and (z - 𝒜_u) f = v_u coefficientwise
    (∀ k : ℕ, PowerSeries.constantCoeff (riccatiSeries u ^ (k + 1)) = 0) ∧
    (∀ n k : ℕ, PowerSeries.coeff (n + 1) (riccatiSeries u ^ (k + 1)) =
      zeroBasedOperator u (fun k' => PowerSeries.coeff n (riccatiSeries u ^ (k' + 1))) k
        + (if n = 0 then zeroBasedSeed u k else 0)) ∧
    -- f = ∑_{m ≥ 0} 𝒜_u^m v_u z^{-m-1}
    (∀ m k : ℕ, PowerSeries.coeff (m + 1) (riccatiSeries u ^ (k + 1)) =
      (zeroBasedOperator u)^[m] (zeroBasedSeed u) k) ∧
    -- each coefficient vector has finitely many nonzero grades
    (∀ m : ℕ, HasFiniteGrades ((zeroBasedOperator u)^[m] (zeroBasedSeed u))) ∧
    -- (𝒜_u^m v_u)_0 = r_{m+1}
    (∀ m : ℕ, (zeroBasedOperator u)^[m] (zeroBasedSeed u) 0 =
      resolventCoefficient u (m + 1))
    := @_root_.NlsGge.Hierarchy.Positive.formal_resolvent_identity u hu
end NlsGge.Hierarchy.Positive
end CP7FT_IN_FORMAL_RESOLVENT

section CP7FT_IN_GAP_CONTINUITY
noncomputable section
open Filter NlsGge.Pilot NlsGge.Schur NlsGge.SpectralFoundations
namespace NlsGge.Signed.Periodic
/-- IN-GAP-CONTINUITY (spec 02b:299–307): the exact unit-period labelled-gap integral, with the
source's unscaled test function H. -/
theorem _root_.CP7FinalTarget.IN_GAP_CONTINUITY
    (n : ℤ) (H : ℝ → ℝ) (hH : Continuous H) :
    Continuous (fun w : WeightedHilbert (sobolevModeWeight (1 : ℝ)) =>
      (2 / Real.pi) * ∫ x in
        (actualGapLowerAllE02_38 (physicalH1ComplexCarrierToL2Actual22 w) n)..
        (actualGapUpperAllE02_38 (physicalH1ComplexCarrierToL2Actual22 w) n),
        H x * actualGapHeightE02_38 (physicalH1ComplexCarrierToL2Actual22 w) x)
    := @_root_.NlsGge.Signed.Periodic.labelled_gap_continuity n H hH
end NlsGge.Signed.Periodic
end
end CP7FT_IN_GAP_CONTINUITY

section CP7FT_IN_GAP_CONTINUITY_3
noncomputable section
open Filter NlsGge.Pilot NlsGge.Schur NlsGge.SpectralFoundations
namespace NlsGge.Signed.Periodic
/-- IN-GAP-CONTINUITY companion (spec 02b:299–307, "only bounded spectral intervals occur"):
along an H¹-convergent sequence, the closed spectral intervals of one fixed label fit in a
single bounded interval. -/
theorem _root_.CP7FinalTarget.IN_GAP_CONTINUITY_3
    (n : ℤ)
    (w : ℕ → WeightedHilbert (sobolevModeWeight (1 : ℝ)))
    (wLimit : WeightedHilbert (sobolevModeWeight (1 : ℝ)))
    (hlim : Tendsto w atTop (nhds wLimit)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ k : ℕ,
      Set.Icc
          (actualGapLowerAllE02_38 (physicalH1ComplexCarrierToL2Actual22 (w k)) n)
          (actualGapUpperAllE02_38 (physicalH1ComplexCarrierToL2Actual22 (w k)) n) ⊆
        Set.Icc (-R) R
    := @_root_.NlsGge.Signed.Periodic.labelled_gap_enclosing_interval_along_tendsto n w wLimit hlim
end NlsGge.Signed.Periodic
end
end CP7FT_IN_GAP_CONTINUITY_3

section CP7FT_IN_GAUSSIAN_SUPPORT
open MeasureTheory ProbabilityTheory Filter AddCircle
open scoped ENNReal Topology ContDiff
noncomputable section
namespace NlsGge.Signed.Periodic
section Reconstruction
open NlsGge.InfiniteVolume
variable {p b : ℝ} (hp : 0 < p) (hb : 0 < b)
    {σ : ℕ → ℝ} (hσ : NlsGge.Signed.IsConvexReference p b σ)
    (s : ℝ) {L : ℝ} (hL : 0 < L)
end Reconstruction
section PhysicalSobolev
open NlsGge.InfiniteVolume
end PhysicalSobolev
end NlsGge.Signed.Periodic
namespace NlsGge.Signed.Periodic
/-- thm:IN-GAUSSIAN-SUPPORT, the chosen physical law, same-sample weighted transport, and all support clauses. -/
theorem _root_.CP7FinalTarget.IN_GAUSSIAN_SUPPORT
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (σ : ℕ → ℝ) (hσ : NlsGge.Signed.IsConvexReference p b σ)
    (L : ℝ) (hL : 0 < L) (s : ℝ) (hs : (1 : ℝ) / 2 < s) :
    ∃ hS : Fact (∀ ξ : ℝ, 0 < (NlsGge.Signed.evenSeries σ) ξ),
      letI : Fact (∀ ξ : ℝ, 0 < (NlsGge.Signed.evenSeries σ) ξ) := hS
      (∀ m : ℕ, Summable (fun n : ℤ =>
        physicalSobolevWeight L m n / (NlsGge.Signed.evenSeries σ) (physicalFrequency L n))) ∧
      (∀ m : ℕ,
        (∀ (A : Finset ℤ) (x y : PeriodicSobolev L m),
          inner ℝ (NlsGge.Pilot.weightedRealProjectionContinuous
            (physicalSobolevWeight L m) A y)
            (x - NlsGge.Pilot.weightedRealProjectionContinuous
              (physicalSobolevWeight L m) A x) = 0) ∧
        (∀ x : PeriodicSobolev L m, Tendsto (fun N : ℕ =>
          NlsGge.Pilot.weightedRealProjectionContinuous (physicalSobolevWeight L m)
            (NlsGge.Pilot.symmetricModes N) x) atTop (𝓝 x))) ∧
      IsProbabilityMeasure (physicalGaussianLaw p b hp hb σ hσ L hL) ∧
      (physicalGaussianLaw p b hp hb σ hσ L hL).map (smoothFourierCoefficients L) =
        fourierCoordinateLaw (NlsGge.Signed.evenSeries σ) L ∧
      (Summable (fun n : ℤ => (1 + physicalFrequency L n ^ 2) ^ (-s)) ∧
        ∃! Γ : Measure (GaussianHilbert (NlsGge.Signed.evenSeries σ) L s),
          IsProbabilityMeasure Γ ∧
          Γ.map (NlsGge.Probability.cmPhysicalCoefficients (NlsGge.Signed.evenSeries σ) L s) =
            fourierCoordinateLaw (NlsGge.Signed.evenSeries σ) L ∧
          (∃ U : (ℤ → ℂ) → SmoothPeriodic L,
            ∃ V : (ℤ → ℂ) → GaussianHilbert (NlsGge.Signed.evenSeries σ) L s,
            ∃ K : SmoothPeriodic L → GaussianHilbert (NlsGge.Signed.evenSeries σ) L s,
              Measurable U ∧ Measurable V ∧ Measurable K ∧
              (fourierCoordinateLaw (NlsGge.Signed.evenSeries σ) L).map U =
                physicalGaussianLaw p b hp hb σ hσ L hL ∧
              (fourierCoordinateLaw (NlsGge.Signed.evenSeries σ) L).map V = Γ ∧
              (physicalGaussianLaw p b hp hb σ hσ L hL).map K = Γ ∧
              (∀ᵐ u ∂physicalGaussianLaw p b hp hb σ hσ L hL,
                NlsGge.Probability.cmPhysicalCoefficients (NlsGge.Signed.evenSeries σ) L s (K u) =
                  smoothFourierCoefficients L u) ∧
              (∀ᵐ z ∂fourierCoordinateLaw (NlsGge.Signed.evenSeries σ) L,
                smoothFourierCoefficients L (U z) = z ∧
                NlsGge.Probability.cmPhysicalCoefficients (NlsGge.Signed.evenSeries σ) L s (V z) = z ∧
                K (U z) = V z ∧
                NlsGge.Probability.cmPhysicalCoefficients (NlsGge.Signed.evenSeries σ) L s (V z) =
                  smoothFourierCoefficients L (U z) ∧
                Tendsto (fun N : ℕ => NlsGge.Pilot.weightedRealProjectionContinuous
                  (NlsGge.Probability.cmPhysicalAmbientWeight (NlsGge.Signed.evenSeries σ) L s)
                  (NlsGge.Pilot.symmetricModes N) (V z)) atTop (𝓝 (V z)) ∧
                (∀ m : ℕ, ∃ x : PeriodicSobolev L m,
                  (show NlsGge.Pilot.WeightedHilbert (physicalSobolevWeight L m) from x).val = z ∧
                  Tendsto (fun N : ℕ => NlsGge.Pilot.weightedRealProjectionContinuous
                    (physicalSobolevWeight L m) (NlsGge.Pilot.symmetricModes N) x)
                    atTop (𝓝 x)) ∧
                (∀ k : ℕ, TendstoUniformlyOn
                  (fun N y => iteratedDeriv k (fourierPartial L N z) y)
                  (iteratedDeriv k (U z).val.toFun) atTop (Set.Icc 0 L)))) ∧
          Integrable (fun x => ‖x‖ ^ 2) Γ ∧
          (∫ x, ‖x‖ ^ 2 ∂Γ) =
            ∑' n : ℤ, (1 + physicalFrequency L n ^ 2) ^ (-s) ∧
          (∀ (x : GaussianHilbert (NlsGge.Signed.evenSeries σ) L s) (r : ℝ), 0 < r →
            0 < Γ (Metric.ball x r)) ∧
          (∀ (A : Finset ℤ) (x y : GaussianHilbert (NlsGge.Signed.evenSeries σ) L s),
            inner ℝ (NlsGge.Pilot.weightedRealProjectionContinuous
              (NlsGge.Probability.cmPhysicalAmbientWeight (NlsGge.Signed.evenSeries σ) L s) A y)
              (x - NlsGge.Pilot.weightedRealProjectionContinuous
                (NlsGge.Probability.cmPhysicalAmbientWeight (NlsGge.Signed.evenSeries σ) L s) A x) = 0) ∧
          (∀ x : GaussianHilbert (NlsGge.Signed.evenSeries σ) L s, Tendsto (fun N : ℕ =>
            NlsGge.Pilot.weightedRealProjectionContinuous
              (NlsGge.Probability.cmPhysicalAmbientWeight (NlsGge.Signed.evenSeries σ) L s)
              (NlsGge.Pilot.symmetricModes N) x) atTop (𝓝 x)) ∧
          ∃ hG : IsGaussian Γ,
            letI : IsGaussian Γ := hG
            (∀ Λ : GaussianHilbert (NlsGge.Signed.evenSeries σ) L s →L[ℝ] ℝ, (∫ x, Λ x ∂Γ) = 0) ∧
            (∀ n : ℤ,
              Γ.map (fun x => (NlsGge.Probability.cmPhysicalCoefficients (NlsGge.Signed.evenSeries σ) L s x n).re) =
                gaussianReal 0 (Real.toNNReal (1 / (2 * (NlsGge.Signed.evenSeries σ) (physicalFrequency L n)))) ∧
              Γ.map (fun x => (NlsGge.Probability.cmPhysicalCoefficients (NlsGge.Signed.evenSeries σ) L s x n).im) =
                gaussianReal 0 (Real.toNNReal (1 / (2 * (NlsGge.Signed.evenSeries σ) (physicalFrequency L n))))) ∧
            (∀ h : @NlsGge.Probability.CameronMartinSpace (GaussianHilbert (NlsGge.Signed.evenSeries σ) L s) _ _ _ _ Γ hG,
              Summable (fun n : ℤ => (NlsGge.Signed.evenSeries σ) (physicalFrequency L n) *
                ‖NlsGge.Probability.cmPhysicalCoefficients (NlsGge.Signed.evenSeries σ) L s
                  (@NlsGge.Probability.cameronMartinInclusion (GaussianHilbert (NlsGge.Signed.evenSeries σ) L s)
                    _ _ _ _ _ _ Γ hG h) n‖ ^ 2) ∧
              @NlsGge.Probability.cameronMartinNormSq (GaussianHilbert (NlsGge.Signed.evenSeries σ) L s) _ _ _ _ Γ hG h =
                2 * ∑' n : ℤ, (NlsGge.Signed.evenSeries σ) (physicalFrequency L n) *
                  ‖NlsGge.Probability.cmPhysicalCoefficients (NlsGge.Signed.evenSeries σ) L s
                    (@NlsGge.Probability.cameronMartinInclusion (GaussianHilbert (NlsGge.Signed.evenSeries σ) L s)
                      _ _ _ _ _ _ Γ hG h) n‖ ^ 2 ∧
              ENNReal.ofReal (@NlsGge.Probability.cameronMartinNormSq
                (GaussianHilbert (NlsGge.Signed.evenSeries σ) L s) _ _ _ _ Γ hG h) =
                physicalCMEnergy (NlsGge.Signed.evenSeries σ) L (NlsGge.Probability.cmPhysicalCoefficients (NlsGge.Signed.evenSeries σ) L s
                  (@NlsGge.Probability.cameronMartinInclusion (GaussianHilbert (NlsGge.Signed.evenSeries σ) L s)
                    _ _ _ _ _ _ Γ hG h))) ∧
            (∀ x : GaussianHilbert (NlsGge.Signed.evenSeries σ) L s,
              x ∈ Set.range (@NlsGge.Probability.cameronMartinInclusion
                (GaussianHilbert (NlsGge.Signed.evenSeries σ) L s) _ _ _ _ _ _ Γ hG) ↔
                physicalCMEnergy (NlsGge.Signed.evenSeries σ) L (NlsGge.Probability.cmPhysicalCoefficients (NlsGge.Signed.evenSeries σ) L s x) < ⊤))
    := @_root_.NlsGge.Signed.Periodic.gaussian_support p b hp hb σ hσ L hL s hs
end NlsGge.Signed.Periodic
end
end CP7FT_IN_GAUSSIAN_SUPPORT

section CP7FT_IN_GEVREY_CUTOFF
open NlsGge.InfiniteVolume.Analysis
open scoped ContDiff
theorem _root_.CP7FinalTarget.IN_GEVREY_CUTOFF :
    -- for p > 2 an order 1 < σ < p/2 exists (so the statements below apply to such an order)
    (∀ p : ℝ, 2 < p → ∃ σ : ℝ, 1 < σ ∧ σ < p / 2) ∧
    ∀ σ : ℝ, 1 < σ →
      -- cutoffs: bounded I ⋐ J
      (∀ I J : Set ℝ, Bornology.IsBounded I → closure I ⊆ interior J →
        ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ interior J ∧
          (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ (∀ x ∈ I, χ x = 1) ∧
          ∃ C : ℝ, 1 ≤ C ∧ GevreyBound σ C χ) ∧
      -- nonnegative compact Gevrey mollifiers of integral one inside every interval (a,b)
      (∀ a b : ℝ, a < b →
        ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧ tsupport ρ ⊆ Set.Ioo a b ∧
          (∀ x, 0 ≤ ρ x) ∧ (∫ x, ρ x) = 1 ∧ ∃ C : ℝ, 1 ≤ C ∧ GevreyBound σ C ρ)
    := _root_.NlsGge.InfiniteVolume.Analysis.compact_gevrey_cutoffs
end CP7FT_IN_GEVREY_CUTOFF

section CP7FT_IN_GRADE_CHANGE
open scoped ComplexConjugate
namespace NlsGge.Hierarchy.Positive
theorem _root_.CP7FinalTarget.IN_GRADE_CHANGE :
    -- U is conjugate-linear
    (∀ (c : ℂ) (h g : GradedField),
      gradeChange (fun k x => c * h k x + g k x) =
        fun m x => conj c * gradeChange h m x + gradeChange g m x) ∧
    -- U preserves pointwise squared norms (componentwise, and as the pointwise ℓ² norm)
    (∀ (h : GradedField) (m : ℕ) (x : ℝ), ‖gradeChange h (m + 1) x‖ ^ 2 = ‖h m x‖ ^ 2) ∧
    (∀ (h : GradedField) (x : ℝ), pointwiseSqNorm (gradeChange h) x = pointwiseSqNorm h x) ∧
    -- U 𝒜_u = A_u U
    (∀ (u : ℝ → ℂ) (h : GradedField),
      gradeChange (zeroBasedOperator u h) = oneBasedOperator u (gradeChange h)) ∧
    -- U v_u = ū e₁
    (∀ u : ℝ → ℂ, gradeChange (zeroBasedSeed u) = oneBasedSeed u) ∧
    -- F_{j,m} = i^{m-1} \overline{(𝒜_u^j v_u)_{m-1}} for j ≥ 0, m ≥ 1
    (∀ (u : ℝ → ℂ) (j m : ℕ) (x : ℝ), 1 ≤ m →
      gradedComponent j m u x =
        Complex.I ^ (m - 1) * conj ((zeroBasedOperator u)^[j] (zeroBasedSeed u) (m - 1) x))
    := _root_.NlsGge.Hierarchy.Positive.grade_conventions_agree
end NlsGge.Hierarchy.Positive
end CP7FT_IN_GRADE_CHANGE

section CP7FT_IN_GRADED_SYMMETRY
open scoped ComplexConjugate ContDiff
namespace NlsGge.Hierarchy.Positive
theorem _root_.CP7FinalTarget.IN_GRADED_SYMMETRY :
    -- periodic: ⟨h, 𝒜_u g⟩ = ⟨𝒜_u h, g⟩ for smooth periodic u and finite smooth periodic h, g
    (∀ (L : ℝ) (u : ℝ → ℂ) (h g : GradedField), 0 < L →
      ContDiff ℝ ∞ u → Function.Periodic u L →
      (∀ k, ContDiff ℝ ∞ (h k) ∧ Function.Periodic (h k) L) →
      (∀ k, ContDiff ℝ ∞ (g k) ∧ Function.Periodic (g k) L) →
      HasFiniteGrades h → HasFiniteGrades g →
      periodPairing L h (zeroBasedOperator u g) = periodPairing L (zeroBasedOperator u h) g) ∧
    -- the iterates 𝒜_u^m v_u are supported in grades 0, …, m
    (∀ (u : ℝ → ℂ) (m k : ℕ), m < k → (zeroBasedOperator u)^[m] (zeroBasedSeed u) k = 0) ∧
    -- line: the same symmetry for compactly supported smooth data and vectors
    (∀ (u : ℝ → ℂ) (h g : GradedField),
      ContDiff ℝ ∞ u → HasCompactSupport u →
      (∀ k, ContDiff ℝ ∞ (h k) ∧ HasCompactSupport (h k)) →
      (∀ k, ContDiff ℝ ∞ (g k) ∧ HasCompactSupport (g k)) →
      HasFiniteGrades h → HasFiniteGrades g →
      linePairing h (zeroBasedOperator u g) = linePairing (zeroBasedOperator u h) g)
    := _root_.NlsGge.Hierarchy.Positive.graded_operator_symmetric
end NlsGge.Hierarchy.Positive
end CP7FT_IN_GRADED_SYMMETRY

section CP7FT_IN_HIERARCHY_GENERATOR
noncomputable section
open MeasureTheory
open scoped ComplexConjugate ContDiff
namespace NlsGge.InfiniteVolume.Hierarchy.CP7GeneratorProbe
end NlsGge.InfiniteVolume.Hierarchy.CP7GeneratorProbe
namespace NlsGge.InfiniteVolume.Hierarchy
open CP7GeneratorProbe
/-- Formal statement. -/
theorem _root_.CP7FinalTarget.IN_HIERARCHY_GENERATOR :
    ∀ j : ℕ,
      -- (1) variational normalization `P_j(u) = −i δQ_{2j}/δū`: for every smooth field and every smooth variation compactly
      --     supported in a bounded interval, the real first variation of the local charge is twice the real pairing with
      --     `δQ_{2j}/δū = i P_j(u)` (on the line; no finite whole-line charge, no period factor)
      (∀ (u φ : ℝ → ℂ), ContDiff ℝ ∞ u → ContDiff ℝ ∞ φ → ∀ a b : ℝ, a < b → tsupport φ ⊆ Set.Ioo a b →
        HasDerivAt (fun ε : ℝ => localCharge j a b (fun x => u x + (ε : ℂ) * φ x))
          (2 * (∫ x in a..b, conj (φ x) * (Complex.I * hiGenerator j u x)).re) 0) ∧
      -- (2) principal part `(−1)^{j+1} i ∂^{2j} u` plus `N_j(u)`, every monomial of `N_j` of odd field degree `d ≥ 3` and
      --     total derivative count `2j + 1 − d` (hence ≤ 2j − 2: no variable-coefficient term of order 2j − 1)
      (∃ N : MvPolynomial (ℕ × Bool) ℂ,
        (∀ m ∈ N.support, Odd m.degree ∧ 3 ≤ m.degree ∧ derivCount m + m.degree = 2 * j + 1) ∧
        ∀ u : ℝ → ℂ, ContDiff ℝ ∞ u → ∀ x : ℝ,
          hiGenerator j u x = (-1 : ℂ) ^ (j + 1) * Complex.I * iteratedDeriv (2 * j) u x +
            MvPolynomial.eval (jetVal u x) N) ∧
      -- (3) zero-curvature identity of the temporal matrix for the same vector field, at `z = iζ/2`:
      --     `U_t − (V_j)_x + [U, V_j] = 0`, `U = −izσ₃ + [[0,q],[r,0]]`, `q_t = −2^{2j}B_{2j+1}`, `r_t = 2^{2j}C_{2j+1}`
      (∀ (q r : ℝ → ℂ), ContDiff ℝ ∞ q → ContDiff ℝ ∞ r → ∀ (ζ : ℂ) (x : ℝ),
        let z : ℂ := Complex.I * ζ / 2
        let U : Matrix (Fin 2) (Fin 2) ℂ := !![-Complex.I * z, q x; r x, Complex.I * z]
        let Ut : Matrix (Fin 2) (Fin 2) ℂ :=
          !![0, -((2 : ℂ) ^ (2 * j)) * (generatorABC q r (2 * j + 1)).2.1 x;
             (2 : ℂ) ^ (2 * j) * (generatorABC q r (2 * j + 1)).2.2 x, 0]
        let Vx : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i k => deriv (fun y => temporalMatrix q r j ζ y i k) x
        Ut - Vx + (U * temporalMatrix q r j ζ x - temporalMatrix q r j ζ x * U) = 0) ∧
      -- (4) the two lowest generators
      (∀ u : ℝ → ℂ, ContDiff ℝ ∞ u → ∀ x : ℝ,
        hiGenerator 0 u x = -Complex.I * u x ∧
        hiGenerator 1 u x = Complex.I * iteratedDeriv 2 u x - 2 * Complex.I * (‖u x‖ ^ 2 : ℝ) * u x)
    := _root_.NlsGge.InfiniteVolume.Hierarchy.generator_euler_and_zeroCurvature
end NlsGge.InfiniteVolume.Hierarchy
end
end CP7FT_IN_HIERARCHY_GENERATOR

section CP7FT_IN_HIERARCHY_PERIODIC
noncomputable section
open MeasureTheory NlsGge.Pilot NlsGge.GKDefinitionDesign NlsGge.Sobolev38 NlsGge.Birkhoff
open NlsGge.Signed.Periodic NlsGge.ThirdConsultation
open scoped ContDiff
namespace NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsR96
open NlsGge.InfiniteVolume.Hierarchy
end NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsR96
end
noncomputable section
namespace NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsRawProbe
open NlsGge.Pilot NlsGge.Birkhoff NlsGge.GKDefinitionDesign NlsGge.ThirdConsultation
open NlsGge.Atomic.Common NlsGge.Sobolev38 NlsGge.SpectralFoundations
open NlsGge.InfiniteVolume.Hierarchy NlsGge.Signed.Periodic
end NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsRawProbe
end
noncomputable section
namespace NlsGge.InfiniteVolume.Hierarchy.CP7HierarchyPeriodicR97
open MeasureTheory Topology NlsGge.Pilot NlsGge.GKDefinitionDesign NlsGge.Sobolev38 NlsGge.Birkhoff
open NlsGge.Signed.Periodic NlsGge.ThirdConsultation NlsGge.InfiniteVolume NlsGge.InfiniteVolume.Hierarchy
open NlsGge.Atomic.Common
open NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsR96
open scoped ContDiff NNReal
end NlsGge.InfiniteVolume.Hierarchy.CP7HierarchyPeriodicR97
end
noncomputable section
namespace NlsGge.InfiniteVolume.Hierarchy.CP7HierarchyPeriodicR97
open MeasureTheory NlsGge.Signed.Periodic NlsGge.InfiniteVolume NlsGge.InfiniteVolume.Hierarchy
open NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsR96 NlsGge.Signed.Periodic.CP7FP01Probe
open scoped NNReal
theorem _root_.CP7FinalTarget.IN_HIERARCHY_PERIODIC (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement) :
    ∀ (c : ℕ → ℝ≥0) (cminus cplus : ℝ), 0 < cminus → (∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) →
    ∀ (L : ℝ) (hL : 0 < L), ∃ Ψ : SmoothPeriodic L → CompatiblePath, ∃ hper : ∀ u, Ψ u ∈ periodicPathSet L,
      -- Borel on smooth periodic fields (equivalently levelwise, `measurable_compatiblePath_iff`)
      Measurable Ψ ∧
      -- packaging of the APPROVED raw stage: the slices of `Ψ u` are smooth `L`-periodic representatives of the
      -- raw `L²` path, at every level and every time (this fixes `Ψ` uniquely: `rawOfPeriodicPath_injective`)
      (∀ u : SmoothPeriodic L, rawOfPeriodicPath L ⟨Ψ u, hper u⟩ = fun n t => rawPathL2 L n u t) ∧
      -- one initial sample
      (∀ u : SmoothPeriodic L, evaluateZero (Ψ u) = u.val) ∧
      -- global joint smooth solutions of all normalized component equations
      (∀ u : SmoothPeriodic L, IsComponentSolution (Ψ u)) ∧
      -- joint-time flows (finite compositions agree independently of order)
      (∀ (u : SmoothPeriodic L) (h : FiniteTimes), ∃ w : SmoothPeriodic L,
        w.val = evaluateZero (shift h 0 (Ψ u)) ∧ shift h 0 (Ψ u) = Ψ w) ∧
      -- the law, for the positive factorial-four canonical law characterized by FP-01
      (∀ μ : Measure (SmoothPeriodic L), IsProbabilityMeasure μ →
        IsFourierCanonicalLimit (positiveFactorialFour c) L hL μ →
          IsProbabilityMeasure (μ.map Ψ) ∧
          (∀ (h : FiniteTimes) (y : ℝ), (μ.map Ψ).map (shift h y) = μ.map Ψ) ∧
          (∀ h : FiniteTimes, (μ.map Ψ).map (fun f => evaluateZero (shift h 0 f)) = μ.map (fun u => u.val)) ∧
          -- Π_L, read on the periodic paths, has the APPROVED raw joint law as its raw image
          @Measure.map _ _ _ rawPathFamilyMeasurable (rawOfPeriodicPath L)
              (μ.map (fun u => (⟨Ψ u, hper u⟩ : PeriodicCompatiblePath L))) = rawPathLaw L μ)
    := @_root_.NlsGge.InfiniteVolume.Hierarchy.CP7HierarchyPeriodicR97.periodic_hierarchy_construction hIN
end NlsGge.InfiniteVolume.Hierarchy.CP7HierarchyPeriodicR97
end
end CP7FT_IN_HIERARCHY_PERIODIC

section CP7FT_IN_JACOBI
open scoped ComplexConjugate ContDiff
namespace NlsGge.Hierarchy.Positive
theorem _root_.CP7FinalTarget.IN_JACOBI :
    -- periodic: (-1)^{j+1} ∫₀ᴸ u p_{2j+1} = ⟨v_u, 𝒜^{2j} v_u⟩ = ‖𝒜^j v_u‖²_{L²(𝕋_L; ℓ²)} ≥ 0
    (∀ (j : ℕ) (L : ℝ) (u : ℝ → ℂ), 0 < L → ContDiff ℝ ∞ u → Function.Periodic u L →
      (-1 : ℂ) ^ (j + 1) * (∫ x in (0 : ℝ)..L, u x * riccatiCoefficient u (2 * j + 1) x) =
          periodPairing L (zeroBasedSeed u)
            ((zeroBasedOperator u)^[2 * j] (zeroBasedSeed u)) ∧
      periodPairing L (zeroBasedSeed u) ((zeroBasedOperator u)^[2 * j] (zeroBasedSeed u)) =
          (((∫ x in (0 : ℝ)..L,
              pointwiseSqNorm ((zeroBasedOperator u)^[j] (zeroBasedSeed u)) x) : ℝ) : ℂ) ∧
      0 ≤ ∫ x in (0 : ℝ)..L, pointwiseSqNorm ((zeroBasedOperator u)^[j] (zeroBasedSeed u)) x) ∧
    -- line: the same identities for compactly supported smooth fields
    (∀ (j : ℕ) (u : ℝ → ℂ), ContDiff ℝ ∞ u → HasCompactSupport u →
      (-1 : ℂ) ^ (j + 1) * (∫ x, u x * riccatiCoefficient u (2 * j + 1) x) =
          linePairing (zeroBasedSeed u) ((zeroBasedOperator u)^[2 * j] (zeroBasedSeed u)) ∧
      linePairing (zeroBasedSeed u) ((zeroBasedOperator u)^[2 * j] (zeroBasedSeed u)) =
          (((∫ x, pointwiseSqNorm ((zeroBasedOperator u)^[j] (zeroBasedSeed u)) x) : ℝ) : ℂ) ∧
      0 ≤ ∫ x, pointwiseSqNorm ((zeroBasedOperator u)^[j] (zeroBasedSeed u)) x)
    := _root_.NlsGge.Hierarchy.Positive.jacobi_charge_identity
end NlsGge.Hierarchy.Positive
end CP7FT_IN_JACOBI

section CP7FT_IN_LOCAL_GALERKIN
open Filter Topology
open NlsGge.Pilot NlsGge.Sobolev38 NlsGge.Birkhoff NlsGge.InfiniteVolume NlsGge.Signed
open NlsGge.ThirdConsultation.PDE
namespace NlsGge.Signed.Periodic
theorem _root_.CP7FinalTarget.IN_LOCAL_GALERKIN :
    -- (I) every fixed h² ball: injectivity of T_N, |Jacobian| ≥ 1/2, uniform convergence to 1
    (∀ R : ℝ,
      (∃ N₀ : ℕ, ∀ N ≥ N₀, Set.InjOn (actualBirkhoffInput38.TN N) (ballV38 N R)) ∧
      (∀ᶠ N : ℕ in atTop, ∀ x ∈ ballV38 N R, (1 / 2 : ℝ) ≤ |actualBirkhoffInput38.detTN N x|) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ x ∈ ballV38 N R,
        |(|actualBirkhoffInput38.detTN N x| - 1)| < ε)) ∧
    -- (II) inverse branch in E_s, and (III) identification with preimages in fixed h² balls,
    -- for every convex reference at p > 2, b > 0 and 1/2 < s < 1 - 1/p
    (∀ {p b : ℝ} (hp : 2 < p) (_hb : 0 < b) {sc : ℕ → ℝ} (hS : IsConvexReference p b sc)
      (s : ℝ), 1 / 2 < s → s < 1 - 1 / p →
      ∀ z : WeightedCircle (convexEWeight (by linarith) hS s) 1,
      ∃ (N₀ : ℕ) (xN : ℕ → WeightedCircle (convexEWeight (by linarith) hS s) 1)
        (w : WeightedCircle (convexEWeight (by linarith) hS s) 1),
        -- the inverse witness w = T⁻¹ z lies in E_s, solves T w = z, and x_N → w in E_s
        (∀ n, (w : ℤ → ℂ) n = actualBirkhoffInput38.Tinv (z : ℤ → ℂ) n) ∧
        actualBirkhoffInput38.T (w : ℤ → ℂ) = (z : ℤ → ℂ) ∧
        (∀ N ≥ N₀, actualBirkhoffInput38.GalerkinSol38 N (z : ℤ → ℂ) (xN N : ℤ → ℂ)) ∧
        Tendsto xN atTop (𝓝 w) ∧
        (∀ R : ℝ, ∃ N₁ : ℕ, ∀ N ≥ N₁, ∀ y w : SobolevCarrier38 ((2 : ℕ) : ℝ), ‖y‖ ≤ R → ‖w‖ ≤ R →
          actualBirkhoffInput38.GalerkinSol38 N (z : ℤ → ℂ) (carrierCoe38 ((2 : ℕ) : ℝ) y) →
          carrierCoe38 ((2 : ℕ) : ℝ) w = (xN N : ℤ → ℂ) →
          carrierCoe38 ((2 : ℕ) : ℝ) y = (xN N : ℤ → ℂ)))
    := _root_.NlsGge.Signed.Periodic.local_galerkin_inverse
end NlsGge.Signed.Periodic
end CP7FT_IN_LOCAL_GALERKIN

section CP7FT_IN_MEASURE_CE
open MeasureTheory Set
namespace NlsGge.Probability
theorem _root_.CP7FinalTarget.IN_MEASURE_CE {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (𝒢 : MeasurableSpace Ω) (h𝒢 : 𝒢 ≤ mΩ)
    (Z : Ω → ℝ) (hZ : Integrable Z P) :
    StronglyMeasurable[𝒢] (P[Z | 𝒢]) ∧ Integrable (P[Z | 𝒢]) P ∧
    (∀ A, MeasurableSet[𝒢] A → (∫ x in A, P[Z | 𝒢] x ∂P) = ∫ x in A, Z x ∂P) ∧
    (∀ f : Ω → ℝ, StronglyMeasurable[𝒢] f → Integrable f P →
      (∀ A, MeasurableSet[𝒢] A → (∫ x in A, f x ∂P) = ∫ x in A, Z x ∂P) →
      f =ᵐ[P] P[Z | 𝒢]) ∧
    (∀ (W : Ω → ℝ), Integrable W P → ∀ a b : ℝ,
      P[(fun x => a * Z x + b * W x) | 𝒢] =ᵐ[P]
        (fun x => a * P[Z | 𝒢] x + b * P[W | 𝒢] x)) ∧
    ((∀ᵐ x ∂P, 0 ≤ Z x) → ∀ᵐ x ∂P, 0 ≤ P[Z | 𝒢] x) ∧
    (∫ x, P[Z | 𝒢] x ∂P) = (∫ x, Z x ∂P) ∧
    (∫ x, |P[Z | 𝒢] x| ∂P) ≤ (∫ x, |Z x| ∂P) ∧
    (StronglyMeasurable[𝒢] Z → P[Z | 𝒢] =ᵐ[P] Z) ∧
    (∀ ℋ : MeasurableSpace Ω, ℋ ≤ 𝒢 →
      P[P[Z | 𝒢] | ℋ] =ᵐ[P] P[Z | ℋ]) ∧
    (∀ (V : Ω → ℝ) (C : ℝ), StronglyMeasurable[𝒢] V → (∀ x, |V x| ≤ C) →
      Integrable (fun x => V x * Z x) P ∧
      P[(fun x => V x * Z x) | 𝒢] =ᵐ[P] (fun x => V x * P[Z | 𝒢] x)) ∧
    (P[Z | 𝒢 ⊔ MeasurableSpace.generateFrom {A : Set Ω | @MeasurableSet Ω mΩ A ∧ P A = 0}]
      =ᵐ[P] P[Z | 𝒢]) ∧
    (∀ 𝒢' : MeasurableSpace Ω, 𝒢 ≤ 𝒢' → 𝒢' ≤ mΩ →
      (∀ A, MeasurableSet[𝒢'] A → ∃ B, MeasurableSet[𝒢] B ∧ A =ᵐ[P] B) →
      P[Z | 𝒢'] =ᵐ[P] P[Z | 𝒢])
    := @_root_.NlsGge.Probability.conditional_expectation_completion Ω mΩ P _ 𝒢 h𝒢 Z hZ
end NlsGge.Probability
end CP7FT_IN_MEASURE_CE

section CP7FT_IN_MEASURE_CONVERGENCE
open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal Topology
namespace NlsGge.Probability
theorem _root_.CP7FinalTarget.IN_MEASURE_CONVERGENCE {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) :
    (∀ (u : ℕ → Ω → ℝ≥0∞) (f : Ω → ℝ≥0∞),
      (∀ n, Measurable (u n)) → Monotone u →
      (∀ x, Tendsto (fun n => u n x) atTop (𝓝 (f x))) →
      Monotone (fun n => ∫⁻ x, u n x ∂μ) ∧
      Tendsto (fun n => ∫⁻ x, u n x ∂μ) atTop (𝓝 (∫⁻ x, f x ∂μ))) ∧
    (∀ u : ℕ → Ω → ℝ≥0∞, (∀ n, Measurable (u n)) →
      (∫⁻ x, liminf (fun n => u n x) atTop ∂μ) ≤
        liminf (fun n => ∫⁻ x, u n x ∂μ) atTop) ∧
    (∀ (u : ℕ → Ω → ℝ) (f g : Ω → ℝ),
      (∀ n, Measurable (u n)) → Integrable g μ → (∀ᵐ x ∂μ, 0 ≤ g x) →
      (∀ n, ∀ᵐ x ∂μ, |u n x| ≤ g x) →
      (∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (f x))) →
      Integrable f μ ∧ (∀ n, Integrable (u n) μ) ∧
      Tendsto (fun n => ∫ x, |u n x - f x| ∂μ) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ x, u n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)))
    := @_root_.NlsGge.Probability.measure_convergence_foundations Ω _ μ
end NlsGge.Probability
end CP7FT_IN_MEASURE_CONVERGENCE

section CP7FT_IN_MEASURE_KERNEL
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NlsGge.Probability
theorem _root_.CP7FinalTarget.IN_MEASURE_KERNEL {Y X : Type*}
    [MeasurableSpace Y] [MeasurableSpace X]
    (ν : Measure Y) [IsProbabilityMeasure ν]
    (K : Kernel Y X) [IsMarkovKernel K] :
    IsProbabilityMeasure (ν ⊗ₘ K) ∧
    (∀ (B : Set Y) (A : Set X), MeasurableSet B → MeasurableSet A →
      (ν ⊗ₘ K) (B ×ˢ A) = ∫⁻ y in B, K y A ∂ν) ∧
    (∀ ρ : Measure (Y × X), IsProbabilityMeasure ρ →
      (∀ (B : Set Y) (A : Set X), MeasurableSet B → MeasurableSet A →
        ρ (B ×ˢ A) = ∫⁻ y in B, K y A ∂ν) → ρ = ν ⊗ₘ K) ∧
    (∀ h : Y × X → ℝ≥0∞, Measurable h →
      Measurable (fun y => ∫⁻ x, h (y, x) ∂K y) ∧
      (∫⁻ z, h z ∂(ν ⊗ₘ K)) = ∫⁻ y, ∫⁻ x, h (y, x) ∂K y ∂ν) ∧
    (∀ h : Y × X → ℝ, Integrable h (ν ⊗ₘ K) →
      (∀ᵐ y ∂ν, Integrable (fun x => h (y, x)) (K y)) ∧
      Integrable (fun y => ∫ x, h (y, x) ∂K y) ν ∧
      (∫ z, h z ∂(ν ⊗ₘ K)) = ∫ y, ∫ x, h (y, x) ∂K y ∂ν) ∧
    (∀ μ : Measure X, IsProbabilityMeasure μ →
      ν ⊗ₘ Kernel.const Y μ = ν.prod μ)
    := @_root_.NlsGge.Probability.kernel_integral_measurable Y X _ _ ν _ K _
end NlsGge.Probability
end CP7FT_IN_MEASURE_KERNEL

section CP7FT_IN_MEASURE_RN
open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal Topology
namespace NlsGge.Probability
theorem _root_.CP7FinalTarget.IN_MEASURE_RN {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hνμ : ν ≪ μ) :
    ∃ f : Ω → ℝ, Measurable f ∧ (∀ x, 0 ≤ f x) ∧ Integrable f μ ∧
      (∀ A, MeasurableSet A → ν A = ENNReal.ofReal (∫ x in A, f x ∂μ)) ∧
      (∫ x, f x ∂μ) = (ν univ).toReal ∧
      (∀ g : Ω → ℝ, Measurable g → (∀ x, 0 ≤ g x) → Integrable g μ →
        (∀ A, MeasurableSet A → ν A = ENNReal.ofReal (∫ x in A, g x ∂μ)) →
        g =ᵐ[μ] f)
    := @_root_.NlsGge.Probability.finite_measure_radon_nikodym Ω _ μ ν _ _ hνμ
end NlsGge.Probability
end CP7FT_IN_MEASURE_RN

section CP7FT_IN_MEASURE_TONELLI
open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal Topology
namespace NlsGge.Probability
theorem _root_.CP7FinalTarget.IN_MEASURE_TONELLI {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν] :
    (∀ ρ : Measure (X × Y),
      (∀ (A : Set X) (B : Set Y), MeasurableSet A → MeasurableSet B →
        ρ (A ×ˢ B) = μ A * ν B) → ρ = μ.prod ν) ∧
    (∀ f : X × Y → ℝ≥0∞, Measurable f →
      Measurable (fun x => ∫⁻ y, f (x, y) ∂ν) ∧
      Measurable (fun y => ∫⁻ x, f (x, y) ∂μ) ∧
      (∫⁻ z, f z ∂μ.prod ν) = ∫⁻ x, ∫⁻ y, f (x, y) ∂ν ∂μ ∧
      (∫⁻ z, f z ∂μ.prod ν) = ∫⁻ y, ∫⁻ x, f (x, y) ∂μ ∂ν) ∧
    (∀ (𝕜 : Type) [RCLike 𝕜] (f : X × Y → 𝕜), Integrable f (μ.prod ν) →
      (∀ᵐ x ∂μ, Integrable (fun y => f (x, y)) ν) ∧
      (∀ᵐ y ∂ν, Integrable (fun x => f (x, y)) μ) ∧
      Integrable (fun x => ∫ y, f (x, y) ∂ν) μ ∧
      Integrable (fun y => ∫ x, f (x, y) ∂μ) ν ∧
      (∫ z, f z ∂μ.prod ν) = ∫ x, ∫ y, f (x, y) ∂ν ∂μ ∧
      (∫ z, f z ∂μ.prod ν) = ∫ y, ∫ x, f (x, y) ∂μ ∂ν) ∧
    (∀ f : X × Y → ℝ≥0∞, Measurable f → (∫⁻ z, f z ∂μ.prod ν) < ∞ →
      (∀ᵐ x ∂μ, (∫⁻ y, f (x, y) ∂ν) < ∞) ∧
      (∀ᵐ y ∂ν, (∫⁻ x, f (x, y) ∂μ) < ∞))
    := @_root_.NlsGge.Probability.product_tonelli_fubini X Y _ _ μ ν _ _
end NlsGge.Probability
end CP7FT_IN_MEASURE_TONELLI

section CP7FT_IN_MEASURE_UNIQUENESS
open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal Topology
universe u v
namespace NlsGge.Probability
theorem _root_.CP7FinalTarget.IN_MEASURE_UNIQUENESS :
    (∀ (X : Type u) [mX : MeasurableSpace X] (μ ν : Measure X)
      [IsFiniteMeasure μ] [IsFiniteMeasure ν] (C : Set (Set X)),
      mX = MeasurableSpace.generateFrom C → IsPiSystem C → univ ∈ C →
      (∀ A ∈ C, μ A = ν A) → μ = ν) ∧
    (∀ (X : Type u) (C : Set (Set X)) (D : MeasurableSpace.DynkinSystem X),
      IsPiSystem C → (∀ A ∈ C, D.Has A) →
      ∀ A, MeasurableSet[MeasurableSpace.generateFrom C] A → D.Has A) ∧
    (∀ (X : Type u) [mX : MeasurableSpace X] [StandardBorelSpace X],
      ∃ C : Set (Set X), C.Countable ∧ IsSetAlgebra C ∧
        mX = MeasurableSpace.generateFrom C ∧
        (∀ (Y : Type v) [MeasurableSpace Y] (μ : Measure Y)
          (K L : Kernel Y X) [IsMarkovKernel K] [IsMarkovKernel L],
          (∀ A ∈ C, ∀ᵐ y ∂μ, K y A = L y A) →
          ∃ N : Set Y, MeasurableSet N ∧ μ N = 0 ∧ ∀ y ∉ N, K y = L y))
    := _root_.NlsGge.Probability.finite_measure_determining_algebra
end NlsGge.Probability
end CP7FT_IN_MEASURE_UNIQUENESS

section CP7FT_IN_PERIODIC_INTERPOLATION
open MeasureTheory
open scoped ContDiff
namespace NlsGge.Hierarchy.Positive
--
theorem _root_.CP7FinalTarget.IN_PERIODIC_INTERPOLATION
    (j k : ℕ) (hj : 1 ≤ j) (hk : k ≤ j)
    (L : ℝ) (hL : 0 < L) (u : ℝ → ℂ)
    (hu : ContDiff ℝ ∞ u) (hperiod : Function.Periodic u L) :
    let μ : Measure ℝ := volume.restrict (Set.Ioc 0 L)
    let p : ℕ → ℝ := fun m => 2 * ((j : ℝ) + 1) / ((m : ℝ) + 1)
    let N : ℕ → ℝ := fun m =>
      (eLpNorm (iteratedDeriv m u) (ENNReal.ofReal (p m)) μ).toReal
    if k = 0 then
      N k = (eLpNorm u (ENNReal.ofReal (2 * (j : ℝ) + 2)) μ).toReal
    else if k = j then
      N k = (eLpNorm (iteratedDeriv j u) 2 μ).toReal
    else
      N k ≤ ((2 * (j : ℝ) + 1) ^
          ((k : ℝ) * ((j : ℝ) - (k : ℝ)) / 2)) *
        ((eLpNorm u (ENNReal.ofReal (2 * (j : ℝ) + 2)) μ).toReal ^
          (1 - (k : ℝ) / (j : ℝ))) *
        ((eLpNorm (iteratedDeriv j u) 2 μ).toReal ^
          ((k : ℝ) / (j : ℝ)))
    := @_root_.NlsGge.Hierarchy.Positive.period_independent_interpolation j k hj hk L hL u hu hperiod
end NlsGge.Hierarchy.Positive
end CP7FT_IN_PERIODIC_INTERPOLATION

section CP7FT_IN_PHYSICAL_PERIOD
open MeasureTheory
open scoped ContDiff
noncomputable section
namespace NlsGge.Signed.Periodic
end NlsGge.Signed.Periodic
open NlsGge.Pilot NlsGge.GKDefinitionDesign NlsGge.SpectralFoundations
open NlsGge.Hierarchy.Positive NlsGge.Signed
open scoped ENNReal
namespace NlsGge.Signed.Periodic.CP7PhysicalPeriodProbe
end NlsGge.Signed.Periodic.CP7PhysicalPeriodProbe
namespace NlsGge.Signed.Periodic
open CP7PhysicalPeriodProbe
/--
Uncertified IN-BIRKHOFF/IN-SPECTRAL-TRACE conclusions are not hypotheses.
-/
theorem _root_.CP7FinalTarget.IN_PHYSICAL_PERIOD :
    ∀ (L : ℝ) (hL : 0 < L),
      (∀ u : SmoothPeriodic L,
        (∀ j : ℕ, periodCharge j 1 (periodUnitize L u).val.toFun =
          L ^ (2 * j + 1) * periodCharge j L u.val.toFun) ∧
        (∀ n : ℤ, smoothFourierCoefficients 1 (periodUnitize L u) n =
          (Real.sqrt L : ℂ) * smoothFourierCoefficients L u n) ∧
        (∀ n : ℤ, physicalPhi L u n =
          (Real.sqrt L : ℂ)⁻¹ * physicalBirkhoff (unitL2 L u) n) ∧
        HasSum (physicalAction L u) (periodCharge 0 L u.val.toFun) ∧
        (∀ ζ : ℂ, (∀ i j : Fin 2,
          Summable (fun k : ℕ => actualComplexZsDysonTerm u.val.toFun ζ k L i j)) ∧
          physicalHalfTrace L u ζ =
            actualPhysicalUnitHalfTrace32 (unitL2 L u) ((L : ℂ) * ζ)) ∧
        (∀ lam : ℝ, actualGapHeightE02_38 (unitL2 L u) (L * lam) =
          L * physicalHeight L u lam) ∧
        (∀ n : ℤ,
          IntervalIntegrable (physicalHeight L u) volume (gapLower L u n) (gapUpper L u n) ∧
          physicalAction L u n = (2 * L / Real.pi) *
            ∫ lam in (gapLower L u n)..(gapUpper L u n), physicalHeight L u lam) ∧
        (∀ j : ℕ, Integrable (fun lam : ℝ => (2 * lam) ^ (2 * j) * physicalHeight L u lam) ∧
          periodCharge j L u.val.toFun = (2 * L / Real.pi) *
            ∫ lam : ℝ, (2 * lam) ^ (2 * j) * physicalHeight L u lam)) ∧
      (∀ (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ) (B η : ℝ),
        IsConvexReferenceWith p b σ B η →
        (∀ r : ℝ, evenSeries (scaledCoefficients L σ) r = L⁻¹ * evenSeries σ (r / L)) ∧
        IsConvexReferenceWith p (b / L) (scaledCoefficients L σ) (B / L) (η / L) ∧
        (∀ n : ℤ, L * evenSeries (scaledCoefficients L σ) (physicalFrequency 1 n) =
          evenSeries σ (physicalFrequency L n))) ∧
      (∀ N : ℕ,
        (volume : Measure (Plane N)).map (fun z => (Real.sqrt L) • z) =
          (ENNReal.ofReal (L ^ (2 * N + 1)))⁻¹ • volume ∧
        (volume : Measure (Fin (2 * N + 1) → ℝ)).map (fun I => L • I) =
          (ENNReal.ofReal (L ^ (2 * N + 1)))⁻¹ • volume) ∧
      (∀ (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
        (σ : ℕ → ℝ) (hσ : IsConvexReference p b σ)
        (P : ℕ →₀ ℝ) (N : ℕ),
        let β : ℕ → ℝ := fun j => σ j + P j
        ∃ hE : EnergySummable β L N,
        ∃ hE₁ : EnergySummable (scaledCoefficients L β) 1 N,
          0 < rawCanonical β L N hE ∧ rawCanonical β L N hE < ⊤ ∧
          0 < rawCanonical (scaledCoefficients L β) 1 N hE₁ ∧
          rawCanonical (scaledCoefficients L β) 1 N hE₁ < ⊤ ∧
          0 < rawFree (evenSeries σ) L N ∧ rawFree (evenSeries σ) L N < ⊤ ∧
          0 < rawFree (evenSeries (scaledCoefficients L σ)) 1 N ∧
          rawFree (evenSeries (scaledCoefficients L σ)) 1 N < ⊤ ∧
          rawCanonical (scaledCoefficients L β) 1 N hE₁ =
            ENNReal.ofReal (L ^ (2 * N + 1)) * rawCanonical β L N hE ∧
          rawFree (evenSeries (scaledCoefficients L σ)) 1 N =
            ENNReal.ofReal (L ^ (2 * N + 1)) * rawFree (evenSeries σ) L N ∧
          rawFree (evenSeries σ) L N =
            ENNReal.ofReal (∏ i : Fin (2 * N + 1),
              Real.pi / evenSeries σ (physicalFrequency L (mode N i))) ∧
          0 < (rawCanonical β L N hE).toReal / (rawFree (evenSeries σ) L N).toReal ∧
          (rawCanonical (scaledCoefficients L β) 1 N hE₁).toReal /
              (rawFree (evenSeries (scaledCoefficients L σ)) 1 N).toReal =
            (rawCanonical β L N hE).toReal / (rawFree (evenSeries σ) L N).toReal)
    := _root_.NlsGge.Signed.Periodic.physical_period_transport
end NlsGge.Signed.Periodic
end
end CP7FT_IN_PHYSICAL_PERIOD

section CP7FT_IN_POSITIVE_DENSITIES
open scoped ComplexConjugate ContDiff
namespace NlsGge.Hierarchy.Positive
theorem _root_.CP7FinalTarget.IN_POSITIVE_DENSITIES :
    -- (1) ρ_{2j} is a nonnegative real polynomial in Re/Im of u, u', …, u^{(j)}:
    --     variable (n, false) ↦ Re u^{(n)}(x), (n, true) ↦ Im u^{(n)}(x), n ≤ j
    (∀ j : ℕ, ∃ R : MvPolynomial (Fin (j + 1) × Bool) ℝ,
      (∀ y : Fin (j + 1) × Bool → ℝ, 0 ≤ MvPolynomial.eval y R) ∧
      ∀ (u : ℝ → ℂ), ContDiff ℝ ∞ u → ∀ x : ℝ,
        density j u x = MvPolynomial.eval
          (fun v : Fin (j + 1) × Bool =>
            if v.2 then (iteratedDeriv v.1 u x).im else (iteratedDeriv v.1 u x).re) R) ∧
    -- (2) smooth periodic field: Q_{2j,L} = (-1)^{j+1} ∫₀ᴸ u p_{2j+1} = ∫₀ᴸ ρ_{2j}
    (∀ (j : ℕ) (L : ℝ) (u : ℝ → ℂ), 0 < L → ContDiff ℝ ∞ u → Function.Periodic u L →
      ((periodCharge j L u : ℝ) : ℂ) =
          (-1 : ℂ) ^ (j + 1) * ∫ x in (0 : ℝ)..L, u x * riccatiCoefficient u (2 * j + 1) x ∧
      periodCharge j L u = ∫ x in (0 : ℝ)..L, density j u x) ∧
    -- (3) every smooth field, pointwise: (-1)^{j+1} p_{j+1} = (-i)^j F_{j,1}, |p_{j+1}|² ≤ ρ_{2j}
    (∀ (j : ℕ) (u : ℝ → ℂ), ContDiff ℝ ∞ u → ∀ x : ℝ,
      (-1 : ℂ) ^ (j + 1) * riccatiCoefficient u (j + 1) x =
          (-Complex.I) ^ j * gradedComponent j 1 u x ∧
      ‖riccatiCoefficient u (j + 1) x‖ ^ 2 ≤ density j u x) ∧
    -- (4) Borel on smooth fields (local smooth topology, DEF-SMOOTH): local densities and
    --     compact-interval integrals
    (∀ (j : ℕ) (x : ℝ),
      Measurable (fun u : NlsGge.InfiniteVolume.SmoothLocal => density j u.toFun x)) ∧
    (∀ (j : ℕ) (a b : ℝ),
      Measurable (fun u : NlsGge.InfiniteVolume.SmoothLocal =>
        ∫ x in a..b, density j u.toFun x)) ∧
    -- Local-domain versions (resubmission): fields in DEF-SMOOTH's `SmoothField U = C^∞(U; ℂ)` for
    -- every open `U ⊆ ℝ` (stored zero-extended; only points of `U` are used), points `x ∈ U`, and
    -- compact intervals contained in `U`.
    -- (1') the same polynomial representation of ρ_{2j} at every point of the domain
    (∀ j : ℕ, ∃ R : MvPolynomial (Fin (j + 1) × Bool) ℝ,
      (∀ y : Fin (j + 1) × Bool → ℝ, 0 ≤ MvPolynomial.eval y R) ∧
      ∀ (U : TopologicalSpace.Opens ℝ) (u : NlsGge.InfiniteVolume.SmoothField U) (x : ℝ),
        x ∈ (U : Set ℝ) →
        density j u.toFun x = MvPolynomial.eval
          (fun v : Fin (j + 1) × Bool =>
            if v.2 then (iteratedDeriv v.1 u.toFun x).im
            else (iteratedDeriv v.1 u.toFun x).re) R) ∧
    -- (3') pointwise identities on the domain of a local smooth field
    (∀ (j : ℕ) (U : TopologicalSpace.Opens ℝ) (u : NlsGge.InfiniteVolume.SmoothField U) (x : ℝ),
      x ∈ (U : Set ℝ) →
      (-1 : ℂ) ^ (j + 1) * riccatiCoefficient u.toFun (j + 1) x =
          (-Complex.I) ^ j * gradedComponent j 1 u.toFun x ∧
      ‖riccatiCoefficient u.toFun (j + 1) x‖ ^ 2 ≤ density j u.toFun x) ∧
    -- (4') Borel in the local smooth topology of `SmoothField U`: local densities at points of `U`
    (∀ (U : TopologicalSpace.Opens ℝ) (j : ℕ) (x : ℝ), x ∈ (U : Set ℝ) →
      Measurable (fun u : NlsGge.InfiniteVolume.SmoothField U => density j u.toFun x)) ∧
    -- (5') ... and integrals over compact intervals contained in `U`
    (∀ (U : TopologicalSpace.Opens ℝ) (j : ℕ) (a b : ℝ), Set.uIcc a b ⊆ (U : Set ℝ) →
      Measurable (fun u : NlsGge.InfiniteVolume.SmoothField U =>
        ∫ x in a..b, density j u.toFun x)) ∧
    -- (6) (second resubmission) every finite-order local density, i.e. every real polynomial `P` in the
    --     real and imaginary parts of the jets u, u', …, u^{(N)}, evaluated at a point of the domain,
    --     is Borel on `SmoothField U`
    (∀ (N : ℕ) (P : MvPolynomial (Fin (N + 1) × Bool) ℝ) (U : TopologicalSpace.Opens ℝ) (x : ℝ),
      x ∈ (U : Set ℝ) →
      Measurable (fun u : NlsGge.InfiniteVolume.SmoothField U =>
        MvPolynomial.eval (fun v : Fin (N + 1) × Bool =>
          if v.2 then (iteratedDeriv v.1 u.toFun x).im else (iteratedDeriv v.1 u.toFun x).re) P)) ∧
    -- (7) ... and so is its integral over every compact interval contained in `U`
    (∀ (N : ℕ) (P : MvPolynomial (Fin (N + 1) × Bool) ℝ) (U : TopologicalSpace.Opens ℝ) (a b : ℝ),
      Set.uIcc a b ⊆ (U : Set ℝ) →
      Measurable (fun u : NlsGge.InfiniteVolume.SmoothField U =>
        ∫ x in a..b, MvPolynomial.eval (fun v : Fin (N + 1) × Bool =>
          if v.2 then (iteratedDeriv v.1 u.toFun x).im else (iteratedDeriv v.1 u.toFun x).re) P))
    := _root_.NlsGge.Hierarchy.Positive.positive_density_charge_identity
end NlsGge.Hierarchy.Positive
end CP7FT_IN_POSITIVE_DENSITIES

section CP7FT_IN_POSITIVE_INVERSE
open MeasureTheory
open scoped ENNReal NNReal
namespace NlsGge.InfiniteVolume.PositiveEnergy
theorem _root_.CP7FinalTarget.IN_POSITIVE_INVERSE {p a b : ℝ} (hp : 2 < p) (ha : 0 ≤ a) (hb : 0 < b) :
    -- G_{p/2-1} is finite at every finite nonnegative argument
    (∀ t : ℝ≥0, inverseMajorant (p / 2 - 1) t ≠ ⊤) ∧
    -- pointwise inverse estimate, for every damping 2^{-(p/2-1)} < θ < 1
    (∀ θ : ℝ, (2 : ℝ) ^ (-(p / 2 - 1)) < θ → θ < 1 →
      ∃ C : ℝ≥0, 0 < C ∧ ∀ (v : SmoothLocal) (x : ℝ), riccatiNorm p a b 1 v x < ⊤ →
        (∑' j : ℕ, weight p a b j * ENNReal.ofReal (‖iteratedDeriv j v.toFun x‖ ^ 2))
            ^ (1 / 2 : ℝ) ≤
          riccatiNorm p a b 1 v x *
            inverseMajorant (p / 2 - 1) (C * (riccatiNorm p a b θ v x).toNNReal)) ∧
    -- in particular: finite Riccati square sum ⇒ finite derivative square sum at the same point
    (∀ (v : SmoothLocal) (x : ℝ), riccatiNorm p a b 1 v x < ⊤ →
      (∑' j : ℕ, weight p a b j * ENNReal.ofReal (‖iteratedDeriv j v.toFun x‖ ^ 2)) < ⊤) ∧
    -- integrated estimate on every bounded interval of positive length
    (∀ α β : ℝ, α < β → ∃ C : ℝ≥0, 0 < C ∧ ∀ v : SmoothLocal,
      (∫⁻ x in Set.Icc α β, energy p a b v x) ≠ ⊤ →
        factorialDerivativeNormSq p a b (Set.Icc α β) v ≤
          (C : ℝ≥0∞) * (∫⁻ x in Set.Icc α β, energy p a b v x) *
            inverseMajorant (p / 2 - 1)
              (C * NNReal.sqrt (∫⁻ x in Set.Icc α β, energy p a b v x).toNNReal) ^ 2)
    := @_root_.NlsGge.InfiniteVolume.PositiveEnergy.riccati_inverse_bound p a b hp ha hb
end NlsGge.InfiniteVolume.PositiveEnergy
end CP7FT_IN_POSITIVE_INVERSE

section CP7FT_IN_SCHUR_BOUNDS
open NlsGge.Schur NlsGge.Pilot NlsGge.SpectralFoundations
namespace NlsGge.Signed.Periodic
theorem _root_.CP7FinalTarget.IN_SCHUR_BOUNDS :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → ∀ n : ℤ, C * R ^ 3 ≤ |(n : ℝ)| →
      -- q_n(u) = b_n(σ_n(u); u, ū) is real analytic on an open neighbourhood of the closed H¹ ball
      (∃ U : Set (WeightedHilbert (sobolevModeWeight (1 : ℝ))), IsOpen U ∧
        Metric.closedBall (0 : WeightedHilbert (sobolevModeWeight (1 : ℝ))) R ⊆ U ∧
        AnalyticOnNhd ℝ (fun v : WeightedHilbert (sobolevModeWeight (1 : ℝ)) =>
          actualSchurQnCanonical38 n (v, actualH1Conj38 v)) U) ∧
      ∀ u : WeightedHilbert (sobolevModeWeight (1 : ℝ)), ‖u‖ ≤ R →
        -- σ_n: unique solution of σ = πn + α_n(σ) in the radius-1/2 complex disk
        (∃! σ : ℂ, σ ∈ Metric.closedBall (spectralCenter n) (1 / 2) ∧
          σ = spectralCenter n + actualSchurAlpha38 n (u, actualH1Conj38 u) σ) ∧
        -- |q_n - u_n| ≤ C R⁴ n⁻²
        ‖actualSchurQnCanonical38 n (u, actualH1Conj38 u) - (u : ℤ → ℂ) n‖ ≤ C * R ^ 4 / |(n : ℝ)| ^ 2 ∧
        -- ‖D(q_n - u_n)‖_{L(H¹;ℂ)} ≤ C R³ n⁻²   (real derivative on the real-type H¹ carrier)
        ‖fderiv ℝ (fun v : WeightedHilbert (sobolevModeWeight (1 : ℝ)) =>
            actualSchurQnCanonical38 n (v, actualH1Conj38 v) - (v : ℤ → ℂ) n) u‖ ≤
          C * R ^ 3 / |(n : ℝ)| ^ 2 ∧
        -- |∂_{(u₁)_n} q_n - 1| ≤ C R⁴ n⁻²  (derivative in the independent complex pair)
        ‖fderiv ℂ (actualSchurQnCanonical38 n) (u, actualH1Conj38 u)
            (actualH1ModeVector38 n, 0) - 1‖ ≤ C * R ^ 4 / |(n : ℝ)| ^ 2 ∧
        -- reflected gap endpoints (= minus the original gap at index -n) within C R³/|n| of πn
        (|-(actualGapLowerAllE02_38 (physicalH1ComplexCarrierToL2Actual22 u) (-n)) - Real.pi * n| ≤
            C * R ^ 3 / |(n : ℝ)| ∧
          |-(actualGapUpperAllE02_38 (physicalH1ComplexCarrierToL2Actual22 u) (-n)) - Real.pi * n| ≤
            C * R ^ 3 / |(n : ℝ)|) ∧
        -- I_n ≥ exp(-C R⁴ n⁻²) |q_n|²  (reflected action of index n = action at index -n)
        Real.exp (-(C * R ^ 4 / |(n : ℝ)| ^ 2)) *
            ‖actualSchurQnCanonical38 n (u, actualH1Conj38 u)‖ ^ 2 ≤
          actualGapActionAllE02_38 (physicalH1ComplexCarrierToL2Actual22 u) (-n)
    := _root_.NlsGge.Signed.Periodic.physical_schur_estimates
end NlsGge.Signed.Periodic
end CP7FT_IN_SCHUR_BOUNDS

section CP7FT_IN_SPECTRAL_TRACE
open MeasureTheory NlsGge.SpectralFoundations NlsGge.GKDefinitionDesign NlsGge.Pilot
open scoped ContDiff
namespace NlsGge.Signed.Periodic
theorem _root_.CP7FinalTarget.IN_SPECTRAL_TRACE
    (U : ℝ → ℂ) (hU : ContDiff ℝ ∞ U) (hper : Function.Periodic U 1) :
    let u : PhysicalL2 := NlsGge.HierarchyRiccati.Core.smoothL2_38 U hU hper
    -- I_n = (2/π) ∫_{g_n} v = |Φ(u)_n|²   (every n ∈ ℤ)
    (∀ n : ℤ,
      NlsGge.SpectralFoundations.actualGapActionAllE02_38 u n =
          (2 / Real.pi) * ∫ x in (actualGapLowerAllE02_38 u n)..(actualGapUpperAllE02_38 u n),
            actualGapHeightE02_38 u x ∧
      ‖physicalBirkhoff u n‖ ^ 2 = actualGapActionAllE02_38 u n) ∧
    -- every j ≥ 0: finite moment, Q_{2j} = (2/π) ∫ (2λ)^{2j} v, and = Riccati charge
    (∀ j : ℕ,
      Integrable (fun t : ℝ => (2 * t) ^ (2 * j) * actualGapHeightE02_38 u t) ∧
      NlsGge.Hierarchy.Positive.periodCharge j 1 U =
        (2 / Real.pi) * ∫ t : ℝ, (2 * t) ^ (2 * j) * actualGapHeightE02_38 u t ∧
      ((NlsGge.Hierarchy.Positive.periodCharge j 1 U : ℝ) : ℂ) =
        (-1 : ℂ) ^ (j + 1) * ∫ x in (0 : ℝ)..1,
          U x * NlsGge.Hierarchy.Positive.riccatiCoefficient U (2 * j + 1) x) ∧
    -- pushforward of (2/π) v dλ under λ ↦ 2λ is a finite positive measure of mass Q_0
    (IsFiniteMeasure
        (Measure.map (fun t : ℝ => 2 * t)
          (volume.withDensity fun t => ENNReal.ofReal ((2 / Real.pi) * actualGapHeightE02_38 u t))) ∧
      Measure.map (fun t : ℝ => 2 * t)
          (volume.withDensity fun t => ENNReal.ofReal ((2 / Real.pi) * actualGapHeightE02_38 u t))
          Set.univ = ENNReal.ofReal (NlsGge.Hierarchy.Positive.periodCharge 0 1 U))
    := @_root_.NlsGge.Signed.Periodic.positive_charge_spectral_trace U hU hper
end NlsGge.Signed.Periodic
end CP7FT_IN_SPECTRAL_TRACE

section CP7FT_IN_STRONG_INDICES
open NlsGge.Signed
namespace NlsGge.Signed
/-- Target `thm:IN-STRONG-INDICES` (crosswalk `NlsGge.Signed.strong_coefficients_in_sqrt_windows`,

"Each window contains at least `ε√j` integers `k ≥ J` with `|β_k|/ω_k ≥ δ`" is encoded as the
existence of a finite set `T` of such integers (all in the closed real window) with `ε√j ≤ #T`;
this avoids any `ncard`/`card` totalization. -/
theorem _root_.CP7FinalTarget.IN_STRONG_INDICES {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    {β : ℕ → ℝ} (hβ : IsAdmissible p b β) (J : ℕ) :
    ∃ D δ₀ δ ε : ℝ, 0 < D ∧ 0 < δ₀ ∧ 0 < δ ∧ 0 < ε ∧ ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j →
      -- lower window [j - D√j, j - δ₀√j]
      (∃ T : Finset ℕ,
        (∀ k ∈ T, J ≤ k ∧ δ ≤ |β k| / factorialWeight p b k ∧
          (j : ℝ) - D * Real.sqrt j ≤ k ∧ (k : ℝ) ≤ (j : ℝ) - δ₀ * Real.sqrt j) ∧
        ε * Real.sqrt j ≤ (T.card : ℝ)) ∧
      -- upper window [j + δ₀√j, j + D√j]
      (∃ T : Finset ℕ,
        (∀ k ∈ T, J ≤ k ∧ δ ≤ |β k| / factorialWeight p b k ∧
          (j : ℝ) + δ₀ * Real.sqrt j ≤ k ∧ (k : ℝ) ≤ (j : ℝ) + D * Real.sqrt j) ∧
        ε * Real.sqrt j ≤ (T.card : ℝ))
    := @_root_.NlsGge.Signed.strong_coefficients_in_sqrt_windows p b hp hb β hβ J
end NlsGge.Signed
end CP7FT_IN_STRONG_INDICES

section CP7FT_IN_SYMBOL_ESTIMATES
open NlsGge.Signed Filter Asymptotics
open scoped ContDiff
namespace NlsGge.Signed
/-- Target `thm:IN-SYMBOL-ESTIMATES` (crosswalk name `NlsGge.Signed.factorial_symbol_estimates`),

(1) two-sided estimate of `F_{p,b}`;
(2) two-sided damping estimate, every real `a ≥ 0`;
(3) derivative estimate, constant `C = C(p,b,B,η)` chosen BEFORE `(a, S)`, valid for `A` and all coefficient tails;
(4) every real polynomial is `o(F_{p,b})` at real infinity. -/
theorem _root_.CP7FinalTarget.IN_SYMBOL_ESTIMATES {p b : ℝ} (hp : 2 < p) (hb : 0 < b) :
    -- (1)  F ≍ (1+b|r|)^{-(p-1)/p} exp(p (b|r|)^{2/p})
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ r : ℝ,
      c * ((1 + b * |r|) ^ (-((p - 1) / p)) * Real.exp (p * (b * |r|) ^ (2 / p)))
          ≤ factorialSymbol p b r ∧
      factorialSymbol p b r ≤
        C * ((1 + b * |r|) ^ (-((p - 1) / p)) * Real.exp (p * (b * |r|) ^ (2 / p)))) ∧
    -- (2)  ∑ ω_j r^{2j}/(j+1)^a ≍ F(r) ⟨r⟩^{-2a/p}, constants depend on (p,b,a)
    (∀ a : ℝ, 0 ≤ a → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ r : ℝ,
      c * (factorialSymbol p b r * Real.sqrt (1 + r ^ 2) ^ (-(2 * a / p)))
          ≤ ∑' j : ℕ, factorialWeight p b j * r ^ (2 * j) / ((j : ℝ) + 1) ^ a ∧
      (∑' j : ℕ, factorialWeight p b j * r ^ (2 * j) / ((j : ℝ) + 1) ^ a) ≤
        C * (factorialSymbol p b r * Real.sqrt (1 + r ^ 2) ^ (-(2 * a / p)))) ∧
    -- (3)  derivative estimate; C depends only on (p,b,B,η)
    (∀ B η : ℝ, 0 < B → 0 < η → ∃ C : ℝ, 1 ≤ C ∧
      ∀ (a : ℕ → ℝ) (S : ℝ → ℝ),
        (∀ j : ℕ, 0 ≤ a j ∧ a j ≤ B * factorialWeight p b j) →
        (∀ r : ℝ, η * factorialSymbol p b r ≤ S r) →
        -- smoothness of A, so that A^{(k)} is the genuine derivative
        ContDiff ℝ ∞ (evenSeries a) ∧
        -- the bound for A itself (m = 0 below) and for every coefficient tail (m ≥ 0)
        ∀ m : ℕ, ∀ k : ℕ, 1 ≤ k → ∀ r : ℝ, 0 ≤ r →
          0 ≤ iteratedDeriv k (evenSeries (fun j => if m ≤ j then a j else 0)) r ∧
          iteratedDeriv k (evenSeries (fun j => if m ≤ j then a j else 0)) r ≤
            C ^ (k + 1) * S r *
              (max (max 1 r) ((k : ℝ) ^ (p / 2))) ^ (-((k : ℝ) * (1 - 2 / p)))) ∧
    -- (4)  fixed polynomials are o(F) at real infinity
    (∀ P : Polynomial ℝ,
      (fun r : ℝ => P.eval r) =o[cocompact ℝ] (fun r : ℝ => factorialSymbol p b r))
    := @_root_.NlsGge.Signed.factorial_symbol_estimates p b hp hb
end NlsGge.Signed
end CP7FT_IN_SYMBOL_ESTIMATES

section CP7FT_IN_SYMPLECTIC_COMPRESSION
open Filter Topology
open NlsGge.Pilot NlsGge.Sobolev38 NlsGge.Birkhoff NlsGge.GKDefinitionDesign
open NlsGge.ThirdConsultation.PDE
namespace NlsGge.Signed.Periodic
theorem _root_.CP7FinalTarget.IN_SYMPLECTIC_COMPRESSION :
    -- T = Φ 𝓕⁻¹ : the Birkhoff map T of the realized input is Φ = physicalBirkhoff on Fourier images
    (∀ u : PhysicalL2, actualBirkhoffInput38.T (fourierSeq38 u) = (physicalBirkhoff u : ℤ → ℂ)) ∧
    -- x ↦ DT(x) - I is continuous from h¹ into HS(h⁰)
    Continuous (actualBirkhoffInput38.BHS actualOneSmoothingInput38) ∧
    -- finite real determinants: |det L_N|² = det(I + J_N C_N^* J_{>N} C_N) for every x ∈ h¹, N
    (∀ (x : H1_38) (N : ℕ), |actualBirkhoffInput38.detLN x N| ^ 2 = actualBirkhoffInput38.detMN x N) ∧
    -- convergence to 1 for each x ∈ h¹
    (∀ x : H1_38, Tendsto (fun N : ℕ => |actualBirkhoffInput38.detLN x N| ^ 2) atTop (𝓝 1)) ∧
    -- uniformly on compact subsets of h¹
    (∀ K : Set H1_38, IsCompact K →
      TendstoUniformlyOn (fun (N : ℕ) (x : H1_38) => |actualBirkhoffInput38.detLN x N| ^ 2)
        (fun _ => (1 : ℝ)) atTop K)
    := _root_.NlsGge.Signed.Periodic.compressed_symplectic_determinant
end NlsGge.Signed.Periodic
end CP7FT_IN_SYMPLECTIC_COMPRESSION

section CP7FT_IN_TOP_GRADES
open scoped ComplexConjugate ContDiff
namespace NlsGge.Hierarchy.Positive
theorem _root_.CP7FinalTarget.IN_TOP_GRADES :
    -- F_{j,j+1} = i^j ū^{j+1}  (every smooth field, every j ≥ 0)
    (∀ (u : ℝ → ℂ), ContDiff ℝ ∞ u → ∀ (j : ℕ) (x : ℝ),
      gradedComponent j (j + 1) u x = Complex.I ^ j * conj (u x) ^ (j + 1)) ∧
    -- F_{j,j} = j i^{j-2} ū^{j-1} ū'  (j ≥ 1; i^{j-2} is an integer power, i^{-1} = -i at j = 1)
    (∀ (u : ℝ → ℂ), ContDiff ℝ ∞ u → ∀ (j : ℕ) (x : ℝ), 1 ≤ j →
      gradedComponent j j u x =
        (j : ℂ) * Complex.I ^ ((j : ℤ) - 2) * conj (u x) ^ (j - 1) *
          deriv (fun y => conj (u y)) x) ∧
    -- ρ_{2j} ≥ |u|^{2j+2}
    (∀ (u : ℝ → ℂ), ContDiff ℝ ∞ u → ∀ (j : ℕ) (x : ℝ),
      ‖u x‖ ^ (2 * j + 2) ≤ density j u x) ∧
    -- ρ_{2j} ≥ j² |u|^{2j-2} |u'|²  (j ≥ 1)
    (∀ (u : ℝ → ℂ), ContDiff ℝ ∞ u → ∀ (j : ℕ) (x : ℝ), 1 ≤ j →
      (j : ℝ) ^ 2 * ‖u x‖ ^ (2 * j - 2) * ‖deriv u x‖ ^ 2 ≤ density j u x)
    := _root_.NlsGge.Hierarchy.Positive.top_two_grades
end NlsGge.Hierarchy.Positive
end CP7FT_IN_TOP_GRADES

section CP7FT_IN_WEIGHTED_BIRKHOFF
open NlsGge.Signed NlsGge.InfiniteVolume NlsGge.Birkhoff NlsGge.ThirdConsultation.PDE
namespace NlsGge.Signed.Periodic
theorem _root_.CP7FinalTarget.IN_WEIGHTED_BIRKHOFF {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {sc : ℕ → ℝ}
    (hS : IsConvexReference p b sc) {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p) :
    -- T, T⁻¹ restrict to inverse real-analytic bijections of 𝓔_s
    (∃ T Tinv : WeightedCircle (convexEWeight (by linarith) hS s) 1 →
        WeightedCircle (convexEWeight (by linarith) hS s) 1,
      (∀ x n, T x n = actualT38 x n) ∧ (∀ x n, Tinv x n = actualTinv38 x n) ∧
      AnalyticOnNhd ℝ T Set.univ ∧ AnalyticOnNhd ℝ Tinv Set.univ ∧
      Function.LeftInverse Tinv T ∧ Function.RightInverse Tinv T) ∧
    -- T - I, T⁻¹ - I : 𝓔_s → 𝓔_{s-1} real analytic
    (∃ K Kinv : WeightedCircle (convexEWeight (by linarith) hS s) 1 →
        WeightedCircle (convexEWeight (by linarith) hS (s - 1)) 1,
      (∀ x n, K x n = actualT38 x n - x n) ∧ (∀ x n, Kinv x n = actualTinv38 x n - x n) ∧
      AnalyticOnNhd ℝ K Set.univ ∧ AnalyticOnNhd ℝ Kinv Set.univ) ∧
    -- the target 𝓔_{s-1} embeds continuously in the real Cameron–Martin space H
    (∃ J : WeightedCircle (convexEWeight (by linarith) hS (s - 1)) 1 →L[ℝ]
        WeightedCircle (convexCMWeight (by linarith) hS) 1, ∀ y n, J y n = y n) ∧
    -- H ↪ 𝓔_s is Hilbert–Schmidt (finite sum of squared images over every real Hilbert basis)
    (∃ J : WeightedCircle (convexCMWeight (by linarith) hS) 1 →L[ℝ]
        WeightedCircle (convexEWeight (by linarith) hS s) 1,
      (∀ x n, J x n = x n) ∧
      ∀ (ι : Type) (e : HilbertBasis ι ℝ (WeightedCircle (convexCMWeight (by linarith) hS) 1)),
        Summable fun i => ‖J (e i)‖ ^ 2) ∧
    -- T and T⁻¹ commute with the rotations S_θ x = (e^{inθ} x_n)
    ((∀ x ∈ seqSobolev38 0, ∀ θ : ℝ, actualT38 (rotSeq38 θ x) = rotSeq38 θ (actualT38 x)) ∧
      (∀ x ∈ seqSobolev38 0, ∀ θ : ℝ,
        actualTinv38 (rotSeq38 θ x) = rotSeq38 θ (actualTinv38 x)))
    := @_root_.NlsGge.Signed.Periodic.weighted_birkhoff_smoothing p b hp hb sc hS s hs1 hs2
end NlsGge.Signed.Periodic
end CP7FT_IN_WEIGHTED_BIRKHOFF

section CP7FT_IN_WORD_SYMBOL
namespace NlsGge.Hierarchy.Positive
namespace WordSymbol
end WordSymbol
/-- Full finite polarized word majorant, including actual plane-wave word action. -/
theorem _root_.CP7FinalTarget.IN_WORD_SYMBOL
    (j k : ℕ) (hk : 1 ≤ k) (hkj : k ≤ j)
    (r : Fin (2 * k + 2) → ℝ) (hmomentum : ∑ i, r i = 0) :
    let P : ℝ := (∑ i, |r i|) / 2
    (∀ p : WordSymbol.Paths k, ∀ v ∈ DerivativePlacement.words j k, ∀ x : ℝ,
      WordSymbol.pairedWord r p v x =
        (DerivativePlacement.multiplier (WordSymbol.grade p)
          (WordSymbol.innerFrequencies r) v : ℂ)) ∧
    WordSymbol.absoluteSymbols j k r ≤
      (16 : ℝ) ^ k * ((2 * j - k).choose k : ℝ) * P ^ (2 * j - 2 * k) ∧
    ∀ c : Equiv.Perm (Fin (2 * k + 2)) → ℝ,
      (∀ σ, 0 ≤ c σ) → (∑ σ, c σ) = 1 →
      |∑ σ, c σ * WordSymbol.orderedKernel j k (fun i => r (σ i))| ≤
        (16 : ℝ) ^ k * ((2 * j - k).choose k : ℝ) * P ^ (2 * j - 2 * k)
    := @_root_.NlsGge.Hierarchy.Positive.polarized_word_majorant j k hk hkj r hmomentum
end NlsGge.Hierarchy.Positive
end CP7FT_IN_WORD_SYMBOL

section CP7FT_MO_01
noncomputable section
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Hierarchy.Positive NlsGge.Signed NlsGge.Signed.Periodic
open scoped ENNReal ContDiff
namespace NlsGge.Signed.Periodic.CP7MO01Probe
end NlsGge.Signed.Periodic.CP7MO01Probe
namespace NlsGge.InfiniteVolume.Moments
open NlsGge.Signed.Periodic.CP7FP01Probe NlsGge.Signed.Periodic.CP7MO01Probe
/-- Formal statement. -/
theorem _root_.CP7FinalTarget.MO_01 :
    -- (1) every admissible physical symbol: one constant `C_W` before `j` and `L`; finiteness before division
    (∀ (p b : ℝ), 2 < p → 0 < b → ∀ β : ℕ → ℝ, IsAdmissible p b β →
      ∃ CW : ℝ, 0 ≤ CW ∧
        ∀ (j : ℕ) (L : ℝ) (hL : 1 ≤ L) (μ : Measure (SmoothPeriodic L)),
          IsFourierCanonicalLimit β L (lt_of_lt_of_le one_pos hL) μ →
          chargeMeanExt j L μ < ⊤ ∧
          factorialWeight p b j / L * (chargeMeanExt j L μ).toReal ≤ CW * ((j : ℝ) + 1) ^ (p / 2 - 1)) ∧
    -- (2) one fixed convex reference `S` and finite polynomial support `0..m`: one constant for all correction
    --     coefficient vectors in a compact set (no sign or nonvanishing condition on any coefficient)
    (∀ (p b : ℝ), 2 < p → 0 < b → ∀ (σ : ℕ → ℝ) (BS η : ℝ), IsConvexReferenceWith p b σ BS η →
      ∀ (m : ℕ) (K : Set (Fin (m + 1) → ℝ)), IsCompact K →
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ a ∈ K, ∀ (j : ℕ) (L : ℝ) (hL : 1 ≤ L) (μ : Measure (SmoothPeriodic L)),
          IsFourierCanonicalLimit (correctedCoefficients σ m a) L (lt_of_lt_of_le one_pos hL) μ →
          chargeMeanExt j L μ < ⊤ ∧
          factorialWeight p b j / L * (chargeMeanExt j L μ).toReal ≤ C * ((j : ℝ) + 1) ^ (p / 2 - 1))
    := _root_.NlsGge.InfiniteVolume.Moments.factorial_charge_means
end NlsGge.InfiniteVolume.Moments
end
end CP7FT_MO_01

section CP7FT_MO_02
noncomputable section
namespace NlsGge.InfiniteVolume
end NlsGge.InfiniteVolume
namespace NlsGge.Signed.Periodic.CP7MO02Probe
open NlsGge.InfiniteVolume
open scoped ENNReal
end NlsGge.Signed.Periodic.CP7MO02Probe
namespace NlsGge.InfiniteVolume.Moments
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Hierarchy.Positive NlsGge.Signed NlsGge.Signed.Periodic
open NlsGge.Signed.Periodic.CP7FP01Probe NlsGge.Signed.Periodic.CP7MO02Probe
open scoped ENNReal
/-- Formal statement. -/
theorem _root_.CP7FinalTarget.MO_02 :
    (∀ (p b : ℝ), 2 < p → 0 < b → ∀ β : ℕ → ℝ, IsAdmissible p b β →
      -- (1) `sup_{L≥1} 𝔼 ‖u‖_{C^m(I)}^q < ∞` for every bounded compact `I = [s,t]`, `m ≥ 0`, real `q ≥ 1`; the same bound under `ν`
      (∀ (s t : ℝ), s ≤ t → ∀ (m : ℕ) (q : ℝ), 1 ≤ q → ∃ M : ℝ≥0∞, M < ⊤ ∧
        (∀ (L : ℝ) (hL : 1 ≤ L) (μ : Measure (SmoothPeriodic L)),
          IsFourierCanonicalLimit β L (lt_of_lt_of_le one_pos hL) μ →
          ∫⁻ u, cmNorm m s t u.val ^ q ∂μ ≤ M) ∧
        (∀ (L : ℕ → ℝ) (hL : ∀ k, 1 ≤ L k), Tendsto L atTop atTop →
          ∀ (μ : ∀ k, Measure (SmoothPeriodic (L k))),
            (∀ k, IsFourierCanonicalLimit β (L k) (lt_of_lt_of_le one_pos (hL k)) (μ k)) →
          ∀ (νk : ℕ → ProbabilityMeasure SmoothLocal),
            (∀ k, (νk k : Measure SmoothLocal) = (μ k).map (fun u : SmoothPeriodic (L k) => u.val)) →
          ∀ ν : ProbabilityMeasure SmoothLocal, Tendsto νk atTop (𝓝 ν) →
          ∫⁻ u, cmNorm m s t u ^ q ∂(ν : Measure SmoothLocal) ≤ M)) ∧
      -- (2) every fixed test `O` (quantified FIRST) has all finite moments uniformly in `L ≥ 1`; the same bound under `ν`
      (∀ O : LocalPolynomialObservable, ∀ q : ℝ, 1 ≤ q → ∃ M : ℝ≥0∞, M < ⊤ ∧
        (∀ (L : ℝ) (hL : 1 ≤ L) (μ : Measure (SmoothPeriodic L)),
          IsFourierCanonicalLimit β L (lt_of_lt_of_le one_pos hL) μ →
          ∫⁻ u, (‖O.eval u.val‖₊ : ℝ≥0∞) ^ q ∂μ ≤ M) ∧
        (∀ (L : ℕ → ℝ) (hL : ∀ k, 1 ≤ L k), Tendsto L atTop atTop →
          ∀ (μ : ∀ k, Measure (SmoothPeriodic (L k))),
            (∀ k, IsFourierCanonicalLimit β (L k) (lt_of_lt_of_le one_pos (hL k)) (μ k)) →
          ∀ (νk : ℕ → ProbabilityMeasure SmoothLocal),
            (∀ k, (νk k : Measure SmoothLocal) = (μ k).map (fun u : SmoothPeriodic (L k) => u.val)) →
          ∀ ν : ProbabilityMeasure SmoothLocal, Tendsto νk atTop (𝓝 ν) →
          ∫⁻ u, (‖O.eval u‖₊ : ℝ≥0∞) ^ q ∂(ν : Measure SmoothLocal) ≤ M)) ∧
      -- (3) expectation convergence of every fixed test along the weak limit
      (∀ O : LocalPolynomialObservable,
        ∀ (L : ℕ → ℝ) (hL : ∀ k, 1 ≤ L k), Tendsto L atTop atTop →
          ∀ (μ : ∀ k, Measure (SmoothPeriodic (L k))),
            (∀ k, IsFourierCanonicalLimit β (L k) (lt_of_lt_of_le one_pos (hL k)) (μ k)) →
          ∀ (νk : ℕ → ProbabilityMeasure SmoothLocal),
            (∀ k, (νk k : Measure SmoothLocal) = (μ k).map (fun u : SmoothPeriodic (L k) => u.val)) →
          ∀ ν : ProbabilityMeasure SmoothLocal, Tendsto νk atTop (𝓝 ν) →
          Integrable O.eval (ν : Measure SmoothLocal) ∧ (∀ k, Integrable O.eval (νk k : Measure SmoothLocal)) ∧
          Tendsto (fun k => ∫ u, O.eval u ∂(νk k : Measure SmoothLocal)) atTop
            (𝓝 (∫ u, O.eval u ∂(ν : Measure SmoothLocal))))) ∧
    -- (4) fixed reference, finite correction support: all (periodic) bounds uniform on compact coefficient sets
    (∀ (p b : ℝ), 2 < p → 0 < b → ∀ (σ : ℕ → ℝ) (BS η : ℝ), IsConvexReferenceWith p b σ BS η →
      ∀ (m' : ℕ) (Kc : Set (Fin (m' + 1) → ℝ)), IsCompact Kc →
      (∀ (s t : ℝ), s ≤ t → ∀ (m : ℕ) (q : ℝ), 1 ≤ q → ∃ M : ℝ≥0∞, M < ⊤ ∧
        ∀ c ∈ Kc,
          (∀ (L : ℝ) (hL : 1 ≤ L) (μ : Measure (SmoothPeriodic L)),
            IsFourierCanonicalLimit (correctedCoefficients σ m' c) L (lt_of_lt_of_le one_pos hL) μ →
            ∫⁻ u, cmNorm m s t u.val ^ q ∂μ ≤ M) ∧
          -- r2 (review c8612a0d): the ν-limit bound, same `M` (06:283-285)
          (∀ (L : ℕ → ℝ) (hL : ∀ k, 1 ≤ L k), Tendsto L atTop atTop →
            ∀ (μ : ∀ k, Measure (SmoothPeriodic (L k))),
              (∀ k, IsFourierCanonicalLimit (correctedCoefficients σ m' c) (L k)
                (lt_of_lt_of_le one_pos (hL k)) (μ k)) →
            ∀ (νk : ℕ → ProbabilityMeasure SmoothLocal),
              (∀ k, (νk k : Measure SmoothLocal) = (μ k).map (fun u : SmoothPeriodic (L k) => u.val)) →
            ∀ ν : ProbabilityMeasure SmoothLocal, Tendsto νk atTop (𝓝 ν) →
            ∫⁻ u, cmNorm m s t u ^ q ∂(ν : Measure SmoothLocal) ≤ M)) ∧
      (∀ O : LocalPolynomialObservable, ∀ q : ℝ, 1 ≤ q → ∃ M : ℝ≥0∞, M < ⊤ ∧
        ∀ c ∈ Kc,
          (∀ (L : ℝ) (hL : 1 ≤ L) (μ : Measure (SmoothPeriodic L)),
            IsFourierCanonicalLimit (correctedCoefficients σ m' c) L (lt_of_lt_of_le one_pos hL) μ →
            ∫⁻ u, (‖O.eval u.val‖₊ : ℝ≥0∞) ^ q ∂μ ≤ M) ∧
          -- r2 (review c8612a0d): the ν-limit bound, same `M` (06:283-285)
          (∀ (L : ℕ → ℝ) (hL : ∀ k, 1 ≤ L k), Tendsto L atTop atTop →
            ∀ (μ : ∀ k, Measure (SmoothPeriodic (L k))),
              (∀ k, IsFourierCanonicalLimit (correctedCoefficients σ m' c) (L k)
                (lt_of_lt_of_le one_pos (hL k)) (μ k)) →
            ∀ (νk : ℕ → ProbabilityMeasure SmoothLocal),
              (∀ k, (νk k : Measure SmoothLocal) = (μ k).map (fun u : SmoothPeriodic (L k) => u.val)) →
            ∀ ν : ProbabilityMeasure SmoothLocal, Tendsto νk atTop (𝓝 ν) →
            ∫⁻ u, (‖O.eval u‖₊ : ℝ≥0∞) ^ q ∂(ν : Measure SmoothLocal) ≤ M)))
    := _root_.NlsGge.InfiniteVolume.Moments.local_polynomial_moments
end NlsGge.InfiniteVolume.Moments
end
end CP7FT_MO_02

section CP7FT_MO_03
noncomputable section
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Hierarchy.Positive NlsGge.Signed NlsGge.Signed.Periodic
open NlsGge.InfiniteVolume.PositiveEnergy
open scoped ENNReal
namespace NlsGge.Signed.Periodic.CP7MO03Probe
end NlsGge.Signed.Periodic.CP7MO03Probe
namespace NlsGge.InfiniteVolume.Moments
open NlsGge.Signed.Periodic.CP7FP01Probe NlsGge.Signed.Periodic.CP7MO03Probe
/-- Formal statement. -/
theorem _root_.CP7FinalTarget.MO_03 :
    -- (1) tail bound under `μ_{W,L}`: `C_a` chosen after `a`, before `L, K, I`
    (∀ (p b : ℝ), 2 < p → 0 < b → ∀ β : ℕ → ℝ, IsAdmissible p b β →
      ∀ a : ℝ, p / 2 < a → ∃ C : ℝ, 0 ≤ C ∧
        (∀ (L : ℝ) (hL : 1 ≤ L) (μ : Measure (SmoothPeriodic L)),
          IsFourierCanonicalLimit β L (lt_of_lt_of_le one_pos hL) μ →
          ∀ (K : ℝ), 0 ≤ K → ∀ (s t : ℝ), s ≤ t →
            ∫⁻ u, (∫⁻ x in Set.Icc s t, dampedTail p a b K u.val x) ∂μ ≤
              ENNReal.ofReal (C * (t - s) * (K + 1) ^ (p / 2 - a)) ∧
            -- (2) `ω_j ↦ |β_j|` multiplies the bound by at most the coefficient upper constant `B`
            (∀ B : ℝ, 0 ≤ B → (∀ j, |β j| ≤ B * factorialWeight p b j) →
              ∫⁻ u, (∫⁻ x in Set.Icc s t, absoluteTail β a K u.val x) ∂μ ≤
                ENNReal.ofReal (B * (C * (t - s) * (K + 1) ^ (p / 2 - a))))) ∧
        -- (3) the same bounds under every locally smoothly weak limit `ν` of the periodic field laws (`L_k → ∞`)
        (∀ (L : ℕ → ℝ) (hL : ∀ k, 1 ≤ L k), Tendsto L atTop atTop →
          ∀ (μ : ∀ k, Measure (SmoothPeriodic (L k))),
            (∀ k, IsFourierCanonicalLimit β (L k) (lt_of_lt_of_le one_pos (hL k)) (μ k)) →
          ∀ (νk : ℕ → ProbabilityMeasure SmoothLocal),
            (∀ k, (νk k : Measure SmoothLocal) = (μ k).map (fun u : SmoothPeriodic (L k) => u.val)) →
          ∀ ν : ProbabilityMeasure SmoothLocal, Tendsto νk atTop (𝓝 ν) →
          (∀ (K : ℝ), 0 ≤ K → ∀ (s t : ℝ), s ≤ t →
            ∫⁻ u, (∫⁻ x in Set.Icc s t, dampedTail p a b K u x) ∂(ν : Measure SmoothLocal) ≤
              ENNReal.ofReal (C * (t - s) * (K + 1) ^ (p / 2 - a)) ∧
            (∀ B : ℝ, 0 ≤ B → (∀ j, |β j| ≤ B * factorialWeight p b j) →
              ∫⁻ u, (∫⁻ x in Set.Icc s t, absoluteTail β a K u x) ∂(ν : Measure SmoothLocal) ≤
                ENNReal.ofReal (B * (C * (t - s) * (K + 1) ^ (p / 2 - a))))) ∧
          -- (4) expectation convergence of `∫_I e_{p,a,b}` and `∫_I e^{abs,J}_{W,a}` to finite limits under `ν`
          (∀ (s t : ℝ), s ≤ t → ∀ J : ℕ,
            (∫⁻ u, (∫⁻ x in Set.Icc s t, energy p a b u x) ∂(ν : Measure SmoothLocal)) < ⊤ ∧
            Tendsto (fun k => ∫⁻ u, (∫⁻ x in Set.Icc s t, energy p a b u x) ∂(νk k : Measure SmoothLocal))
              atTop (𝓝 (∫⁻ u, (∫⁻ x in Set.Icc s t, energy p a b u x) ∂(ν : Measure SmoothLocal))) ∧
            (∫⁻ u, (∫⁻ x in Set.Icc s t, absoluteEnergy β a J u x) ∂(ν : Measure SmoothLocal)) < ⊤ ∧
            Tendsto (fun k => ∫⁻ u, (∫⁻ x in Set.Icc s t, absoluteEnergy β a J u x) ∂(νk k : Measure SmoothLocal))
              atTop (𝓝 (∫⁻ u, (∫⁻ x in Set.Icc s t, absoluteEnergy β a J u x) ∂(ν : Measure SmoothLocal)))))) ∧
    -- (5) compact-coefficient uniformity with a fixed reference: one `C_a` for all correction vectors in a compact set
    (∀ (p b : ℝ), 2 < p → 0 < b → ∀ (σ : ℕ → ℝ) (BS η : ℝ), IsConvexReferenceWith p b σ BS η →
      ∀ (m : ℕ) (Kc : Set (Fin (m + 1) → ℝ)), IsCompact Kc →
      ∀ a : ℝ, p / 2 < a → ∃ C : ℝ, 0 ≤ C ∧
        ∀ c ∈ Kc,
          (∀ (L : ℝ) (hL : 1 ≤ L) (μ : Measure (SmoothPeriodic L)),
            IsFourierCanonicalLimit (correctedCoefficients σ m c) L (lt_of_lt_of_le one_pos hL) μ →
            ∀ (K : ℝ), 0 ≤ K → ∀ (s t : ℝ), s ≤ t →
              ∫⁻ u, (∫⁻ x in Set.Icc s t, dampedTail p a b K u.val x) ∂μ ≤
                ENNReal.ofReal (C * (t - s) * (K + 1) ^ (p / 2 - a))) ∧
          -- r2 (review 3621694a): the ν-limit tail bound with the SAME compact-set constant `C` (06:297-304, :336-338)
          (∀ (L : ℕ → ℝ) (hL : ∀ k, 1 ≤ L k), Tendsto L atTop atTop →
            ∀ (μ : ∀ k, Measure (SmoothPeriodic (L k))),
              (∀ k, IsFourierCanonicalLimit (correctedCoefficients σ m c) (L k)
                (lt_of_lt_of_le one_pos (hL k)) (μ k)) →
            ∀ (νk : ℕ → ProbabilityMeasure SmoothLocal),
              (∀ k, (νk k : Measure SmoothLocal) = (μ k).map (fun u : SmoothPeriodic (L k) => u.val)) →
            ∀ ν : ProbabilityMeasure SmoothLocal, Tendsto νk atTop (𝓝 ν) →
            ∀ (K : ℝ), 0 ≤ K → ∀ (s t : ℝ), s ≤ t →
              ∫⁻ u, (∫⁻ x in Set.Icc s t, dampedTail p a b K u x) ∂(ν : Measure SmoothLocal) ≤
                ENNReal.ofReal (C * (t - s) * (K + 1) ^ (p / 2 - a))))
    := _root_.NlsGge.InfiniteVolume.Moments.damped_energy_tails
end NlsGge.InfiniteVolume.Moments
end
end CP7FT_MO_03

section CP7FT_MO_04
noncomputable section
open MeasureTheory Filter Topology
open NlsGge.Hierarchy.Positive NlsGge.Signed
open scoped ENNReal
namespace NlsGge.Signed.Periodic.CP7MO04Probe
end NlsGge.Signed.Periodic.CP7MO04Probe
namespace NlsGge.InfiniteVolume.Moments
open NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7MO04Probe
/-- thm:MO-04, including both approximation schemes, all finite tilts and compact
parameter uniformity. Canonical laws, summability and partition guards are outputs.
No uncertified dependency is assumed as a premise. -/
theorem _root_.CP7FinalTarget.MO_04
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ)
    (hβ : IsAdmissible p b β) :
    ∃ (hEF : ∀ (L : ℝ) (hL : 0 < L) (P : ℕ →₀ ℝ) (N : ℕ),
        FourierEnergySummable (coefficients β P) L hL N)
      (hPF : ∀ (L : ℝ) (hL : 0 < L) (P : ℕ →₀ ℝ) (N : ℕ),
        0 < fourierPartition (coefficients β P) L hL N (hEF L hL P N))
      (hFF : ∀ (L : ℝ) (hL : 0 < L) (P : ℕ →₀ ℝ) (N : ℕ),
        fourierPartition (coefficients β P) L hL N (hEF L hL P N) < ⊤)
      (hEG : ∀ (L : ℝ) (hL : 0 < L) (P : ℕ →₀ ℝ) (Λ : Finset ℤ),
        FiniteGap.FiniteGapEnergySummable (coefficients β P) L hL Λ)
      (hPG : ∀ (L : ℝ) (hL : 0 < L) (P : ℕ →₀ ℝ) (Λ : Finset ℤ),
        0 < FiniteGap.finiteGapPartition (coefficients β P) L hL Λ (hEG L hL P Λ))
      (hFG : ∀ (L : ℝ) (hL : 0 < L) (P : ℕ →₀ ℝ) (Λ : Finset ℤ),
        FiniteGap.finiteGapPartition (coefficients β P) L hL Λ (hEG L hL P Λ) < ⊤),
    let νF := fun (L : ℝ) (hL : 0 < L) (P : ℕ →₀ ℝ) (N : ℕ) =>
      fourierLaw (coefficients β P) L hL N (hEF L hL P N) (hPF L hL P N) (hFF L hL P N)
    let νG := fun (L : ℝ) (hL : 0 < L) (P : ℕ →₀ ℝ) (Λ : Finset ℤ) =>
      FiniteGap.finiteGapLaw (coefficients β P) L hL Λ
        (hEG L hL P Λ) (hPG L hL P Λ) (hFG L hL P Λ)
    ∃ μ : ∀ (L : ℝ), 0 < L → (ℕ →₀ ℝ) → Measure (SmoothPeriodic L),
      -- Canonical identification, shared by every strength and index choice.
      (∀ (L : ℝ) (hL : 0 < L) (P : ℕ →₀ ℝ),
        IsProbabilityMeasure (μ L hL P) ∧
        (∀ N, IsProbabilityMeasure (νF L hL P N)) ∧
        (∀ Λ, IsProbabilityMeasure (νG L hL P Λ)) ∧
        (∀ m : ℕ, ∀ H : BoundedContinuousFunction (PeriodicSobolev L m) ℝ,
          Tendsto (fun N => ∫ u, H (physicalSobolevEmbedding L hL m u) ∂νF L hL P N)
            atTop (𝓝 (∫ u, H (physicalSobolevEmbedding L hL m u) ∂μ L hL P)) ∧
          ∀ Λs : ℕ → Finset ℤ, Monotone Λs → (∀ n : ℤ, ∃ k, n ∈ Λs k) →
            Tendsto (fun k => ∫ u, H (physicalSobolevEmbedding L hL m u) ∂νG L hL P (Λs k))
              atTop (𝓝 (∫ u, H (physicalSobolevEmbedding L hL m u) ∂μ L hL P)))) ∧
      -- The finite tilts are the exact physical tilts of the SAME base law.
      (∀ (L : ℝ) (hL : 0 < L) (P : ℕ →₀ ℝ),
        let g := fun u : SmoothPeriodic L => Real.exp (-polynomialCharge P L u)
        Integrable g (μ L hL 0) ∧ 0 < ∫ u, g u ∂μ L hL 0 ∧
        μ L hL P = (ENNReal.ofReal (∫ u, g u ∂μ L hL 0))⁻¹ •
          (μ L hL 0).withDensity (fun u => ENNReal.ofReal (g u))) ∧
      -- Finiteness precedes every real-valued expectation and logarithm below.
      (∀ (L : ℝ) (hL : 0 < L) (P : ℕ →₀ ℝ) (r : ℕ)
          (J : Fin r → ℕ) (t : Fin r → ℝ), (∀ i, 0 ≤ t i) →
        let w := weight L r J t
        Measurable w ∧ Integrable w (μ L hL P) ∧
        (∀ N, Integrable w (νF L hL P N)) ∧
        (∀ Λ, Integrable w (νG L hL P Λ)) ∧
        (∫⁻ u, ENNReal.ofReal (w u) ∂μ L hL P) < ⊤ ∧
        0 < ∫ u, w u ∂μ L hL P ∧
        Tendsto (fun N => ∫ u, w u ∂νF L hL P N)
          atTop (𝓝 (∫ u, w u ∂μ L hL P)) ∧
        (∀ Λs : ℕ → Finset ℤ, Monotone Λs → (∀ n : ℤ, ∃ k, n ∈ Λs k) →
          Tendsto (fun k => ∫ u, w u ∂νG L hL P (Λs k))
            atTop (𝓝 (∫ u, w u ∂μ L hL P)))) ∧
      -- Fixed L: separate bounds for ALL cutoffs and ALL finite active sets,
      -- uniform over compact coefficient/strength parameter sets.
      (∀ (m r : ℕ) (J : Fin r → ℕ)
          (K : Set ((Fin (m + 1) → ℝ) × (Fin r → ℝ))), IsCompact K →
        ∀ (L : ℝ) (hL : 0 < L), ∃ C : ℝ, 0 ≤ C ∧
          ∀ a ∈ K, (∀ i, 0 ≤ a.2 i) →
            let P := finiteCoefficients m a.1
            let w := weight L r J a.2
            (∫⁻ u, ENNReal.ofReal (w u) ∂μ L hL P) ≤ ENNReal.ofReal C ∧
            (∀ N, (∫⁻ u, ENNReal.ofReal (w u) ∂νF L hL P N) ≤ ENNReal.ofReal C) ∧
            (∀ Λ, (∫⁻ u, ENNReal.ofReal (w u) ∂νG L hL P Λ) ≤ ENNReal.ofReal C)) ∧
      -- After cutoff removal: C is chosen BEFORE L≥1 and all compact parameters.
      (∀ (m r : ℕ) (J : Fin r → ℕ)
          (K : Set ((Fin (m + 1) → ℝ) × (Fin r → ℝ))), IsCompact K →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ) (hL : 0 < L), 1 ≤ L →
          ∀ a ∈ K, (∀ i, 0 ≤ a.2 i) →
            Real.log (∫ u, weight L r J a.2 u ∂μ L hL (finiteCoefficients m a.1)) ≤ C * L)
    := @_root_.NlsGge.InfiniteVolume.Moments.fixed_charge_exponential_moments p b hp hb β hβ
end NlsGge.InfiniteVolume.Moments
end
end CP7FT_MO_04

section CP7FT_MO_05
noncomputable section
open MeasureTheory NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Specification
open scoped ENNReal
namespace NlsGge.InfiniteVolume.PositiveEnergy
theorem _root_.CP7FinalTarget.MO_05
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : IsConvexReference p b sc)
    (β : ℕ → ℝ) (hβ : IsAdmissible p b β)
    (P : Measure SmoothLocal) [IsProbabilityMeasure P]
    (hP : LocallyGaussianAC p b hp hb sc hsc P) :
    ∃ E : Set SmoothLocal, MeasurableSet E ∧ P E = 1 ∧
      ∀ u ∈ E, ∀ I : Set ℝ, I.OrdConnected → 0 < volume I →
        ∀ J₀ : ℕ, ∫⁻ x in I, absoluteEnergy β 0 J₀ u x = ⊤
    := @_root_.NlsGge.InfiniteVolume.PositiveEnergy.absolute_coefficient_interval_divergence p b hp hb sc hsc β hβ P _ hP
end NlsGge.InfiniteVolume.PositiveEnergy
end
end CP7FT_MO_05

section CP7FT_MO_06
noncomputable section
open MeasureTheory NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Specification
namespace NlsGge.InfiniteVolume.PositiveEnergy
theorem _root_.CP7FinalTarget.MO_06
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : IsConvexReference p b sc)
    (β : ℕ → ℝ) (hβ : IsAdmissible p b β)
    (P : Measure SmoothLocal) [IsProbabilityMeasure P]
    (hP : LocallyGaussianAC p b hp hb sc hsc P) :
    (∀ x : ℝ, ∀ᵐ u ∂P, energy p 0 b u x = ⊤) ∧
    (∃ E : Set SmoothLocal, MeasurableSet E ∧ P E = 1 ∧
      ∀ u ∈ E, ∀ᵐ x ∂(volume : Measure ℝ), energy p 0 b u x = ⊤) ∧
    ((∃ c : ℝ, 0 < c ∧ ∃ J₁ : ℕ, ∀ j : ℕ, J₁ ≤ j → c * factorialWeight p b j ≤ |β j|) →
      (∀ (J₀ : ℕ) (x : ℝ), ∀ᵐ u ∂P, absoluteEnergy β 0 J₀ u x = ⊤) ∧
      (∃ E : Set SmoothLocal, MeasurableSet E ∧ P E = 1 ∧
        ∀ u ∈ E, ∀ J₀ : ℕ, ∀ᵐ x ∂(volume : Measure ℝ), absoluteEnergy β 0 J₀ u x = ⊤))
    := @_root_.NlsGge.InfiniteVolume.PositiveEnergy.completed_pointwise_energy_divergence p b hp hb sc hsc β hβ P _ hP
end NlsGge.InfiniteVolume.PositiveEnergy
end
end CP7FT_MO_06

section CP7FT_MO_07
open MeasureTheory Set
open scoped ENNReal NNReal ContDiff
namespace NlsGge.InfiniteVolume.PositiveEnergy
theorem _root_.CP7FinalTarget.MO_07 {p a b lam D δ₀ δ ε : ℝ} (hp : 2 ≤ p) (hb : 0 < b)
    (ha : 0 ≤ a) (hlam : 0 < lam) (hpar : StrongWindowParams D δ₀ δ ε) (j₀ : ℕ) (Bc : ℝ≥0) :
    (∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ c : ℕ → ℝ≥0, (∀ j, c j ≤ Bc) → StrongWindows c D δ₀ δ ε j₀ →
        ∀ μ : Measure SmoothLocal, IsProbabilityMeasure μ →
          (∀ M : ℝ≥0∞,
            (⨆ n : ℤ, ∫⁻ u, (∫⁻ x in Icc (n : ℝ) (n + 1),
              ∑' j : ℕ, (c j : ℝ≥0∞) * weight p a b j *
                ENNReal.ofReal (NlsGge.Hierarchy.Positive.density j u.toFun x)) ∂μ) ≤ M →
            (⨆ n : ℤ, ∫⁻ u, (∫⁻ x in Icc (n : ℝ) (n + 1),
              ∑' j : ℕ, weight p a b j *
                ENNReal.ofReal (NlsGge.Hierarchy.Positive.density j u.toFun x)) ∂μ) ≤ C * (1 + M)) ∧
          (∀ M : ℝ≥0∞,
            (⨆ n : ℤ, ∫⁻ u, (∫⁻ x in Icc (n : ℝ) (n + 1),
              ∑' j : ℕ, weight p a b j *
                ENNReal.ofReal (NlsGge.Hierarchy.Positive.density j u.toFun x)) ∂μ) ≤ M →
            (⨆ n : ℤ, ∫⁻ u, (∫⁻ x in Icc (n : ℝ) (n + 1),
              ∑' j : ℕ, (c j : ℝ≥0∞) * weight p a b j *
                ENNReal.ofReal (NlsGge.Hierarchy.Positive.density j u.toFun x)) ∂μ) ≤ (Bc : ℝ≥0∞) * M)) ∧
    (2 < p → ∀ β β' : ℕ → ℝ, ∀ N : ℕ, (∀ j, N ≤ j → β' j = β j) →
      (NlsGge.Signed.IsAdmissible p b β ↔ NlsGge.Signed.IsAdmissible p b β') ∧
      (NlsGge.Signed.IsAdmissible p b β →
        ∃ Bc' : ℝ≥0, (∀ j, Real.toNNReal (|β' j| / NlsGge.Signed.factorialWeight p b j) ≤ Bc') ∧
        ∃ D' δ₀' δ' ε' : ℝ, StrongWindowParams D' δ₀' δ' ε' ∧ ∃ j₀' : ℕ,
          StrongWindows (fun j => Real.toNNReal (|β' j| / NlsGge.Signed.factorialWeight p b j))
            D' δ₀' δ' ε' j₀' ∧
          ∃ C' : ℝ≥0∞, C' < ⊤ ∧
            ∀ μ : Measure SmoothLocal, IsProbabilityMeasure μ →
              (∀ M : ℝ≥0∞,
                (⨆ n : ℤ, ∫⁻ u, (∫⁻ x in Icc (n : ℝ) (n + 1),
                  ∑' j : ℕ, ((Real.toNNReal (|β' j| / NlsGge.Signed.factorialWeight p b j) : ℝ≥0) : ℝ≥0∞) *
                    weight p a b j * ENNReal.ofReal (NlsGge.Hierarchy.Positive.density j u.toFun x)) ∂μ) ≤ M →
                (⨆ n : ℤ, ∫⁻ u, (∫⁻ x in Icc (n : ℝ) (n + 1),
                  ∑' j : ℕ, weight p a b j *
                    ENNReal.ofReal (NlsGge.Hierarchy.Positive.density j u.toFun x)) ∂μ) ≤ C' * (1 + M)) ∧
              (∀ M : ℝ≥0∞,
                (⨆ n : ℤ, ∫⁻ u, (∫⁻ x in Icc (n : ℝ) (n + 1),
                  ∑' j : ℕ, weight p a b j *
                    ENNReal.ofReal (NlsGge.Hierarchy.Positive.density j u.toFun x)) ∂μ) ≤ M →
                (⨆ n : ℤ, ∫⁻ u, (∫⁻ x in Icc (n : ℝ) (n + 1),
                  ∑' j : ℕ, ((Real.toNNReal (|β' j| / NlsGge.Signed.factorialWeight p b j) : ℝ≥0) : ℝ≥0∞) *
                    weight p a b j * ENNReal.ofReal (NlsGge.Hierarchy.Positive.density j u.toFun x)) ∂μ) ≤
                  (Bc' : ℝ≥0∞) * M)))
    := @_root_.NlsGge.InfiniteVolume.PositiveEnergy.expected_cell_energy_class_equivalence p a b lam D δ₀ δ ε hp hb ha hlam hpar j₀ Bc
end NlsGge.InfiniteVolume.PositiveEnergy
end CP7FT_MO_07

section CP7FT_MO_08
open scoped ContDiff ENNReal NNReal
open NlsGge.Hierarchy.Positive
namespace NlsGge.InfiniteVolume.PositiveEnergy
/-- Target `thm:MO-08` (crosswalk `NlsGge.InfiniteVolume.PositiveEnergy.positive_spatial_weight_comparison`),

Window hypothesis `eq:C07-energy-windows` is written out.  The constant `C` is chosen after the window
PARAMETERS `D, δ₀, δ, ε, j₀` (and `p,b,a,λ`) but BEFORE the coefficient sequence `c`, its window witnesses,
`u` and `y`: the source's finite choice of a strong index lies in `[N, N + D√N]`, a range fixed by the window
parameters, so it is absorbed into `C`. -/
theorem _root_.CP7FinalTarget.MO_08 {p b a lam : ℝ} (hp : 2 ≤ p) (hb : 0 < b) (ha : 0 ≤ a)
    (hlam : 0 < lam) (D δ₀ δ ε : ℝ) (hD : 0 < D) (hδ₀ : 0 < δ₀) (hδ : 0 < δ) (hε : 0 < ε)
    (j₀ : ℕ) :
    ∃ C : ℝ, ∀ c : ℕ → ℝ≥0,
      (∀ j : ℕ, j₀ ≤ j → ∃ Sm Sp : Finset ℕ,
        (∀ k ∈ Sm, δ ≤ (c k : ℝ) ∧ (j : ℝ) - D * Real.sqrt j ≤ k ∧
          (k : ℝ) ≤ (j : ℝ) - δ₀ * Real.sqrt j) ∧ ε * Real.sqrt j ≤ (Sm.card : ℝ) ∧
        (∀ k ∈ Sp, δ ≤ (c k : ℝ) ∧ (j : ℝ) + δ₀ * Real.sqrt j ≤ k ∧
          (k : ℝ) ≤ (j : ℝ) + D * Real.sqrt j) ∧ ε * Real.sqrt j ≤ (Sp.card : ℝ)) →
      ∀ (u : ℝ → ℂ) (y : ℝ), ContDiff ℝ ∞ u →
        completedSum p a b lam y u ≤
          ENNReal.ofReal C * (chiMass lam + sparseEnergy c p a b lam y u)
    := @_root_.NlsGge.InfiniteVolume.PositiveEnergy.positive_spatial_weight_comparison p b a lam hp hb ha hlam D δ₀ δ ε hD hδ₀ hδ hε j₀
end NlsGge.InfiniteVolume.PositiveEnergy
end CP7FT_MO_08

section CP7FT_MO_09
open scoped ContDiff
open NlsGge.Hierarchy.Positive
namespace NlsGge.InfiniteVolume.PositiveEnergy
theorem _root_.CP7FinalTarget.MO_09 {p b a : ℝ} (hp : 2 ≤ p) (hb : 0 < b) (ha : 0 ≤ a)
    (s : ℕ) (hs : 1 ≤ s) (j : ℕ) (hj : j < s) :
    ∃ C : ℝ, ∀ (n : ℤ) (u : ℝ → ℂ), ContDiff ℝ ∞ u →
      b ^ (2 * j) / ((j.factorial : ℝ) ^ p * ((j : ℝ) + 1) ^ a) *
          (∫ x in (n : ℝ)..((n : ℝ) + 1), density j u x) ≤
        C * ((∫ x in ((n : ℝ) - 1)..((n : ℝ) + 2), ‖u x‖ ^ 2) +
          b ^ (2 * s) / ((s.factorial : ℝ) ^ p * ((s : ℝ) + 1) ^ a) *
            (∫ x in ((n : ℝ) - 1)..((n : ℝ) + 2), density s u x))
    := @_root_.NlsGge.InfiniteVolume.PositiveEnergy.finite_block_on_padded_cell p b a hp hb ha s hs j hj
end NlsGge.InfiniteVolume.PositiveEnergy
end CP7FT_MO_09

section CP7FT_MO_10
open scoped ContDiff ENNReal NNReal
open NlsGge.Hierarchy.Positive
namespace NlsGge.InfiniteVolume.PositiveEnergy
/-- Target `thm:MO-10` (crosswalk `NlsGge.InfiniteVolume.PositiveEnergy.individual_weighted_norms`),
-/
theorem _root_.CP7FinalTarget.MO_10 {p b a lam : ℝ} (hp : 2 ≤ p) (hb : 0 < b) (ha : 0 ≤ a)
    (hlam : 0 < lam) (δ : ℝ) (hδ : 0 < δ) :
    -- (1) every individual weighted integral is finite once the sparse energy is finite
    (∀ (c : ℕ → ℝ≥0) (u : ℝ → ℂ) (y : ℝ), ContDiff ℝ ∞ u →
        (∀ N : ℕ, ∃ s : ℕ, N ≤ s ∧ δ ≤ (c s : ℝ)) →
        sparseEnergy c p a b lam y u < ⊤ →
        ∀ j : ℕ, weight p a b j * weightedIntegral lam y u j < ⊤) ∧
    -- (2) the mass bound at every strong index `s ≥ 1`
    (∀ (c : ℕ → ℝ≥0) (u : ℝ → ℂ) (y : ℝ), ContDiff ℝ ∞ u →
        ∀ s : ℕ, 1 ≤ s → δ ≤ (c s : ℝ) →
        massIntegral lam y u ≤
          chiMass lam + sparseEnergy c p a b lam y u / ((c s : ℝ≥0∞) * weight p a b s)) ∧
    -- (3) for every strong `s > j`: a finite constant times (mass + E_c / c_s)
    (∀ j s : ℕ, j < s → ∃ C : ℝ, ∀ (c : ℕ → ℝ≥0) (u : ℝ → ℂ) (y : ℝ), ContDiff ℝ ∞ u →
        δ ≤ (c s : ℝ) →
        weight p a b j * weightedIntegral lam y u j ≤
          ENNReal.ofReal C *
            (massIntegral lam y u + sparseEnergy c p a b lam y u / (c s : ℝ≥0∞)))
    := @_root_.NlsGge.InfiniteVolume.PositiveEnergy.individual_weighted_norms p b a lam hp hb ha hlam δ hδ
end NlsGge.InfiniteVolume.PositiveEnergy
end CP7FT_MO_10

section CP7FT_MO_11
open scoped ContDiff ENNReal NNReal
open NlsGge.Hierarchy.Positive
namespace NlsGge.InfiniteVolume.PositiveEnergy
/-- Target `thm:MO-11` (crosswalk `NlsGge.InfiniteVolume.PositiveEnergy.weighted_grade_recurrence`),

`V_j² ≤ A_j V_{j-1} V_{j+1} + 2 λ R_j V_{j-1} V_j`, `A_j = w_j / √(w_{j-1} w_{j+1})`,
`R_j = √(w_j / w_{j-1})` (exact ratios of `eq:C07-energy-ratios`). -/
theorem _root_.CP7FinalTarget.MO_11 {p b a lam : ℝ} (hp : 2 ≤ p) (hb : 0 < b) (ha : 0 ≤ a)
    (hlam : 0 < lam) (u : ℝ → ℂ) (hu : ContDiff ℝ ∞ u) (y : ℝ)
    (hfin : ∀ j : ℕ, weight p a b j * weightedIntegral lam y u j < ⊤) (k : ℕ) :
    weightedVFin p a b lam y u (k + 1) (hfin (k + 1)) ^ 2 ≤
      (Comparison.energyWeight p a b (k + 1) /
          Real.sqrt (Comparison.energyWeight p a b k * Comparison.energyWeight p a b (k + 2))) *
          weightedVFin p a b lam y u k (hfin k) * weightedVFin p a b lam y u (k + 2) (hfin (k + 2)) +
        2 * lam * Real.sqrt (Comparison.energyWeight p a b (k + 1) / Comparison.energyWeight p a b k) *
          weightedVFin p a b lam y u k (hfin k) * weightedVFin p a b lam y u (k + 1) (hfin (k + 1))
    := @_root_.NlsGge.InfiniteVolume.PositiveEnergy.weighted_grade_recurrence p b a lam hp hb ha hlam u hu y hfin k
end NlsGge.InfiniteVolume.PositiveEnergy
end CP7FT_MO_11

section CP7FT_MO_12
open scoped ContDiff ENNReal NNReal
open NlsGge.Hierarchy.Positive
namespace NlsGge.InfiniteVolume.PositiveEnergy
/-- Target `thm:MO-12` (crosswalk `NlsGge.InfiniteVolume.PositiveEnergy.sqrt_window_endpoint_control`),

`p, b, λ, D₀` (they are chosen before `a`, `u`, `y` and the indices). -/
theorem _root_.CP7FinalTarget.MO_12 {p b lam D₀ : ℝ} (hp : 2 ≤ p) (hb : 0 < b) (hlam : 0 < lam)
    (hD₀ : 0 < D₀) :
    ∃ (L₀ : ℕ) (C₀ : ℝ), 1 ≤ L₀ ∧ ∀ a : ℝ, 0 ≤ a → ∀ (u : ℝ → ℂ) (y : ℝ), ContDiff ℝ ∞ u →
      ∀ hfin : (∀ j : ℕ, weight p a b j * weightedIntegral lam y u j < ⊤),
      ∀ l r : ℕ, L₀ ≤ l → l < r → (r : ℝ) - l ≤ D₀ * Real.sqrt l →
        ∀ j : ℕ, l ≤ j → j ≤ r →
          weightedQFin p a b lam y u j (hfin j) ≤
            C₀ * (weightedQFin p a b lam y u l (hfin l) + weightedQFin p a b lam y u r (hfin r))
    := @_root_.NlsGge.InfiniteVolume.PositiveEnergy.sqrt_window_endpoint_control p b lam D₀ hp hb hlam hD₀
end NlsGge.InfiniteVolume.PositiveEnergy
end CP7FT_MO_12

section CP7FT_MO_13
noncomputable section
open MeasureTheory Filter Topology
open NlsGge.Hierarchy.Positive NlsGge.Signed
open scoped ENNReal
namespace NlsGge.Signed.Periodic.CP7MO13Probe
end NlsGge.Signed.Periodic.CP7MO13Probe
namespace NlsGge.InfiniteVolume.Moments
open NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7MO13Probe
/--
Canonical laws and normalizers are existential outputs pinned to both actual
approximation schemes. Constants precede all indices/periods/compact parameters.
No unproved prerequisite is inserted as an extra premise. -/
theorem _root_.CP7FinalTarget.MO_13
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ) (B η : ℝ)
    (hσ : IsConvexReferenceWith p b σ B η) :
    let d : ℕ → ℝ := fun j => η * factorialWeight p b j / 4
    let lower : ℕ → (ℕ →₀ ℝ) := fun j => Finsupp.single j (-d j)
    let σj : ℕ → ℕ → ℝ := fun j => coefficients σ (lower j)
    -- Same b, uniform upper bound and 3η/4 margin, including j=0.
    ∃ (B' : ℝ) (hSj : ∀ j : ℕ, IsConvexReferenceWith p b (σj j) B' (3 * η / 4)),
    let hS : ∀ r : ℝ, 0 < evenSeries σ r :=
      IsConvexReference.evenSeries_pos (by linarith) ⟨B, η, hσ⟩
    let hSsub : ∀ j : ℕ, ∀ r : ℝ, 0 < evenSeries (σj j) r :=
      fun j => IsConvexReference.evenSeries_pos (by linarith) ⟨B', 3 * η / 4, hSj j⟩
    ∃ (hEF : ∀ (L : ℝ) (hL : 0 < L) (P : ℕ →₀ ℝ) (N : ℕ),
        FourierEnergySummable (coefficients σ P) L hL N)
      (hPF : ∀ (L : ℝ) (hL : 0 < L) (P : ℕ →₀ ℝ) (N : ℕ),
        0 < fourierPartition (coefficients σ P) L hL N (hEF L hL P N))
      (hFF : ∀ (L : ℝ) (hL : 0 < L) (P : ℕ →₀ ℝ) (N : ℕ),
        fourierPartition (coefficients σ P) L hL N (hEF L hL P N) < ⊤)
      (hEG : ∀ (L : ℝ) (hL : 0 < L) (P : ℕ →₀ ℝ) (Λ : Finset ℤ),
        FiniteGap.FiniteGapEnergySummable (coefficients σ P) L hL Λ)
      (hPG : ∀ (L : ℝ) (hL : 0 < L) (P : ℕ →₀ ℝ) (Λ : Finset ℤ),
        0 < FiniteGap.finiteGapPartition (coefficients σ P) L hL Λ (hEG L hL P Λ))
      (hFG : ∀ (L : ℝ) (hL : 0 < L) (P : ℕ →₀ ℝ) (Λ : Finset ℤ),
        FiniteGap.finiteGapPartition (coefficients σ P) L hL Λ (hEG L hL P Λ) < ⊤),
    let νF := fun (L : ℝ) (hL : 0 < L) (P : ℕ →₀ ℝ) (N : ℕ) =>
      fourierLaw (coefficients σ P) L hL N (hEF L hL P N) (hPF L hL P N) (hFF L hL P N)
    let νG := fun (L : ℝ) (hL : 0 < L) (P : ℕ →₀ ℝ) (Λ : Finset ℤ) =>
      FiniteGap.finiteGapLaw (coefficients σ P) L hL Λ
        (hEG L hL P Λ) (hPG L hL P Λ) (hFG L hL P Λ)
    ∃ (μ : ∀ (L : ℝ), 0 < L → (ℕ →₀ ℝ) → Measure (SmoothPeriodic L))
      (Z : ∀ (L : ℝ), 0 < L → (ℕ →₀ ℝ) → ℝ)
      (Zsub : ∀ (L : ℝ), 0 < L → ℕ → ℝ),
      -- Z(P) always uses the SAME S-Gaussian. Zsub(j) uses its OWN S_j-Gaussian.
      (∀ (L : ℝ) (hL : 0 < L) (P : ℕ →₀ ℝ),
        IsProbabilityMeasure (μ L hL P) ∧ 0 < Z L hL P ∧
        (∀ N, IsProbabilityMeasure (νF L hL P N)) ∧
        (∀ Λ, IsProbabilityMeasure (νG L hL P Λ)) ∧
        Tendsto (fun N => (fourierPartition (coefficients σ P) L hL N (hEF L hL P N)).toReal /
          freePartition σ hS L hL (modes N)) atTop (𝓝 (Z L hL P)) ∧
        (∀ Λs : ℕ → Finset ℤ, Monotone Λs → (∀ n : ℤ, ∃ k, n ∈ Λs k) →
          Tendsto (fun k => (FiniteGap.finiteGapPartition (coefficients σ P) L hL (Λs k)
            (hEG L hL P (Λs k))).toReal / freePartition σ hS L hL (Λs k))
            atTop (𝓝 (Z L hL P))) ∧
        (∀ m : ℕ, ∀ H : BoundedContinuousFunction (PeriodicSobolev L m) ℝ,
          Tendsto (fun N => ∫ u, H (physicalSobolevEmbedding L hL m u) ∂νF L hL P N)
            atTop (𝓝 (∫ u, H (physicalSobolevEmbedding L hL m u) ∂μ L hL P)) ∧
          ∀ Λs : ℕ → Finset ℤ, Monotone Λs → (∀ n : ℤ, ∃ k, n ∈ Λs k) →
            Tendsto (fun k => ∫ u, H (physicalSobolevEmbedding L hL m u) ∂νG L hL P (Λs k))
              atTop (𝓝 (∫ u, H (physicalSobolevEmbedding L hL m u) ∂μ L hL P)))) ∧
      (∀ (L : ℝ) (hL : 0 < L) (j : ℕ),
        0 < Zsub L hL j ∧ Zsub L hL j ≤ 1 ∧
        Tendsto (fun N => (fourierPartition (σj j) L hL N (hEF L hL (lower j) N)).toReal /
          freePartition (σj j) (hSsub j) L hL (modes N)) atTop (𝓝 (Zsub L hL j)) ∧
        (∀ Λs : ℕ → Finset ℤ, Monotone Λs → (∀ n : ℤ, ∃ k, n ∈ Λs k) →
          Tendsto (fun k => (FiniteGap.finiteGapPartition (σj j) L hL (Λs k)
            (hEG L hL (lower j) (Λs k))).toReal /
            freePartition (σj j) (hSsub j) L hL (Λs k)) atTop (𝓝 (Zsub L hL j)))) ∧
      -- Exact full physical tilts of the SAME cutoff-removed reference law.
      (∀ (L : ℝ) (hL : 0 < L) (P : ℕ →₀ ℝ),
        let F := tilt P L
        let M : ℝ := ∫ u, Real.exp (F u) ∂μ L hL 0
        Measurable F ∧ Integrable (fun u => Real.exp (F u)) (μ L hL 0) ∧ 0 < M ∧
        μ L hL P = (ENNReal.ofReal M)⁻¹ •
          (μ L hL 0).withDensity (fun u => ENNReal.ofReal (Real.exp (F u))) ∧
        Z L hL P = Z L hL 0 * M) ∧
      -- Convex-reference normalizers only: extensive lower bound and upper bound one.
      (∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ (L : ℝ) (hL : 0 < L), 1 ≤ L →
        Real.exp (-(C0 * L)) ≤ Z L hL 0 ∧ Z L hL 0 ≤ 1) ∧
      -- C is chosen before BOTH j and L. Log summability precedes the product value.
      (∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ) (L : ℝ) (hL : 0 < L), 1 ≤ L →
        let q := fun n : ℤ => evenSeries σ (physicalFrequency L n) /
          evenSeries (σj j) (physicalFrequency L n)
        let w := fun u : SmoothPeriodic L => Real.exp (d j * periodCharge j L u.val.toFun)
        (∀ n, 0 ≤ Real.log (q n)) ∧ Summable (fun n : ℤ => Real.log (q n)) ∧
        HasProd q (Real.exp (∑' n : ℤ, Real.log (q n))) ∧
        (∑' n : ℤ, Real.log (q n)) ≤ C * L * ((j : ℝ) + 1) ^ (p / 2 - 1) ∧
        Measurable w ∧ Integrable w (μ L hL 0) ∧
        (∫⁻ u, ENNReal.ofReal (w u) ∂μ L hL 0) < ⊤ ∧ 0 < ∫ u, w u ∂μ L hL 0 ∧
        (∫ u, w u ∂μ L hL 0) = (Zsub L hL j / Z L hL 0) *
          Real.exp (∑' n : ℤ, Real.log (q n)) ∧
        Real.log (∫ u, w u ∂μ L hL 0) ≤ C * L * ((j : ℝ) + 1) ^ (p / 2 - 1)) ∧
      -- D and CP are shared over each compact set of a FIXED finite coefficient support.
      (∀ (m : ℕ) (K : Set (Fin (m + 1) → ℝ)), IsCompact K →
        ∃ D CP : ℝ, 0 ≤ D ∧ 0 ≤ CP ∧
          ∀ a ∈ K, ∀ (L : ℝ) (hL : 0 < L), 1 ≤ L →
            let P := finiteCoefficients m a
            let F := tilt P L
            let M : ℝ := ∫ u, Real.exp (F u) ∂μ L hL 0
            Integrable (fun u => Real.exp (2 * |F u|)) (μ L hL 0) ∧
            0 < ∫ u, Real.exp (2 * |F u|) ∂μ L hL 0 ∧
            Real.log (∫ u, Real.exp (2 * |F u|) ∂μ L hL 0) ≤ D * L ∧
            Real.exp (-(D * L / 2)) ≤ M ∧ M ≤ Real.exp (D * L / 2) ∧
            Integrable (fun u => Real.exp (|F u|)) (μ L hL P) ∧
            (∫ u, Real.exp (|F u|) ∂μ L hL P) ≤ Real.exp (3 * D * L / 2) ∧
            Integrable F (μ L hL P) ∧ Integrable (fun u => |F u|) (μ L hL P) ∧
            (μ L hL P) ≪ (μ L hL 0) ∧
            Integrable (llr (μ L hL P) (μ L hL 0)) (μ L hL P) ∧
            (∀ᵐ u ∂μ L hL P, llr (μ L hL P) (μ L hL 0) u = F u - Real.log M) ∧
            InformationTheory.klDiv (μ L hL P) (μ L hL 0) < ⊤ ∧
            (InformationTheory.klDiv (μ L hL P) (μ L hL 0)).toReal =
              (∫ u, F u ∂μ L hL P) - Real.log M ∧
            0 ≤ (∫ u, F u ∂μ L hL P) - Real.log M ∧
            (∫ u, F u ∂μ L hL P) - Real.log M ≤ 2 * D * L ∧
            Real.exp (-(CP * L)) ≤ Z L hL P ∧ Z L hL P ≤ Real.exp (CP * L))
    := @_root_.NlsGge.InfiniteVolume.Moments.all_index_reference_reserves p b hp hb σ B η hσ
end NlsGge.InfiniteVolume.Moments
end
end CP7FT_MO_13

section CP7FT_MO_14
noncomputable section
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Hierarchy.Positive NlsGge.Signed
open scoped ENNReal ContDiff
namespace NlsGge.Signed.Periodic.CP7FP08Probe
end NlsGge.Signed.Periodic.CP7FP08Probe
namespace NlsGge.InfiniteVolume.Moments
open NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7FP08Probe
/--
No charge mean, invariance or derivative moment is a hypothesis. -/
theorem _root_.CP7FinalTarget.MO_14 :
    (∀ m q : ℕ, 1 ≤ q → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (L : ℝ) (u : ℝ → ℂ), 0 < L → ContDiff ℝ ∞ u → Function.Periodic u L →
        (∫ x in (0 : ℝ)..L, ‖iteratedDeriv m u x‖ ^ (2 * q)) ≤
          C * periodCharge (q * (m + 1) - 1) L u) ∧
    (∀ (p b : ℝ), 2 < p → 0 < b → ∀ β : ℕ → ℝ, IsAdmissible p b β →
      ∀ μ : (L : ℝ) → 0 < L → Measure (SmoothPeriodic L),
        (∀ (L : ℝ) (hL : 0 < L), IsProbabilityMeasure (μ L hL)) →
        (∀ (L : ℝ) (hL : 0 < L), IsFourierCanonicalLimit β L hL (μ L hL)) →
      ∀ m q : ℕ, 1 ≤ q → ∃ C : ℝ, 0 ≤ C ∧
        ∀ (L : ℝ) (hL : 0 < L), 1 ≤ L → ∀ x : ℝ,
          Integrable (fun u : SmoothPeriodic L => ‖iteratedDeriv m u.val.toFun x‖ ^ (2 * q)) (μ L hL) ∧
          (∫ u : SmoothPeriodic L, ‖iteratedDeriv m u.val.toFun x‖ ^ (2 * q) ∂μ L hL) ≤ C)
    := _root_.NlsGge.InfiniteVolume.Moments.period_independent_derivative_moments
end NlsGge.InfiniteVolume.Moments
end
end CP7FT_MO_14

section CP7FT_MO_15
open scoped ENNReal ContDiff
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.PositiveEnergy NlsGge.InfiniteVolume.Analysis
  NlsGge.Signed
theorem _root_.CP7FinalTarget.MO_15
    -- symbol data: exponent, radius, convex reference S = ∑ s_j r^{2j}
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (sc : ℕ → ℝ) (hS : IsConvexReference p b sc)
    -- Sobolev index
    (s : ℝ) (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p)
    -- fixed real compactly supported Gevrey multiplier of order 1 < σ < p/2
    (σ : ℝ) (hσ1 : 1 < σ) (hσ2 : σ < p / 2)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφG : ∃ C : ℝ, 1 ≤ C ∧ GevreyBound σ C φ)
    -- coefficients 0 ≤ a_j ≤ B ω_j
    (B : ℝ) (a : ℕ → ℝ) (ha0 : ∀ j, 0 ≤ a j) (haB : ∀ j, a j ≤ B * factorialWeight p b j) :
    -- (1) scalar tails: uniformly over periods L ≥ 1, translations τ of the multiplier whose support lies in
    -- the cell [0, L], and weighted fields in the ball of radius M of the weighted Hilbert space X_{S,s,L}
    (∀ M : ℝ, 0 ≤ M → ∀ ε : ℝ, 0 < ε → ∃ J₀ : ℕ, ∀ J : ℕ, J₀ ≤ J →
      ∀ L : ℝ, ∀ hL : 1 ≤ L, ∀ τ : ℝ, tsupport (fun x => φ (x - τ)) ⊆ Set.Icc 0 L →
      ∀ c : WeightedCircle (convexSobolevWeight (by linarith) hS s) L, ‖c‖ ≤ M →
        ∑' j : ℕ, (if J < j then
            ENNReal.ofReal (a j * |weightedRemainder (by linarith) hb hS s (by linarith) j (fun x => φ (x - τ)) c|)
          else 0) ≤ ENNReal.ofReal ε) ∧
    -- (2) every R_{j,φ_τ,L} has a real Fréchet derivative (continuous real-linear) on X_{S,s,L}
    (∀ L : ℝ, ∀ hL : 1 ≤ L, ∀ τ : ℝ, tsupport (fun x => φ (x - τ)) ⊆ Set.Icc 0 L →
      ∀ (j : ℕ) (c : WeightedCircle (convexSobolevWeight (by linarith) hS s) L),
        ∃ Λ : WeightedCircle (convexSobolevWeight (by linarith) hS s) L →L[ℝ] ℝ,
          HasFDerivAt (𝕜 := ℝ)
            (fun v : WeightedCircle (convexSobolevWeight (by linarith) hS s) L =>
              weightedRemainder (by linarith) hb hS s (by linarith) j (fun x => φ (x - τ)) v) Λ c) ∧
    -- (3) common-direction derivative tails
    (∀ M : ℝ, 0 ≤ M → ∀ ε : ℝ, 0 < ε → ∃ J₀ : ℕ, ∀ J : ℕ, J₀ ≤ J →
      ∀ L : ℝ, ∀ hL : 1 ≤ L, ∀ τ : ℝ, tsupport (fun x => φ (x - τ)) ⊆ Set.Icc 0 L →
      ∀ c h : WeightedCircle (convexSobolevWeight (by linarith) hS s) L, ‖c‖ ≤ M → ‖h‖ ≤ 1 →
        ∀ Λ : ℕ → (WeightedCircle (convexSobolevWeight (by linarith) hS s) L →L[ℝ] ℝ),
          (∀ j, HasFDerivAt (𝕜 := ℝ)
            (fun v : WeightedCircle (convexSobolevWeight (by linarith) hS s) L =>
              weightedRemainder (by linarith) hb hS s (by linarith) j (fun x => φ (x - τ)) v) (Λ j) c) →
          ∑' j : ℕ, (if J < j then ENNReal.ofReal (a j * |Λ j h|) else 0) ≤ ENNReal.ofReal ε)
    := @_root_.NlsGge.InfiniteVolume.PositiveEnergy.localized_scalar_remainder_tails p b hp hb sc hS s hs1 hs2 σ hσ1 hσ2 φ hφ hφc hφG B a ha0 haB
end CP7FT_MO_15

section CP7FT_MO_16
open NlsGge.Signed
theorem _root_.CP7FinalTarget.MO_16
    (p b η : ℝ) (hp : 2 < p) (hb : 0 < b) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (sc : ℕ → ℝ) (B_S : ℝ), (∀ j : ℕ, |sc j| ≤ B_S * factorialWeight p b j) →
        (∀ r : ℝ, η * factorialSymbol p b r ≤ evenSeries sc r) →
        ∀ (j : ℕ) (L : ℝ), 1 ≤ L →
          -- finite cutoffs N ∈ ℕ
          (∀ N : ℕ,
            (1 / L) * ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
                |2 * Real.pi * n / L| ^ (2 * j) / evenSeries sc (2 * Real.pi * n / L)
              ≤ C * (b ^ (2 * j))⁻¹ * ((j.factorial : ℝ) ^ p) * (((j : ℝ) + 1) ^ (p / 2 - 1))) ∧
          -- N = ∞: the full lattice series converges and obeys the same bound
          (Summable (fun n : ℤ =>
              |2 * Real.pi * n / L| ^ (2 * j) / evenSeries sc (2 * Real.pi * n / L)) ∧
            (1 / L) * ∑' n : ℤ,
                |2 * Real.pi * n / L| ^ (2 * j) / evenSeries sc (2 * Real.pi * n / L)
              ≤ C * (b ^ (2 * j))⁻¹ * ((j.factorial : ℝ) ^ p) * (((j : ℝ) + 1) ^ (p / 2 - 1)))
    := @_root_.NlsGge.InfiniteVolume.Moments.covariance_moments_same_radius p b η hp hb hη
end CP7FT_MO_16

section CP7FT_MO_17
open MeasureTheory ProbabilityTheory Filter
open NlsGge.Signed NlsGge.Signed.Periodic
open scoped ENNReal Topology ContDiff
noncomputable section
namespace NlsGge.InfiniteVolume.PositiveEnergy
/-- The trace estimate for any centered proper complex Hilbert Gaussian. -/
theorem _root_.CP7FinalTarget.MO_17
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H]
    [CompleteSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H]
    (μ : Measure H) [IsGaussian μ]
    (hcenter : ∀ ℓ : H →L[ℂ] ℂ, (∫ x, ℓ x ∂μ) = 0)
    (hproper : ∀ ℓ k : H →L[ℂ] ℂ, (∫ x, ℓ x * k x ∂μ) = 0) :
    Integrable (fun x : H => ‖x‖ ^ 2) μ ∧
    ∀ t : ℝ, 0 < t →
      Integrable (fun x : H => Real.exp (-t * ‖x‖ ^ 2)) μ ∧
      (∫ x : H, Real.exp (-t * ‖x‖ ^ 2) ∂μ) ≤
        (1 + t * ∫ x : H, ‖x‖ ^ 2 ∂μ)⁻¹
    := @_root_.NlsGge.InfiniteVolume.PositiveEnergy.proper_complex_gaussian_trace_divergence H _ _ _ _ _ _ _ _ μ _ hcenter hproper
end NlsGge.InfiniteVolume.PositiveEnergy
end
end CP7FT_MO_17

section CP7FT_MX_01
noncomputable section
namespace NlsGge.Spatial
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open NlsGge.InfiniteVolume NlsGge.Signed
open NlsGge.Specification NlsGge.Specification.SonnetBR3
/-- `thm:MX-01` (completed spatial tail triviality). -/
theorem _root_.CP7FinalTarget.MX_01
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (hβ : IsAdmissible p b β)
    (a₀ a₂ : ℝ) (ha₀ : 0 ≤ a₀) (ha₂ : 0 ≤ a₂) (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
    {additional : ℕ → ExteriorChoice} (F : ExteriorFamily additional)
    (A : AdmissibleExteriorFamily (sigmaStar p) F)
    (P : Measure SmoothLocal) (hP : InSpecificationEnergyClass hp hb hsc F A P) :
    -- (1) every completed-tail event has probability 0 or 1
    (∀ B : Set SmoothLocal, MeasurableSet[completedSpatialTail P] B → P B = 0 ∨ P B = 1) ∧
    -- (2) closure under conditioning on a positive completed-tail event, and (3) the expected-cell bound
    (∀ B : Set SmoothLocal, MeasurableSet[completedSpatialTail P] B → 0 < P B →
      InSpecificationEnergyClass hp hb hsc F A (cond P B) ∧
      ∀ (J : ℕ) (a : ℝ), p / 2 < a → a < p - 1 → ∀ M : ℝ≥0∞,
        (∀ n : ℤ, ∫⁻ u, specificationCellEnergy β a J n u ∂P ≤ M) →
        ∀ n : ℤ, ∫⁻ u, specificationCellEnergy β a J n u ∂(cond P B) ≤ M / P B)
    := @_root_.NlsGge.Spatial.completed_tail_trivial p b hp hb β hβ a₀ a₂ ha₀ ha₂ hsc additional F A P hP
end NlsGge.Spatial
end
end CP7FT_MX_01

section CP7FT_MX_02
noncomputable section
namespace NlsGge.Spatial
open MeasureTheory Filter Topology NlsGge.Signed NlsGge.InfiniteVolume
open scoped ENNReal
/-- `thm:MX-02`. -/
theorem _root_.CP7FinalTarget.MX_02 (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (hβ : IsAdmissible p b β) :
    -- invariance under every spatial translation and every phase rotation
    (∀ h : ℝ, ((NlsGge.Thermodynamic.canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal)).map
        (SmoothField.translate h) = (NlsGge.Thermodynamic.canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal)) ∧
    (∀ θ : ℝ, ((NlsGge.Thermodynamic.canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal)).map
        (SmoothField.phaseRotate θ) = (NlsGge.Thermodynamic.canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal)) ∧
    -- mixing: for bounded Borel f, g, ∫ f(u) g(τ_h u) dP → (∫ f dP)(∫ g dP) as |h| → ∞
    (∀ f g : SmoothLocal → ℂ, Measurable f → Measurable g → (∃ C : ℝ, ∀ u, ‖f u‖ ≤ C) → (∃ C : ℝ, ∀ u, ‖g u‖ ≤ C) →
      Tendsto (fun h : ℝ => ∫ u, f u * g (SmoothField.translate h u)
          ∂(NlsGge.Thermodynamic.canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal)) (cocompact ℝ)
        (𝓝 ((∫ u, f u ∂(NlsGge.Thermodynamic.canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal)) *
          (∫ u, g u ∂(NlsGge.Thermodynamic.canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal))))) ∧
    -- ergodicity: every event invariant modulo P-null sets under all translations has probability 0 or 1
    (∀ A : Set SmoothLocal, MeasurableSet A →
      (∀ h : ℝ, (NlsGge.Thermodynamic.canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal)
        (symmDiff (SmoothField.translate h ⁻¹' A) A) = 0) →
      (NlsGge.Thermodynamic.canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal) A = 0 ∨
        (NlsGge.Thermodynamic.canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal) A = 1) ∧
    -- 0 < ∫ |u(0)|² dP < ∞ (finiteness stated as integrability, then positivity of the genuine integral)
    Integrable (fun u : SmoothLocal => ‖u.toFun 0‖ ^ 2)
      (NlsGge.Thermodynamic.canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal) ∧
    0 < ∫ u, ‖u.toFun 0‖ ^ 2 ∂(NlsGge.Thermodynamic.canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal)
    := @_root_.NlsGge.Spatial.canonical_spatial_mixing p b hp hb β hβ
end NlsGge.Spatial
end
end CP7FT_MX_02

section CP7FT_MX_03
noncomputable section
namespace NlsGge.Spatial
open MeasureTheory ProbabilityTheory Filter Topology
open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7FP01Probe
open NlsGge.Specification NlsGge.Specification.SonnetBR3 NlsGge.Thermodynamic NlsGge.Probability
/-- `thm:MX-03` (canonical random-boundary independence). -/
theorem _root_.CP7FinalTarget.MX_03
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (hβ : IsAdmissible p b β)
    (a₀ a₂ : ℝ) (ha₀ : 0 ≤ a₀) (ha₂ : 0 ≤ a₂) (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
    {additional : ℕ → ExteriorChoice} (F : ExteriorFamily additional)
    (A : AdmissibleExteriorFamily (sigmaStar p) F)
    (k : ℕ → ℕ)
    (hk : ∀ n : ℕ, (F.choice (k n)).region.interior = Set.Ioo (-(n + 1 : ℝ)) (n + 1 : ℝ) ∧
      (F.choice (k n)).region.collars =
        Set.Ioo (-(n + 1 : ℝ) - 1) (-(n + 1 : ℝ)) ∪ Set.Ioo (n + 1 : ℝ) ((n + 1 : ℝ) + 1))
    (x₀ x₁ : ℝ) (hx : x₀ < x₁) :
    let I : TopologicalSpace.Opens ℝ := ⟨Set.Ioo x₀ x₁, isOpen_Ioo⟩
    let rI : SmoothLocal → SmoothField I := SmoothField.restrict (le_top : I ≤ ⊤)
    -- (1) conditional laws given the whole exterior `ℰ_{A_n}`, `A_n = (-(n+1), n+1)`
    (∃ κ : ℕ → SmoothLocal → ProbabilityMeasure (SmoothField I),
      (∀ (n : ℕ) (B : Set (SmoothField I)), MeasurableSet B →
        Measurable[exteriorSigma (Set.Ioo (-(n + 1 : ℝ)) (n + 1 : ℝ))]
          (fun u => (κ n u : Measure (SmoothField I)) B)) ∧
      (∀ (n : ℕ) (B : Set (SmoothField I)), MeasurableSet B →
        ∀ E : Set SmoothLocal, MeasurableSet[exteriorSigma (Set.Ioo (-(n + 1 : ℝ)) (n + 1 : ℝ))] E →
          (canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal) (E ∩ rI ⁻¹' B) =
            ∫⁻ u in E, (κ n u : Measure (SmoothField I)) B ∂(canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal)) ∧
      (∀ n : ℕ, Measurable[exteriorSigma (Set.Ioo (-(n + 1 : ℝ)) (n + 1 : ℝ))]
        (fun u => probabilityTV (κ n u : Measure (SmoothField I))
          ((canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal).map rI))) ∧
      (∀ᵐ u ∂(canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal),
        Tendsto (fun n => probabilityTV (κ n u : Measure (SmoothField I))
          ((canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal).map rI)) atTop (𝓝 0)) ∧
      Tendsto (fun n => ∫⁻ u, ENNReal.ofReal (probabilityTV (κ n u : Measure (SmoothField I))
          ((canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal).map rI))
            ∂(canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal)) atTop (𝓝 0)) ∧
    -- (2) `d_n` Borel, and the finite-period collar error with one padding constant `C`
    (∀ (n : ℕ) (hIn : I ≤ (F.choice (k n)).region.interiorPatch),
      Measurable (fun c : SmoothField (F.choice (k n)).region.collarPatch =>
        probabilityTV
          ((physicalCollarKernel hp hb hsc (F.choice (k n)).region (A.cutoff (k n)) (A.cell (k n)) c).map
            (SmoothField.restrict hIn))
          ((canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal).map rI))) ∧
    ∃ C : ℝ, ∀ ν : (L : {L : ℝ // 0 < L}) → ProbabilityMeasure (SmoothPeriodic L.val),
      (∀ L : {L : ℝ // 0 < L},
        IsFourierCanonicalLimit β L.val L.property (ν L : Measure (SmoothPeriodic L.val))) →
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ hIn : I ≤ (F.choice (k n)).region.interiorPatch,
        ∀ L : {L : ℝ // 0 < L}, 4 * (n + 1 : ℝ) + C ≤ L.val →
          ∫⁻ c, ENNReal.ofReal (probabilityTV
              ((physicalCollarKernel hp hb hsc (F.choice (k n)).region (A.cutoff (k n)) (A.cell (k n)) c).map
                (SmoothField.restrict hIn))
              ((canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal).map rI))
            ∂((ν L : Measure (SmoothPeriodic L.val)).map
                (fun u : SmoothPeriodic L.val => restrictCollar (F.choice (k n)) u.val))
            ≤ ENNReal.ofReal ε
    := @_root_.NlsGge.Spatial.canonical_random_boundary_independence p b hp hb β hβ a₀ a₂ ha₀ ha₂ hsc additional F A k hk x₀ x₁ hx
end NlsGge.Spatial
end
end CP7FT_MX_03

section CP7FT_NS_01
noncomputable section
open scoped ContDiff ENNReal NNReal Topology
open MeasureTheory Filter NlsGge.InfiniteVolume
namespace NlsGge.InfiniteVolume.Nls
end NlsGge.InfiniteVolume.Nls
namespace NlsGge.InfiniteVolume.Nls
theorem _root_.CP7FinalTarget.NS_01
    (p a b : ℝ) (hp : 2 < p) (hb : 0 < b) (ha₀ : p / 2 < a) (ha₁ : a < p - 1)
    (u v : SmoothNlsPath) (hu : InAveragedEnergyClass p a b u)
    (hv : InAveragedEnergyClass p a b v) (t₀ : ℝ)
    (h₀ : evaluate t₀ u = evaluate t₀ v) : u = v
    := @_root_.NlsGge.InfiniteVolume.Nls.eq_of_same_field_averagedEnergy p a b hp hb ha₀ ha₁ u v hu hv t₀ h₀
end NlsGge.InfiniteVolume.Nls
end
end CP7FT_NS_01

section CP7FT_NS_04
noncomputable section
open MeasureTheory Filter Topology NlsGge.InfiniteVolume
open NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7FP01Probe
namespace NlsGge.InfiniteVolume.Nls
theorem _root_.CP7FinalTarget.NS_04
    (p a b : ℝ) (β : ℕ → ℝ)
    (hp : 2 < p) (hb : 0 < b) (ha₀ : p / 2 < a) (ha₁ : a < p - 1)
    (hβ : NlsGge.Signed.IsAdmissible p b β)
    (hPeriodicFlow : PeriodicLawsConditional.FlowStatement)
    (μ : ProbabilityMeasure SmoothLocal)
    -- Exact ST-02 output, with its unique probability witness named μ.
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
    let Φ : ℝ → canonicalDomain p a b → canonicalDomain p a b := flow p a b hp hb ha₀ ha₁
    (∀ (t : ℝ) (v : canonicalDomain p a b),
      (Φ t v).val = evaluate t (trajectory p a b v.val)) ∧
    Measurable (fun z : ℝ × canonicalDomain p a b => Φ z.1 z.2) ∧
    (∀ v : canonicalDomain p a b, Φ 0 v = v) ∧
    (∀ (s t : ℝ) (v : canonicalDomain p a b), Φ (s + t) v = Φ s (Φ t v)) ∧
    (∀ v : canonicalDomain p a b, IsSolution (trajectory p a b v.val)) ∧
    (∀ y θ : ℝ,
      (fun v : SmoothLocal => SmoothField.phaseRotate θ (SmoothField.translate y v)) ''
        canonicalDomain p a b = canonicalDomain p a b) ∧
    (∀ (t y θ : ℝ) (v : canonicalDomain p a b),
      ∃ w : canonicalDomain p a b,
        w.val = SmoothField.phaseRotate θ (SmoothField.translate y v.val) ∧
        (Φ t w).val = SmoothField.phaseRotate θ (SmoothField.translate y (Φ t v).val)) ∧
    (∀ t : ℝ, (μ : Measure SmoothLocal).map (fun v : SmoothLocal => evaluate t (trajectory p a b v)) = (μ : Measure SmoothLocal))
    := @_root_.NlsGge.InfiniteVolume.Nls.flow_group_and_canonical_invariant p a b β hp hb ha₀ ha₁ hβ hPeriodicFlow μ hST02
end NlsGge.InfiniteVolume.Nls
end
end CP7FT_NS_04

section CP7FT_NS_06
noncomputable section
open NlsGge.InfiniteVolume
namespace NlsGge.InfiniteVolume.Nls
--
theorem _root_.CP7FinalTarget.NS_06 :
    PolishSpace SmoothLocal ∧ PolishSpace SmoothNlsPath ∧
    Continuous (fun z : ℝ × SmoothNlsPath => evaluate z.1 z.2) ∧
    (∀ s y θ : ℝ, ∃ h : SmoothNlsPath ≃ₜ SmoothNlsPath,
      ∀ u : SmoothNlsPath, h u = pathShift s y θ u) ∧
    Continuous (fun z : (ℝ × ℝ × ℝ) × SmoothNlsPath =>
      pathShift z.1.1 z.1.2.1 z.1.2.2 z.2) ∧
    IsClosed {u : SmoothNlsPath | IsSolution u}
    := _root_.NlsGge.InfiniteVolume.Nls.polish_pathSpace_and_continuous_evaluation
end NlsGge.InfiniteVolume.Nls
end
end CP7FT_NS_06

section CP7FT_NS_07
noncomputable section
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.Nls
namespace NlsGge.InfiniteVolume.Nls
theorem _root_.CP7FinalTarget.NS_07
    (p a b : ℝ) (hp : 2 < p) (hb : 0 < b) (ha₀ : p / 2 < a) (ha₁ : a < p - 1) :
    MeasurableSet (borelPathClass p a b) ∧
    (∀ s y θ : ℝ, pathShift s y θ ⁻¹' borelPathClass p a b = borelPathClass p a b) ∧
    (∀ s y θ : ℝ, pathShift s y θ '' borelPathClass p a b = borelPathClass p a b) ∧
    (∀ u ∈ borelPathClass p a b, InAveragedEnergyClass p a b u) ∧
    (∀ t : ℝ, Set.InjOn (evaluate t) (borelPathClass p a b))
    := @_root_.NlsGge.InfiniteVolume.Nls.measurableSet_canonicalPathClass_and_shift_invariant p a b hp hb ha₀ ha₁
end NlsGge.InfiniteVolume.Nls
end
end CP7FT_NS_07

section CP7FT_NS_08
noncomputable section
open scoped ENNReal NNReal Topology CompactlySupported
open MeasureTheory Filter NlsGge.InfiniteVolume
namespace NlsGge.InfiniteVolume.Nls
/-- Formal statement. -/
theorem _root_.CP7FinalTarget.NS_08
    (p a b : ℝ) (hp : 2 < p) (hb : 0 < b) (ha : p / 2 < a) (hap : a < p - 1)
    (P : ProbabilityMeasure SmoothNlsPath)
    (hsolution : ∀ᵐ u ∂(P : Measure SmoothNlsPath), IsSolution u)
    (hshift : MeasurePreserving (pathShift 0 1 0)
      (P : Measure SmoothNlsPath) (P : Measure SmoothNlsPath))
    (hcell : ∀ τ₀ τ₁ : ℝ, τ₀ ≤ τ₁ →
      (∫⁻ u, (∫⁻ t in Set.Icc τ₀ τ₁, ∫⁻ x in Set.Icc (0 : ℝ) 1,
        PositiveEnergy.energy p a b (evaluate t u) x) ∂(P : Measure SmoothNlsPath)) < ⊤) :
    (P : Measure SmoothNlsPath) (borelPathClass p a b) = 1
    := @_root_.NlsGge.InfiniteVolume.Nls.ae_canonicalPathClass_of_stationary_energy_moment p a b hp hb ha hap P hsolution hshift hcell
end NlsGge.InfiniteVolume.Nls
end
end CP7FT_NS_08

section CP7FT_NS_10
noncomputable section
open scoped ContDiff ENNReal NNReal Topology
open MeasureTheory Filter NlsGge.InfiniteVolume
namespace NlsGge.InfiniteVolume.Nls
--
theorem _root_.CP7FinalTarget.NS_10
    (p a : ℝ) (hp : 4 ≤ p) (ha : 0 ≤ a) :
    ∃ C : ℝ, 0 < C ∧
      ∀ I : Set ℝ, MeasurableSet I → Set.OrdConnected I → (1 : ℝ≥0∞) ≤ volume I →
      ∀ v : SmoothLocal,
        let E := ∫⁻ x in I, PositiveEnergy.energy p a 1 v x
        E < ⊤ →
        ∃ hfin : PositiveEnergy.factorialDerivativeNormSq p a 1 I v < ⊤,
          max 0 (Real.log (PositiveEnergy.factorialDerivativeNorm p a 1 I ⟨v, hfin⟩)) ≤
            C * (1 + E.toReal ^ (1 / (p - 2)))
    := @_root_.NlsGge.InfiniteVolume.Nls.local_factorial_norm_log_bound p a hp ha
end NlsGge.InfiniteVolume.Nls
end
end CP7FT_NS_10

section CP7FT_NS_11
noncomputable section
open scoped ENNReal NNReal
open MeasureTheory Filter NlsGge.InfiniteVolume
open scoped Topology
namespace CP7.NS11
end CP7.NS11
namespace NlsGge.InfiniteVolume.Nls
--
theorem _root_.CP7FinalTarget.NS_11
    (p a b : ℝ) (hp : 2 < p) (hp4 : p < 4) (ha : 0 ≤ a) (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧
      (∀ (v : SmoothLocal) (x : ℝ),
        PositiveEnergy.energy 4 (5 / 2) 1 v x ≤
          ENNReal.ofReal C * PositiveEnergy.energy p a b v x) ∧
      (∀ u : SmoothNlsPath,
        let D := fun z : ℝ × ℝ => PositiveEnergy.energy p a b (evaluate z.1 u) z.2
        let D₄ := fun z : ℝ × ℝ => PositiveEnergy.energy 4 (5 / 2) 1 (evaluate z.1 u) z.2
        (CP7.NS11.LocalEnergyIntegrable D → CP7.NS11.LocalEnergyIntegrable D₄) ∧
        (∀ g : ℝ → ℝ, CP7.NS11.AveragedUpperBound D g →
          CP7.NS11.AveragedUpperBound D₄ (fun t => C * g t)))
    := @_root_.NlsGge.InfiniteVolume.Nls.factorialFour_energy_le_lower_exponent_energy p a b hp hp4 ha hb
end NlsGge.InfiniteVolume.Nls
end
end CP7FT_NS_11

section CP7FT_NS_13
noncomputable section
open MeasureTheory NlsGge.InfiniteVolume NlsGge.InfiniteVolume.Nls
namespace NlsGge.InfiniteVolume.Nls
theorem _root_.CP7FinalTarget.NS_13
    (p a b : ℝ) (hp : 2 < p) (hb : 0 < b) (ha₀ : p / 2 < a) (ha₁ : a < p - 1)
    (P : Measure SmoothNlsPath) (hP : IsProbabilityMeasure P)
    (hPclass : P (borelPathClass p a b) = 1) :
    Measurable (trajectory p a b) ∧
    (P.map (evaluate 0)) (canonicalDomain p a b) = 1 ∧
    P = (P.map (evaluate 0)).map (trajectory p a b)
    := @_root_.NlsGge.InfiniteVolume.Nls.pathLaw_eq_trajectory_map_initial p a b hp hb ha₀ ha₁ P hP hPclass
end NlsGge.InfiniteVolume.Nls
end
end CP7FT_NS_13

section CP7FT_NS_15
noncomputable section
open scoped ContDiff ENNReal NNReal Topology
open MeasureTheory Filter NlsGge.InfiniteVolume
namespace NlsGge.InfiniteVolume.Nls
end NlsGge.InfiniteVolume.Nls
namespace NlsGge.InfiniteVolume.Nls
theorem _root_.CP7FinalTarget.NS_15
    (p a : ℝ) (hp : 4 ≤ p) (ha₀ : p / 2 < a) (ha₁ : a < p - 1)
    (u v : SmoothNlsPath) (hu : InAveragedEnergyClass p a 1 u)
    (hv : InAveragedEnergyClass p a 1 v) (t₀ : ℝ)
    (h₀ : evaluate t₀ u = evaluate t₀ v) : u = v
    := @_root_.NlsGge.InfiniteVolume.Nls.eq_of_same_field_upper_exponent p a hp ha₀ ha₁ u v hu hv t₀ h₀
end NlsGge.InfiniteVolume.Nls
end
end CP7FT_NS_15

section CP7FT_NS_16
noncomputable section
open scoped ContDiff
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.PositiveEnergy
namespace NlsGge.InfiniteVolume.Nls
--
theorem _root_.CP7FinalTarget.NS_16 :
    ∀ p a : ℝ, 4 ≤ p → 0 ≤ a →
    (∀ (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (Cη A σ : ℝ),
      0 ≤ Cη → 0 ≤ A → σ < p / 2 →
      (∀ k x, |iteratedDeriv k η x| ≤ Cη * A ^ k * (k.factorial : ℝ) ^ σ) →
      Summable (fun k : ℕ => A ^ k / (k.factorial : ℝ) ^ (p / 2 - σ)) ∧
      ∀ I : Set ℝ, MeasurableSet I → Set.OrdConnected I →
        Function.support η ⊆ I →
        ∀ v : FiniteDerivativeNorm p a 1 I,
          ∃ hfin : factorialDerivativeNormSq p a 1 Set.univ (multiplyField η hη v.val) < ⊤,
            factorialDerivativeNorm p a 1 Set.univ ⟨multiplyField η hη v.val, hfin⟩ ≤
              Cη * (∑' k : ℕ, A ^ k / (k.factorial : ℝ) ^ (p / 2 - σ)) *
                factorialDerivativeNorm p a 1 I v) ∧
    (∃ (χ : ℝ → ℝ) (C : ℝ),
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      Function.support χ ⊆ Set.Icc (-2) 2 ∧
      (∀ x ∈ Set.Icc (-1) 1, χ x = 1) ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ 0 ≤ C ∧
      ∀ R : ℝ, 1 ≤ R →
        (∀ μ : ℝ → ℝ,
          μ = cutoffEnvelope R ∨ μ = scaledCutoff χ R ∨
            μ = (fun x => cutoffEnvelope R x * scaledCutoff χ R x) →
          ∃ hμ : ContDiff ℝ ∞ μ,
            ∀ v : FiniteDerivativeNorm p a 1 Set.univ,
              ∃ hfin : factorialDerivativeNormSq p a 1 Set.univ
                  (multiplyField μ hμ v.val) < ⊤,
                factorialDerivativeNorm p a 1 Set.univ ⟨multiplyField μ hμ v.val, hfin⟩ ≤
                  C * factorialDerivativeNorm p a 1 Set.univ v) ∧
        (∀ x, |deriv (cutoffEnvelope R) x / cutoffEnvelope R x| ≤ (2 * R)⁻¹) ∧
        (∀ x ∈ Function.support (deriv (scaledCutoff χ R)),
          cutoffEnvelope R x ^ 2 ≤ Real.exp (-R)) ∧
        (∀ x, |deriv (scaledCutoff χ R) x| ≤ C * R ^ (-2 : ℤ)))
    := _root_.NlsGge.InfiniteVolume.Nls.gevrey_cutoff_factorial_multiplier
end NlsGge.InfiniteVolume.Nls
end
end CP7FT_NS_16

section CP7FT_NS_17
noncomputable section
open scoped ENNReal NNReal
open MeasureTheory NlsGge.InfiniteVolume
namespace NlsGge.InfiniteVolume.Nls
--
theorem _root_.CP7FinalTarget.NS_17
    (p a : ℝ) (hp : 4 ≤ p) (ha : 0 ≤ a) :
    ∃ C : ℝ, 0 < C ∧
      ∀ f : PositiveEnergy.FiniteDerivativeNorm p a 1 Set.univ,
      HasCompactSupport f.val.toFun →
        (∀ d : ℝ, 0 < d → ENNReal.ofReal d = eLpNorm f.val.toFun 2 volume →
          eLpNorm (deriv f.val.toFun) 2 volume ≤ ENNReal.ofReal
            (C * d * (1 + Real.log
              (PositiveEnergy.factorialDerivativeNorm p a 1 Set.univ f / d)) ^ (p / 2))) ∧
        (eLpNorm f.val.toFun 2 volume = 0 →
          f.val.toFun = 0 ∧ deriv f.val.toFun = 0)
    := @_root_.NlsGge.InfiniteVolume.Nls.factorial_log_derivative_interpolation p a hp ha
end NlsGge.InfiniteVolume.Nls
end
end CP7FT_NS_17

section CP7FT_NS_18
noncomputable section
open scoped ContDiff ENNReal NNReal Topology
open MeasureTheory Filter NlsGge.InfiniteVolume
namespace NlsGge.InfiniteVolume.Nls
--
theorem _root_.CP7FinalTarget.NS_18
    (p a : ℝ) (hp : 4 ≤ p) (ha : 0 ≤ a) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ I : Set ℝ, MeasurableSet I → Set.OrdConnected I → (1 : ℝ≥0∞) ≤ volume I →
      ∀ v : SmoothLocal,
        let E := ∫⁻ x in I, PositiveEnergy.energy p a 1 v x
        E < ⊤ → ∀ x ∈ I, ‖v.toFun x‖ ^ 2 ≤ C * E.toReal ^ (1 / ((m : ℝ) + 1))
    := @_root_.NlsGge.InfiniteVolume.Nls.amplitude_le_fixed_positive_grades p a hp ha m
end NlsGge.InfiniteVolume.Nls
end
end CP7FT_NS_18

section CP7FT_NS_19
noncomputable section
open scoped ContDiff ENNReal NNReal Topology
open MeasureTheory Filter NlsGge.InfiniteVolume
namespace NlsGge.InfiniteVolume.Nls
end NlsGge.InfiniteVolume.Nls
namespace NlsGge.InfiniteVolume.Nls
-- The one cutoff and constant are selected before both paths and all radii.
theorem _root_.CP7FinalTarget.NS_19
    (p a : ℝ) (hp : 4 ≤ p) (ha : 0 ≤ a) (m : ℕ) (hm : p - 2 < (m : ℝ) + 1) :
    ∃ (χ : ℝ → ℝ) (C Cχ A : ℝ),
      0 < C ∧ 0 ≤ Cχ ∧ 0 ≤ A ∧ ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      Function.support χ ⊆ Set.Icc (-2) 2 ∧
      (∀ x ∈ Set.Icc (-1) 1, χ x = 1) ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ k x, |iteratedDeriv k χ x| ≤ Cχ * A ^ k * (k.factorial : ℝ) ^ (3 / 2 : ℝ)) ∧
      ∀ u v : SmoothNlsPath, IsSolution u → IsSolution v →
        LocalEnergyIntegrable (fun z => PositiveEnergy.energy p a 1 (evaluate z.1 u) z.2) →
        LocalEnergyIntegrable (fun z => PositiveEnergy.energy p a 1 (evaluate z.1 v) z.2) →
        let E := fun R t : ℝ => ∫⁻ x in Set.Icc (-2 * R ^ 2) (2 * R ^ 2),
          (PositiveEnergy.energy p a 1 (evaluate t u) x +
            PositiveEnergy.energy p a 1 (evaluate t v) x)
        let y := fun R t : ℝ => ∫ x : ℝ,
          ‖((Real.exp (-Real.sqrt (1 + (x / R) ^ 2) / 2) * χ (x / R ^ 2) : ℝ) : ℂ) *
            (u.toFun (t, x) - v.toFun (t, x))‖ ^ 2
        ∀ R : ℝ, 2 ≤ R →
          ContDiff ℝ 1 (y R) ∧ AEMeasurable (E R) volume ∧
          (∀ T : ℝ, 0 < T → (∫⁻ t in Set.Icc (-T) T, E R t) < ⊤) ∧
          ∀ᵐ t : ℝ, E R t < ⊤ ∧
            |deriv (y R) t| ≤
              C / R * y R t * (1 + (E R t).toReal ^ (p / (2 * (p - 2))) +
                (max 0 (Real.log (1 / y R t))) ^ (p / 2)) +
              C * (E R t).toReal ^ (1 / ((m : ℝ) + 1)) * y R t +
              C * R ^ (-2 : ℤ) * Real.exp (-R) * (E R t).toReal
    := @_root_.NlsGge.InfiniteVolume.Nls.localized_difference_differential_inequality p a hp ha m hm
end NlsGge.InfiniteVolume.Nls
end
end CP7FT_NS_19

section CP7FT_PB_01
open MeasureTheory ProbabilityTheory Set
namespace NlsGge.Probability
theorem _root_.CP7FinalTarget.PB_01 {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [StandardBorelSpace X] [StandardBorelSpace Y]
    (P : Measure Ω) [IsProbabilityMeasure P] (Xr : Ω → X) (Yr : Ω → Y)
    (hXr : Measurable Xr) (hYr : Measurable Yr)
    (K : Kernel Y X) [IsMarkovKernel K]
    (hK : P.map (fun ω => (Yr ω, Xr ω)) = (P.map Yr) ⊗ₘ K) :
    Measurable (fun y => probabilityTV (K y) (P.map Xr)) ∧
    probabilityTV (P.map fun ω => (Xr ω, Yr ω)) ((P.map Xr).prod (P.map Yr)) =
      ∫ y, probabilityTV (K y) (P.map Xr) ∂(P.map Yr)
    := @_root_.NlsGge.Probability.conditional_tv_identity Ω X Y _ _ _ _ _ P _ Xr Yr hXr hYr K _ hK
end NlsGge.Probability
end CP7FT_PB_01

section CP7FT_PB_02
open MeasureTheory ProbabilityTheory Set
namespace NlsGge.Probability
theorem _root_.CP7FinalTarget.PB_02 :
    (∀ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (p q : Measure X)
      [IsProbabilityMeasure p] [IsProbabilityMeasure q] (T : Kernel X Y) [IsMarkovKernel T],
      letI : IsProbabilityMeasure (p.bind fun x => T x) :=
        isProbabilityMeasure_bind (Kernel.aemeasurable T) (Filter.Eventually.of_forall fun _ => inferInstance)
      letI : IsProbabilityMeasure (q.bind fun x => T x) :=
        isProbabilityMeasure_bind (Kernel.aemeasurable T) (Filter.Eventually.of_forall fun _ => inferInstance)
      probabilityTV (p.bind fun x => T x) (q.bind fun x => T x) ≤ probabilityTV p q) ∧
    (∀ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (p q : Measure X)
      [IsProbabilityMeasure p] [IsProbabilityMeasure q] (r : Measure Y) [IsProbabilityMeasure r],
      probabilityTV (p.prod r) (q.prod r) = probabilityTV p q) ∧
    (∀ {Ω X Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
      [MeasurableSpace Z] [StandardBorelSpace X] [StandardBorelSpace Y] [StandardBorelSpace Z]
      (P : Measure Ω) [IsProbabilityMeasure P] (Xr : Ω → X) (Yr : Ω → Y) (g : Y → Z)
      (KY : Kernel Y X) [IsMarkovKernel KY] (KZ : Kernel Z X) [IsMarkovKernel KZ] (r : Measure X)
      [IsProbabilityMeasure r],
      Measurable Xr → Measurable Yr → Measurable g →
      P.map (fun ω => (Yr ω, Xr ω)) = P.map Yr ⊗ₘ KY →
      P.map (fun ω => (g (Yr ω), Xr ω)) = P.map (g ∘ Yr) ⊗ₘ KZ →
      ∫ ω, probabilityTV (KZ (g (Yr ω))) r ∂P ≤ ∫ ω, probabilityTV (KY (Yr ω)) r ∂P)
    := _root_.NlsGge.Probability.tv_kernel_contraction
end NlsGge.Probability
end CP7FT_PB_02

section CP7FT_PB_04
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace NlsGge.Probability
/-- thm:PB-04, with completions expressed by a.e.-equal raw representatives. -/
theorem _root_.CP7FinalTarget.PB_04 {Ω : Type*} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω]
    (𝒞 : Set (Measure Ω)) (h𝒞 : ∀ P ∈ 𝒞, IsProbabilityMeasure P)
    (𝓧 𝓨 : ℕ → Type*) [mX : ∀ n, MeasurableSpace (𝓧 n)]
    [mY : ∀ n, MeasurableSpace (𝓨 n)]
    [∀ n, StandardBorelSpace (𝓧 n)] [∀ n, StandardBorelSpace (𝓨 n)]
    (X : ∀ n, Ω → 𝓧 n) (Y : ∀ n, Ω → 𝓨 n)
    (hX : ∀ n, @Measurable Ω (𝓧 n) mΩ (mX n) (X n))
    (hY : ∀ n, @Measurable Ω (𝓨 n) mΩ (mY n) (Y n))
    (hobs :
      Monotone (fun n => MeasurableSpace.comap (fun ω => (X n ω, Y n ω))
        ((mX n).prod (mY n))) ∧
      (⨆ n, MeasurableSpace.comap (fun ω => (X n ω, Y n ω))
        ((mX n).prod (mY n))) = mΩ)
    (𝓔 : ℕ → MeasurableSpace Ω)
    (h𝓔 : ∀ n, 𝓔 n ≤ mΩ) (hdec : Antitone 𝓔)
    (hYE : ∀ n, @Measurable Ω (𝓨 n) (𝓔 n) (mY n) (Y n))
    (hlate : ∀ m, ∀ᶠ n in atTop, @Measurable Ω (𝓨 n) (𝓔 m) (mY n) (Y n))
    (K : ∀ n, Kernel (𝓨 n) (𝓧 n)) [∀ n, IsMarkovKernel (K n)]
    (hkernel : ∀ n P, P ∈ 𝒞 → ∀ (f : 𝓧 n → ℝ),
      @Measurable (𝓧 n) ℝ (mX n) (borel ℝ) f →
      (∃ M : ℝ, ∀ x, |f x| ≤ M) →
      P[(fun ω => f (X n ω)) | 𝓔 n] =ᵐ[P]
        (fun ω => ∫ x, f x ∂K n (Y n ω)))
    (hmodulus : ∀ P ∈ 𝒞, ∀ Q ∈ 𝒞, ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ n (A : Set (𝓨 n)),
        @MeasurableSet (𝓨 n) (mY n) A →
        (((P.map (Y n)) A < ENNReal.ofReal δ →
          (Q.map (Y n)) A < ENNReal.ofReal ε) ∧
         ((Q.map (Y n)) A < ENNReal.ofReal δ →
          (P.map (Y n)) A < ENNReal.ofReal ε)))
    (hcondition : ∀ P ∈ 𝒞, ∀ B : Set Ω, @MeasurableSet Ω mΩ B →
      (∀ n, ∃ A : Set Ω, @MeasurableSet Ω (𝓔 n) A ∧ B =ᵐ[P] A) →
      0 < P B → (P B)⁻¹ • P.restrict B ∈ 𝒞) :
    (∀ P ∈ 𝒞, ∀ Q ∈ 𝒞, P ≪ Q ∧ Q ≪ P) ∧
    (∀ P ∈ 𝒞, ∀ B : Set Ω,
      (∀ n, ∃ A : Set Ω, @MeasurableSet Ω (𝓔 n) A ∧ B =ᵐ[P] A) →
      P B = 0 ∨ P B = 1) ∧
    (∀ P ∈ 𝒞, ∀ Q ∈ 𝒞, P = Q)
    := @_root_.NlsGge.Probability.common_collar_uniqueness Ω mΩ _ 𝒞 h𝒞 𝓧 𝓨 mX mY _ _ X Y hX hY hobs 𝓔 h𝓔 hdec hYE hlate K _ hkernel hmodulus hcondition
end NlsGge.Probability
end CP7FT_PB_04

section CP7FT_PB_06
open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal Topology
namespace NlsGge.Probability
theorem _root_.CP7FinalTarget.PB_06 {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ)
    (hM : Martingale M ℱ P) (hMint : ∀ n, Integrable (M n) P)
    (hUI : UniformIntegrable M 1 P) :
    ∃ Mlim : Ω → ℝ, Integrable Mlim P ∧
      @NullMeasurable Ω ℝ (⨆ n, ℱ n) inferInstance Mlim (P.trim (iSup_le ℱ.le)) ∧
      (∀ᵐ x ∂P, Tendsto (fun n => M n x) atTop (𝓝 (Mlim x))) ∧
      Tendsto (fun n => ∫ x, |M n x - Mlim x| ∂P) atTop (𝓝 0) ∧
      (∀ n, M n =ᵐ[P] P[Mlim | ℱ n]) ∧
      ((∀ n, ∀ᵐ x ∂P, 0 ≤ M n x) → (∀ n, (∫ x, M n x ∂P) = 1) →
        (∀ᵐ x ∂P, 0 ≤ Mlim x) ∧ (∫ x, Mlim x ∂P) = 1)
    := @_root_.NlsGge.Probability.ui_forward_martingale_limit Ω mΩ P _ ℱ M hM hMint hUI
end NlsGge.Probability
end CP7FT_PB_06

section CP7FT_PB_07
open MeasureTheory Filter Topology Set
namespace NlsGge.Probability
theorem _root_.CP7FinalTarget.PB_07 {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ℰ : ℕ → MeasurableSpace Ω) (hℰ : ∀ n, ℰ n ≤ mΩ) (hdec : ∀ n, ℰ (n + 1) ≤ ℰ n)
    (Z : Ω → ℝ) (hZ : Integrable Z P) :
    (∀ᵐ x ∂(Pc mΩ P), Tendsto
      (fun n => condExp (completedSigmaIn mΩ P (ℰ n)) (Pc mΩ P) Z x) atTop
      (𝓝 (condExp (⨅ n, completedSigmaIn mΩ P (ℰ n)) (Pc mΩ P) Z x))) ∧
    Tendsto (fun n => ∫ x : Ωc mΩ P,
      |condExp (completedSigmaIn mΩ P (ℰ n)) (Pc mΩ P) Z x -
        condExp (⨅ n, completedSigmaIn mΩ P (ℰ n)) (Pc mΩ P) Z x| ∂(Pc mΩ P))
      atTop (𝓝 0) ∧
    ((∀ A : Set (Ωc mΩ P),
        @MeasurableSet (Ωc mΩ P) (⨅ n, completedSigmaIn mΩ P (ℰ n)) A →
          Pc mΩ P A = 0 ∨ Pc mΩ P A = 1) →
      ∀ᵐ x ∂(Pc mΩ P), condExp (⨅ n, completedSigmaIn mΩ P (ℰ n)) (Pc mΩ P) Z x = ∫ y, Z y ∂P)
    := @_root_.NlsGge.Probability.reverse_conditional_expectation_limit Ω mΩ P _ ℰ hℰ hdec Z hZ
end NlsGge.Probability
end CP7FT_PB_07

section CP7FT_PB_09
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
attribute [local instance] Classical.propDecidable
namespace NlsGge.Probability
theorem _root_.CP7FinalTarget.PB_09 {Ω X Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Ω → X) (V : Ω → Y) (hU : Measurable U) (hV : Measurable V) :
    ∃ K : Kernel Y X, IsMarkovKernel K ∧
      (∀ (A : Set X) (B : Set Y), MeasurableSet A → MeasurableSet B →
        P (U ⁻¹' A ∩ V ⁻¹' B) = ∫⁻ y in B, K y A ∂P.map V) ∧
      (∀ L : Kernel Y X, IsMarkovKernel L →
        (∀ (A : Set X) (B : Set Y), MeasurableSet A → MeasurableSet B →
          P (U ⁻¹' A ∩ V ⁻¹' B) = ∫⁻ y in B, L y A ∂P.map V) →
        ∃ N : Set Y, MeasurableSet N ∧ P.map V N = 0 ∧
          ∀ y ∉ N, K y = L y) ∧
      (∀ (N : Set Y) (hN : MeasurableSet N), P.map V N = 0 →
        ∀ R : Kernel Y X, IsMarkovKernel R →
          IsMarkovKernel (Kernel.piecewise hN R K) ∧
          ∀ (A : Set X) (B : Set Y), MeasurableSet A → MeasurableSet B →
            P (U ⁻¹' A ∩ V ⁻¹' B) =
              ∫⁻ y in B, Kernel.piecewise hN R K y A ∂P.map V) ∧
      (∀ (N : Set Y) (hN : MeasurableSet N), P.map V N = 0 →
        ∀ ρ : Measure X, IsProbabilityMeasure ρ →
          IsMarkovKernel (Kernel.piecewise hN (Kernel.const Y ρ) K) ∧
          ∀ (A : Set X) (B : Set Y), MeasurableSet A → MeasurableSet B →
            P (U ⁻¹' A ∩ V ⁻¹' B) =
              ∫⁻ y in B, Kernel.piecewise hN (Kernel.const Y ρ) K y A ∂P.map V)
    := @_root_.NlsGge.Probability.standard_borel_conditional_probability Ω X Y _ _ _ _ _ P _ U V hU hV
end NlsGge.Probability
end CP7FT_PB_09

section CP7FT_PB_12
open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction
namespace NlsGge.InfiniteVolume.Probability
/-- Polish tight subsequences (spec `thm:PB-12`).
Index convention: Lean sequences are indexed from 0, the spec from 1 (same content).
Tightness is the spec's own form: for every `ε > 0` a compact `K` with
`lam n K ≥ 1 - ε` for every `n`. Conclusion: a strictly increasing `φ`, a Borel
probability `μ` with `∫ f d(lam (φ k)) → ∫ f dμ` for every bounded continuous real `f`,
and each individual Borel probability on `X` is tight in the same sense. -/
theorem _root_.CP7FinalTarget.PB_12
    {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (lam : ℕ → Measure X) [∀ n, IsProbabilityMeasure (lam n)]
    (htight : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set X, IsCompact K ∧ ∀ n, 1 - ε ≤ lam n K) :
    (∃ (φ : ℕ → ℕ) (μ : Measure X), StrictMono φ ∧ IsProbabilityMeasure μ ∧
        ∀ f : X →ᵇ ℝ, Tendsto (fun k => ∫ x, f x ∂(lam (φ k))) atTop (𝓝 (∫ x, f x ∂μ))) ∧
    (∀ μ : Measure X, IsProbabilityMeasure μ → ∀ ε : ℝ≥0∞, 0 < ε →
        ∃ K : Set X, IsCompact K ∧ 1 - ε ≤ μ K)
    := @_root_.NlsGge.InfiniteVolume.Probability.exists_tight_subsequence X _ _ _ _ lam _ htight
end NlsGge.InfiniteVolume.Probability
end CP7FT_PB_12

section CP7FT_PB_13
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace NlsGge.InfiniteVolume.Probability
/-- thm:PB-13. The ambient sigma-algebra is installed AFTER the sub-sigma binder. -/
theorem _root_.CP7FinalTarget.PB_13 {Ω : Type*}
    (𝒢 : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (h𝒢 : 𝒢 ≤ mΩ)
    (H : ℝ × Ω → ℝ≥0∞)
    (hH : @Measurable (ℝ × Ω) ℝ≥0∞ ((borel ℝ).prod mΩ) inferInstance H)
    (hlocal : ∀ m : ℕ, 1 ≤ m →
      (∫⁻ z in (Icc (-(m : ℝ)) (m : ℝ)) ×ˢ (univ : Set Ω), H z ∂volume.prod P) < ⊤) :
    ∃ g : ℝ × Ω → ℝ,
      @Measurable (ℝ × Ω) ℝ ((borel ℝ).prod 𝒢) (borel ℝ) g ∧
      (∀ z, 0 ≤ g z) ∧
      (∀ᵐ ω ∂P, ∀ m : ℕ,
        IntegrableOn (fun t => g (t, ω)) (Icc (-(m : ℝ)) (m : ℝ)) volume ∧
        (∫⁻ t in Icc (-(m : ℝ)) (m : ℝ), H (t, ω)) < ⊤) ∧
      (∀ J : Set ℝ, @MeasurableSet ℝ (borel ℝ) J → Bornology.IsBounded J →
        (∀ᵐ ω ∂P, (∫⁻ t in J, H (t, ω)) < ⊤) ∧
        Integrable (fun ω => (∫⁻ t in J, H (t, ω)).toReal) P ∧
        Integrable (fun ω => ∫ t in J, g (t, ω)) P ∧
        (fun ω => ∫ t in J, g (t, ω)) =ᵐ[P]
          P[(fun ω => (∫⁻ t in J, H (t, ω)).toReal) | 𝒢] ∧
        (∫ ω, (∫ t in J, g (t, ω)) ∂P) =
          (∫⁻ ω, (∫⁻ t in J, H (t, ω)) ∂P).toReal ∧
        (∫⁻ ω, (∫⁻ t in J, ENNReal.ofReal (g (t, ω))) ∂P) =
          ∫⁻ ω, (∫⁻ t in J, H (t, ω)) ∂P) ∧
      (∀ᵐ ω ∂P,
        (∀ m : ℕ, IntegrableOn (fun t => g (t, ω))
          (Icc (-(m : ℝ)) (m : ℝ)) volume) ∧
        ∀ a b : ℚ, a ≤ b →
          (∫ t in Icc (a : ℝ) (b : ℝ), g (t, ω)) =
            P[(fun η => (∫⁻ t in Icc (a : ℝ) (b : ℝ), H (t, η)).toReal) | 𝒢] ω)
    := @_root_.NlsGge.InfiniteVolume.Probability.exists_product_condExp_time_density Ω 𝒢 mΩ P _ h𝒢 H hH hlocal
end NlsGge.InfiniteVolume.Probability
end CP7FT_PB_13

section CP7FT_PB_15
open MeasureTheory
open scoped CompactlySupported ENNReal
namespace NlsGge.InfiniteVolume.Probability
/-- Positive-functional representation on the line, with the open-set formula. -/
theorem _root_.CP7FinalTarget.PB_15
    (L : C_c(ℝ, ℝ) →ₚ[ℝ] ℝ) :
    ∃ ν : Measure ℝ,
      ν.Regular ∧
      (∀ f : C_c(ℝ, ℝ), ∫ x, f x ∂ν = L f) ∧
      (∀ O : Set ℝ, IsOpen O →
        ν O =
          ⨆ f : {f : C_c(ℝ, ℝ) //
            (∀ x : ℝ, 0 ≤ f x ∧ f x ≤ 1) ∧ tsupport f ⊆ O},
            ENNReal.ofReal (L f.1)) ∧
      (∀ μ : Measure ℝ, μ.Regular →
        (∀ f : C_c(ℝ, ℝ), ∫ x, f x ∂μ = L f) → μ = ν)
    := @_root_.NlsGge.InfiniteVolume.Probability.positiveFunctional_radonRepresentation L
end NlsGge.InfiniteVolume.Probability
end CP7FT_PB_15

section CP7FT_PB_16
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NlsGge.Probability
theorem _root_.CP7FinalTarget.PB_16 {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    [StandardBorelSpace Y] [StandardBorelSpace X]
    (K : Kernel Y X) [IsMarkovKernel K]
    (ν : Measure Y) [IsProbabilityMeasure ν] (p : Measure X) [IsProbabilityMeasure p]
    (hac : ∀ᵐ y ∂ν, K y ≪ p) :
    ∃ k : Y → X → ℝ≥0∞, (∀ y x, k y x < ∞) ∧
      Measurable (fun q : Y × X => k q.1 q.2) ∧
      (∀ᵐ y ∂ν, (∀ A : Set X, MeasurableSet A → K y A = ∫⁻ x in A, k y x ∂p) ∧
        ∫⁻ x, k y x ∂p = 1) ∧
      (ν.bind (fun y => K y) = p → ∀ᵐ x ∂p, ∫⁻ y, k y x ∂ν = 1)
    := @_root_.NlsGge.Probability.measurable_conditional_density Y X _ _ _ _ K _ ν _ p _ hac
end NlsGge.Probability
end CP7FT_PB_16

section CP7FT_PB_17
open MeasureTheory Filter Set
open scoped Topology
namespace NlsGge.Probability
theorem _root_.CP7FinalTarget.PB_17 {Ω : Type*} [MeasurableSpace Ω]
    (Γ : Measure Ω) [IsProbabilityMeasure Γ]
    (π : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (π n)]
    (ω : ℝ → ℝ) (hωmono : MonotoneOn ω (Icc 0 1))
    (hωrange : MapsTo ω (Icc 0 1) (Icc 0 1))
    (hωzero : Tendsto ω (𝓝[Icc 0 1] 0) (𝓝 0))
    (hdom : ∀ n A, MeasurableSet A → (π n A).toReal ≤ ω (Γ A).toReal)
    (𝕜 : Type) [RCLike 𝕜] (g : ℕ → Ω → 𝕜) (M : ℝ)
    (hgmeas : ∀ n, Measurable (g n)) (hbound : ∀ n x, ‖g n x‖ ≤ M)
    (hlim : ∀ᵐ x ∂Γ, Tendsto (fun n => g n x) atTop (𝓝 0)) :
    (∀ n, Integrable (g n) (π n)) ∧
    Tendsto (fun n => ∫ x, ‖g n x‖ ∂π n) atTop (𝓝 0)
    := @_root_.NlsGge.Probability.bounded_varying_tests Ω _ Γ _ π _ ω hωmono hωrange hωzero hdom 𝕜 _ g M hgmeas hbound hlim
end NlsGge.Probability
end CP7FT_PB_17

section CP7FT_PB_18
open MeasureTheory ProbabilityTheory NlsGge.Probability
open scoped ENNReal
namespace NlsGge.Probability
theorem _root_.CP7FinalTarget.PB_18 {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (Γ : Measure E) [IsGaussian Γ] [Measure.InnerRegular Γ]
    (hcenter : ∀ L : E →L[ℝ] ℝ, (∫ x, L x ∂Γ) = 0)
    (h : CameronMartinSpace Γ) :
    Measurable (cameronMartinScore Γ h) ∧
    Measure.map (cameronMartinScore Γ h) Γ =
      gaussianReal 0 (cameronMartinNormSq Γ h).toNNReal ∧
    Integrable (cameronMartinScore Γ h) Γ ∧
    (∫ x, cameronMartinScore Γ h x ∂Γ) = 0 ∧
    Var[cameronMartinScore Γ h; Γ] = cameronMartinNormSq Γ h ∧
    (let Γh := Measure.map (fun x => x + cameronMartinInclusion Γ h) Γ
     Γh ≪ Γ ∧ Γ ≪ Γh ∧
       (Γh.rnDeriv Γ =ᵐ[Γ] fun x =>
         ENNReal.ofReal (Real.exp (cameronMartinScore Γ h x - cameronMartinNormSq Γ h / 2))) ∧
       ∀ A, MeasurableSet A →
         (Γh A).toReal ≤ Real.exp (cameronMartinNormSq Γ h / 2) * Real.sqrt (Γ A).toReal ∧
         (Γ A).toReal ≤ Real.exp (cameronMartinNormSq Γ h / 2) * Real.sqrt (Γh A).toReal)
    := @_root_.NlsGge.Probability.cameron_martin_translation E _ _ _ _ _ _ Γ _ _ hcenter h
end NlsGge.Probability
end CP7FT_PB_18

section CP7FT_PB_20
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace NlsGge.Probability
theorem _root_.CP7FinalTarget.PB_20
    {Ω E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E] [StandardBorelSpace Ω]
    [StandardBorelSpace E] {E' : ℕ → Type*} [∀ n, MeasurableSpace (E' n)]
    [∀ n, StandardBorelSpace (E' n)]
    -- the fixed countable generating algebra of E (source 09_probability_C06.tex:4-17), chosen before P, X, Y, K0
    (𝒜 : Set (Set E)) (h𝒜count : 𝒜.Countable) (h𝒜alg : IsSetAlgebra 𝒜)
    (h𝒜gen : MeasurableSpace.generateFrom 𝒜 = ‹MeasurableSpace E›)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → E) (Y : (n : ℕ) → Ω → E' n)
    (hX : Measurable X) (hY : ∀ n, Measurable (Y n))
    -- the P-completed σ-fields G_n = σ(Y_n)^P decrease
    (hdec : ∀ n, completedSigmaIn mΩ P (MeasurableSpace.comap (Y (n + 1)) inferInstance) ≤
      completedSigmaIn mΩ P (MeasurableSpace.comap (Y n) inferInstance))
    -- the P-completed tail ⋂ G_n is P-trivial (in the completed ambient space)
    (htrivial : ∀ A : Set (Ωc mΩ P),
      @MeasurableSet (Ωc mΩ P) (⨅ n, completedSigmaIn mΩ P (MeasurableSpace.comap (Y n) inferInstance)) A →
        Pc mΩ P A = 0 ∨ Pc mΩ P A = 1)
    -- an arbitrary regular conditional law K₀ of X given Y₀ with K₀(ω,·) ≪ p for P-a.e. ω
    (K0 : Kernel (E' 0) E) [IsMarkovKernel K0]
    (hK0 : P.map (fun ω => (Y 0 ω, X ω)) = P.map (Y 0) ⊗ₘ K0)
    (hac : ∀ᵐ ω ∂P, K0 (Y 0 ω) ≪ P.map X) :
    ∃ K : (n : ℕ) → Kernel (E' n) E,
      (∀ n, IsMarkovKernel (K n)) ∧
      (∀ n, P.map (fun ω => (Y n ω, X ω)) = P.map (Y n) ⊗ₘ K n) ∧
      -- total variation to p tends to zero a.s. and in L¹(P)
      (∃ _ : ∀ n, IsMarkovKernel (K n),
        (∀ᵐ ω ∂P, Tendsto (fun n => probabilityTV (K n (Y n ω)) (P.map X)) atTop (𝓝 0)) ∧
        Tendsto (fun n => ∫ ω, probabilityTV (K n (Y n ω)) (P.map X) ∂P) atTop (𝓝 0)) ∧
      -- tower identities on one full-measure event, for the FIXED algebra 𝒜 (bound before P, X, Y, K0)
      (∀ᵐ ω ∂(Pc mΩ P), ∀ m n : ℕ, m ≤ n → ∀ A ∈ 𝒜,
          (K n (Y n ω) A).toReal = condExp (completedSigmaIn mΩ P (MeasurableSpace.comap (Y n) inferInstance))
            (Pc mΩ P) (fun ω' => (K m (Y m ω') A).toReal) ω)
    := @_root_.NlsGge.Probability.conditionalTotalVariation_of_trivialTail Ω E mΩ _ _ _ E' _ _ 𝒜 h𝒜count h𝒜alg h𝒜gen P _ X Y hX hY hdec htrivial K0 _ hK0 hac
end NlsGge.Probability
end CP7FT_PB_20

section CP7FT_PB_21
open MeasureTheory ProbabilityTheory Set
namespace NlsGge.Probability
theorem _root_.CP7FinalTarget.PB_21 {Y E : Type*} [MeasurableSpace Y] [MeasurableSpace E]
    [StandardBorelSpace Y] [StandardBorelSpace E]
    (ν : Measure Y) [IsProbabilityMeasure ν]
    (K L : Kernel Y E) [IsMarkovKernel K] [IsMarkovKernel L] :
    Measurable (fun y => probabilityTV (K y) (L y)) ∧
    probabilityTV (ν.compProd K) (ν.compProd L) = ∫ y, probabilityTV (K y) (L y) ∂ν
    := @_root_.NlsGge.Probability.totalVariation_jointKernels Y E _ _ _ _ ν _ K L _ _
end NlsGge.Probability
end CP7FT_PB_21

section CP7FT_PB_23
open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction
namespace NlsGge.InfiniteVolume.Probability
/-- Tightness and a unique weak subsequential limit (spec `thm:PB-23`).
Hypothesis `hunique`: whenever a strictly increasing subsequence `φ` converges weakly
(bounded continuous tests) to a Borel probability `ν`, `ν` equals the given limit `μ`.
Conclusion: `λ_n → μ` weakly, tested against every bounded continuous real `f`. -/
theorem _root_.CP7FinalTarget.PB_23
    {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (lam : ℕ → Measure X) [∀ n, IsProbabilityMeasure (lam n)]
    (htight : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set X, IsCompact K ∧ ∀ n, 1 - ε ≤ lam n K)
    (μ : Measure X) [IsProbabilityMeasure μ]
    (hunique : ∀ (φ : ℕ → ℕ) (ν : Measure X), StrictMono φ → IsProbabilityMeasure ν →
        (∀ f : X →ᵇ ℝ, Tendsto (fun k => ∫ x, f x ∂(lam (φ k))) atTop (𝓝 (∫ x, f x ∂ν))) →
        ν = μ) :
    ∀ f : X →ᵇ ℝ, Tendsto (fun n => ∫ x, f x ∂(lam n)) atTop (𝓝 (∫ x, f x ∂μ))
    := @_root_.NlsGge.Probability.weak_convergence_of_unique_subsequential_limit X _ _ _ _ lam _ htight μ _ hunique
end NlsGge.InfiniteVolume.Probability
end CP7FT_PB_23

section CP7FT_PR_01
noncomputable section
namespace NlsGge.Pressure
open MeasureTheory Filter Topology Set NlsGge.Signed NlsGge.Hierarchy.Positive NlsGge.InfiniteVolume NlsGge.Signed.Periodic
open scoped ENNReal
/-- `thm:PR-01`. -/
theorem _root_.CP7FinalTarget.PR_01 (t : FiniteTiltParameters) :
    -- 𝔭^S(θ) = lim_{L→∞} 𝔭_L^S(θ) exists and is finite for every θ ∈ ℝ^d (positive real periods)
    (∀ θ : Fin t.d → ℝ, ∃ pθ : ℝ,
      Tendsto (fun L : {L : ℝ // 0 < L} => finitePeriodPressure' t θ L.val L.property) atTop (𝓝 pθ)) ∧
    -- the physical symbol S (P = 0) and the mass formula
    ∃ (hpos₀ : ∀ (L : ℝ) (hL : 0 < L), 0 < bracketPartition t 0 L hL)
      (hfin₀ : ∀ (L : ℝ) (hL : 0 < L), bracketPartition t 0 L hL < ⊤) (pS : ℝ),
      Tendsto (fun L : {L : ℝ // 0 < L} => NlsGge.Pressure.Internal.bracketPressure t 0 L.val L.property (hpos₀ _ _) (hfin₀ _ _)) atTop
        (𝓝 pS) ∧
      (∀ s : ℝ, 0 ≤ s → Integrable (fun u : SmoothLocal => ‖u.toFun 0‖ ^ 2) (massShiftLineLaw t s : Measure SmoothLocal)) ∧
      (∀ T : ℝ, 0 ≤ T → IntervalIntegrable
        (fun s => physicalMassDensity t s - gaussianMassDensityLine t s) volume 0 T) ∧
      Tendsto (fun T : ℝ => ∫ s in (0 : ℝ)..T, (physicalMassDensity t s - gaussianMassDensityLine t s)) atTop (𝓝 pS) ∧
      (∀ ε : ℝ → ℝ, (∀ s, 0 ≤ s → 0 ≤ ε s) → Tendsto ε atTop (𝓝 0) →
        (∀ (s : ℝ) (hs : 0 ≤ s) (L : ℝ) (hL : 0 < L), 1 ≤ L →
          -ε s ≤ massShiftGaussianPressure t.p t.b t.p_gt_two t.b_pos t.referenceCoefficients t.reference_convex
              L hL s hs ∧
          massShiftGaussianPressure t.p t.b t.p_gt_two t.b_pos t.referenceCoefficients t.reference_convex L hL s hs ≤ 0) →
        ∀ T : ℝ, 0 ≤ T →
          |pS - ∫ s in (0 : ℝ)..T, (physicalMassDensity t s - gaussianMassDensityLine t s)| ≤ ε T) ∧
      -- 𝔞_L(t) converge uniformly for t ∈ [0, ∞) to their thermodynamic limits
      (∃ a : ℝ → ℝ, ∀ δ : ℝ, 0 < δ → ∃ L₀ : ℝ, ∀ (L : ℝ) (hL : 0 < L), L₀ ≤ L → ∀ (s : ℝ) (hs : 0 ≤ s),
        |massShiftGaussianPressure t.p t.b t.p_gt_two t.b_pos t.referenceCoefficients t.reference_convex L hL s hs -
          a s| < δ) ∧
      -- every finite real perturbation W̃ = S + P: finite limit, and the polynomial formula
      ∀ P : ℕ →₀ ℝ,
        ∃ (hpos : ∀ (L : ℝ) (hL : 0 < L), 0 < bracketPartition t P L hL)
          (hfin : ∀ (L : ℝ) (hL : 0 < L), bracketPartition t P L hL < ⊤) (pP : ℝ),
          Tendsto (fun L : {L : ℝ // 0 < L} => NlsGge.Pressure.Internal.bracketPressure t P L.val L.property (hpos _ _) (hfin _ _)) atTop
            (𝓝 pP) ∧
          (∀ (s : ℝ), 0 ≤ s → s ≤ 1 → ∀ j ∈ P.support,
            Integrable (fun u : SmoothLocal => density j u.toFun 0) (perturbedLineLaw t (s • P) : Measure SmoothLocal)) ∧
          IntervalIntegrable (fun s : ℝ => P.sum (fun j c =>
            c * ∫ u : SmoothLocal, density j u.toFun 0 ∂(perturbedLineLaw t (s • P) : Measure SmoothLocal)))
            volume 0 1 ∧
          pP = pS - ∫ s in (0 : ℝ)..1, P.sum (fun j c =>
            c * ∫ u : SmoothLocal, density j u.toFun 0 ∂(perturbedLineLaw t (s • P) : Measure SmoothLocal))
    := @_root_.NlsGge.Pressure.fixed_reference_pressure_exists t
end NlsGge.Pressure
end
end CP7FT_PR_01

section CP7FT_PR_02
noncomputable section
namespace NlsGge.Pressure
open MeasureTheory Filter Topology Set NlsGge.Signed NlsGge.Hierarchy.Positive NlsGge.InfiniteVolume NlsGge.Signed.Periodic
open scoped ENNReal
/-- Formal statement. -/
theorem _root_.CP7FinalTarget.PR_02 (t : FiniteTiltParameters) :
    ∃ (pS : (Fin t.d → ℝ) → ℝ)
      (hI : ∀ (θ : Fin t.d → ℝ) (ℓ : Fin t.d),
        Integrable (fun u : SmoothLocal => density (t.indices ℓ) u.toFun 0) (finiteTiltLineLaw t θ : Measure SmoothLocal)),
    -- 𝔭^S(θ) = lim_{L→∞} 𝔭_L^S(θ) along positive real periods (PR-01's limit; unique)
    (∀ θ : Fin t.d → ℝ, Tendsto (fun L : {L : ℝ // 0 < L} => finitePeriodPressure' t θ L.val L.property) atTop
      (𝓝 (pS θ))) ∧
    -- C¹ on ℝ^d with ∂_ℓ 𝔭^S = −𝔪_{j_ℓ}
    ContDiff ℝ 1 pS ∧
    (∀ (θ : Fin t.d → ℝ) (ℓ : Fin t.d),
      HasDerivAt (fun s : ℝ => pS (θ + s • Pi.single ℓ 1))
        (-(chargeDensityMean (finiteTiltLineLaw t θ : Measure SmoothLocal) (t.indices ℓ) (hI θ ℓ))) 0) ∧
    -- uniform convergence of the finite-period pressures and gradients on compacts (each 𝔭_L^S is differentiable)
    (∀ (L : ℝ) (hL : 0 < L), Differentiable ℝ (fun θ => finitePeriodPressure' t θ L hL)) ∧
    (∀ K : Set (Fin t.d → ℝ), IsCompact K → ∀ ε : ℝ, 0 < ε → ∃ L₀ : ℝ, ∀ (L : ℝ) (hL : 0 < L), L₀ ≤ L → ∀ θ ∈ K,
      |finitePeriodPressure' t θ L hL - pS θ| +
        ‖fderiv ℝ (fun θ' => finitePeriodPressure' t θ' L hL) θ - fderiv ℝ pS θ‖ < ε) ∧
    -- local TV continuity of the line laws on every bounded open interval, and the varying-period version
    (∀ a b : ℝ, a < b →
      (∀ θ : Fin t.d → ℝ, Tendsto (fun θ' => NlsGge.Probability.probabilityTV
          (patchMarginal (finiteTiltLineLaw t θ') ⟨Set.Ioo a b, isOpen_Ioo⟩ : Measure (SmoothField ⟨Set.Ioo a b, isOpen_Ioo⟩))
          (patchMarginal (finiteTiltLineLaw t θ) ⟨Set.Ioo a b, isOpen_Ioo⟩ : Measure (SmoothField ⟨Set.Ioo a b, isOpen_Ioo⟩)))
        (𝓝 θ) (𝓝 0)) ∧
      ∀ (θs : ℕ → Fin t.d → ℝ) (θ : Fin t.d → ℝ), Tendsto θs atTop (𝓝 θ) →
        ∀ (L : ℕ → ℝ) (hL : ∀ n, 0 < L n), Tendsto L atTop atTop →
          Tendsto (fun n => NlsGge.Probability.probabilityTV
            (patchMarginal (periodicTiltLineView t (θs n) (L n) (hL n)) ⟨Set.Ioo a b, isOpen_Ioo⟩ :
              Measure (SmoothField ⟨Set.Ioo a b, isOpen_Ioo⟩))
            (patchMarginal (finiteTiltLineLaw t θ) ⟨Set.Ioo a b, isOpen_Ioo⟩ :
              Measure (SmoothField ⟨Set.Ioo a b, isOpen_Ioo⟩))) atTop (𝓝 0))
    := @_root_.NlsGge.Pressure.finite_parameter_response t
end NlsGge.Pressure
end
end CP7FT_PR_02

section CP7FT_PR_03
noncomputable section
namespace NlsGge.Pressure
open MeasureTheory Filter Topology Set NlsGge.Signed NlsGge.Hierarchy.Positive NlsGge.InfiniteVolume NlsGge.Signed.Periodic
open scoped ENNReal
/-- Formal statement. -/
theorem _root_.CP7FinalTarget.PR_03 (t : FiniteTiltParameters) :
    ∃ (pS : (Fin t.d → ℝ) → ℝ)
      (hI : ∀ (θ : Fin t.d → ℝ) (ℓ : Fin t.d),
        Integrable (fun u : SmoothLocal => density (t.indices ℓ) u.toFun 0) (finiteTiltLineLaw t θ : Measure SmoothLocal)),
    (∀ θ : Fin t.d → ℝ, Tendsto (fun L : {L : ℝ // 0 < L} => finitePeriodPressure' t θ L.val L.property) atTop
      (𝓝 (pS θ))) ∧
    -- local uniform strict convexity on compact convex sets
    (∀ K : Set (Fin t.d → ℝ), IsCompact K → Convex ℝ K → ∃ cK : ℝ, 0 < cK ∧
      ∀ α ∈ K, ∀ β ∈ K, ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
        pS ((1 - s) • α + s • β) ≤
          (1 - s) * pS α + s * pS β - cK / 2 * s * (1 - s) * ∑ ℓ : Fin t.d, (α ℓ - β ℓ) ^ 2) ∧
    StrictConvexOn ℝ Set.univ pS ∧
    -- every coordinate derivative is −∫ ρ_{2j_ℓ}(u;0) dμ^∞_{W_θ} < 0
    (∀ (θ : Fin t.d → ℝ) (ℓ : Fin t.d),
      HasDerivAt (fun s : ℝ => pS (θ + s • Pi.single ℓ 1))
        (-(chargeDensityMean (finiteTiltLineLaw t θ : Measure SmoothLocal) (t.indices ℓ) (hI θ ℓ))) 0 ∧
      0 < chargeDensityMean (finiteTiltLineLaw t θ : Measure SmoothLocal) (t.indices ℓ) (hI θ ℓ))
    := @_root_.NlsGge.Pressure.strict_convexity_negative_gradient t
end NlsGge.Pressure
end
end CP7FT_PR_03

section CP7FT_PR_04_2
noncomputable section
namespace NlsGge.Pressure
open MeasureTheory NlsGge.Signed NlsGge.Signed.Periodic NlsGge.InfiniteVolume NlsGge.Pressure.MassAnchorConditional
open scoped ENNReal
/--
PR-01 (:312-318): `d/ds (L⁻¹ E_{μ_{S+s,L}} Q_{0,L}) = −L⁻¹ Var_{μ_{S+s,L}}(Q_{0,L}) ≤ 0`, with `Q_{0,L} ∈ L²` first. -/
theorem _root_.CP7FinalTarget.PR_04_2 (t : FiniteTiltParameters) (L : ℝ) (hL : 0 < L) :
    ∀ (s : ℝ) (hs : 0 ≤ s),
      MemLp (fun u : SmoothPeriodic L => NlsGge.Hierarchy.Positive.periodCharge 0 L u.val.toFun) 2
        (massShiftFiniteLaw t L hL s hs) ∧
      HasDerivWithinAt
        (fun r : ℝ => L⁻¹ * ∫ u, NlsGge.Hierarchy.Positive.periodCharge 0 L u.val.toFun
          ∂(massShiftFiniteLaw t L hL (max r 0) (le_max_right r 0)))
        (-(L⁻¹ * ProbabilityTheory.variance
          (fun u : SmoothPeriodic L => NlsGge.Hierarchy.Positive.periodCharge 0 L u.val.toFun)
          (massShiftFiniteLaw t L hL s hs)))
        (Set.Ici 0) s
    := @_root_.NlsGge.Pressure.mass_ray_charge_mean_derivative t L hL
end NlsGge.Pressure
end
end CP7FT_PR_04_2

section CP7FT_PR_04_3
noncomputable section
namespace NlsGge.Pressure
open MeasureTheory NlsGge.Signed NlsGge.Signed.Periodic NlsGge.InfiniteVolume NlsGge.Pressure.MassAnchorConditional
open scoped ENNReal
/--
`𝔞_L'(s) = c_L(s) − L⁻¹ ∫ Q_{0,L} dμ_{S+s,L}` on the mass ray `s ≥ 0` (one-sided at `s = 0`), with
the charge integrability asserted first. `𝔞_L` is read on `[0,∞)` through `max r 0`. -/
theorem _root_.CP7FinalTarget.PR_04_3 (t : FiniteTiltParameters) (L : ℝ) (hL : 0 < L) :
    ∀ (s : ℝ) (hs : 0 ≤ s),
      Integrable (fun u : SmoothPeriodic L => NlsGge.Hierarchy.Positive.periodCharge 0 L u.val.toFun)
        (massShiftFiniteLaw t L hL s hs) ∧
      HasDerivWithinAt
        (fun r : ℝ => massShiftGaussianPressure t.p t.b t.p_gt_two t.b_pos t.referenceCoefficients
          t.reference_convex L hL (max r 0) (le_max_right r 0))
        (gaussianMassDensityFinite t L s -
          L⁻¹ * ∫ u, NlsGge.Hierarchy.Positive.periodCharge 0 L u.val.toFun ∂(massShiftFiniteLaw t L hL s hs))
        (Set.Ici 0) s
    := @_root_.NlsGge.Pressure.mass_ray_pressure_derivative t L hL
end NlsGge.Pressure
end
end CP7FT_PR_04_3

section CP7FT_PR_05
noncomputable section
namespace NlsGge.Pressure.CP7PR05Draft
open MeasureTheory Filter Topology
open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7FP08Probe
/-- `thm:PR-05` (vanishing large-mass anchor). -/
theorem _root_.CP7FinalTarget.PR_05 (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ) (hσ : IsConvexReference p b σ) :
    ∃ ε : ℝ → ℝ, (∀ t, 0 ≤ t → 0 ≤ ε t) ∧ AntitoneOn ε (Set.Ici 0) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ (t : ℝ) (ht : 0 ≤ t),
        (∀ (L : ℝ), 1 ≤ L → ∀ N : ℕ,
          (∀ z : FourierCoordinates N, Summable fun j : ℕ =>
            σ j * NlsGge.Signed.Periodic.CP7FP09Probe.scalarRemainder j L (fourierSynthesis L N z)) ∧
          Integrable (cutoffPotential σ L N) (cutoffGaussian σ t L N) ∧
          L⁻¹ * |∫ z, cutoffPotential σ L N z ∂(cutoffGaussian σ t L N)| ≤ ε t) ∧
        (∀ (L : ℝ) (hL : 1 ≤ L),
          -ε t ≤ NlsGge.Pressure.massShiftGaussianPressure p b hp hb σ hσ L (lt_of_lt_of_le one_pos hL) t ht ∧
          NlsGge.Pressure.massShiftGaussianPressure p b hp hb σ hσ L (lt_of_lt_of_le one_pos hL) t ht ≤ 0)
    := @_root_.NlsGge.Pressure.CP7PR05Draft.large_mass_anchor p b hp hb σ hσ
end NlsGge.Pressure.CP7PR05Draft
end
end CP7FT_PR_05

section CP7FT_PR_07
noncomputable section
namespace NlsGge.Pressure
open MeasureTheory Filter Topology Set NlsGge.Signed NlsGge.Hierarchy.Positive NlsGge.InfiniteVolume NlsGge.Signed.Periodic
open scoped ENNReal
/-- Formal statement. -/
theorem _root_.CP7FinalTarget.PR_07 (t : FiniteTiltParameters) (K : Set (Fin t.d → ℝ)) (hK : IsCompact K) :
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
                (NlsGge.Specification.SonnetBR3.isProbabilityMeasure_physicalGaussianLaw _ _ _ _ _ _ _ _)) md)
    := @_root_.NlsGge.Pressure.compact_parameter_static_bounds t K hK
end NlsGge.Pressure
end
end CP7FT_PR_07

section CP7FT_SP_03
open MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff Topology
noncomputable section
namespace NlsGge.Specification
open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Signed.Periodic
end NlsGge.Specification
namespace NlsGge.Thermodynamic.HSACarrierProbe
open NlsGge.Probability NlsGge.InfiniteVolume NlsGge.Signed
open NlsGge.Signed.Periodic
open scoped ENNReal
end NlsGge.Thermodynamic.HSACarrierProbe
namespace NlsGge.Specification
open NlsGge.InfiniteVolume NlsGge.Probability NlsGge.Signed NlsGge.Signed.Periodic
theorem _root_.CP7FinalTarget.SP_03
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : IsConvexReference p b sc)
    (n : ℕ)
    (target : Fin n →
      {V : TopologicalSpace.Opens ℝ // Bornology.IsBounded (V : Set ℝ)})
    (δ : ℝ) (hδ : 0 < δ) :
  ∃ modulus : ℝ → ℝ,
    ∀ (r : CollaredRegion),
  let Apatch : TopologicalSpace.Opens ℝ :=
    ⟨r.interior, isOpen_iUnion fun c => isOpen_iUnion fun _ => isOpen_Ioo⟩
  let Cpatch : TopologicalSpace.Opens ℝ :=
    ⟨r.collars, isOpen_iUnion fun c => isOpen_iUnion fun _ =>
      isOpen_Ioo.union isOpen_Ioo⟩
  let Upatch : TopologicalSpace.Opens ℝ :=
    ⟨r.padded, isOpen_iUnion fun c => isOpen_iUnion fun _ => isOpen_Ioo⟩
  let hA : Apatch ≤ Upatch := by
    intro x hx
    change x ∈ ⋃ c ∈ r.components, c.interior at hx
    rcases Set.mem_iUnion₂.mp hx with ⟨c, hc, hx⟩
    apply Set.mem_iUnion₂.mpr
    refine ⟨c, hc, ?_⟩
    have hl : (0 : ℝ) < (c.leftWidth : ℝ) := by exact_mod_cast c.leftWidth_pos
    have hr : (0 : ℝ) < (c.rightWidth : ℝ) := by exact_mod_cast c.rightWidth_pos
    simp only [RationalCollaredInterval.interior, Set.mem_Ioo] at hx
    simp only [RationalCollaredInterval.padded, Set.mem_Ioo, Rat.cast_sub, Rat.cast_add]
    constructor <;> linarith [hx.1, hx.2]
  let hC : Cpatch ≤ Upatch := by
    intro x hx
    change x ∈ ⋃ c ∈ r.components, c.collars at hx
    rcases Set.mem_iUnion₂.mp hx with ⟨c, hc, hx⟩
    apply Set.mem_iUnion₂.mpr
    refine ⟨c, hc, ?_⟩
    have hmid : (c.left : ℝ) < (c.right : ℝ) := by exact_mod_cast c.left_lt_right
    have hl : (0 : ℝ) < (c.leftWidth : ℝ) := by exact_mod_cast c.leftWidth_pos
    have hr : (0 : ℝ) < (c.rightWidth : ℝ) := by exact_mod_cast c.rightWidth_pos
    simp only [RationalCollaredInterval.collars, Set.mem_union, Set.mem_Ioo,
      Rat.cast_sub, Rat.cast_add] at hx
    simp only [RationalCollaredInterval.padded, Set.mem_Ioo, Rat.cast_sub, Rat.cast_add]
    rcases hx with hx | hx <;> constructor <;> linarith [hx.1, hx.2]
  let compatible : Set (SmoothField Cpatch × SmoothField Apatch) :=
    Set.range (fun w : SmoothField Upatch =>
      (SmoothField.restrict hC w, SmoothField.restrict hA w))
  let components := {c : RationalCollaredInterval // c ∈ r.components}
  letI : Fact (∀ ξ : ℝ, 0 < evenSeries sc ξ) :=
    ⟨hsc.evenSeries_pos (lt_trans (by norm_num) hp)⟩
  let Icomp : components → TopologicalSpace.Opens ℝ :=
    fun c => ⟨c.val.interior, isOpen_Ioo⟩
  MeasurableSet compatible ∧
    ∃ q : Kernel (SmoothField Cpatch) (SmoothField Apatch),
      IsMarkovKernel q ∧
      ∃ T₀ : ℝ, ∃ hT₀ : 0 < T₀,
        ∀ (L : ℝ) (hL : T₀ < L),
          let γ := physicalGaussianLaw p b hp hb sc hsc L (lt_trans hT₀ hL)
          letI : IsProbabilityMeasure γ :=
            (physicalGaussianLaw_characterization p b hp hb sc hsc L
              (lt_trans hT₀ hL)).1
          let X : SmoothPeriodic L → SmoothField Cpatch :=
            fun u => SmoothField.restrict le_top u.1
          let Y : SmoothPeriodic L → SmoothField Apatch :=
            fun u => SmoothField.restrict le_top u.1
          (⨆ x : {x : ℝ // x ∈ Set.Icc (-(L / 2)) (L / 2) ∧
              x ∉ r.interior},
            MeasurableSpace.comap
              (fun u : SmoothPeriodic L => u.val.toFun x) (borel ℂ)) ≤
              borel (SmoothPeriodic L) ∧
          Measurable X ∧ Measurable Y ∧
          (∀ Bc : Set (SmoothField Cpatch), MeasurableSet Bc →
            ∀ B : Set (SmoothField Apatch), MeasurableSet B →
              γ (X ⁻¹' Bc ∩ Y ⁻¹' B) =
                ∫⁻ c in Bc, q c B ∂(γ.map X)) ∧
          (∀ E : Set (SmoothPeriodic L),
            @MeasurableSet (SmoothPeriodic L)
              (⨆ x : {x : ℝ // x ∈ Set.Icc (-(L / 2)) (L / 2) ∧
                  x ∉ r.interior},
                MeasurableSpace.comap
                  (fun u : SmoothPeriodic L => u.val.toFun x) (borel ℂ)) E →
            ∀ B : Set (SmoothField Apatch), MeasurableSet B →
              γ (E ∩ Y ⁻¹' B) = ∫⁻ u in E, q (X u) B ∂γ) ∧
          (∀ᵐ c ∂γ.map X, q c {v | (c, v) ∈ compatible} = 1) ∧
          PatchInCell Upatch L ∧
          ∀ (V : TopologicalSpace.Opens ℝ) (hV : Bornology.IsBounded (V : Set ℝ))
            (L₁ L₂ : ℝ) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂),
            PatchInCell V L₁ → PatchInCell V L₂ →
              LocalGaussianReference p b hp hb sc hsc V L₁ hL₁ ≪
                LocalGaussianReference p b hp hb sc hsc V L₂ hL₂ ∧
              LocalGaussianReference p b hp hb sc hsc V L₂ hL₂ ≪
                LocalGaussianReference p b hp hb sc hsc V L₁ hL₁ ∧
          ∃ M : SmoothPeriodic L → SmoothPeriodic L,
            Measurable[
              MeasurableSpace.comap
                (fun u : SmoothPeriodic L =>
                  SmoothField.restrict (show Cpatch ≤ ⊤ from le_top) u.val)
                (borel (SmoothField Cpatch)),
              borel (SmoothPeriodic L)] M ∧
            (∀ x : ℝ,
              Integrable (fun u : SmoothPeriodic L => u.val.toFun x) γ ∧
              (fun u : SmoothPeriodic L => (M u).val.toFun x) =ᵐ[γ]
                γ[fun u : SmoothPeriodic L => u.val.toFun x |
                  MeasurableSpace.comap
                    (fun u : SmoothPeriodic L =>
                      SmoothField.restrict (show Cpatch ≤ ⊤ from le_top) u.val)
                    (borel (SmoothField Cpatch))]) ∧
            iIndepFun
              (fun c u =>
                SmoothField.restrict (show Icomp c ≤ ⊤ from le_top)
                  (SmoothField.ofContDiff
                    (fun x => u.val.toFun x - (M u).val.toFun x)
                    ((smoothPeriodic_contDiff L u).sub
                      (smoothPeriodic_contDiff L (M u)))))
              γ ∧
            ∃ Γ : Measure (GaussianHilbert (evenSeries sc) L 1),
              ∃ K : SmoothPeriodic L → GaussianHilbert (evenSeries sc) L 1,
                IsProbabilityMeasure Γ ∧ Measurable K ∧
                Measure.map K γ = Γ ∧
                (∀ᵐ u ∂γ,
                  cmPhysicalCoefficients (evenSeries sc) L 1 (K u) =
                    smoothFourierCoefficients L u) ∧
                ∃ hΓ : Γ.map (cmPhysicalCoefficients (evenSeries sc) L 1) =
                    fourierCoordinateLaw (evenSeries sc) L,
                  ∃ hG : IsGaussian Γ,
                    (letI : IsGaussian Γ := hG
                     ∃ hCM : @sourcePhysicalCMHasSummableEnergy
                          (evenSeries sc)
                          (show Fact (∀ ξ : ℝ, 0 < evenSeries sc ξ) from
                            ⟨hsc.evenSeries_pos (lt_trans (by norm_num) hp)⟩)
                          L Γ hG,
                      (∀ Λ : GaussianHilbert (evenSeries sc) L 1 →L[ℝ] ℝ,
                        ∫ x, Λ x ∂Γ = 0) ∧
                      @sourceIntrinsicCovarianceIdentity p b hp hb sc hsc
                        (show Fact (∀ ξ : ℝ, 0 < evenSeries sc ξ) from
                          ⟨hsc.evenSeries_pos (lt_trans (by norm_num) hp)⟩)
                        L (lt_trans hT₀ hL) Γ hG hΓ hCM r.interior γ M K) ∧
            ∀ (e : Fin n ≃ components),
              let V : components → TopologicalSpace.Opens ℝ :=
                fun c => (target (e.symm c)).val
              let Tidx := {t : components → ℝ //
                ∀ c, shiftedOpen (V c) (t c) ≤ Apatch ∧
                  paddedTranslate (V c) δ (t c) ⊆ c.val.interior}
              let P : Tidx → Measure (∀ c, SmoothField (V c)) :=
                fun t => physicalTranslatedTargetLaw γ V t.val
              let Q : Tidx → Measure (∀ c, SmoothField (V c)) :=
                fun t => averagedCenteredTranslatedTargetLaw γ q X M V t.val
                  (fun c => (t.property c).1)
              ∃ hP : ∀ t, IsProbabilityMeasure (P t),
                ∃ hQ : ∀ t, IsProbabilityMeasure (Q t),
                  uniformMutualACWithProbabilityProofs P Q hP hQ modulus
    := @_root_.NlsGge.Specification.common_gaussian_collar_kernels p b hp hb sc hsc n target δ hδ
end NlsGge.Specification
end
end CP7FT_SP_03

section CP7FT_SP_04
open NlsGge.InfiniteVolume
open NlsGge.Specification
open NlsGge.Signed
open NlsGge.Hierarchy.Positive
open Filter
open scoped ContDiff Topology
theorem _root_.CP7FinalTarget.SP_04
    {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    (B : ℝ) (hB : 0 < B) (β : ℕ → ℝ)
    (hβ : ∀ j : ℕ, |β j| ≤ B * factorialWeight p b j)
    (a₀ a₂ : ℝ) (ha₀ : 0 ≤ a₀) (ha₂ : 0 ≤ a₂)
    (hS : IsConvexReference p b (physicalCorrection β a₀ a₂))
    (s : ℝ) (hs₁ : 1 / 2 < s) (hs₂ : s < 1 - 1 / p)
    (r : CollaredRegion) {σ : ℝ} (hσ₁ : 1 < σ) (hσp : σ < p / 2)
    (ζ : ℝ → ℝ)
    (hζGevrey : NlsGge.InfiniteVolume.Analysis.IsGevrey σ ζ)
    (hζcompact : HasCompactSupport ζ)
    (hζone : ∀ x ∈ closure r.interior, ζ =ᶠ[𝓝 x] 1)
    (auxOrigin auxPeriod : ℝ) (hAuxPeriod : 0 < auxPeriod)
    (hζcell : tsupport ζ ⊆ Set.Ioo auxOrigin (auxOrigin + auxPeriod))
    (L a : ℝ) (hL : 0 < L)
    (hAcell : closure r.interior ⊆ Set.Ioo a (a + L))
    (u : ℝ → ℂ) (hu : ContDiff ℝ ∞ u)
    (huper : Function.Periodic u L)
    (cu : WeightedCircle
      (convexSobolevWeight (lt_trans (by norm_num) hp) hS s) L)
    (hcu : ∀ n : ℤ,
      (cu : ℤ → ℂ) n = periodicFourierCoeff L u n)
    (h : ℝ → ℂ) (hh : ContDiff ℝ ∞ h)
    (hhsupp : Function.support h ⊆ closure r.interior)
    (ch : WeightedCircle
      (convexSobolevWeight (lt_trans (by norm_num) hp) hS s) L)
    (hch : ∀ n : ℤ,
      (ch : ℤ → ℂ) n = cellFourierCoeff L h n) :
    let hLfield : ℝ → ℂ := cellPeriodicLift L a hL h
    let uPlusH : ℝ → ℂ := fun x => u x + hLfield x
    let zetaU : ℝ → ℂ := fun x => (ζ x : ℂ) * u x
    let zetaUPlusH : ℝ → ℂ := fun x => (ζ x : ℂ) * u x + h x
    let auxU : ℝ → ℂ := cellPeriodicLift auxPeriod auxOrigin hAuxPeriod zetaU
    let auxUPlusH : ℝ → ℂ :=
      cellPeriodicLift auxPeriod auxOrigin hAuxPeriod zetaUPlusH
    ∃ (huSum : HasRelativeScalar (physicalCorrection β a₀ a₂) L u)
      (hUPlusHSum : HasRelativeScalar (physicalCorrection β a₀ a₂) L uPlusH)
      (hAuxUSum : HasRelativeScalar (physicalCorrection β a₀ a₂) auxPeriod auxU)
      (hAuxUPlusHSum :
        HasRelativeScalar (physicalCorrection β a₀ a₂) auxPeriod auxUPlusH),
      (relativeScalarOnDomain β a₀ a₂ L uPlusH hUPlusHSum -
          relativeScalarOnDomain β a₀ a₂ L u huSum =
        relativeScalarOnDomain β a₀ a₂ auxPeriod auxUPlusH hAuxUPlusHSum -
          relativeScalarOnDomain β a₀ a₂ auxPeriod auxU hAuxUSum) ∧
      ∀ (k : ℝ → ℂ) (hk : ContDiff ℝ ∞ k)
        (hkcompact : HasCompactSupport k)
        (hkcell : tsupport k ⊆ Set.Ioo a (a + L))
        (ck : WeightedCircle
          (convexSobolevWeight (lt_trans (by norm_num) hp) hS s) L)
        (hck : ∀ n : ℤ,
          (ck : ℤ → ℂ) n = cellFourierCoeff L k n),
        Disjoint (Function.support h) (Function.support k) →
        let kLfield : ℝ → ℂ := cellPeriodicLift L a hL k
        let uPlusK : ℝ → ℂ := fun x => u x + kLfield x
        let uPlusHPlusK : ℝ → ℂ := fun x => uPlusH x + kLfield x
        ∃ (hUPlusKSum :
            HasRelativeScalar (physicalCorrection β a₀ a₂) L uPlusK)
          (hUPlusHPlusKSum :
            HasRelativeScalar (physicalCorrection β a₀ a₂) L uPlusHPlusK),
          (relativeScalarOnDomain β a₀ a₂ L uPlusHPlusK hUPlusHPlusKSum -
              relativeScalarOnDomain β a₀ a₂ L uPlusH hUPlusHSum -
              relativeScalarOnDomain β a₀ a₂ L uPlusK hUPlusKSum +
              relativeScalarOnDomain β a₀ a₂ L u huSum = 0)
    := @_root_.relative_potential_local_increment p b hp hb B hB β hβ a₀ a₂ ha₀ ha₂ hS s hs₁ hs₂ r σ hσ₁ hσp ζ hζGevrey hζcompact hζone auxOrigin auxPeriod hAuxPeriod hζcell L a hL hAcell u hu huper cu hcu h hh hhsupp ch hch
end CP7FT_SP_04

section CP7FT_SP_08
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
open NlsGge.Probability
noncomputable section
namespace NlsGge.Specification
/-- SP-08, against the admitted first-chaos Cameron–Martin space and probability-domain DEF-TV. -/
theorem _root_.CP7FinalTarget.SP_08
    {ι : Type*}
    (H : ι → Type*) [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
    [∀ i, CompleteSpace (H i)] [∀ i, SecondCountableTopology (H i)]
    [∀ i, MeasurableSpace (H i)] [∀ i, BorelSpace (H i)]
    (β : ι → Type*) [∀ i, MeasurableSpace (β i)] [∀ i, StandardBorelSpace (β i)]
    (E : ι → Type*) [∀ i, MeasurableSpace (E i)]
    (G : ∀ i, Measure (H i)) [∀ i, IsGaussian (G i)]
    (hcentered : ∀ i (L : StrongDual ℝ (H i)), ∫ x, L x ∂(G i) = 0)
    (T : ∀ i, H i → β i) (hT : ∀ i, Measurable (T i))
    (π : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (π i)]
    (h : ∀ i, E i → CameronMartinSpace (G i))
    (hh : ∀ i, @Measurable (E i) (CameronMartinSpace (G i)) _ (borel _) (h i))
    (htight : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ i,
      π i {e | M < ‖h i e‖} ≤ ENNReal.ofReal ε) :
    let R : ∀ i, ProbabilityMeasure (β i) := fun i => parameterMixture (G i) (π i)
      (fun p => T i (p.2 + cameronMartinInclusion (G i) (h i p.1)))
      (measurable_cameronMartin_observation (G i) (h i) (hh i) (T i) (hT i))
    let GT : ∀ i, ProbabilityMeasure (β i) := fun i => ⟨(G i).map (T i), inferInstance⟩
    let η : ℝ → ℝ≥0∞ := fun M => ⨆ i, π i {e | M < ‖h i e‖}
    (∃ ω : ℝ → ℝ, UniformMutualAC (fun i => (R i : Measure (β i)))
      (fun i => (GT i : Measure (β i))) ω) ∧
    (∀ M : ℝ, 0 ≤ M → ∀ (i : ι) (D : Set (β i)), MeasurableSet D →
      (R i : Measure (β i)) D ≤ η M + ENNReal.ofReal (Real.exp (M ^ 2 / 2)) * ((GT i : Measure (β i)) D) ^ (1 / 2 : ℝ)) ∧
    (∀ M₀ : ℝ, 0 ≤ M₀ → η M₀ ≤ 1 / 2 → ∀ (i : ι) (D : Set (β i)), MeasurableSet D →
      (GT i : Measure (β i)) D ≤ ENNReal.ofReal (Real.sqrt 2 * Real.exp (M₀ ^ 2 / 2)) * ((R i : Measure (β i)) D) ^ (1 / 2 : ℝ))
    := @_root_.NlsGge.Specification.gaussian_shift_mixture_modulus ι H _ _ _ _ _ _ β _ _ E _ G _ hcentered T hT π _ h hh htight
end NlsGge.Specification
end
end CP7FT_SP_08

section CP7FT_ST_02_2
noncomputable section
open MeasureTheory Filter Topology NlsGge.InfiniteVolume
open NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7FP01Probe
namespace NlsGge.Thermodynamic
theorem _root_.CP7FinalTarget.ST_02_2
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
            atTop (𝓝 (∫ u : SmoothLocal, f u ∂(μ : Measure SmoothLocal)))
    := @_root_.NlsGge.Thermodynamic.canonical_smooth_weak_convergence p b hp hb β hβ
end NlsGge.Thermodynamic
end
end CP7FT_ST_02_2

section CP7FT_ST_06
open Topology
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.Analysis NlsGge.Signed
noncomputable section
namespace NlsGge.Thermodynamic
/-- thm:ST-06 / proof:ST-06, stated over the admitted source carriers. -/
theorem _root_.CP7FinalTarget.ST_06
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : IsConvexReference p b sc)
    (σ : ℝ) (hσ₁ : 1 < σ) (hσp : σ < p / 2)
    (sys : GevreyCutoffSystem σ) :
    let hp₀ : 0 < p := lt_trans (by norm_num) hp
    let S := evenSeries sc
    let hS : ∀ r, 0 < S r := IsConvexReference.evenSeries_pos hp₀ hsc
    -- DEF-SMOOTH: all open-set smooth fields and the whole-line field are Polish.
    (PolishSpace SmoothLocal ∧
      ∀ U : TopologicalSpace.Opens ℝ, PolishSpace (SmoothField U)) ∧
    -- DEF-WEIGHTED: Polishness and Borel image/trace identification for every s.
    (∀ s : ℝ,
      PolishSpace (LocalWeighted S hS s sys) ∧
      Continuous (fun u : LocalWeighted S hS s sys => u.1) ∧
      Function.Injective (fun u : LocalWeighted S hS s sys => u.1) ∧
      MeasurableSet (Set.range (fun u : LocalWeighted S hS s sys => u.1)) ∧
      MeasurableSpace.comap (fun u : LocalWeighted S hS s sys => u.1)
        (borel SmoothLocal) = borel (LocalWeighted S hS s sys)) ∧
    -- DEF-LOG-WEIGHTED: the source selects q>1 for this Polish assertion.
    (∀ q : ℝ, 1 < q →
      PolishSpace (LocalLogWeighted S hS q sys) ∧
      Continuous (fun u : LocalLogWeighted S hS q sys => u.1) ∧
      Function.Injective (fun u : LocalLogWeighted S hS q sys => u.1) ∧
      MeasurableSet (Set.range (fun u : LocalLogWeighted S hS q sys => u.1)) ∧
      MeasurableSpace.comap (fun u : LocalLogWeighted S hS q sys => u.1)
        (borel SmoothLocal) = borel (LocalLogWeighted S hS q sys)) ∧
    -- Each smooth-field Borel structure is generated by evaluations on a
    -- countable dense subset of its open domain.
    (∀ U : TopologicalSpace.Opens ℝ,
      ∃ D : Set U, D.Countable ∧ Dense D ∧
        MeasurableSpace.comap
          (fun u : SmoothField U => fun x : D => u.toFun x.1)
          (borel (D → ℂ)) = borel (SmoothField U)) ∧
    -- Replacing the padded exhaustion/circles gives the same carrier and topology.
    (∀ (sys' : GevreyCutoffSystem σ) (s : ℝ),
      (∃ e : LocalWeighted S hS s sys ≃ₜ LocalWeighted S hS s sys',
        ∀ u, (e u).1 = u.1)) ∧
    (∀ (sys' : GevreyCutoffSystem σ) (q : ℝ),
      (∃ e : LocalLogWeighted S hS q sys ≃ₜ LocalLogWeighted S hS q sys',
        ∀ u, (e u).1 = u.1)) ∧
    -- Each additional compact Gevrey multiplier maps into an explicitly
    -- supported coefficient carrier on a containing period cell.
    (∀ (s : ℝ) (χ : ℝ → ℝ), IsGevrey σ χ → HasCompactSupport χ →
      ∃ (T : ℝ), 0 < T ∧ ∃ (a : ℝ),
        tsupport χ ⊆ Set.Ioo a (a + T) ∧
      ∃ F : LocalWeighted S hS s sys →
          SupportedWeightedCircle (sobolevWeight S hS s) T a,
        Continuous F ∧
        ∀ (u : LocalWeighted S hS s sys) (n : ℤ),
          ((F u).1 : ℤ → ℂ) n = cellFourierCoeff T
            (fun x => (χ x : ℂ) * u.1.toFun x) n) ∧
    (∀ (q : ℝ) (χ : ℝ → ℝ), IsGevrey σ χ → HasCompactSupport χ →
      ∃ (T : ℝ), 0 < T ∧ ∃ (a : ℝ),
        tsupport χ ⊆ Set.Ioo a (a + T) ∧
      ∃ F : LocalLogWeighted S hS q sys →
          SupportedWeightedCircle (logSobolevWeight S hS q) T a,
        Continuous F ∧
        ∀ (u : LocalLogWeighted S hS q sys) (n : ℤ),
          ((F u).1 : ℤ → ℂ) n = cellFourierCoeff T
            (fun x => (χ x : ℂ) * u.1.toFun x) n)
    := @_root_.NlsGge.Thermodynamic.local_spaces_polish_borel p b hp hb sc hsc σ hσ₁ hσp sys
end NlsGge.Thermodynamic
end
end CP7FT_ST_06

section CP7FT_ST_07
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology ContDiff
noncomputable section
namespace NlsGge.Thermodynamic
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.Analysis NlsGge.Signed.Periodic
namespace GaussianLocalization
end GaussianLocalization
open GaussianLocalization
/-- Formal statement. -/
theorem _root_.CP7FinalTarget.ST_07
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : NlsGge.Signed.IsConvexReference p b sc)
    (σ : ℝ) (hσ₁ : 1 < σ) (hσp : σ < p / 2) :
    let hp₀ : 0 < p := lt_trans (by norm_num) hp
    let S := NlsGge.Signed.evenSeries sc
    let hS : ∀ r, 0 < S r := NlsGge.Signed.IsConvexReference.evenSeries_pos hp₀ hsc
    letI : Fact (∀ r, 0 < S r) := ⟨hS⟩
    let w := fun t => convexSobolevWeight hp₀ hsc t
    let d := 1 - 2 / p
    -- Cross-circle multiplication, hence also t=0 (the real CM space).
    (∀ (χ : ℝ → ℝ), CompactGevrey σ χ → ∀ (T L : ℝ) (hT : 0 < T)
      (hL : 0 < L), (∃ a : ℝ, tsupport χ ⊆ Set.Ioo a (a + T)) → ∀ t h : ℝ,
      ∃ A : WeightedCircle (w t) L →L[ℂ] WeightedCircle (w t) T,
        ∀ (c : WeightedCircle (w t) L) (n : ℤ),
          (A c : ℤ → ℂ) n = cellFourierCoeff T
            (localizedField χ h (convexFieldOfCoeffs hp₀ hb hsc t hL c)) n) ∧
    -- Supported spaces: absolute derivative formula and exact circle independence.
    (∀ (f : SmoothLocal) (T T' : ℝ), 0 < T → 0 < T' →
      HasCompactSupport f.toFun →
      (∃ a : ℝ, tsupport f.toFun ⊆ Set.Ioo a (a + T)) →
      (∃ a : ℝ, tsupport f.toFun ⊆ Set.Ioo a (a + T')) →
      intrinsicEnergy S hS T f.toFun < ⊤ →
      intrinsicEnergy S hS T' f.toFun = intrinsicEnergy S hS T f.toFun ∧
      Summable (fun j : ℕ => |sc j| * ∫ x : ℝ, ‖iteratedDeriv j f.toFun x‖ ^ 2) ∧
      (∀ j : ℕ, Integrable (fun x : ℝ => ‖iteratedDeriv j f.toFun x‖ ^ 2)) ∧
      (intrinsicEnergy S hS T f.toFun).toReal =
        2 * ∑' j : ℕ, sc j * ∫ x : ℝ, ‖iteratedDeriv j f.toFun x‖ ^ 2) ∧
    -- Actual CM inclusion, not merely a Hilbert space with a CM name.
    (∀ (f : SmoothLocal) (T : ℝ), 0 < T → HasCompactSupport f.toFun →
      (∃ a : ℝ, tsupport f.toFun ⊆ Set.Ioo a (a + T)) →
      intrinsicEnergy S hS T f.toFun < ⊤ →
      ∃ Γ : Measure (GaussianHilbert S T 1), IsProbabilityMeasure Γ ∧
        Γ.map (NlsGge.Probability.cmPhysicalCoefficients S T 1) = fourierCoordinateLaw S T ∧
        ∃ hG : IsGaussian Γ,
          letI : IsGaussian Γ := hG
          ∃ v : @NlsGge.Probability.CameronMartinSpace (GaussianHilbert S T 1)
              _ _ _ _ Γ hG,
            NlsGge.Probability.cmPhysicalCoefficients S T 1
              (@NlsGge.Probability.cameronMartinInclusion (GaussianHilbert S T 1)
                _ _ _ _ _ _ Γ hG v) = cellFourierCoeff T f.toFun ∧
            @NlsGge.Probability.cameronMartinNormSq (GaussianHilbert S T 1)
              _ _ _ _ Γ hG v =
              (intrinsicEnergy S hS T f.toFun).toReal) ∧
    -- Fixed finite tuple: constants precede all physical lengths and translations.
    (∀ (k : ℕ) (χ : Fin k → ℝ → ℝ) (T : Fin k → ℝ),
      (∀ i, CompactGevrey σ (χ i)) → (∀ i, 0 < T i) →
      (∀ i, ∃ a : ℝ, tsupport (χ i) ⊆ Set.Ioo a (a + T i)) →
      ∀ s s₀ : ℝ, (1 : ℝ) / 2 < s₀ → s₀ < s →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ) (hL : 0 < L), 1 ≤ L → ∀ h : Fin k → ℝ,
        let γ := physicalGaussianLaw p b hp hb sc hsc L hL
        (∃ F : SmoothPeriodic L → ((i : Fin k) → GaussianHilbert S (T i) s),
          Measurable F ∧ IsGaussian (γ.map F) ∧
          (∀ Λ : ((i : Fin k) → GaussianHilbert S (T i) s) →L[ℝ] ℝ,
            (∫ u, Λ (F u) ∂γ) = 0) ∧
          Integrable (fun u => ∑ i : Fin k, ‖F u i‖ ^ 2) γ ∧
          (∀ᵐ u ∂γ, ∀ (i : Fin k) (n : ℤ),
            NlsGge.Probability.cmPhysicalCoefficients S (T i) s (F u i) n =
              cellFourierCoeff (T i) (localizedField (χ i) (h i) u.val.toFun) n)) ∧
        (∫⁻ u : SmoothPeriodic L,
          ∑ i : Fin k, localizedEnergy (w s) (T i) (χ i) (h i) u.val.toFun ∂γ) ≤
            ENNReal.ofReal C ∧
        (∀ R : ℝ, 0 ≤ R →
          (∫⁻ u : SmoothPeriodic L,
            ∑ i : Fin k, localizedTail (w s) (T i) R (χ i) (h i) u.val.toFun ∂γ) ≤
              ENNReal.ofReal (C * (1 + R ^ 2) ^ (-(s - s₀)))) ∧
        -- Conditional covariance and averaged conditional mean bounds use the SAME C.
        (∀ O : TopologicalSpace.Opens ℝ,
          ∃ M : SmoothPeriodic L → SmoothPeriodic L,
            Measurable[observedSigma L O, borel (SmoothPeriodic L)] M ∧
            (∀ x : ℝ, Integrable (fun u : SmoothPeriodic L => u.val.toFun x) γ ∧
              (fun u => (M u).val.toFun x) =ᵐ[γ]
                γ[fun u : SmoothPeriodic L => u.val.toFun x | observedSigma L O]) ∧
            -- Every finite residual vector is a centered real Gaussian.
            (∀ (n : ℕ) (x : Fin n → ℝ),
              IsGaussian (γ.map (realEvaluations x
                (fun u y => u.val.toFun y - (M u).val.toFun y))) ∧
              ∀ i : Fin n × Bool,
                (∫ u, realEvaluations x
                  (fun u y => u.val.toFun y - (M u).val.toFun y) u i ∂γ) = 0) ∧
            -- Independence of the centered fluctuation and the observations.
            Indep (MeasurableSpace.comap
              (fun u : SmoothPeriodic L => fun x : ℝ => u.val.toFun x - (M u).val.toFun x)
              (inferInstance : MeasurableSpace (ℝ → ℂ))) (observedSigma L O) γ ∧
            (∀ᵐ u ∂γ,
              (∑ i : Fin k, localizedEnergy (w s) (T i) (χ i) (h i)
                (fun x => u.val.toFun x - (M u).val.toFun x)) < ⊤) ∧
            Integrable (fun v : SmoothPeriodic L =>
              (∑ i : Fin k, localizedEnergy (w s) (T i) (χ i) (h i)
                (fun x => v.val.toFun x - (M v).val.toFun x)).toReal) γ ∧
            (∀ᵐ u ∂γ,
              γ[fun v : SmoothPeriodic L =>
                (∑ i : Fin k, localizedEnergy (w s) (T i) (χ i) (h i)
                  (fun x => v.val.toFun x - (M v).val.toFun x)).toReal |
                    observedSigma L O] u ≤ C) ∧
            (∫⁻ u : SmoothPeriodic L,
              ∑ i : Fin k, localizedEnergy (w s) (T i) (χ i) (h i) (M u).val.toFun ∂γ) ≤
                ENNReal.ofReal C ∧
            (∀ R : ℝ, 0 ≤ R →
              Integrable (fun v : SmoothPeriodic L =>
                (∑ i : Fin k, localizedTail (w s) (T i) R (χ i) (h i)
                  (fun x => v.val.toFun x - (M v).val.toFun x)).toReal) γ ∧
              (∀ᵐ u ∂γ,
                γ[fun v : SmoothPeriodic L =>
                  (∑ i : Fin k, localizedTail (w s) (T i) R (χ i) (h i)
                    (fun x => v.val.toFun x - (M v).val.toFun x)).toReal |
                      observedSigma L O] u ≤ C * (1 + R ^ 2) ^ (-(s - s₀))) ∧
              (∫⁻ u : SmoothPeriodic L,
                ∑ i : Fin k, localizedTail (w s) (T i) R (χ i) (h i) (M u).val.toFun ∂γ) ≤
                  ENNReal.ofReal (C * (1 + R ^ 2) ^ (-(s - s₀)))) ∧
            -- Periodic observation sets prevent observing I through another lift.
            (∀ a c : ℝ, a < c →
              (∀ x : ℝ, x + L ∈ (O : Set ℝ) ↔ x ∈ (O : Set ℝ)) →
              Disjoint (Set.Ioo a c) (O : Set ℝ) →
              ∀ᵐ u ∂γ, GevreyHarmonic sc σ (Set.Ioo a c) (M u).val.toFun))) ∧
    -- Q is a genuine local operator on compact Gevrey tests.
    (∀ χ : ℝ → ℝ, CompactGevrey σ χ →
      CompactGevrey σ (precisionTest sc χ) ∧
      tsupport (precisionTest sc χ) ⊆ tsupport χ ∧
      (∀ (r : ℕ) (x : ℝ), Summable (fun j : ℕ =>
        sc j * (-1 : ℝ) ^ j * iteratedDeriv (2 * j + r) χ x)) ∧
      (∀ (r : ℕ) (K : Set ℝ), IsCompact K →
        TendstoUniformlyOn
          (fun N x => ∑ j ∈ Finset.range N,
            sc j * (-1 : ℝ) ^ j * iteratedDeriv (2 * j + r) χ x)
          (iteratedDeriv r (precisionTest sc χ)) atTop K)) ∧
    -- Bounded Fourier commutator; its defining series must actually converge.
    (∀ χ : ℝ → ℝ, CompactGevrey σ χ → ∀ (T : ℝ) (hT : 0 < T),
      (∃ a : ℝ, tsupport χ ⊆ Set.Ioo a (a + T)) → ∀ t : ℝ,
      ∃ A : WeightedCircle (w t) T →L[ℂ] WeightedCircle (w (t - d)) T,
        ∀ (c : WeightedCircle (w t) T) (m : ℤ),
          HasSum (fun n : ℤ =>
            (((S (freq T m) - S (freq T n)) / S (freq T m) : ℝ) : ℂ) *
              ((T⁻¹ : ℝ) : ℂ) * cutoffFourier χ (freq T m - freq T n) * (c : ℤ → ℂ) n)
            ((A c : ℤ → ℂ) m)) ∧
    -- Intrinsic harmonic lift; the fixed C is independent of m.
    (∀ (sys : GevreyCutoffSystem σ) (s : ℝ), (1 : ℝ) / 2 < s →
      ∀ (a c : ℝ), a < c → ∀ (χ ζ : ℝ → ℝ),
      CompactGevrey σ χ → CompactGevrey σ ζ →
      tsupport χ ⊆ Set.Ioo a c → tsupport ζ ⊆ Set.Ioo a c →
      (∃ V ∈ 𝓝ˢ (tsupport χ), ∀ x ∈ V, ζ x = 1) →
      ∀ (T : ℝ), 0 < T → (∃ e : ℝ, Set.Icc a c ⊆ Set.Ioo e (e + T)) →
      ∃ C : ℝ, 0 ≤ C ∧
        (∀ m : LocalWeighted S hS s sys,
          GevreyHarmonic sc σ (Set.Ioo a c) m.val.toFun →
          localizedEnergy (w s) T ζ 0 m.val.toFun < ⊤ ∧
          intrinsicEnergy S hS T (localizedField χ 0 m.val.toFun) < ⊤ ∧
          intrinsicEnergy S hS T (localizedField χ 0 m.val.toFun) ≤
            ENNReal.ofReal (C ^ 2) * localizedEnergy (w s) T ζ 0 m.val.toFun) ∧
        ∃ (N : ℕ) (κ : ℕ → ℝ → ℝ), s / d < (N : ℝ) ∧ κ 0 = χ ∧ κ N = ζ ∧
          (∀ i ≤ N, CompactGevrey σ (κ i) ∧ tsupport (κ i) ⊆ Set.Ioo a c) ∧
          ∀ i < N, ∃ V ∈ 𝓝ˢ (tsupport (κ i)), ∀ x ∈ V, κ (i + 1) x = 1)
    := @_root_.NlsGge.Thermodynamic.gaussian_localization_harmonic_lift p b hp hb sc hsc σ hσ₁ hσp
end NlsGge.Thermodynamic
end
end CP7FT_ST_07

section CP7FT_ST_08
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology ContDiff
noncomputable section
namespace NlsGge.Thermodynamic
open NlsGge.InfiniteVolume NlsGge.Signed.Periodic
namespace LogGaussianLocalization
end LogGaussianLocalization
open LogGaussianLocalization
/-- Formal statement. -/
theorem _root_.CP7FinalTarget.ST_08
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : NlsGge.Signed.IsConvexReference p b sc)
    (σ : ℝ) (hσ₁ : 1 < σ) (hσp : σ < p / 2) :
    let hp₀ : 0 < p := lt_trans (by norm_num) hp
    let S := NlsGge.Signed.evenSeries sc
    let hS : ∀ r, 0 < S r := NlsGge.Signed.IsConvexReference.evenSeries_pos hp₀ hsc
    let w := fun q => logSobolevWeight S hS q
    -- Exact support threshold and almost-sure divergence in the complement.
    (∀ (T : ℝ) (hT : 0 < T) (q : ℝ),
      let γ := physicalGaussianLaw p b hp hb sc hsc T hT
      MeasurableSet {u : SmoothPeriodic T |
        coeffNormSq (w q) T (smoothFourierCoefficients T u) < ⊤} ∧
      (γ {u : SmoothPeriodic T |
        coeffNormSq (w q) T (smoothFourierCoefficients T u) < ⊤} = 1 ↔ 1 < q) ∧
      (q ≤ 1 → ∀ᵐ u : SmoothPeriodic T ∂γ,
        coeffNormSq (w q) T (smoothFourierCoefficients T u) = ⊤)) ∧
    -- Inclusion is the identity on Fourier coefficients, and is compact.
    (∀ (T : ℝ), 0 < T → ∀ q₀ q : ℝ, 1 < q₀ → q₀ < q →
      ∃ A : LogWeightedCircle S hS q₀ T →L[ℂ] LogWeightedCircle S hS q T,
        (∀ (c : LogWeightedCircle S hS q₀ T) (n : ℤ), (A c : ℤ → ℂ) n = (c : ℤ → ℂ) n) ∧
        IsCompactOperator A) ∧
    -- Bounded Gevrey multiplication, including changes of containing circle.
    -- The defining Fourier matrix series converges, with its exact physical normalization.
    (∀ χ : ℝ → ℝ, NlsGge.InfiniteVolume.Analysis.IsGevrey σ χ → HasCompactSupport χ →
      ∀ (T L : ℝ), 0 < T → 0 < L →
      (∃ a : ℝ, tsupport χ ⊆ Set.Ioo a (a + T)) → ∀ q h : ℝ,
      ∃ A : LogWeightedCircle S hS q L →L[ℂ] LogWeightedCircle S hS q T,
        (∀ (c : LogWeightedCircle S hS q L) (m : ℤ),
          HasSum (fun n : ℤ =>
            (((Real.sqrt (L * T) : ℝ) : ℂ)⁻¹) *
              cutoffFourier χ (freq T m - freq L n) *
              Complex.exp (Complex.I * ((freq L n * h : ℝ) : ℂ)) * (c : ℤ → ℂ) n)
            ((A c : ℤ → ℂ) m)) ∧
        (∀ (f : SmoothPeriodic L) (c : LogWeightedCircle S hS q L),
          (c : ℤ → ℂ) = smoothFourierCoefficients L f →
          ∀ m : ℤ, (A c : ℤ → ℂ) m =
            cellFourierCoeff T (localizedField χ h f.val.toFun) m)) ∧
    -- Equivalent supported norms; constants precede the supported field.
    (∀ (q : ℝ) (K : Set ℝ), IsCompact K → ∀ (T T' : ℝ), 0 < T → 0 < T' →
      (∃ a : ℝ, K ⊆ Set.Ioo a (a + T)) →
      (∃ a : ℝ, K ⊆ Set.Ioo a (a + T')) →
      ∃ C : ℝ, 1 ≤ C ∧ ∀ f : SmoothLocal, tsupport f.toFun ⊆ K →
        cellWeightedNormSq (w q) T' f.toFun ≤
          ENNReal.ofReal (C ^ 2) * cellWeightedNormSq (w q) T f.toFun ∧
        cellWeightedNormSq (w q) T f.toFun ≤
          ENNReal.ofReal (C ^ 2) * cellWeightedNormSq (w q) T' f.toFun) ∧
    -- Finite tuples, arbitrary translated patches, all physical periods L ≥ 1.
    (∀ (k : ℕ) (χ : Fin k → ℝ → ℝ) (T : Fin k → ℝ),
      (∀ i, NlsGge.InfiniteVolume.Analysis.IsGevrey σ (χ i) ∧ HasCompactSupport (χ i)) →
      (∀ i, 0 < T i) →
      (∀ i, ∃ a : ℝ, tsupport (χ i) ⊆ Set.Ioo a (a + T i)) →
      ∀ q₀ q : ℝ, 1 < q₀ → q₀ < q →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ) (hL : 0 < L), 1 ≤ L → ∀ h : Fin k → ℝ,
        let γ := physicalGaussianLaw p b hp hb sc hsc L hL
        (∫⁻ u : SmoothPeriodic L,
          ∑ i : Fin k, localizedEnergy (w q) (T i) (χ i) (h i) u.val.toFun ∂γ) ≤
            ENNReal.ofReal C ∧
        (∀ R : ℝ, 0 ≤ R →
          (∫⁻ u : SmoothPeriodic L,
            ∑ i : Fin k, localizedTail (w q) (T i) R (χ i) (h i) u.val.toFun ∂γ) ≤
              ENNReal.ofReal (C * logWeightL R ^ (-(q - q₀)))) ∧
        -- Conditional means are constructed, not added as assumptions.
        (∀ O : TopologicalSpace.Opens ℝ,
          ∃ M : SmoothPeriodic L → SmoothPeriodic L,
            Measurable[observedSigma L O, borel (SmoothPeriodic L)] M ∧
            (∀ x : ℝ, Integrable (fun u : SmoothPeriodic L => u.val.toFun x) γ ∧
              (fun u => (M u).val.toFun x) =ᵐ[γ]
                γ[fun u : SmoothPeriodic L => u.val.toFun x | observedSigma L O]) ∧
            (∀ᵐ u ∂γ,
              (∑ i : Fin k, localizedEnergy (w q) (T i) (χ i) (h i)
                (fun x => u.val.toFun x - (M u).val.toFun x)) < ⊤) ∧
            Integrable (fun v : SmoothPeriodic L =>
              (∑ i : Fin k, localizedEnergy (w q) (T i) (χ i) (h i)
                (fun x => v.val.toFun x - (M v).val.toFun x)).toReal) γ ∧
            (∀ᵐ u ∂γ,
              γ[fun v : SmoothPeriodic L =>
                (∑ i : Fin k, localizedEnergy (w q) (T i) (χ i) (h i)
                  (fun x => v.val.toFun x - (M v).val.toFun x)).toReal |
                    observedSigma L O] u ≤ C) ∧
            (∀ R : ℝ, 0 ≤ R →
              Integrable (fun v : SmoothPeriodic L =>
                (∑ i : Fin k, localizedTail (w q) (T i) R (χ i) (h i)
                  (fun x => v.val.toFun x - (M v).val.toFun x)).toReal) γ ∧
              (∀ᵐ u ∂γ,
                γ[fun v : SmoothPeriodic L =>
                  (∑ i : Fin k, localizedTail (w q) (T i) R (χ i) (h i)
                    (fun x => v.val.toFun x - (M v).val.toFun x)).toReal |
                      observedSigma L O] u ≤ C * logWeightL R ^ (-(q - q₀))))) )
    := @_root_.NlsGge.Thermodynamic.log_gaussian_support_compact p b hp hb sc hsc σ hσ₁ hσp
end NlsGge.Thermodynamic
end
end CP7FT_ST_08

section CP7FT_ST_09
open MeasureTheory NlsGge.InfiniteVolume NlsGge.Signed
open scoped NNReal ENNReal ContDiff
namespace NlsGge.Thermodynamic
theorem _root_.CP7FinalTarget.ST_09
    (p b a : ℝ) (hp : 2 < p) (hb : 0 < b) (ha : 0 ≤ a)
    (sc : ℕ → ℝ) (hsc : IsConvexReference p b sc)
    (σ : ℝ) (hσ : 1 < σ) (hσp : σ < p / 2)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχcompact : HasCompactSupport χ)
    (hχG : NlsGge.InfiniteVolume.Analysis.IsGevrey σ χ)
    (α β : ℝ) (hαβ : α ≤ β) (hχI : tsupport χ ⊆ Set.Icc α β)
    (T : ℝ) (hT : 0 < T)
    (hχT : ∃ γ : ℝ, tsupport χ ⊆ Set.Ioo γ (γ + T)) :
    ∃ (C : ℝ≥0) (Ψ : ℝ≥0 → ℝ≥0), 0 < C ∧ Continuous Ψ ∧ Monotone Ψ ∧
      (∀ t : ℝ≥0,
        (Ψ t : ℝ≥0∞) = C * t *
          PositiveEnergy.inverseMajorant (p / 2 - 1) (C * NNReal.sqrt t) ^ 2) ∧
      (∀ (u : SmoothLocal) (y : ℝ),
        let E := ∫⁻ x in Set.Icc (α + y) (β + y), PositiveEnergy.energy p a b u x
        E < ⊤ →
          cellWeightedNormSq (convexSobolevWeight (by linarith : 0 < p) hsc (a / p)) T
            (fun x => (χ x : ℂ) * u.toFun (x + y)) ≤ Ψ E.toNNReal) ∧
      (∀ (Ps : Set (ProbabilityMeasure SmoothLocal)) (M : ℝ≥0),
        (∀ P ∈ Ps, ∀ n : ℤ,
          (∫⁻ u, (∫⁻ x in Set.Icc (n : ℝ) ((n : ℝ) + 1),
            PositiveEnergy.energy p a b u x) ∂(P : Measure SmoothLocal)) ≤ M) →
        (∀ R : ℝ≥0, 0 < R → ∀ P ∈ Ps, ∀ y : ℝ,
          (P : Measure SmoothLocal)
            {u | (Ψ R : ℝ≥0∞) <
              cellWeightedNormSq (convexSobolevWeight (by linarith : 0 < p) hsc (a / p)) T
                (fun x => (χ x : ℂ) * u.toFun (x + y))} ≤
            (ENNReal.ofReal (↑(Nat.ceil (β - α)) + 2) * M) / R) ∧
        (∀ ε : ℝ≥0, 0 < ε → ∃ K : ℝ≥0, ∀ P ∈ Ps, ∀ y : ℝ,
          (P : Measure SmoothLocal)
            {u | (K : ℝ≥0∞) <
              cellWeightedNormSq (convexSobolevWeight (by linarith : 0 < p) hsc (a / p)) T
                (fun x => (χ x : ℂ) * u.toFun (x + y))} ≤ ε))
    := @_root_.NlsGge.Thermodynamic.localized_norm_tightness_of_completed_energy p b a hp hb ha sc hsc σ hσ hσp χ hχ hχcompact hχG α β hαβ hχI T hT hχT
end NlsGge.Thermodynamic
end CP7FT_ST_09

section CP7FT_FP_01
noncomputable section
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Hierarchy.Positive NlsGge.Signed
open scoped ENNReal ContDiff
namespace NlsGge.Signed.Periodic.CP7FP01Probe
end NlsGge.Signed.Periodic.CP7FP01Probe
namespace NlsGge.Signed.Periodic.CP7FP01Probe
open NlsGge.Signed.Periodic.FourierChart
end NlsGge.Signed.Periodic.CP7FP01Probe
namespace NlsGge.Signed.Periodic
open CP7FP01Probe
/-- Formal statement. -/
theorem _root_.CP7FinalTarget.FP_01 :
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
    := _root_.NlsGge.Specification.SP05Grand.fp01_signed_holds
end NlsGge.Signed.Periodic
end
end CP7FT_FP_01

section CP7FT_SP_02
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace NlsGge.Specification.SonnetBR3
open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Hierarchy.Positive
variable {C V : Type*} [MeasurableSpace C] [MeasurableSpace V]
open NlsGge.Signed.Periodic NlsGge.Specification
end NlsGge.Specification.SonnetBR3
namespace NlsGge.Specification.SP02R4
open MeasureTheory
open scoped ENNReal NNReal
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.PositiveEnergy NlsGge.Signed
open NlsGge.Specification.SonnetBR3
/-- SP-02 (thm:SP-02), round 4, over the CONCRETE approved r3 class `InSpecificationEnergyClass`
(= C_W with `K_W = physicalCollarKernel`; no free kernel, `q`, weight, version events or reference `sc`).
Any two probabilities in C_W coincide.  Damping exponents / energy constants are existentially quantified inside the
-/
theorem _root_.CP7FinalTarget.SP_02
    {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    (β : ℕ → ℝ) (hβ : IsAdmissible p b β) {a₀ a₂ : ℝ} (ha₀ : 0 ≤ a₀) (ha₂ : 0 ≤ a₂)
    (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
    {additional : ℕ → ExteriorChoice} (F : ExteriorFamily additional)
    (A : AdmissibleExteriorFamily (sigmaStar p) F)
    (P Q : Measure SmoothLocal)
    (hP : InSpecificationEnergyClass hp hb hsc F A P)
    (hQ : InSpecificationEnergyClass hp hb hsc F A Q) :
    P = Q
    := @_root_.NlsGge.Specification.SP02Grand.sp02_unconditional p b hp hb β hβ a₀ a₂ ha₀ ha₂ hsc additional F A P Q hP hQ
end NlsGge.Specification.SP02R4
end
end CP7FT_SP_02

section CP7FT_SP_06
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace NlsGge.Specification.SonnetBR3
open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Hierarchy.Positive
variable {C V : Type*} [MeasurableSpace C] [MeasurableSpace V]
open NlsGge.Signed.Periodic NlsGge.Specification
end NlsGge.Specification.SonnetBR3
namespace NlsGge.Specification.SP06R4
open MeasureTheory
open scoped ENNReal NNReal
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.PositiveEnergy NlsGge.Signed
open NlsGge.Specification.SonnetBR3
/-- SP-06 (thm:SP-06), round 4, over the CONCRETE approved r3 class.  Conclusions: local equivalence with the common
`S`-Gaussian class (`S = physicalCorrection β a₀ a₂`), membership in `InSpecificationEnergyClass` (with the concrete
`physicalCollarKernel`), the whole-line exterior identities for every family entry, and the completed expected
-/
theorem _root_.CP7FinalTarget.SP_06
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
          (NlsGge.Hierarchy.Positive.density j u.toFun x)) ∂(P : Measure SmoothLocal) ≤ M)
    := @_root_.NlsGge.Specification.P1SP06f.sp06_holds p b hp hb β hβ a₀ a₂ ha₀ ha₂ hsc additional F A L hL ν P hconv
end NlsGge.Specification.SP06R4
end
end CP7FT_SP_06

section CP7FT_FP_04
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction ContDiff
namespace NlsGge.Signed.Periodic
open NlsGge.Signed NlsGge.Pilot NlsGge.GKDefinitionDesign NlsGge.SpectralFoundations NlsGge.Signed.Periodic.FiniteGap
/-- `thm:FP-04`.  `H` is the weighted Birkhoff/Fourier coordinate space `𝓔_s ≅ 𝓕⁻¹𝓔_s` in orthonormal physical
Fourier coefficients, `1/2 < s < 1 − 1/p`. -/
theorem _root_.CP7FinalTarget.FP_04 (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ)
    (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L) (s : ℝ) (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p) :
    letI : Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ) :=
      ⟨IsConvexReference.evenSeries_pos (by linarith) hσ⟩
    let coeff : GaussianHilbert (evenSeries σ) L s → ℤ → ℂ :=
      NlsGge.Probability.cmPhysicalCoefficients (evenSeries σ) L s
    ∃ (Γ : Measure (GaussianHilbert (evenSeries σ) L s))
      (ℓ : GaussianHilbert (evenSeries σ) L s →L[ℝ] lp (fun _ : ℤ => ℂ) 2)
      (Ψ : GaussianHilbert (evenSeries σ) L s → GaussianHilbert (evenSeries σ) L s),
      IsProbabilityMeasure Γ ∧ Γ.map coeff = fourierCoordinateLaw (evenSeries σ) L ∧
      (∀ x n, (ℓ x : ℤ → ℂ) n = coeff x n) ∧ Measurable Ψ ∧
      -- Ψ z = physical Fourier coefficients of the physical field Φ_L⁻¹ z (unit class Φ_1⁻¹(√L z))
      (∀ z n, coeff (Ψ z) n = -((Real.sqrt L : ℂ)⁻¹ *
        NlsGge.Birkhoff.fourierSeq38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) (-n))) ∧
      let Rz : GaussianHilbert (evenSeries σ) L s → ℝ := fun z =>
        remainderLFP (evenSeries σ) L (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z))
      let Z : ℝ := ∫ z, Real.exp (-Rz z) ∂Γ
      let μ : Measure (GaussianHilbert (evenSeries σ) L s) :=
        Measure.map Ψ ((ENNReal.ofReal Z)⁻¹ • Γ.withDensity fun z => ENNReal.ofReal (Real.exp (-Rz z)))
      -- the remainder is a genuine nonnegative absolutely convergent sum of interval-integrable gap terms on
      -- Γ-almost every input (established BEFORE its real `tsum` is consumed), and `e^{-Rz}` is integrable
      (∀ᵐ z ∂Γ, (∀ n : ℤ, IntervalIntegrable (fun x => (evenSeries σ (2 * x / L) - evenSeries σ (2 * Real.pi * n / L)) *
            actualGapHeightE02_38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) x) MeasureTheory.volume
          (actualGapLowerAllE02_38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) n)
          (actualGapUpperAllE02_38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) n)) ∧
        Summable (fun n : ℤ => |remainderTermFP (evenSeries σ) L
          (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) n|) ∧ 0 ≤ Rz z) ∧
      Integrable (fun z => Real.exp (-Rz z)) Γ ∧
      -- Z ∈ (0,1] and the integrand is measurable
      (AEMeasurable Rz Γ ∧ 0 < Z ∧ Z ≤ 1) ∧
      -- finite active sets: the embedding of active coordinates into H exists, is determined by its coefficients,
      -- and Ψ∘embedding is the actual finite-gap chart's physical Fourier coefficient sequence
      (∀ Λ : Finset ℤ, (∃ e : (Λ → ℂ) → GaussianHilbert (evenSeries σ) L s,
          ∀ z n, coeff (e z) n = extZeroFun Λ z n) ∧
        ∀ e : (Λ → ℂ) → GaussianHilbert (evenSeries σ) L s, (∀ z n, coeff (e z) n = extZeroFun Λ z n) →
          ∀ z n, coeff (Ψ (e z)) n = smoothFourierCoefficients L (finiteGapChart L hL Λ z) n) ∧
      -- finite normalizers identified with the guarded chart partition: for every finite Λ and every energy-summability
      -- witness, the remainder along the coordinate projection is summable at EVERY input, `e^{-R(Φ⁻¹P_Λ z)}` is
      -- integrable, and `Z^{fg}_{S;S,L,Λ} = ∫ e^{-R(Φ_L⁻¹ P_Λ z)} dΓ(z)` (the spec's rewriting by the energy identity)
      (∀ (Λ : Finset ℤ) (hE : FiniteGapEnergySummable σ L hL Λ),
        (∀ z : GaussianHilbert (evenSeries σ) L s,
          Summable (fun n : ℤ => |remainderTermFP (evenSeries σ) L (physicalInverseBirkhoff ((Real.sqrt L : ℂ) •
            ℓ (weightedRealProjectionContinuous (NlsGge.Probability.cmPhysicalAmbientWeight (evenSeries σ) L s) Λ z))) n|)) ∧
        Integrable (fun z => Real.exp (-Rz (weightedRealProjectionContinuous
          (NlsGge.Probability.cmPhysicalAmbientWeight (evenSeries σ) L s) Λ z))) Γ ∧
        finiteGapRelNorm σ L hL Λ hE = ∫ z, Real.exp (-Rz (weightedRealProjectionContinuous
          (NlsGge.Probability.cmPhysicalAmbientWeight (evenSeries σ) L s) Λ z)) ∂Γ) ∧
      -- every finite-gap energy-summability domain and partition integral is established (finite, positive)
      (∀ Λ : Finset ℤ, ∃ hE : FiniteGapEnergySummable σ L hL Λ,
        0 < finiteGapPartition σ L hL Λ hE ∧ finiteGapPartition σ L hL Λ hE < ⊤) ∧
      -- every increasing finite-gap exhaustion
      (∀ Λ : ℕ → Finset ℤ, Monotone Λ → (∀ n : ℤ, ∃ k, n ∈ Λ k) →
        ∀ (hE : ∀ k, FiniteGapEnergySummable σ L hL (Λ k))
          (hpos : ∀ k, 0 < finiteGapPartition σ L hL (Λ k) (hE k))
          (hfin : ∀ k, finiteGapPartition σ L hL (Λ k) (hE k) < ⊤)
          (e : ∀ k, (Λ k → ℂ) → GaussianHilbert (evenSeries σ) L s),
          (∀ k z n, coeff (e k z) n = extZeroFun (Λ k) z n) →
        Tendsto (fun k => finiteGapRelNorm σ L hL (Λ k) (hE k)) atTop (𝓝 Z) ∧
        (∀ G : BoundedContinuousFunction (GaussianHilbert (evenSeries σ) L s) ℝ,
          Tendsto (fun k => ∫ x, G x ∂(Measure.map (fun z => Ψ (e k z))
              (finiteGapCoordinateMeasure σ L hL (Λ k) (hE k) (hpos k) (hfin k))))
            atTop (𝓝 (∫ x, G x ∂μ))) ∧
        (∀ m : ℕ, 1 ≤ m → ∃ ιm : GaussianHilbert (evenSeries σ) L s →L[ℝ] PeriodicSobolev L m,
          (∀ x n, (show WeightedHilbert (physicalSobolevWeight L m) from ιm x) n = coeff x n) ∧
          ∀ G : BoundedContinuousFunction (PeriodicSobolev L m) ℝ,
            Tendsto (fun k => ∫ x, G (ιm x) ∂(Measure.map (fun z => Ψ (e k z))
                (finiteGapCoordinateMeasure σ L hL (Λ k) (hE k) (hpos k) (hfin k))))
              atTop (𝓝 (∫ x, G (ιm x) ∂μ)))) ∧
      -- uniform positive lower bound over ALL finite active sets
      (∃ c : ℝ, 0 < c ∧ ∀ (Λ : Finset ℤ) (hE : FiniteGapEnergySummable σ L hL Λ),
        c ≤ finiteGapRelNorm σ L hL Λ hE)
    := @_root_.NlsGge.Signed.Periodic.fp04Statement_holds p b hp hb σ hσ L hL s hs1 hs2
end NlsGge.Signed.Periodic
end
end CP7FT_FP_04

section CP7FT_FP_05_2
noncomputable section
open MeasureTheory Filter Topology
open NlsGge.Hierarchy.Positive NlsGge.Signed
open scoped ENNReal
namespace NlsGge.Signed.Periodic.CP7FP05Probe
end NlsGge.Signed.Periodic.CP7FP05Probe
namespace NlsGge.Signed.Periodic
open CP7FP05Probe
/--
The reference law/density is characterized by its unperturbed finite approximants;
its existence and those characterizations are conclusions, never hypotheses. -/
theorem _root_.CP7FinalTarget.FP_05_2
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ)
    (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L) (P : ℕ →₀ ℝ) :
    let S : ℝ → ℝ := evenSeries σ
    let hS : ∀ r : ℝ, 0 < S r := IsConvexReference.evenSeries_pos (by linarith) hσ
    letI : Fact (∀ r : ℝ, 0 < S r) := ⟨hS⟩
    let β : ℕ → ℝ := fun j => σ j + P j
    let γF : Measure (ℤ → ℂ) := fourierCoordinateLaw S L
    let γ : Measure (SmoothPeriodic L) := physicalGaussianLaw p b hp hb σ hσ L hL
    let G : SmoothPeriodic L → ℝ := polynomialCharge P L
    ∃ (hES : ∀ N : ℕ, FourierEnergySummable σ L hL N)
      (hPS : ∀ N : ℕ, 0 < fourierPartition σ L hL N (hES N))
      (hFS : ∀ N : ℕ, fourierPartition σ L hL N (hES N) < ⊤)
      (hEP : ∀ N : ℕ, FourierEnergySummable β L hL N)
      (hPP : ∀ N : ℕ, 0 < fourierPartition β L hL N (hEP N))
      (hFP : ∀ N : ℕ, fourierPartition β L hL N (hEP N) < ⊤)
      (hGS : ∀ Λ : Finset ℤ, FiniteGap.FiniteGapEnergySummable σ L hL Λ)
      (hGPS : ∀ Λ : Finset ℤ, 0 < FiniteGap.finiteGapPartition σ L hL Λ (hGS Λ))
      (hGFS : ∀ Λ : Finset ℤ, FiniteGap.finiteGapPartition σ L hL Λ (hGS Λ) < ⊤)
      (hGP : ∀ Λ : Finset ℤ, FiniteGap.FiniteGapEnergySummable β L hL Λ)
      (hGPP : ∀ Λ : Finset ℤ, 0 < FiniteGap.finiteGapPartition β L hL Λ (hGP Λ))
      (hGFP : ∀ Λ : Finset ℤ, FiniteGap.finiteGapPartition β L hL Λ (hGP Λ) < ⊤),
    let νSF := fun N => fourierLaw σ L hL N (hES N) (hPS N) (hFS N)
    let νPF := fun N => fourierLaw β L hL N (hEP N) (hPP N) (hFP N)
    let νSG := fun Λ => FiniteGap.finiteGapLaw σ L hL Λ (hGS Λ) (hGPS Λ) (hGFS Λ)
    let νPG := fun Λ => FiniteGap.finiteGapLaw β L hL Λ (hGP Λ) (hGPP Λ) (hGFP Λ)
    let ZSF := fun N => (fourierPartition σ L hL N (hES N)).toReal /
      freePartition S hS L hL (modes N)
    let ZPF := fun N => (fourierPartition β L hL N (hEP N)).toReal /
      freePartition S hS L hL (modes N)
    let ZSG := fun Λ => (FiniteGap.finiteGapPartition σ L hL Λ (hGS Λ)).toReal /
      freePartition S hS L hL Λ
    let ZPG := fun Λ => (FiniteGap.finiteGapPartition β L hL Λ (hGP Λ)).toReal /
      freePartition S hS L hL Λ
    ∃ (μS μP : Measure (SmoothPeriodic L)) (fS fP : (ℤ → ℂ) → ℝ),
      IsProbabilityMeasure μS ∧ IsProbabilityMeasure μP ∧
      (∀ N, IsProbabilityMeasure (νSF N) ∧ IsProbabilityMeasure (νPF N)) ∧
      (∀ Λ, IsProbabilityMeasure (νSG Λ) ∧ IsProbabilityMeasure (νPG Λ)) ∧
      Measurable fS ∧ Measurable fP ∧
      (∀ᵐ x ∂γF, 0 < fS x ∧ 0 < fP x) ∧
      Integrable fS γF ∧ Integrable fP γF ∧
      let ZS : ℝ := ∫ x, fS x ∂γF
      let M : ℝ := ∫ u, Real.exp (-G u) ∂μS
      0 < ZS ∧ Integrable (fun u => Real.exp (-G u)) μS ∧ 0 < M ∧
      μS = (ENNReal.ofReal ZS)⁻¹ •
        γ.withDensity (fun u => ENNReal.ofReal (fS (smoothFourierCoefficients L u))) ∧
      μP = (ENNReal.ofReal M)⁻¹ •
        μS.withDensity (fun u => ENNReal.ofReal (Real.exp (-G u))) ∧
      -- This ae identity on actual fields defines the product density on the Gaussian
      -- coordinate law without inventing inverse Fourier behavior off its source domain.
      (∀ᵐ u ∂γ, fP (smoothFourierCoefficients L u) =
        Real.exp (-G u) * fS (smoothFourierCoefficients L u)) ∧
      (∫ x, fP x ∂γF) = ZS * M ∧
      μP.map (smoothFourierCoefficients L) = (ENNReal.ofReal (ZS * M))⁻¹ •
        γF.withDensity (fun x => ENNReal.ofReal (fP x)) ∧
      (∀ N, Integrable (likelihood σ σ L hL N (hES N)) γF ∧
        Integrable (likelihood β σ L hL N (hEP N)) γF) ∧
      Tendsto (fun N => ∫ x, |likelihood σ σ L hL N (hES N) x - fS x| ∂γF)
        atTop (𝓝 0) ∧
      Tendsto (fun N => ∫ x, |likelihood β σ L hL N (hEP N) x - fP x| ∂γF)
        atTop (𝓝 0) ∧
      Tendsto ZSF atTop (𝓝 ZS) ∧ Tendsto ZPF atTop (𝓝 (ZS * M)) ∧
      (∀ Λs : ℕ → Finset ℤ, Monotone Λs → (∀ n : ℤ, ∃ k, n ∈ Λs k) →
        Tendsto (fun k => ZSG (Λs k)) atTop (𝓝 ZS) ∧
        Tendsto (fun k => ZPG (Λs k)) atTop (𝓝 (ZS * M))) ∧
      -- All fixed Sobolev orders, with the genuine embedding of smooth fields.
      (∀ m : ℕ, ∀ H : BoundedContinuousFunction (PeriodicSobolev L m) ℝ,
        Tendsto (fun N => ∫ u, H (physicalSobolevEmbedding L hL m u) ∂νSF N)
          atTop (𝓝 (∫ u, H (physicalSobolevEmbedding L hL m u) ∂μS)) ∧
        Tendsto (fun N => ∫ u, H (physicalSobolevEmbedding L hL m u) ∂νPF N)
          atTop (𝓝 (∫ u, H (physicalSobolevEmbedding L hL m u) ∂μP)) ∧
        ∀ Λs : ℕ → Finset ℤ, Monotone Λs → (∀ n : ℤ, ∃ k, n ∈ Λs k) →
          Tendsto (fun k => ∫ u, H (physicalSobolevEmbedding L hL m u) ∂νSG (Λs k))
            atTop (𝓝 (∫ u, H (physicalSobolevEmbedding L hL m u) ∂μS)) ∧
          Tendsto (fun k => ∫ u, H (physicalSobolevEmbedding L hL m u) ∂νPG (Λs k))
            atTop (𝓝 (∫ u, H (physicalSobolevEmbedding L hL m u) ∂μP))) ∧
      -- Weighted laws live on the actual weighted space, and every pushforward is pinned.
      (∀ s : ℝ, 1 / 2 < s → s < 1 - 1 / p →
        ∃ (ρS ρP : Measure (GaussianHilbert S L s))
          (ρSF ρPF : ℕ → Measure (GaussianHilbert S L s))
          (ρSG ρPG : Finset ℤ → Measure (GaussianHilbert S L s)),
          IsProbabilityMeasure ρS ∧ IsProbabilityMeasure ρP ∧
          ρS.map (NlsGge.Probability.cmPhysicalCoefficients S L s) =
            μS.map (smoothFourierCoefficients L) ∧
          ρP.map (NlsGge.Probability.cmPhysicalCoefficients S L s) =
            μP.map (smoothFourierCoefficients L) ∧
          (∀ N, IsProbabilityMeasure (ρSF N) ∧ IsProbabilityMeasure (ρPF N) ∧
            (ρSF N).map (NlsGge.Probability.cmPhysicalCoefficients S L s) =
              (νSF N).map (smoothFourierCoefficients L) ∧
            (ρPF N).map (NlsGge.Probability.cmPhysicalCoefficients S L s) =
              (νPF N).map (smoothFourierCoefficients L)) ∧
          (∀ Λ, IsProbabilityMeasure (ρSG Λ) ∧ IsProbabilityMeasure (ρPG Λ) ∧
            (ρSG Λ).map (NlsGge.Probability.cmPhysicalCoefficients S L s) =
              (νSG Λ).map (smoothFourierCoefficients L) ∧
            (ρPG Λ).map (NlsGge.Probability.cmPhysicalCoefficients S L s) =
              (νPG Λ).map (smoothFourierCoefficients L)) ∧
          ∀ H : BoundedContinuousFunction (GaussianHilbert S L s) ℝ,
            Tendsto (fun N => ∫ x, H x ∂ρSF N) atTop (𝓝 (∫ x, H x ∂ρS)) ∧
            Tendsto (fun N => ∫ x, H x ∂ρPF N) atTop (𝓝 (∫ x, H x ∂ρP)) ∧
            ∀ Λs : ℕ → Finset ℤ, Monotone Λs → (∀ n : ℤ, ∃ k, n ∈ Λs k) →
              Tendsto (fun k => ∫ x, H x ∂ρSG (Λs k)) atTop (𝓝 (∫ x, H x ∂ρS)) ∧
              Tendsto (fun k => ∫ x, H x ∂ρPG (Λs k)) atTop (𝓝 (∫ x, H x ∂ρP))) ∧
      -- UI is a tail-integral statement because the reference measures vary with cutoff.
      (∀ q : ℝ, 0 < q →
        let w : SmoothPeriodic L → ℝ := fun u => Real.exp (q * |G u|)
        Integrable w μS ∧
        (∀ N, Integrable w (νSF N)) ∧ (∀ Λ, Integrable w (νSG Λ)) ∧
        (∃ C : ℝ, (∫ u, w u ∂μS) ≤ C ∧
          (∀ N, (∫ u, w u ∂νSF N) ≤ C) ∧ (∀ Λ, (∫ u, w u ∂νSG Λ) ≤ C)) ∧
        (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
          (∀ N, (∫ u in {u | R < w u}, w u ∂νSF N) ≤ ε) ∧
          (∀ Λ, (∫ u in {u | R < w u}, w u ∂νSG Λ) ≤ ε)))
    := @_root_.NlsGge.Specification.SP05Grand.fp05_holds p b hp hb σ hσ L hL P
end NlsGge.Signed.Periodic
end
end CP7FT_FP_05_2

section CP7FT_MO_01_2
noncomputable section
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Hierarchy.Positive NlsGge.Signed NlsGge.Signed.Periodic
open scoped ENNReal ContDiff
namespace NlsGge.Signed.Periodic.CP7MO01Probe
end NlsGge.Signed.Periodic.CP7MO01Probe
namespace NlsGge.InfiniteVolume.Moments
open NlsGge.Signed.Periodic.CP7FP01Probe NlsGge.Signed.Periodic.CP7MO01Probe
/-- Formal statement. -/
theorem _root_.CP7FinalTarget.MO_01_2 :
    -- (1) every admissible physical symbol: one constant `C_W` before `j` and `L`; finiteness before division
    (∀ (p b : ℝ), 2 < p → 0 < b → ∀ β : ℕ → ℝ, IsAdmissible p b β →
      ∃ CW : ℝ, 0 ≤ CW ∧
        ∀ (j : ℕ) (L : ℝ) (hL : 1 ≤ L) (μ : Measure (SmoothPeriodic L)),
          IsFourierCanonicalLimit β L (lt_of_lt_of_le one_pos hL) μ →
          chargeMeanExt j L μ < ⊤ ∧
          factorialWeight p b j / L * (chargeMeanExt j L μ).toReal ≤ CW * ((j : ℝ) + 1) ^ (p / 2 - 1)) ∧
    -- (2) one fixed convex reference `S` and finite polynomial support `0..m`: one constant for all correction
    --     coefficient vectors in a compact set (no sign or nonvanishing condition on any coefficient)
    (∀ (p b : ℝ), 2 < p → 0 < b → ∀ (σ : ℕ → ℝ) (BS η : ℝ), IsConvexReferenceWith p b σ BS η →
      ∀ (m : ℕ) (K : Set (Fin (m + 1) → ℝ)), IsCompact K →
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ a ∈ K, ∀ (j : ℕ) (L : ℝ) (hL : 1 ≤ L) (μ : Measure (SmoothPeriodic L)),
          IsFourierCanonicalLimit (correctedCoefficients σ m a) L (lt_of_lt_of_le one_pos hL) μ →
          chargeMeanExt j L μ < ⊤ ∧
          factorialWeight p b j / L * (chargeMeanExt j L μ).toReal ≤ C * ((j : ℝ) + 1) ^ (p / 2 - 1))
    := _root_.NlsGge.Signed.Periodic.FP06ChainD1.mo01_holds
end NlsGge.InfiniteVolume.Moments
end
end CP7FT_MO_01_2

section CP7FT_ST_01
noncomputable section
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Signed
open NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7FP01Probe
open scoped ENNReal
namespace NlsGge.Thermodynamic
theorem _root_.CP7FinalTarget.ST_01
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
        (𝓝 (μ.map (fun u : X => u.val))))
    := @_root_.NlsGge.Thermodynamic.st01_holds_P3 p b hp hb β hβ
end NlsGge.Thermodynamic
end
end CP7FT_ST_01

section CP7FT_ST_02
noncomputable section
open MeasureTheory Filter Topology NlsGge.InfiniteVolume
open NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7FP01Probe
namespace NlsGge.Thermodynamic
theorem _root_.CP7FinalTarget.ST_02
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
            atTop (𝓝 (∫ u : SmoothLocal, f u ∂(μ : Measure SmoothLocal)))
    := @_root_.NlsGge.Thermodynamic.ST02Conditional.st02_holds p b hp hb β hβ
end NlsGge.Thermodynamic
end
end CP7FT_ST_02

section CP7FT_SP_09
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
namespace NlsGge.Specification.SP09R1
/-- SP-09 (`thm:SP-09`, `04_specification_uniqueness.tex:591-624`).

Data: a family indexed by `ι` of standard Borel spaces `E i`, `V i`, real separable Hilbert spaces `H i`, probabilities `π i`,
Borel (Markov) kernels `Γ i`, Borel maps `Y i`, and C¹ scalars `F i`.  The common constants `T₀, K` (trace and root-covariance
bounds) and the common radius-bounds `Bd R` on `|F|` and `‖DF‖` are quantified BEFORE the family, as in "common finite bounds ...
throughout the family".  The hypotheses are exactly those listed in the source: (a) for `π`-a.e. `e` the conditional image is Gaussian
with `tr C_e ≤ T₀` and `‖C_e^{1/2}‖ ≤ K` (the latter as `‖C_e^{1/2}‖² = ‖C_e‖ = sup_{‖h‖≤1} C_e(h,h) ≤ K²`); (b) `F` continuously
Fréchet differentiable with the radius-`R` bounds; (c) `Z(e) ∈ (0,∞)` `π`-a.s.; (d) `‖Y‖` uniformly bounded in probability under `P`.
Conclusions: `‖Y‖` uniformly bounded in probability under `Λ`; `‖m‖` uniformly bounded in probability under `π`; `(P,Λ)` have a
uniform mutual absolute-continuity modulus (with the probability-measure facts as data, the SP-03/SP-05 device).  No `a₀, a₂`
hypothesis appears in the source lemma. -/
theorem _root_.CP7FinalTarget.SP_09
    (T₀ K : ℝ)
    (Bd : ℝ → ℝ)
    {ι : Type*} {E V H : ι → Type*}
    [∀ i, MeasurableSpace (E i)] [∀ i, StandardBorelSpace (E i)]
    [∀ i, MeasurableSpace (V i)] [∀ i, StandardBorelSpace (V i)]
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)] [∀ i, CompleteSpace (H i)]
    [∀ i, SecondCountableTopology (H i)] [∀ i, MeasurableSpace (H i)] [∀ i, BorelSpace (H i)]
    (π : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (π i)]
    (Γ : ∀ i, Kernel (E i) (V i)) [∀ i, IsMarkovKernel (Γ i)]
    (Y : ∀ i, E i × V i → H i) (hY : ∀ i, Measurable (Y i))
    (F : ∀ i, H i → ℝ) (hF : ∀ i, ContDiff ℝ 1 (F i))
    -- (a) conditional Gaussian image with trace and root-covariance bounds, π-a.e. exterior
    (hGauss : ∀ i, ∀ᵐ e ∂(π i),
      IsGaussian (conditionalImage (Γ i) (Y i) e) ∧
      (∃ (κ : Type) (b : HilbertBasis κ ℝ (H i)),
        ∑' k, ENNReal.ofReal (covarianceBilin (centeredImage (Γ i) (Y i) e) (b k) (b k)) ≤ ENNReal.ofReal T₀) ∧
      (∀ h : H i, ‖h‖ ≤ 1 → covarianceBilin (centeredImage (Γ i) (Y i) e) h h ≤ K ^ 2))
    -- (b) common finite bounds on |F| and ‖DF‖ on every radius-R ball, throughout the family
    (hBd : ∀ (R : ℝ) (i : ι) (y : H i), ‖y‖ ≤ R → |F i y| ≤ Bd R ∧ ‖fderiv ℝ (F i) y‖ ≤ Bd R)
    -- (c) 0 < Z(e) < ∞ π-almost surely
    (hZ : ∀ i, ∀ᵐ e ∂(π i), 0 < normalizer (Γ i) (Y i) (F i) e ∧ normalizer (Γ i) (Y i) (F i) e < ⊤)
    -- (d) ‖Y‖ uniformly bounded in probability under P
    (hP : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ i,
      normalizedJoint (π i) (Γ i) (Y i) (F i) {z | R < ‖Y i z‖} < ENNReal.ofReal ε) :
    -- ‖Y‖ uniformly bounded in probability under Λ = π ⊗ Γ
    (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ i,
      replacementJoint (π i) (Γ i) {z | R < ‖Y i z‖} < ENNReal.ofReal ε) ∧
    -- ‖m(e)‖ uniformly bounded in probability under π
    (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ i,
      π i {e | R < ‖conditionalMean (Γ i) (Y i) e‖} < ENNReal.ofReal ε) ∧
    -- (P, Λ) have a uniform mutual absolute-continuity modulus
    (∃ (hPprob : ∀ i, IsProbabilityMeasure (normalizedJoint (π i) (Γ i) (Y i) (F i)))
       (hΛprob : ∀ i, IsProbabilityMeasure (replacementJoint (π i) (Γ i)))
       (ω : ℝ → ℝ),
      uniformMutualACWithProbabilityProofs
        (fun i => normalizedJoint (π i) (Γ i) (Y i) (F i)) (fun i => replacementJoint (π i) (Γ i))
        hPprob hΛprob ω)
    := @_root_.NlsGge.Specification.SP09R1.sp09_unconditional T₀ K Bd ι E V H _ _ _ _ _ _ _ _ _ _ π _ Γ _ Y hY F hF hGauss hBd hZ hP
end NlsGge.Specification.SP09R1
end CP7FT_SP_09

section CP7FT_SP_07
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace NlsGge.Specification
open NlsGge.InfiniteVolume NlsGge.Thermodynamic.GaussianLocalization
/-- thm:SP-07, first assertion: compactly supported Gevrey functions of fixed order `1<σ<p/2` with support
strictly inside `A` are dense in `H_{S,A}` (norm = intrinsic CM norm) at the unchanged radius `b`.
`T` is any auxiliary circle length whose cell contains `closure A`. -/
theorem _root_.CP7FinalTarget.SP_07 (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : NlsGge.Signed.IsConvexReference p b sc)
    (σ : ℝ) (hσ₁ : 1 < σ) (hσp : σ < p / 2)
    (A : Set ℝ) (hA : IsFiniteIntervalUnion A)
    (T : ℝ) (hT : 0 < T) (hAT : ∃ e : ℝ, closure A ⊆ Set.Ioo e (e + T)) :
    let S := NlsGge.Signed.evenSeries sc
    let hS : ∀ r, 0 < S r :=
      NlsGge.Signed.IsConvexReference.evenSeries_pos (lt_trans (by norm_num) hp) hsc
    ∀ h : ℝ → ℂ, SupportedCM S hS A T h →
      ∀ ε : ℝ, 0 < ε → ∃ φ : ℝ → ℂ, GevreyCoreFn σ A φ ∧
        intrinsicEnergy S hS T (fun x => h x - φ x) < ENNReal.ofReal ε
    := @_root_.NlsGge.Specification.gevrey_core_dense p b hp hb sc hsc σ hσ₁ hσp A hA T hT hAT
end NlsGge.Specification
end
end CP7FT_SP_07

section CP7FT_SP_07_3
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace NlsGge.Specification
open NlsGge.InfiniteVolume NlsGge.Thermodynamic.GaussianLocalization NlsGge.Probability NlsGge.Specification
/-- SP-07, second assertion (see statement.md for the English reading of every binder). -/
theorem _root_.CP7FinalTarget.SP_07_3 (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : NlsGge.Signed.IsConvexReference p b sc)
    (σ : ℝ) (hσ₁ : 1 < σ) (hσp : σ < p / 2) (s : ℝ)
    (r : CollaredRegion) (χ : r.CutoffData σ) (cell : r.AuxiliaryCellData χ)
    (c : SmoothField r.collarPatch)
    (ν₁ ν₂ : Measure (SmoothField r.interiorPatch))
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (μ₁ μ₂ : SmoothField r.interiorPatch)
    (h₁ : (c, μ₁) ∈ r.collarCompatibility) (h₂ : (c, μ₂) ∈ r.collarCompatibility)
    (G₀ : Measure (WeightedCircle (circleWeight hp hsc s) cell.period)) [IsGaussian G₀]
    (hcenter : ∀ L : WeightedCircle (circleWeight hp hsc s) cell.period →L[ℝ] ℝ, (∫ x, L x ∂G₀) = 0)
    (m₁ m₂ : WeightedCircle (circleWeight hp hsc s) cell.period) :
    let S := NlsGge.Signed.evenSeries sc
    let hS : ∀ r, 0 < S r :=
      NlsGge.Signed.IsConvexReference.evenSeries_pos (lt_trans (by norm_num) hp) hsc
    -- the two interior laws are carried by the admissible interiors over the common collar value
    (∀ᵐ v ∂ν₁, (c, v) ∈ r.admissibleCollarPairs χ cell (circleWeight hp hsc s)) →
    (∀ᵐ v ∂ν₂, (c, v) ∈ r.admissibleCollarPairs χ cell (circleWeight hp hsc s)) →
    -- common intrinsic centered covariance: Cameron-Martin space of `G₀` sits isometrically in `H_{S,A}`
    (∀ v : CameronMartinSpace G₀, ∃ f : ℝ → ℂ,
      SupportedCM S hS (cellInterior r cell.origin) cell.period f ∧
      (cameronMartinInclusion G₀ v : ℤ → ℂ) = cellFourierCoeff cell.period f ∧
      ‖v‖ ^ 2 = (intrinsicEnergy S hS cell.period f).toReal) →
    -- localized means lie in `X_{S,s,T}`, with coefficients `m_i`
    (m₁ : ℤ → ℂ) = periodicFourierCoeff cell.period (localizedField r χ cell c μ₁ h₁) →
    (m₂ : ℤ → ℂ) = periodicFourierCoeff cell.period (localizedField r χ cell c μ₂ h₂) →
    -- localized means are `S(D)`-harmonic in `A`
    GevreyHarmonic sc σ (cellInterior r cell.origin) (localizedField r χ cell c μ₁ h₁) →
    GevreyHarmonic sc σ (cellInterior r cell.origin) (localizedField r χ cell c μ₂ h₂) →
    -- the concatenated, cut-off image laws are the shifts of `G₀` by the localized means
    ν₁.map (localizedCoeffMap r χ cell (circleWeight hp hsc s) c) = G₀.map (fun x => m₁ + x) →
    ν₂.map (localizedCoeffMap r χ cell (circleWeight hp hsc s) c) = G₀.map (fun x => m₂ + x) →
    -- the interior laws are equivalent
    ν₁ ≪ ν₂ → ν₂ ≪ ν₁ →
    μ₁ = μ₂ ∧ m₁ = m₂ ∧ ν₁ = ν₂
    := @_root_.NlsGge.Specification.gevrey_harmonic_means_unique p b hp hb sc hsc σ hσ₁ hσp s r χ cell c ν₁ ν₂ _ _ μ₁ μ₂ h₁ h₂ G₀ _ hcenter m₁ m₂
end NlsGge.Specification
end
end CP7FT_SP_07_3

section CP7FT_NS_04_2
section
noncomputable section
open MeasureTheory Filter Topology NlsGge.InfiniteVolume
open NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7FP01Probe
namespace NlsGge.InfiniteVolume.Nls
/-- NS-04 with its binders discharged by proved producers: `hPeriodicFlow := actual_nls_flow_interface` and
`hST02` at `μ := canonicalStaticLaw p b hp hb β hβ` (ST-02 `canonical_smooth_weak_convergence` and
`canonicalStaticLaw_spec`). The approved statement is unchanged; this is a separate corollary. -/
theorem _root_.CP7FinalTarget.NS_04_2
    (p a b : ℝ) (β : ℕ → ℝ)
    (hp : 2 < p) (hb : 0 < b) (ha₀ : p / 2 < a) (ha₁ : a < p - 1)
    (hβ : NlsGge.Signed.IsAdmissible p b β) :
    let Φ : ℝ → canonicalDomain p a b → canonicalDomain p a b := flow p a b hp hb ha₀ ha₁
    (∀ (t : ℝ) (v : canonicalDomain p a b),
      (Φ t v).val = evaluate t (trajectory p a b v.val)) ∧
    Measurable (fun z : ℝ × canonicalDomain p a b => Φ z.1 z.2) ∧
    (∀ v : canonicalDomain p a b, Φ 0 v = v) ∧
    (∀ (s t : ℝ) (v : canonicalDomain p a b), Φ (s + t) v = Φ s (Φ t v)) ∧
    (∀ v : canonicalDomain p a b, IsSolution (trajectory p a b v.val)) ∧
    (∀ y θ : ℝ,
      (fun v : SmoothLocal => SmoothField.phaseRotate θ (SmoothField.translate y v)) ''
        canonicalDomain p a b = canonicalDomain p a b) ∧
    (∀ (t y θ : ℝ) (v : canonicalDomain p a b),
      ∃ w : canonicalDomain p a b,
        w.val = SmoothField.phaseRotate θ (SmoothField.translate y v.val) ∧
        (Φ t w).val = SmoothField.phaseRotate θ (SmoothField.translate y (Φ t v).val)) ∧
    (∀ t : ℝ, (NlsGge.Thermodynamic.canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal).map (fun v : SmoothLocal => evaluate t (trajectory p a b v)) = (NlsGge.Thermodynamic.canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal))
    := @_root_.NlsGge.InfiniteVolume.Nls.flow_group_and_canonical_invariant_at_canonicalStaticLaw p a b β hp hb ha₀ ha₁ hβ
end NlsGge.InfiniteVolume.Nls
end
end
end CP7FT_NS_04_2

section CP7FT_PR_04_4
noncomputable section
namespace NlsGge.Pressure
open MeasureTheory NlsGge.Signed NlsGge.Signed.Periodic NlsGge.InfiniteVolume NlsGge.Pressure.MassAnchorConditional
open scoped ENNReal
/-- Formal statement. -/
theorem _root_.CP7FinalTarget.PR_04_4 (t : FiniteTiltParameters) (L : ℝ) (hL : 0 < L) :
    ∃ η' : ℝ, ∃ hη' : 0 < η',
    ∃ hadm : ∀ δ : ℝ, -η' < δ →
        IsConvexReference t.p t.b (physicalCorrection t.referenceCoefficients δ 0),
      let Z : (δ : ℝ) → -η' < δ → ℝ≥0∞ := fun δ hδ =>
        ∫⁻ u, ENNReal.ofReal (Real.exp
          (-NlsGge.Specification.SonnetBR3.relativeScalarTotal t.referenceCoefficients 0 0 L u.val.toFun))
          ∂(physicalGaussianLaw t.p t.b t.p_gt_two t.b_pos (physicalCorrection t.referenceCoefficients δ 0)
              (hadm δ hδ) L hL)
      -- (E1) the extended normalizer is positive and finite (before any real logarithm)
      (∀ (δ : ℝ) (hδ : -η' < δ), 0 < Z δ hδ ∧ Z δ hδ < ⊤) ∧
      -- (E2) it is the DEF-MASS-ANCHOR pressure of the admissible reference `S+δ` at zero mass shift
      (∀ (δ : ℝ) (hδ : -η' < δ), L⁻¹ * Real.log (Z δ hδ).toReal =
        massShiftGaussianPressure t.p t.b t.p_gt_two t.b_pos (physicalCorrection t.referenceCoefficients δ 0)
          (hadm δ hδ) L hL 0 le_rfl) ∧
      -- (E3) on the ray `δ ≥ 0` it is the ray partition function `Z^{S+δ}_{S+δ,L}` itself
      (∀ (δ : ℝ) (hδ : 0 ≤ δ), Z δ (lt_of_lt_of_le (neg_neg_of_pos hη') hδ) = massShiftPartition t L hL δ hδ) ∧
      -- (E4) `Q_{0,L}` is integrable under `μ_{S,L}`
      Integrable (fun u : SmoothPeriodic L => NlsGge.Hierarchy.Positive.periodCharge 0 L u.val.toFun)
        (massShiftFiniteLaw t L hL 0 le_rfl) ∧
      -- (E5) a local extension exists (non-vacuity of E6)
      (∃ F : ℝ → ℝ, ∀ (δ : ℝ) (hδ : -η' < δ), F δ = L⁻¹ * Real.log (Z δ hδ).toReal) ∧
      -- (E6) EVERY local extension agrees with `𝔞_L` on `[0,∞)` and has the ordinary derivative at `0`
      ∀ F : ℝ → ℝ, (∀ (δ : ℝ) (hδ : -η' < δ), F δ = L⁻¹ * Real.log (Z δ hδ).toReal) →
        (∀ (δ : ℝ) (hδ : 0 ≤ δ), F δ = massShiftGaussianPressure t.p t.b t.p_gt_two t.b_pos
          t.referenceCoefficients t.reference_convex L hL δ hδ) ∧
        HasDerivAt F (gaussianMassDensityFinite t L 0 -
          L⁻¹ * ∫ u, NlsGge.Hierarchy.Positive.periodCharge 0 L u.val.toFun
            ∂(massShiftFiniteLaw t L hL 0 le_rfl)) 0
    := @_root_.NlsGge.Pressure.mass_ray_pressure_local_extension t L hL
end NlsGge.Pressure
end
end CP7FT_PR_04_4

section CP7FT_IN_SPECTRAL_CONVEXITY
open Filter Set MeasureTheory
open NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.GKDefinitionDesign
namespace NlsGge.Signed.Periodic
/-- Finite-gap C¹ spectral convexity for the selected physical Birkhoff map, using the B6
clause of `actual_birkhoff_interface`. -/
theorem _root_.CP7FinalTarget.IN_SPECTRAL_CONVEXITY
    (u : PhysicalL2)
    (huSmooth : ∀ m : ℕ, SobolevSquareSummable m (physicalFourier u))
    (hfinite : {n : ℤ | actualGapLowerAllE02_38 u n < actualGapUpperAllE02_38 u n}.Finite)
    (H : ℝ → ℝ) (hH : ContDiff ℝ 1 H)
    (hconv : ConvexOn ℝ Set.univ H) :
    Integrable (fun l : ℝ => H l * actualGapHeightE02_38 u l) ∧
    Summable (fun n : ℤ => H ((n : ℝ) * Real.pi) * ‖physicalBirkhoff u n‖ ^ 2) ∧
    (∑' n : ℤ, H ((n : ℝ) * Real.pi) * ‖physicalBirkhoff u n‖ ^ 2) ≤
      (2 / Real.pi) * ∫ l : ℝ, H l * actualGapHeightE02_38 u l
    := @_root_.NlsGge.Signed.Periodic.convex_symbol_spectral_inequality_from_actual_birkhoff u huSmooth hfinite H hH hconv
end NlsGge.Signed.Periodic
end CP7FT_IN_SPECTRAL_CONVEXITY

section CP7FT_IN_SPECTRAL_CONVEXITY_3
open Filter Set MeasureTheory
open NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.GKDefinitionDesign
namespace NlsGge.Signed.Periodic
/-- Infinite-gap finite-approximation passage for the selected physical Birkhoff map. The two
actual-side convergence premises are retained verbatim; only the action identity is obtained from
the production IN-BIRKHOFF interface. -/
theorem _root_.CP7FinalTarget.IN_SPECTRAL_CONVEXITY_3
    (u : PhysicalL2)
    (H : ℝ → ℝ) (hH : ContDiff ℝ 1 H)
    (hconv : ConvexOn ℝ Set.univ H)
    (uApprox : ℕ → PhysicalL2)
    (hInfinite : ¬ {n : ℤ |
      actualGapLowerAllE02_38 u n < actualGapUpperAllE02_38 u n}.Finite)
    (hApproxSmooth : ∀ k : ℕ, ∀ m : ℕ,
      SobolevSquareSummable m (physicalFourier (uApprox k)))
    (hApproxFinite : ∀ k, {n : ℤ |
      actualGapLowerAllE02_38 (uApprox k) n < actualGapUpperAllE02_38 (uApprox k) n}.Finite)
    (hApproxTendsto : Tendsto uApprox atTop (nhds u))
    (hIntegral : Integrable
      (fun l : ℝ => H l * actualGapHeightE02_38 u l))
    (hActionSummable : Summable
      (fun n : ℤ => H ((n : ℝ) * Real.pi) * ‖physicalBirkhoff u n‖ ^ 2))
    (hIntegralTendsto : Tendsto
      (fun k => (2 / Real.pi) * ∫ l : ℝ,
        H l * actualGapHeightE02_38 (uApprox k) l)
      atTop
      (nhds ((2 / Real.pi) * ∫ l : ℝ,
        H l * actualGapHeightE02_38 u l)))
    (hActionTendsto : Tendsto
      (fun k => ∑' n : ℤ, H ((n : ℝ) * Real.pi) *
        ‖physicalBirkhoff (uApprox k) n‖ ^ 2)
      atTop
      (nhds (∑' n : ℤ, H ((n : ℝ) * Real.pi) *
        ‖physicalBirkhoff u n‖ ^ 2))) :
    (∑' n : ℤ, H ((n : ℝ) * Real.pi) *
        ‖physicalBirkhoff u n‖ ^ 2) ≤
      (2 / Real.pi) * ∫ l : ℝ,
        H l * actualGapHeightE02_38 u l
    := @_root_.NlsGge.Signed.Periodic.convex_symbol_spectral_inequality_limit_from_actual_birkhoff u H hH hconv uApprox hInfinite hApproxSmooth hApproxFinite hApproxTendsto hIntegral hActionSummable hIntegralTendsto hActionTendsto
end NlsGge.Signed.Periodic
end CP7FT_IN_SPECTRAL_CONVEXITY_3

section CP7FT_HI_13
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.Hierarchy NlsGge.Signed NlsGge.Signed.Periodic
open NlsGge.Signed.Periodic.CP7FP01Probe
open NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsR96 NlsGge.InfiniteVolume.Hierarchy.CP7HierarchyPeriodicR97
namespace NlsGge.InfiniteVolume.Hierarchy.CP7HI13Draft
theorem _root_.CP7FinalTarget.HI_13 :
    ∀ (c : ℕ → ℝ≥0) (cminus cplus : ℝ) (hcm : 0 < cminus) (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus),
    -- for every sequence of real periods tending to infinity
    (∀ (L : ℕ → ℝ) (hL : ∀ n, 0 < L n), Tendsto L atTop atTop →
      -- the actual laws Π_L are tight on 𝒞
      IsTightMeasureSet (Set.range fun n => hierarchyPeriodicPathLaw inBirkhoff_holds c cminus cplus hcm hc (L n) (hL n)) ∧
      -- every subsequential weak limit Π ...
      ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ P : Measure CompatiblePath, IsProbabilityMeasure P →
        (∀ F : BoundedContinuousFunction CompatiblePath ℝ,
          Tendsto (fun k => ∫ g, F g ∂(hierarchyPeriodicPathLaw inBirkhoff_holds c cminus cplus hcm hc (L (φ k)) (hL (φ k))))
            atTop (𝓝 (∫ g, F g ∂P))) →
        -- ... has marginal μ_β^∞ at every fixed finite-support time (ST-02 characterization of μ_β^∞)
        (∀ h : FiniteTimes,
          ∀ ν : (L : {L : ℝ // 0 < L}) → ProbabilityMeasure (SmoothPeriodic L.val),
            (∀ L : {L : ℝ // 0 < L}, IsFourierCanonicalLimit (positiveFactorialFour c) L.val L.property
              (ν L : Measure (SmoothPeriodic L.val))) →
            ∀ f : BoundedContinuousFunction SmoothLocal ℝ,
              Tendsto (fun L : {L : ℝ // 0 < L} =>
                ∫ u : SmoothPeriodic L.val, f u.val ∂(ν L : Measure (SmoothPeriodic L.val)))
                atTop (𝓝 (∫ v : SmoothLocal, f v ∂(P.map
                  (fun g => evaluateZero (shift h 0 g)))))) ∧
        -- ... is invariant under every fixed Θ_{h,y}
        (∀ (h : FiniteTimes) (y : ℝ), P.map (shift h y) = P) ∧
        -- ... and has Π(𝒢) = 1
        P mixedJetClass = 1) ∧
    -- E_{μ_β^∞} ρ_{2k}(u;x) ≤ C (k+1) (k!)^4, one constant independent of k, x
    (∃ C : ℝ, ∀ μ : ProbabilityMeasure SmoothLocal,
      (∀ ν : (L : {L : ℝ // 0 < L}) → ProbabilityMeasure (SmoothPeriodic L.val),
        (∀ L : {L : ℝ // 0 < L}, IsFourierCanonicalLimit (positiveFactorialFour c) L.val L.property
          (ν L : Measure (SmoothPeriodic L.val))) →
        ∀ f : BoundedContinuousFunction SmoothLocal ℝ,
          Tendsto (fun L : {L : ℝ // 0 < L} =>
            ∫ u : SmoothPeriodic L.val, f u.val ∂(ν L : Measure (SmoothPeriodic L.val)))
            atTop (𝓝 (∫ v : SmoothLocal, f v ∂(μ : Measure SmoothLocal)))) →
      ∀ (k : ℕ) (x : ℝ),
        ∫⁻ v, ENNReal.ofReal (NlsGge.Hierarchy.Positive.density k v.toFun x) ∂(μ : Measure SmoothLocal) ≤
          ENNReal.ofReal (C * ((k : ℝ) + 1) * ((k.factorial : ℝ) ^ 4)))
    := _root_.NlsGge.InfiniteVolume.Hierarchy.CP7HI13Draft.periodic_tightness_and_cluster_properties_concrete
end NlsGge.InfiniteVolume.Hierarchy.CP7HI13Draft
end
end CP7FT_HI_13

section CP7FT_HI_02
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.Hierarchy NlsGge.Signed NlsGge.Signed.Periodic
open NlsGge.Signed.Periodic.CP7FP01Probe
open NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsR96 NlsGge.InfiniteVolume.Hierarchy.CP7HierarchyPeriodicR97
namespace NlsGge.InfiniteVolume.Hierarchy.CP7HI13Draft
end NlsGge.InfiniteVolume.Hierarchy.CP7HI13Draft
namespace NlsGge.InfiniteVolume.Hierarchy.CP7HI02Draft
theorem _root_.CP7FinalTarget.HI_02 :
    ∀ (c : ℕ → ℝ≥0) (cminus cplus : ℝ) (hcm : 0 < cminus) (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus),
    ∀ (aH : ℝ), 2 < aH →
    ∀ (L : ℕ → ℝ) (hL : ∀ n, 0 < L n), Tendsto L atTop atTop →
    ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ P : Measure CompatiblePath, IsProbabilityMeasure P →
      (∀ F : BoundedContinuousFunction CompatiblePath ℝ,
        Tendsto (fun k => ∫ g, F g ∂(hierarchyPeriodicPathLaw inBirkhoff_holds c cminus cplus hcm hc (L (φ k)) (hL (φ k))))
          atTop (𝓝 (∫ g, F g ∂P))) →
      P (canonicalPathClass c aH) = 1
    := _root_.NlsGge.InfiniteVolume.Hierarchy.CP7HI02Draft.ae_mem_common_canonicalPathClass_concrete
end NlsGge.InfiniteVolume.Hierarchy.CP7HI02Draft
end
end CP7FT_HI_02

section CP7FT_HI_05
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.Hierarchy NlsGge.Signed NlsGge.Signed.Periodic
open NlsGge.Signed.Periodic.CP7FP01Probe
open NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsR96 NlsGge.InfiniteVolume.Hierarchy.CP7HierarchyPeriodicR97
namespace NlsGge.InfiniteVolume.Hierarchy.CP7HI13Draft
end NlsGge.InfiniteVolume.Hierarchy.CP7HI13Draft
namespace NlsGge.InfiniteVolume.Hierarchy.CP7HI02Draft
end NlsGge.InfiniteVolume.Hierarchy.CP7HI02Draft
namespace NlsGge.InfiniteVolume.Hierarchy.CP7HI05Draft
theorem _root_.CP7FinalTarget.HI_05 :
    ∀ (c : ℕ → ℝ≥0) (cminus cplus : ℝ) (hcm : 0 < cminus) (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus)
      (aH : ℝ) (haH : 2 < aH) (μ : ProbabilityMeasure SmoothLocal), IsHierarchyLineLaw c μ →
    -- the domain is Borel and carries μ_β^∞; 𝒯 and every Φ_h^H are Borel (asserted before any pushforward)
    MeasurableSet (canonicalDomain c aH) ∧
    (μ : Measure SmoothLocal) (canonicalDomain c aH)ᶜ = 0 ∧
    Measurable (trajectory c cminus cplus hcm hc aH haH) ∧
    (∀ h : FiniteTimes, Measurable (fun v => (action c cminus cplus hcm hc aH haH h v : SmoothLocal))) ∧
    -- (Φ_h^H)_# μ_β^∞ = μ_β^∞ for every finite-support h
    (∀ h : FiniteTimes,
      ((μ : Measure SmoothLocal).comap (Subtype.val : canonicalDomain c aH → SmoothLocal)).map
        (fun v => (action c cminus cplus hcm hc aH haH h v : SmoothLocal)) = μ) ∧
    -- every Borel probability on 𝒞 concentrated on 𝓗 is 𝒯 of its time-zero marginal
    (∀ Λ : Measure CompatiblePath, IsProbabilityMeasure Λ → Λ (canonicalPathClass c aH)ᶜ = 0 →
      Λ = trajectoryLaw c cminus cplus hcm hc aH haH (Λ.map evaluateZero)) ∧
    -- every canonical subsequential hierarchy law is 𝒯_# μ_β^∞
    (∀ (L : ℕ → ℝ) (hL : ∀ n, 0 < L n), Tendsto L atTop atTop →
      ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ P : ProbabilityMeasure CompatiblePath,
        (∀ F : BoundedContinuousFunction CompatiblePath ℝ,
          Tendsto (fun k => ∫ f, F f ∂(hierarchyPeriodicPathLaw inBirkhoff_holds c cminus cplus hcm hc (L (φ k)) (hL (φ k))))
            atTop (𝓝 (∫ f, F f ∂(P : Measure CompatiblePath)))) →
        (P : Measure CompatiblePath) = trajectoryLaw c cminus cplus hcm hc aH haH (μ : Measure SmoothLocal))
    := _root_.NlsGge.InfiniteVolume.Hierarchy.CP7HI05Draft.canonical_invariant_and_pathLaw_identified_concrete
end NlsGge.InfiniteVolume.Hierarchy.CP7HI05Draft
end
end CP7FT_HI_05

section CP7FT_HI_06
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.Hierarchy NlsGge.Signed NlsGge.Signed.Periodic
open NlsGge.Signed.Periodic.CP7FP01Probe
open NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsR96 NlsGge.InfiniteVolume.Hierarchy.CP7HierarchyPeriodicR97
namespace NlsGge.InfiniteVolume.Hierarchy.CP7HI13Draft
end NlsGge.InfiniteVolume.Hierarchy.CP7HI13Draft
namespace NlsGge.InfiniteVolume.Hierarchy.CP7HI02Draft
end NlsGge.InfiniteVolume.Hierarchy.CP7HI02Draft
namespace NlsGge.InfiniteVolume.Hierarchy.CP7HI05Draft
end NlsGge.InfiniteVolume.Hierarchy.CP7HI05Draft
namespace NlsGge.InfiniteVolume.Hierarchy.CP7HI06Draft
open CP7HI05Draft
theorem _root_.CP7FinalTarget.HI_06 :
    ∀ (c : ℕ → ℝ≥0) (cminus cplus : ℝ) (hcm : 0 < cminus) (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus)
      (aH : ℝ) (haH : 2 < aH) (μ : ProbabilityMeasure SmoothLocal), IsHierarchyLineLaw c μ →
    ∀ (L : ℕ → ℝ) (hL : ∀ n, 0 < L n), Tendsto L atTop atTop →
    -- Π_{L_n} ⇒ 𝒯_# μ_β^∞ on 𝒞 (whole sequence)
    (∀ F : BoundedContinuousFunction CompatiblePath ℝ,
      Tendsto (fun n => ∫ f, F f ∂(hierarchyPeriodicPathLaw inBirkhoff_holds c cminus cplus hcm hc (L n) (hL n))) atTop
        (𝓝 (∫ f, F f ∂(trajectoryLaw c cminus cplus hcm hc aH haH (μ : Measure SmoothLocal))))) ∧
    -- for every fixed finite J (read on any level m ≥ max J), the J-restricted laws converge weakly in
    -- C^∞_loc(ℝ^J × ℝ; ℂ) ≅ the J-masked level-m paths, to the restriction of the same limit (no J-dependent subsequence)
    (∀ (m : ℕ) (J : Finset (Fin (m + 1))) (G : BoundedContinuousFunction (LevelPath m) ℝ),
      Tendsto (fun n => ∫ f, G (restrictTimes m J f)
          ∂(hierarchyPeriodicPathLaw inBirkhoff_holds c cminus cplus hcm hc (L n) (hL n))) atTop
        (𝓝 (∫ f, G (restrictTimes m J f)
          ∂(trajectoryLaw c cminus cplus hcm hc aH haH (μ : Measure SmoothLocal)))))
    := _root_.NlsGge.InfiniteVolume.Hierarchy.CP7HI06Draft.periodicPathLaw_tendsto_concrete
end NlsGge.InfiniteVolume.Hierarchy.CP7HI06Draft
end
end CP7FT_HI_06

section CP7FT_IN_GAUSSIAN_JACOBIAN
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal
attribute [local instance] cmComplete
open NlsGge.Analysis.RegularizedDeterminant
namespace NlsGge.Probability.RamerJacobiProbe
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] (γ : Measure E) [IsGaussian γ]
end NlsGge.Probability.RamerJacobiProbe
namespace NlsGge.Signed.Periodic.GaussianJacobianProbe
open NlsGge.Probability NlsGge.Analysis.RegularizedDeterminant
end NlsGge.Signed.Periodic.GaussianJacobianProbe
namespace NlsGge.Signed.Periodic
open NlsGge.Probability NlsGge.Analysis.RegularizedDeterminant
open GaussianJacobianProbe
/-- Exact abstract source statement, thm:IN-GAUSSIAN-JACOBIAN, lines 603–622.
The data below describe only the manuscript carriers and its explicit hypotheses.
No Ramer conclusion, divergence approximation or determinant convergence is an input. -/
theorem _root_.CP7FinalTarget.IN_GAUSSIAN_JACOBIAN
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (e : E →L[ℝ] H1) (he : Function.Injective e)
    (q : ℤ → ℝ) (hq : ∀ n, 0 < q n)
    (γ : Measure E) [IsGaussian γ] [γ.IsOpenPosMeasure]
    (hproduct : γ.map (coefficients e) = NlsGge.Measure.countableComplexGaussian q)
    (hCM : ∀ h : CameronMartinSpace γ,
      Summable (fun n => q n * ‖coefficients e (cameronMartinInclusion γ h) n‖ ^ 2) ∧
      cameronMartinNormSq γ h =
        2 * ∑' n, q n * ‖coefficients e (cameronMartinInclusion γ h) n‖ ^ 2)
    (hi : IsHilbertSchmidt (cameronMartinInclusion γ))
    (P : ℕ → E →L[ℝ] E)
    (hPid : ∀ N, (P N).comp (P N) = P N)
    (hPsym : ∀ N, (P N).IsSymmetric)
    (hPcoord : ∀ N x n, coefficients e (P N x) n =
      if n ∈ NlsGge.Pilot.symmetricModes N then coefficients e x n else 0)
    (hPstrong : ∀ x, Tendsto (fun N => P N x) atTop (𝓝 x))
    (Q : ℕ → CameronMartinSpace γ →L[ℝ] CameronMartinSpace γ)
    (hQid : ∀ N, (Q N).comp (Q N) = Q N)
    (hQsym : ∀ N, (Q N).IsSymmetric)
    (hQincl : ∀ N h, cameronMartinInclusion γ (Q N h) = P N (cameronMartinInclusion γ h))
    (hQstrong : ∀ h, Tendsto (fun N => Q N h) atTop (𝓝 h))
    (T : E ≃ₜ E) (K Kinv : E → CameronMartinSpace γ)
    (hT : ∀ x, T x = x + cameronMartinInclusion γ (K x))
    (hTinv : ∀ x, T.symm x = x + cameronMartinInclusion γ (Kinv x))
    (hK : AnalyticOnNhd ℝ K Set.univ)
    (hKinv : AnalyticOnNhd ℝ Kinv Set.univ) :
    (∀ N, FiniteDimensional ℝ (LinearMap.range (P N).toLinearMap)) ∧
    ∃ D : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ),
      (∀ x, HilbertSchmidt.toCLM (D x) = (fderiv ℝ K x).comp (cameronMartinInclusion γ)) ∧
      (∀ x, HasFDerivAt
        (fun h : CameronMartinSpace γ => K (x + cameronMartinInclusion γ h))
        (HilbertSchmidt.toCLM (D x)) 0) ∧ Continuous D ∧
      (∀ x, IsUnit (1 + HilbertSchmidt.toCLM (D x))) ∧
      ∃ d : E → ℝ, RamerJacobiProbe.LocalGaussianDivergence γ K D Set.univ d ∧
        let J : E → ℝ := fun x =>
          |det2 (D x)| * Real.exp (-d x - cameronMartinNormSq γ (K x) / 2)
        γ.map T.symm = γ.withDensity (fun x => ENNReal.ofReal (J x)) ∧
        (∀ᵐ x ∂γ, 0 < J x) ∧ Integrable J γ ∧ (∫ x, J x ∂γ) = 1 ∧
        TendstoInMeasure γ (finiteDensity q (coefficients e) T P) atTop J
    := @_root_.NlsGge.Signed.Periodic.gaussian_jacobian_bridge E _ _ _ _ _ _ e he q hq γ _ _ hproduct hCM hi P hPid hPsym hPcoord hPstrong Q hQid hQsym hQincl hQstrong T K Kinv hT hTinv hK hKinv
end NlsGge.Signed.Periodic
end
end CP7FT_IN_GAUSSIAN_JACOBIAN

section CP7FT_NS_05
noncomputable section
open MeasureTheory Filter Topology NlsGge.InfiniteVolume
open NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7FP01Probe
namespace NlsGge.InfiniteVolume.Nls
theorem _root_.CP7FinalTarget.NS_05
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
              ∂((μ : Measure SmoothLocal).map (trajectory p a b))))
    := @_root_.NlsGge.InfiniteVolume.Nls.periodicPathLaw_tendsto_literal_approved p a b β hp hb ha₀ ha₁ hβ hPeriodicFlow μ hST02
end NlsGge.InfiniteVolume.Nls
end
end CP7FT_NS_05

section CP7FT_NS_09
noncomputable section
open scoped ENNReal NNReal Topology CompactlySupported
open MeasureTheory Filter NlsGge.InfiniteVolume
open NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7FP01Probe
namespace NlsGge.InfiniteVolume.Nls
theorem _root_.CP7FinalTarget.NS_09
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
          (μ : Measure SmoothLocal)
    := @_root_.NlsGge.InfiniteVolume.Nls.periodic_mixed_moments_tightness_and_cluster_literal_approved p a b β hp hb ha hap hβ hPeriodicFlow μ hST02
end NlsGge.InfiniteVolume.Nls
end
end CP7FT_NS_09

section CP7FT_NS_14
noncomputable section
open scoped ENNReal NNReal Topology CompactlySupported
open MeasureTheory Filter NlsGge.InfiniteVolume
open NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7FP01Probe
namespace NlsGge.InfiniteVolume.Nls
theorem _root_.CP7FinalTarget.NS_14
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
            bound < ⊤
    := @_root_.NlsGge.InfiniteVolume.Nls.cluster_rectangle_energy_bound_literal_approved p a b β hp hb ha hap hβ hPeriodicFlow μ hST02
end NlsGge.InfiniteVolume.Nls
end
end CP7FT_NS_14

section CP7FT_NS_05_2
section
noncomputable section
open scoped ENNReal NNReal Topology CompactlySupported
open MeasureTheory Filter Topology NlsGge.InfiniteVolume
open NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7FP01Probe
namespace NlsGge.InfiniteVolume.Nls
/-- NS-05 with every named Prop hypothesis discharged by a proved producer: the approved statement with
`hPeriodicFlow := actual_nls_flow_interface` and `μ := canonicalStaticLaw p b hp hb β hβ` (its `hST02` is
`canonical_smooth_weak_convergence`/`canonicalStaticLaw_spec`); the augmented-root inputs `hFP08`, `hMO14`, `hMO01` are
supplied by `canonical_nls_invariant`, `period_independent_derivative_moments`, `FP06ChainD1.mo01_holds`.
Nothing else is changed. -/
theorem _root_.CP7FinalTarget.NS_05_2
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
              ∂((μ : Measure SmoothLocal).map (trajectory p a b))))
    := @_root_.NlsGge.InfiniteVolume.Nls.periodicPathLaw_tendsto_at_canonicalStaticLaw p a b β hp hb ha₀ ha₁ hβ
end NlsGge.InfiniteVolume.Nls
end
end
end CP7FT_NS_05_2

section CP7FT_NS_09_2
section
noncomputable section
open scoped ENNReal NNReal Topology CompactlySupported
open MeasureTheory Filter Topology NlsGge.InfiniteVolume
open NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7FP01Probe
namespace NlsGge.InfiniteVolume.Nls
/-- NS-09 with every named Prop hypothesis discharged by a proved producer: the approved statement with
`hPeriodicFlow := actual_nls_flow_interface` and `μ := canonicalStaticLaw p b hp hb β hβ` (its `hST02` is
`canonical_smooth_weak_convergence`/`canonicalStaticLaw_spec`); the augmented-root inputs `hFP08`, `hMO14` are
supplied by `canonical_nls_invariant`, `period_independent_derivative_moments`.
Nothing else is changed. -/
theorem _root_.CP7FinalTarget.NS_09_2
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
          (μ : Measure SmoothLocal)
    := @_root_.NlsGge.InfiniteVolume.Nls.periodic_mixed_moments_tightness_and_cluster_at_canonicalStaticLaw p a b β hp hb ha hap hβ
end NlsGge.InfiniteVolume.Nls
end
end
end CP7FT_NS_09_2

section CP7FT_NS_14_2
section
noncomputable section
open scoped ENNReal NNReal Topology CompactlySupported
open MeasureTheory Filter Topology NlsGge.InfiniteVolume
open NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7FP01Probe
namespace NlsGge.InfiniteVolume.Nls
/-- NS-14 with every named Prop hypothesis discharged by a proved producer: the approved statement with
`hPeriodicFlow := actual_nls_flow_interface` and `μ := canonicalStaticLaw p b hp hb β hβ` (its `hST02` is
`canonical_smooth_weak_convergence`/`canonicalStaticLaw_spec`); the augmented-root inputs `hFP08`, `hMO01` are
supplied by `canonical_nls_invariant`, `FP06ChainD1.mo01_holds`.
Nothing else is changed. -/
theorem _root_.CP7FinalTarget.NS_14_2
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
            bound < ⊤
    := @_root_.NlsGge.InfiniteVolume.Nls.cluster_rectangle_energy_bound_at_canonicalStaticLaw p a b β hp hb ha hap hβ
end NlsGge.InfiniteVolume.Nls
end
end
end CP7FT_NS_14_2

section CP7FT_IN_MOMENTUM_TRACE
open MeasureTheory NlsGge.Pilot NlsGge.GKDefinitionDesign NlsGge.SpectralFoundations NlsGge.Signed.Periodic
open NlsGge.HierarchyRiccati.Core NlsGge.Birkhoff
open scoped ContDiff
noncomputable section
namespace NlsGge.Signed.Periodic.CP7MomentumTraceProbe
end NlsGge.Signed.Periodic.CP7MomentumTraceProbe
namespace NlsGge.Signed.Periodic
open CP7MomentumTraceProbe
/-- Formal statement. -/
theorem _root_.CP7FinalTarget.IN_MOMENTUM_TRACE :
    -- unit period, smooth (real-type defocusing pair (u, ū) is built into `realSlice`):
    (∀ (U : ℝ → ℂ) (hU : ContDiff ℝ ∞ U) (hper : Function.Periodic U 1),
      -- finite first odd moment and (2/π)∫(2λ)v = -Im∫₀¹ ū u_x
      Integrable (fun lam : ℝ => (2 * lam) * actualGapHeightE02_38 (smoothL2_38 U hU hper) lam) ∧
      (2 / Real.pi) * ∫ lam : ℝ, (2 * lam) * actualGapHeightE02_38 (smoothL2_38 U hU hper) lam =
        -momentumE02_38 U ∧
      -- -Im∫₀¹ ū u_x = Σ 2πn |Φ(u)_n|² (absolutely convergent)
      Summable (fun n : ℤ => 2 * Real.pi * (n : ℝ) * ‖physicalBirkhoff (smoothL2_38 U hU hper) n‖ ^ 2) ∧
      HasSum (fun n : ℤ => 2 * Real.pi * (n : ℝ) * ‖physicalBirkhoff (smoothL2_38 U hU hper) n‖ ^ 2)
        (-momentumE02_38 U)) ∧
    -- unit period, extension to H¹ (momentum -Im⟪u, u_x⟫ with the weak derivative; translation u(·+t))
    (∀ u : PhysicalL2, SobolevSquareSummable 1 (physicalFourier u) →
      Summable (fun n : ℤ => 2 * Real.pi * (n : ℝ) * ‖physicalBirkhoff u n‖ ^ 2) ∧
      HasSum (fun n : ℤ => 2 * Real.pi * (n : ℝ) * ‖physicalBirkhoff u n‖ ^ 2)
        (-(inner ℂ u (weakDerivative u)).im) ∧
      ∀ (t : ℝ) (n : ℤ), physicalBirkhoff (translateL2_38 t u) n =
        Complex.exp (-(2 * Real.pi * (n : ℝ) * t : ℝ) * Complex.I) * physicalBirkhoff u n) ∧
    -- physical period L: factors 2L/π, 2πn/L and phase e^{-2πint/L}
    (∀ (L : ℝ), 0 < L → ∀ u : SmoothPeriodic L,
      Integrable (fun lam : ℝ => (2 * lam) * physicalHeight L u lam) ∧
      (2 * L / Real.pi) * ∫ lam : ℝ, (2 * lam) * physicalHeight L u lam = -physicalMomentum L u ∧
      Summable (fun n : ℤ => 2 * Real.pi * (n : ℝ) / L * ‖physicalPhi L u n‖ ^ 2) ∧
      HasSum (fun n : ℤ => 2 * Real.pi * (n : ℝ) / L * ‖physicalPhi L u n‖ ^ 2)
        (-physicalMomentum L u) ∧
      ∀ (t : ℝ) (n : ℤ), physicalPhi L (CP7MomentumTraceProbe.periodTranslate L t u) n =
        Complex.exp (-(2 * Real.pi * (n : ℝ) * t / L : ℝ) * Complex.I) * physicalPhi L u n)
    := _root_.NlsGge.Signed.Periodic.odd_momentum_trace
end NlsGge.Signed.Periodic
end
end CP7FT_IN_MOMENTUM_TRACE

section CP7FT_FP_06
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction ContDiff
namespace NlsGge.Signed.Periodic
open NlsGge.Signed NlsGge.Pilot NlsGge.GKDefinitionDesign NlsGge.SpectralFoundations NlsGge.Signed.Periodic.FiniteGap NlsGge.Hierarchy.Positive
open NlsGge.Pilot (symmetricModes) in
/-- Domain witness: the complete charge series converges at every Fourier-plane field of `P_N`. -/
def FourierEnergySummable (β : ℕ → ℝ) (L : ℝ) (N : ℕ) : Prop :=
  ∀ z : (symmetricModes N) → ℂ, Summable (fun j : ℕ =>
    β j * periodCharge j L (fourierPartial L N (extZeroFun (symmetricModes N) z)))
open NlsGge.Pilot (symmetricModes) in
/-- Fourier partition `∫ e^{-E_{S,L}(P_N)} ∏_{|n|≤N} d²z_n` (extended until finiteness is proved). -/
def fourierPartition (β : ℕ → ℝ) (L : ℝ) (N : ℕ) (_hE : FourierEnergySummable β L N) : ℝ≥0∞ :=
  ∫⁻ z : (symmetricModes N) → ℂ, ENNReal.ofReal (Real.exp
    (-NlsGge.Signed.chargeEnergy β (fun j =>
      periodCharge j L (fourierPartial L N (extZeroFun (symmetricModes N) z)))))
open NlsGge.Pilot (symmetricModes) in
/-- Normalized planar coordinate measure of the Fourier ensemble, on its positive finite domain. -/
def fourierCoordinateMeasure (β : ℕ → ℝ) (L : ℝ) (N : ℕ) (hE : FourierEnergySummable β L N)
    (_hpos : 0 < fourierPartition β L N hE) (_hfin : fourierPartition β L N hE < ⊤) :
    Measure ((symmetricModes N) → ℂ) :=
  (fourierPartition β L N hE)⁻¹ • (volume.withDensity fun z => ENNReal.ofReal (Real.exp
    (-NlsGge.Signed.chargeEnergy β (fun j =>
      periodCharge j L (fourierPartial L N (extZeroFun (symmetricModes N) z))))))
open NlsGge.Pilot (symmetricModes) in
/-- Relative Fourier normalizer `Z^F_{S;S,L,N} = Z^F_{S,L,N}/∏_{|n|≤N}(π/S(2πn/L))`. -/
def fourierRelNorm (σ : ℕ → ℝ) (L : ℝ) (N : ℕ) (hE : FourierEnergySummable σ L N) : ℝ :=
  (fourierPartition σ L N hE).toReal /
    ∏ n ∈ symmetricModes N, (Real.pi / evenSeries σ (2 * Real.pi * n / L))
open NlsGge.Pilot (symmetricModes) in
/-- Lifted Fourier likelihood `f_{S;S,L,N}(x) = exp(-E_{S,L}(P_N x) + ∑_{|n|≤N} S(ξ_n)|x_n|²)` of the full
coefficient sequence `x` (physical orthonormal Fourier coefficients). -/
def fourierLikelihood (σ : ℕ → ℝ) (L : ℝ) (N : ℕ) (x : ℤ → ℂ) : ℝ :=
  Real.exp (-NlsGge.Signed.chargeEnergy σ (fun j => periodCharge j L (fourierPartial L N x)) +
    ∑ n ∈ symmetricModes N, evenSeries σ (2 * Real.pi * n / L) * ‖x n‖ ^ 2)
/-- `thm:FP-06`.  `H = 𝓔_s` in orthonormal physical Fourier coefficients; `Γ` is the Fourier Gaussian
`γ^F_{S,L}` carried by `H` (`Γ.map coeff = fourierCoordinateLaw`); `Ψ`, `Z`, `μ` exactly as FP-04. -/
theorem _root_.CP7FinalTarget.FP_06 (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ)
    (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L) (s : ℝ) (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p) :
    letI : Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ) :=
      ⟨IsConvexReference.evenSeries_pos (by linarith) hσ⟩
    let coeff : GaussianHilbert (evenSeries σ) L s → ℤ → ℂ :=
      NlsGge.Probability.cmPhysicalCoefficients (evenSeries σ) L s
    ∃ (Γ : Measure (GaussianHilbert (evenSeries σ) L s))
      (ℓ : GaussianHilbert (evenSeries σ) L s →L[ℝ] lp (fun _ : ℤ => ℂ) 2)
      (Ψ : GaussianHilbert (evenSeries σ) L s → GaussianHilbert (evenSeries σ) L s),
      IsProbabilityMeasure Γ ∧ Γ.map coeff = fourierCoordinateLaw (evenSeries σ) L ∧
      (∀ x n, (ℓ x : ℤ → ℂ) n = coeff x n) ∧ Measurable Ψ ∧
      (∀ z n, coeff (Ψ z) n = -((Real.sqrt L : ℂ)⁻¹ *
        NlsGge.Birkhoff.fourierSeq38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) (-n))) ∧
      let Rz : GaussianHilbert (evenSeries σ) L s → ℝ := fun z =>
        remainderLFP (evenSeries σ) L (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z))
      let Z : ℝ := ∫ z, Real.exp (-Rz z) ∂Γ
      let μ : Measure (GaussianHilbert (evenSeries σ) L s) :=
        Measure.map Ψ ((ENNReal.ofReal Z)⁻¹ • Γ.withDensity fun z => ENNReal.ofReal (Real.exp (-Rz z)))
      (∀ᵐ z ∂Γ, (∀ n : ℤ, IntervalIntegrable (fun x => (evenSeries σ (2 * x / L) - evenSeries σ (2 * Real.pi * n / L)) *
            actualGapHeightE02_38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) x) MeasureTheory.volume
          (actualGapLowerAllE02_38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) n)
          (actualGapUpperAllE02_38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) n)) ∧
        Summable (fun n : ℤ => |remainderTermFP (evenSeries σ) L
          (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) n|) ∧ 0 ≤ Rz z) ∧
      Integrable (fun z => Real.exp (-Rz z)) Γ ∧
      (AEMeasurable Rz Γ ∧ 0 < Z ∧ Z ≤ 1) ∧
      -- full charge series of every Fourier-plane field summable (genuine, before any totalized tsum)
      (∀ N : ℕ, ∀ x : GaussianHilbert (evenSeries σ) L s,
        Summable (fun j : ℕ => σ j * periodCharge j L (fourierPartial L N (coeff x)))) ∧
      -- Fourier ensembles: guards established first (finite, positive partitions; characterized embeddings)
      (∀ N : ℕ, ∃ hE : FourierEnergySummable σ L N,
        0 < fourierPartition σ L N hE ∧ fourierPartition σ L N hE < ⊤) ∧
      (∀ N : ℕ, ∃ e : ((NlsGge.Pilot.symmetricModes N) → ℂ) → GaussianHilbert (evenSeries σ) L s,
        ∀ z n, coeff (e z) n = extZeroFun (NlsGge.Pilot.symmetricModes N) z n) ∧
      -- relative normalizers and Fourier laws converge (to Z and μ), in H and in every H^m
      (∀ (hE : ∀ N, FourierEnergySummable σ L N)
          (hpos : ∀ N, 0 < fourierPartition σ L N (hE N))
          (hfin : ∀ N, fourierPartition σ L N (hE N) < ⊤)
          (e : ∀ N, ((NlsGge.Pilot.symmetricModes N) → ℂ) → GaussianHilbert (evenSeries σ) L s),
          (∀ N z n, coeff (e N z) n = extZeroFun (NlsGge.Pilot.symmetricModes N) z n) →
        Tendsto (fun N => fourierRelNorm σ L N (hE N)) atTop (𝓝 Z) ∧
        (∀ G : BoundedContinuousFunction (GaussianHilbert (evenSeries σ) L s) ℝ,
          Tendsto (fun N => ∫ x, G x ∂(Measure.map (e N)
              (fourierCoordinateMeasure σ L N (hE N) (hpos N) (hfin N))))
            atTop (𝓝 (∫ x, G x ∂μ))) ∧
        (∀ m : ℕ, 1 ≤ m → ∃ ιm : GaussianHilbert (evenSeries σ) L s →L[ℝ] PeriodicSobolev L m,
          (∀ x n, (show WeightedHilbert (physicalSobolevWeight L m) from ιm x) n = coeff x n) ∧
          ∀ G : BoundedContinuousFunction (PeriodicSobolev L m) ℝ,
            Tendsto (fun N => ∫ x, G (ιm x) ∂(Measure.map (e N)
                (fourierCoordinateMeasure σ L N (hE N) (hpos N) (hfin N))))
              atTop (𝓝 (∫ x, G (ιm x) ∂μ)))) ∧
      -- positive finite Borel likelihood, L¹(Γ) limit of the lifted Fourier likelihoods, μ = Z⁻¹ f Γ, equivalence
      (∃ f : GaussianHilbert (evenSeries σ) L s → ℝ, Measurable f ∧ (∀ᵐ x ∂Γ, 0 < f x) ∧
        Integrable f Γ ∧
        (∀ N : ℕ, Integrable (fun x => fourierLikelihood σ L N (coeff x)) Γ) ∧
        Tendsto (fun N : ℕ => ∫⁻ x, ENNReal.ofReal |fourierLikelihood σ L N (coeff x) - f x| ∂Γ)
          atTop (𝓝 0) ∧
        μ = (ENNReal.ofReal Z)⁻¹ • Γ.withDensity (fun x => ENNReal.ofReal (f x)) ∧
        ((ENNReal.ofReal Z)⁻¹ • Γ.withDensity (fun x => ENNReal.ofReal (f x))) ≪ Γ ∧
        Γ ≪ ((ENNReal.ofReal Z)⁻¹ • Γ.withDensity (fun x => ENNReal.ofReal (f x))))
    := @_root_.NlsGge.Signed.Periodic.FP06ChainD1.fp06_holds p b hp hb σ hσ L hL s hs1 hs2
end NlsGge.Signed.Periodic
end
end CP7FT_FP_06

section CP7FT_FP_03
open MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
namespace NlsGge.Signed.Periodic
end NlsGge.Signed.Periodic
open NlsGge.Pilot NlsGge.GKDefinitionDesign NlsGge.SpectralFoundations
open NlsGge.Hierarchy.Positive NlsGge.Signed
open scoped ENNReal
namespace NlsGge.Signed.Periodic.CP7PhysicalPeriodProbe
end NlsGge.Signed.Periodic.CP7PhysicalPeriodProbe
namespace NlsGge.Signed.Periodic
open CP7PhysicalPeriodProbe
/-- Physical spectral remainder `R_{S,L}`, expressed through the unit-period gap data of the unit class `w`:
`R_{S,L} = (2L/π) ∑ₙ ∫_{g_n^L}[S(2λ) - S(2πn/L)] v_L dλ`, `g_n^L = g_n/L`, `v_L(λ) = L⁻¹ v(Lλ)`, i.e.
`(2/(πL)) ∑ₙ ∫_{g_n}[S(2x/L) - S(2πn/L)] v(x) dx`. -/
def remainderL (S : ℝ → ℝ) (L : ℝ) (w : PhysicalL2) : ℝ :=
  ∑' n : ℤ, (2 / (Real.pi * L)) *
    ∫ x in (actualGapLowerAllE02_38 w n)..(actualGapUpperAllE02_38 w n),
      (S (2 * x / L) - S (2 * Real.pi * n / L)) * actualGapHeightE02_38 w x
/-- Orthonormal physical Fourier coefficients (`û_L(n)`) of the physical field with unit class `w`:
`û_L(n) = L^{-1/2} û_1(n)` and `fourierSeq38 w n = -û_1(-n)`. -/
def physicalCoeffs (L : ℝ) (w : PhysicalL2) : ℤ → ℂ :=
  fun n => -((Real.sqrt L : ℂ)⁻¹ * NlsGge.Birkhoff.fourierSeq38 w (-n))
open Filter Topology NlsGge.Pilot NlsGge.Sobolev38 NlsGge.Birkhoff NlsGge.InfiniteVolume NlsGge.Signed
open NlsGge.SpectralFoundations NlsGge.GKDefinitionDesign NlsGge.Hierarchy.Positive NlsGge.ThirdConsultation
open NlsGge.Signed.Periodic.CP7PhysicalPeriodProbe
/-- L² class of a smooth period-one field (the `L = 1` case of `unitL2`). -/
noncomputable def smoothL2One (u : SmoothPeriodic 1) : PhysicalL2 :=
  ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (smoothCircle 1 u)
/-- Physical spectral remainder of a smooth `L`-periodic field (DEF-SPECTRAL-REMAINDER):
`R_{S,L}(u) = (2L/π) ∑ₙ ∫_{g_{n,L}} [S(2λ) − S(2πn/L)] v_L(λ) dλ`, with the physical gap
`g_{n,L} = [gapLower, gapUpper]` and height `v_L = physicalHeight`. -/
noncomputable def physicalRemainder (S : ℝ → ℝ) (L : ℝ) (u : SmoothPeriodic L) : ℝ :=
  ∑' n : ℤ, (2 * L / Real.pi) * ∫ lam in (gapLower L u n)..(gapUpper L u n),
    (S (2 * lam) - S (2 * Real.pi * n / L)) * physicalHeight L u lam
def SpectralRemainderUnit {p b : ℝ} (hp : 2 < p) (_hb : 0 < b) {sc : ℕ → ℝ}
    (hS : IsConvexReference p b sc) {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p) : Prop :=
    -- (1) absolute convergence on 𝓕⁻¹𝓔_s and nonnegativity of R_S
    (∀ u : PhysicalL2,
      Summable (fun n : ℤ => (convexEWeight (by linarith) hS s).toFun (freq 1 n) *
        ‖fourierSeq38 u n‖ ^ 2) →
      (∀ n : ℤ, IntervalIntegrable (fun x : ℝ => (evenSeries sc (2 * x) - evenSeries sc (2 * Real.pi * n)) *
          actualGapHeightE02_38 u x) volume (actualGapLowerAllE02_38 u n) (actualGapUpperAllE02_38 u n)) ∧
      Summable (fun n : ℤ => |gapRemainderTermE02_38 (evenSeries sc) u n|) ∧
      0 ≤ ∑' n : ℤ, gapRemainderTermE02_38 (evenSeries sc) u n) ∧
    -- (2) continuity of R_S for the 𝓔_s topology (pulled back by 𝓕)
    (∀ u : PhysicalL2,
      Summable (fun n : ℤ => (convexEWeight (by linarith) hS s).toFun (freq 1 n) *
        ‖fourierSeq38 u n‖ ^ 2) →
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ v : PhysicalL2,
        Summable (fun n : ℤ => (convexEWeight (by linarith) hS s).toFun (freq 1 n) *
          ‖fourierSeq38 v n‖ ^ 2) →
        ∑' n : ℤ, (convexEWeight (by linarith) hS s).toFun (freq 1 n) *
          ‖fourierSeq38 (v - u) n‖ ^ 2 < δ →
        |∑' n : ℤ, gapRemainderTermE02_38 (evenSeries sc) v n -
          ∑' n : ℤ, gapRemainderTermE02_38 (evenSeries sc) u n| < ε) ∧
    -- (3) summand bound on every bounded H¹ set
    (∀ B : ℝ, ∃ C : ℝ, ∀ u : PhysicalL2,
      SobolevSquareSummable 1 (physicalFourier u) →
      ∑' n : ℤ, sobolevModeWeight 1 n * ‖physicalFourier u n‖ ^ 2 ≤ B ^ 2 →
      ∀ n : ℤ, |gapRemainderTermE02_38 (evenSeries sc) u n| ≤
        C * evenSeries sc (2 * Real.pi * n) * actualGapActionAllE02_38 u n *
          Real.rpow (japaneseBracket n) (2 / p - 2)) ∧
    -- (4) exact energy identity whenever the absolute energy is finite (field then lies in 𝓕⁻¹𝓔_s);
    --     (5) in particular for every Fourier-plane (trigonometric polynomial) and finite-gap field
    (∀ u : SmoothPeriodic 1,
      (Summable (fun j : ℕ => |sc j * periodCharge j 1 u.val.toFun|) ∨
        {n : ℤ | physicalFourier (smoothL2One u) n ≠ 0}.Finite ∨ finiteGap (smoothL2One u)) →
      Summable (fun j : ℕ => |sc j * periodCharge j 1 u.val.toFun|) ∧
      Summable (fun n : ℤ => (convexEWeight (by linarith) hS s).toFun (freq 1 n) *
        ‖fourierSeq38 (smoothL2One u) n‖ ^ 2) ∧
      Summable (fun n : ℤ => evenSeries sc (2 * Real.pi * n) *
        ‖physicalBirkhoff (smoothL2One u) n‖ ^ 2) ∧
      ∑' j : ℕ, sc j * periodCharge j 1 u.val.toFun =
        ∑' n : ℤ, evenSeries sc (2 * Real.pi * n) * ‖physicalBirkhoff (smoothL2One u) n‖ ^ 2 +
          ∑' n : ℤ, gapRemainderTermE02_38 (evenSeries sc) (smoothL2One u) n) 
/-- Physical-period transport of `thm:FP-03` (every clause, fixed `L > 0`; constants depend on `L`).
Weights are those of DEF-WEIGHTED at period `L`: `S(ξ)(1+ξ²)^{-s}`, `ξ = 2πn/L`; fields are unit classes `w`
of physical fields (`physicalCoeffs L w n = û_L(n)`); physical gaps/heights/actions are
`gapLower/gapUpper/physicalHeight/physicalAction` (unit data transported by `1/L`, `L⁻¹`, `‖Φ_L‖²`). -/
def SpectralRemainderPhysical {p b : ℝ} (hp : 2 < p) (_hb : 0 < b) {sc : ℕ → ℝ}
    (hS : IsConvexReference p b sc) {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p)
    (L : ℝ) (_hL : 0 < L) : Prop :=
    -- (1) absolute convergence on the weighted physical field space, nonnegativity of R_{S,L}
    (∀ w : PhysicalL2,
      Summable (fun n : ℤ => (convexSobolevWeight (by linarith) hS s).toFun (freq L n) *
        ‖physicalCoeffs L w n‖ ^ 2) →
      (∀ n : ℤ, IntervalIntegrable (fun x : ℝ => (evenSeries sc (2 * x / L) - evenSeries sc (2 * Real.pi * n / L)) *
          actualGapHeightE02_38 w x) volume (actualGapLowerAllE02_38 w n) (actualGapUpperAllE02_38 w n)) ∧
      Summable (fun n : ℤ => |(2 / (Real.pi * L)) *
        ∫ x in (actualGapLowerAllE02_38 w n)..(actualGapUpperAllE02_38 w n),
          (evenSeries sc (2 * x / L) - evenSeries sc (2 * Real.pi * n / L)) *
            actualGapHeightE02_38 w x|) ∧
      -- PHYSICAL-variable series for the general weighted `w` (established BEFORE its totalized sum is used):
      -- interval integrability, absolute summability, exact change-of-variables term identity (`x = Lλ`),
      -- equality of the physical sum with the unit-gap sum
      (∀ n : ℤ, IntervalIntegrable (fun lam : ℝ =>
          (evenSeries sc (2 * lam) - evenSeries sc (2 * Real.pi * n / L)) *
            (L⁻¹ * actualGapHeightE02_38 w (L * lam))) volume
          (actualGapLowerAllE02_38 w n / L) (actualGapUpperAllE02_38 w n / L)) ∧
      Summable (fun n : ℤ => |(2 * L / Real.pi) *
        ∫ lam in (actualGapLowerAllE02_38 w n / L)..(actualGapUpperAllE02_38 w n / L),
          (evenSeries sc (2 * lam) - evenSeries sc (2 * Real.pi * n / L)) *
            (L⁻¹ * actualGapHeightE02_38 w (L * lam))|) ∧
      (∀ n : ℤ, (2 * L / Real.pi) *
        ∫ lam in (actualGapLowerAllE02_38 w n / L)..(actualGapUpperAllE02_38 w n / L),
          (evenSeries sc (2 * lam) - evenSeries sc (2 * Real.pi * n / L)) *
            (L⁻¹ * actualGapHeightE02_38 w (L * lam)) =
        (2 / (Real.pi * L)) * ∫ x in (actualGapLowerAllE02_38 w n)..(actualGapUpperAllE02_38 w n),
          (evenSeries sc (2 * x / L) - evenSeries sc (2 * Real.pi * n / L)) *
            actualGapHeightE02_38 w x) ∧
      ∑' n : ℤ, (2 * L / Real.pi) *
        ∫ lam in (actualGapLowerAllE02_38 w n / L)..(actualGapUpperAllE02_38 w n / L),
          (evenSeries sc (2 * lam) - evenSeries sc (2 * Real.pi * n / L)) *
            (L⁻¹ * actualGapHeightE02_38 w (L * lam)) = remainderL (evenSeries sc) L w ∧
      0 ≤ remainderL (evenSeries sc) L w) ∧
    -- (2) continuity of R_{S,L} for the weighted topology
    (∀ w : PhysicalL2,
      Summable (fun n : ℤ => (convexSobolevWeight (by linarith) hS s).toFun (freq L n) *
        ‖physicalCoeffs L w n‖ ^ 2) →
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ v : PhysicalL2,
        Summable (fun n : ℤ => (convexSobolevWeight (by linarith) hS s).toFun (freq L n) *
          ‖physicalCoeffs L v n‖ ^ 2) →
        ∑' n : ℤ, (convexSobolevWeight (by linarith) hS s).toFun (freq L n) *
          ‖physicalCoeffs L (v - w) n‖ ^ 2 < δ →
        |remainderL (evenSeries sc) L v - remainderL (evenSeries sc) L w| < ε) ∧
    -- (3) summand bound on bounded H¹ sets, physical normalization (smooth physical fields)
    (∀ B : ℝ, ∃ C : ℝ, ∀ u : SmoothPeriodic L,
      SobolevSquareSummable 1 (physicalFourier (unitL2 L u)) →
      ∑' n : ℤ, sobolevModeWeight 1 n * ‖physicalFourier (unitL2 L u) n‖ ^ 2 ≤ B ^ 2 →
      ∀ n : ℤ, |(2 * L / Real.pi) * ∫ lam in (gapLower L u n)..(gapUpper L u n),
          (evenSeries sc (2 * lam) - evenSeries sc (2 * Real.pi * n / L)) * physicalHeight L u lam| ≤
        C * evenSeries sc (2 * Real.pi * n / L) * physicalAction L u n *
          Real.rpow (japaneseBracket n) (2 / p - 2)) ∧
    -- (3') the same bound on the FULL physical H¹ carrier (all unit classes `w` in H¹), with the transported
    -- physical gap `[g⁻/L, g⁺/L]`, height `v_L(λ) = L⁻¹ v(Lλ)` and action `‖Φ(w)_n‖²/L = ‖Φ_L(u)_n‖²`
    (∀ B : ℝ, ∃ C : ℝ, ∀ w : PhysicalL2,
      SobolevSquareSummable 1 (physicalFourier w) →
      ∑' n : ℤ, sobolevModeWeight 1 n * ‖physicalFourier w n‖ ^ 2 ≤ B ^ 2 →
      ∀ n : ℤ, |(2 * L / Real.pi) * ∫ lam in (actualGapLowerAllE02_38 w n / L)..(actualGapUpperAllE02_38 w n / L),
          (evenSeries sc (2 * lam) - evenSeries sc (2 * Real.pi * n / L)) *
            (L⁻¹ * actualGapHeightE02_38 w (L * lam))| ≤
        C * evenSeries sc (2 * Real.pi * n / L) * (‖physicalBirkhoff w n‖ ^ 2 / L) *
          Real.rpow (japaneseBracket n) (2 / p - 2)) ∧
    -- (4)-(5) exact energy identity for smooth fields (the carrier of the charges, DEF-GRADED-CHARGES)
    (∀ u : SmoothPeriodic L,
      (Summable (fun j : ℕ => |sc j * periodCharge j L u.val.toFun|) ∨
        {n : ℤ | smoothFourierCoefficients L u n ≠ 0}.Finite ∨ finiteGap (unitL2 L u)) →
      Summable (fun j : ℕ => |sc j * periodCharge j L u.val.toFun|) ∧
      Summable (fun n : ℤ => (convexSobolevWeight (by linarith) hS s).toFun (freq L n) *
        ‖physicalCoeffs L (unitL2 L u) n‖ ^ 2) ∧
      Summable (fun n : ℤ => evenSeries sc (2 * Real.pi * n / L) * physicalAction L u n) ∧
      -- the PHYSICAL remainder is a genuine series: interval integrability of every physical gap integrand,
      -- absolute summability of the physical terms, and exact term/sum transport to the unit-data series
      (∀ n : ℤ, IntervalIntegrable (fun lam : ℝ =>
          (evenSeries sc (2 * lam) - evenSeries sc (2 * Real.pi * n / L)) * physicalHeight L u lam)
          volume (gapLower L u n) (gapUpper L u n)) ∧
      Summable (fun n : ℤ => |(2 * L / Real.pi) * ∫ lam in (gapLower L u n)..(gapUpper L u n),
          (evenSeries sc (2 * lam) - evenSeries sc (2 * Real.pi * n / L)) * physicalHeight L u lam|) ∧
      (∀ n : ℤ, (2 * L / Real.pi) * ∫ lam in (gapLower L u n)..(gapUpper L u n),
          (evenSeries sc (2 * lam) - evenSeries sc (2 * Real.pi * n / L)) * physicalHeight L u lam =
        (2 / (Real.pi * L)) * ∫ x in (actualGapLowerAllE02_38 (unitL2 L u) n)..(actualGapUpperAllE02_38 (unitL2 L u) n),
          (evenSeries sc (2 * x / L) - evenSeries sc (2 * Real.pi * n / L)) *
            actualGapHeightE02_38 (unitL2 L u) x) ∧
      physicalRemainder (evenSeries sc) L u = remainderL (evenSeries sc) L (unitL2 L u) ∧
      ∑' j : ℕ, sc j * periodCharge j L u.val.toFun =
        ∑' n : ℤ, evenSeries sc (2 * Real.pi * n / L) * physicalAction L u n +
          physicalRemainder (evenSeries sc) L u)
/-- `thm:FP-03`: the unit-period statement and its exact physical-period transport for every `L > 0`. -/
theorem _root_.CP7FinalTarget.FP_03 {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {sc : ℕ → ℝ}
    (hS : IsConvexReference p b sc) {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p) :
    SpectralRemainderUnit hp hb hS hs1 hs2 ∧
      ∀ (L : ℝ) (hL : 0 < L), SpectralRemainderPhysical hp hb hS hs1 hs2 L hL
    := @_root_.NlsGge.Signed.Periodic.CP7FP03Probe.spectral_remainder_bound p b hp hb sc hS s hs1 hs2
end NlsGge.Signed.Periodic
end
end CP7FT_FP_03

section CP7FT_FP_12
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction ContDiff
namespace NlsGge.Signed.Periodic
open NlsGge.Signed NlsGge.Pilot NlsGge.GKDefinitionDesign NlsGge.SpectralFoundations NlsGge.Signed.Periodic.FiniteGap NlsGge.Hierarchy.Positive
/-- `V_{S,L}(P_N U) = ∑_j s_j R_{j,L}(P_N U)`, `R_{j,L} = Q_{2j,L} - ∫₀ᴸ |u^{(j)}|²` (DEF-SPECTRAL-REMAINDER),
for the finite Fourier field `P_N U = fourierPartial L N z` of the Gaussian coordinate sequence `z`
(`z ∼ fourierCoordinateLaw S L`, DEF-GAUSSIAN-WORD-SECTORS; only modes `|n| ≤ N` enter). -/
def nonlinearRemainderV (σ : ℕ → ℝ) (L : ℝ) (N : ℕ) (z : ℤ → ℂ) : ℝ :=
  ∑' j : ℕ, σ j * (periodCharge j L (fourierPartial L N z) -
    ∫ x in (0 : ℝ)..L, ‖iteratedDeriv j (fourierPartial L N z) x‖ ^ 2)
/-- `thm:FP-12`.  `C` depends only on `(p, b, B_S, η)`, uniformly in `S`, `L ≥ 1`, `N`. -/
theorem _root_.CP7FinalTarget.FP_12 (p b B_S η : ℝ) (hp : 2 < p) (hb : 0 < b)
    (hB : 0 < B_S) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ σ : ℕ → ℝ, (∀ j : ℕ, |σ j| ≤ B_S * factorialWeight p b j) →
        ∀ (hSη : ∀ r : ℝ, η * factorialSymbol p b r ≤ evenSeries σ r),
        ∀ L : ℝ, 1 ≤ L → ∀ N : ℕ,
          letI : Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ) :=
            ⟨fun ξ => lt_of_lt_of_le (mul_pos hη (lt_of_lt_of_le one_pos
              (factorialSymbol_one_le (b := b) (by linarith) ξ))) (hSη ξ)⟩
          IsProbabilityMeasure (fourierCoordinateLaw (evenSeries σ) L) ∧
          -- (i) GENUINE nonnegative absolute energy: pointwise summable, Gaussian-integrable, with the
          -- spectral-sector bound `E ∑|s_j|Q_{2j}(P_N U) ≤ (B_S/η)(2N+1) + C L` (established first)
          (∀ z : ℤ → ℂ, Summable (fun j : ℕ => |σ j| * periodCharge j L (fourierPartial L N z))) ∧
          Integrable (fun z => ∑' j : ℕ, |σ j| * periodCharge j L (fourierPartial L N z))
            (fourierCoordinateLaw (evenSeries σ) L) ∧
          ∫ z, (∑' j : ℕ, |σ j| * periodCharge j L (fourierPartial L N z))
              ∂(fourierCoordinateLaw (evenSeries σ) L) ≤ (B_S / η) * (2 * N + 1) + C * L ∧
          -- (ii) absolute quadratic part, expectation ≤ (B_S/η)(2N+1)
          (∀ z : ℤ → ℂ, Summable (fun j : ℕ => |σ j| *
            ∫ x in (0 : ℝ)..L, ‖iteratedDeriv j (fourierPartial L N z) x‖ ^ 2)) ∧
          Integrable (fun z => ∑' j : ℕ, |σ j| *
            ∫ x in (0 : ℝ)..L, ‖iteratedDeriv j (fourierPartial L N z) x‖ ^ 2)
            (fourierCoordinateLaw (evenSeries σ) L) ∧
          ∫ z, (∑' j : ℕ, |σ j| * ∫ x in (0 : ℝ)..L, ‖iteratedDeriv j (fourierPartial L N z) x‖ ^ 2)
              ∂(fourierCoordinateLaw (evenSeries σ) L) ≤ (B_S / η) * (2 * N + 1) ∧
          -- (iii) only now: the signed full energy and the sum of absolute remainders are integrable
          Integrable (fun z => ∑' j : ℕ, σ j * periodCharge j L (fourierPartial L N z))
            (fourierCoordinateLaw (evenSeries σ) L) ∧
          (∀ z : ℤ → ℂ, Summable (fun j : ℕ => |σ j * (periodCharge j L (fourierPartial L N z) -
            ∫ x in (0 : ℝ)..L, ‖iteratedDeriv j (fourierPartial L N z) x‖ ^ 2)|)) ∧
          Integrable (fun z => ∑' j : ℕ, |σ j * (periodCharge j L (fourierPartial L N z) -
            ∫ x in (0 : ℝ)..L, ‖iteratedDeriv j (fourierPartial L N z) x‖ ^ 2)|)
            (fourierCoordinateLaw (evenSeries σ) L) ∧
          Integrable (nonlinearRemainderV σ L N) (fourierCoordinateLaw (evenSeries σ) L) ∧
          |∫ z, nonlinearRemainderV σ L N z ∂(fourierCoordinateLaw (evenSeries σ) L)| ≤ C * L ∧
          ∃ hE : FourierEnergySummable σ L N,
            0 < fourierPartition σ L N hE ∧ fourierPartition σ L N hE < ⊤ ∧
            Real.exp (-(C * L)) ≤ fourierRelNorm σ L N hE) ∧
      (∀ (σ : ℕ → ℝ) (hσ : IsConvexReferenceWith p b σ B_S η),
        ∀ L : ℝ, 1 ≤ L → ∀ s : ℝ, 1 / 2 < s → s < 1 - 1 / p →
        letI : Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ) :=
          ⟨IsConvexReference.evenSeries_pos (by linarith) ⟨B_S, η, hσ⟩⟩
        let coeff : GaussianHilbert (evenSeries σ) L s → ℤ → ℂ :=
          NlsGge.Probability.cmPhysicalCoefficients (evenSeries σ) L s
        ∃ (Γ : Measure (GaussianHilbert (evenSeries σ) L s))
          (ℓ : GaussianHilbert (evenSeries σ) L s →L[ℝ] lp (fun _ : ℤ => ℂ) 2)
          (Ψ : GaussianHilbert (evenSeries σ) L s → GaussianHilbert (evenSeries σ) L s),
          IsProbabilityMeasure Γ ∧ Γ.map coeff = fourierCoordinateLaw (evenSeries σ) L ∧
          (∀ x n, (ℓ x : ℤ → ℂ) n = coeff x n) ∧ Measurable Ψ ∧
          (∀ z n, coeff (Ψ z) n = -((Real.sqrt L : ℂ)⁻¹ *
            NlsGge.Birkhoff.fourierSeq38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) (-n))) ∧
          let Rz : GaussianHilbert (evenSeries σ) L s → ℝ := fun z =>
            remainderLFP (evenSeries σ) L (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z))
          let Z : ℝ := ∫ z, Real.exp (-Rz z) ∂Γ
          (∀ᵐ z ∂Γ, (∀ n : ℤ, IntervalIntegrable (fun x => (evenSeries σ (2 * x / L) - evenSeries σ (2 * Real.pi * n / L)) *
                actualGapHeightE02_38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) x) MeasureTheory.volume
              (actualGapLowerAllE02_38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) n)
              (actualGapUpperAllE02_38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) n)) ∧
            Summable (fun n : ℤ => |remainderTermFP (evenSeries σ) L
              (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) n|) ∧ 0 ≤ Rz z) ∧
          Integrable (fun z => Real.exp (-Rz z)) Γ ∧
          Real.exp (-(C * L)) ≤ Z ∧ Z ≤ 1)
    := @_root_.NlsGge.Signed.Periodic.extensive_reference_partition_lower p b B_S η hp hb hB hη
end NlsGge.Signed.Periodic
end
end CP7FT_FP_12

section CP7FT_NS_02
noncomputable section
open scoped ENNReal NNReal Topology
open MeasureTheory Filter NlsGge.InfiniteVolume
namespace NlsGge.InfiniteVolume.Nls
theorem _root_.CP7FinalTarget.NS_02
    (p a b : ℝ) (β : ℕ → ℝ)
    (hp : 2 < p) (hb : 0 < b) (ha : p / 2 < a) (hap : a < p - 1)
    (hβ : NlsGge.Signed.IsAdmissible p b β) :
    ∀ P : MeasureTheory.ProbabilityMeasure SmoothNlsPath,
    (∃ L : ℕ → {r : ℝ // 0 < r},
        Tendsto (fun n => (L n).val) atTop atTop ∧
        Tendsto (fun n => periodicPathLaw p b hp hb β hβ (L n).val (L n).property) atTop (𝓝 P)) →
    (P : Measure SmoothNlsPath) (borelPathClass p a b) = 1
    := @_root_.NlsGge.InfiniteVolume.Nls.ae_mem_canonicalPathClass p a b β hp hb ha hap hβ
end NlsGge.InfiniteVolume.Nls
end
end CP7FT_NS_02

section CP7FT_PR_04
noncomputable section
namespace NlsGge.Pressure
open MeasureTheory NlsGge.Signed NlsGge.Hierarchy.Positive NlsGge.InfiniteVolume NlsGge.Signed.Periodic
open scoped ENNReal ContDiff
theorem _root_.CP7FinalTarget.PR_04 (t : FiniteTiltParameters) (L : ℝ) (hL : 0 < L) :
    ContDiff ℝ ∞ (fun θ : Fin t.d → ℝ => finitePeriodPressure' t θ L hL) ∧
    ∀ θ : Fin t.d → ℝ,
      (∀ ℓ : Fin t.d, Integrable (fun u : SmoothPeriodic L => periodCharge (t.indices ℓ) L u.val.toFun)
        (finiteTiltLaw' t θ L hL)) ∧
      (∀ v : Fin t.d → ℝ, MemLp (fun u : SmoothPeriodic L =>
        ∑ ℓ : Fin t.d, v ℓ * periodCharge (t.indices ℓ) L u.val.toFun) 2 (finiteTiltLaw' t θ L hL)) ∧
      (∀ ℓ : Fin t.d, HasDerivAt (fun s : ℝ => finitePeriodPressure' t (θ + s • Pi.single ℓ 1) L hL)
        (-(L⁻¹ * ∫ u, periodCharge (t.indices ℓ) L u.val.toFun ∂(finiteTiltLaw' t θ L hL))) 0) ∧
      (∀ v : Fin t.d → ℝ, iteratedDeriv 2 (fun s : ℝ => finitePeriodPressure' t (θ + s • v) L hL) 0 =
        L⁻¹ * ProbabilityTheory.variance (fun u : SmoothPeriodic L =>
          ∑ ℓ : Fin t.d, v ℓ * periodCharge (t.indices ℓ) L u.val.toFun) (finiteTiltLaw' t θ L hL))
    := @_root_.NlsGge.Pressure.finite_period_pressure_derivatives t L hL
end NlsGge.Pressure
end
end CP7FT_PR_04

section CP7FT_PR_08
noncomputable section
namespace NlsGge.Pressure
open MeasureTheory ProbabilityTheory Filter Topology NlsGge.Signed NlsGge.InfiniteVolume NlsGge.Signed.Periodic
open NlsGge.Specification
open scoped ENNReal
theorem _root_.CP7FinalTarget.PR_08 (t : FiniteTiltParameters)
    {additional : ℕ → ExteriorChoice} (F : ExteriorFamily additional)
    (A : SonnetBR3.AdmissibleExteriorFamily (SonnetBR3.sigmaStar t.p) F) :
    ∃ (G : ∀ k : ℕ, Set (SmoothField (F.choice k).region.collarPatch))
      (K : ∀ k : ℕ, Kernel ((Fin t.d → ℝ) × SmoothField (F.choice k).region.collarPatch)
        (SmoothField (F.choice k).region.interiorPatch))
      (hK : ∀ k, IsMarkovKernel (K k))
      (Kc : ∀ (k : ℕ) (i : {x // x ∈ (F.choice k).region.components}),
        Kernel ((Fin t.d → ℝ) × SmoothField (SP01R4.componentRegion i.1).collarPatch)
          (SmoothField (SP01R4.componentRegion i.1).interiorPatch))
      (hKc : ∀ k i, IsMarkovKernel (Kc k i)),
    ∀ k : ℕ,
      -- (1) one Borel collar set, full for the common local S-Gaussian class, independent of θ
      MeasurableSet (G k) ∧
      (∀ Q : Measure SmoothLocal, SP01R4.CommonLocalGaussianClass t.p_gt_two t.b_pos t.reference_convex Q →
        Q (SonnetBR3.restrictCollar (F.choice k) ⁻¹' (G k)ᶜ) = 0) ∧
      -- (2) on it, for every θ, strictly equivalent to q_A(c,·)
      (∀ θ : Fin t.d → ℝ, ∀ c ∈ G k,
        K k (θ, c) ≪ SonnetBR3.gaussianCollarKernel t.p_gt_two t.b_pos t.reference_convex (F.choice k).region c ∧
        SonnetBR3.gaussianCollarKernel t.p_gt_two t.b_pos t.reference_convex (F.choice k).region c ≪ K k (θ, c)) ∧
      -- (3) on it, continuous in θ for total variation
      (∀ c ∈ G k, ∀ θ : Fin t.d → ℝ,
        Tendsto (fun θ' => NlsGge.Probability.probabilityTV (K k (θ', c)) (K k (θ, c))) (𝓝 θ) (𝓝 0)) ∧
      -- (4) at every fixed θ: a version of the line conditional of μ^∞_{W_θ}, for the region and for each component,
      --     and the finite-union factorization a.s. under μ^∞_{W_θ}
      (∀ θ : Fin t.d → ℝ,
        @SonnetBR3.ExteriorIdentity (finiteTiltLineLaw t θ : Measure SmoothLocal) (F.choice k)
          ((K k).comap (fun c => (θ, c)) (measurable_const.prodMk measurable_id))
          (by haveI := hK k; infer_instance) ∧
        (∀ i : {x // x ∈ (F.choice k).region.components}, @SonnetBR3.ExteriorIdentity (finiteTiltLineLaw t θ : Measure SmoothLocal) (componentChoice (F.choice k) i)
          ((Kc k i).comap (fun c => (θ, c)) (measurable_const.prodMk measurable_id))
          (by haveI := hKc k i; infer_instance)) ∧
        ∀ᵐ u ∂(finiteTiltLineLaw t θ : Measure SmoothLocal),
          Measure.map (SP01R4.componentInteriorTuple (F.choice k).region)
              (K k (θ, SonnetBR3.restrictCollar (F.choice k) u)) =
            Measure.pi (fun i => Kc k i (θ, SmoothField.restrict
              (SP01R4.componentRegion_collar_le (F.choice k).region i.2) (SonnetBR3.restrictCollar (F.choice k) u)))) ∧
      -- (5) at every fixed θ: versions of the actual-circle-exterior conditionals of μ_{θ,L} (every sufficiently large
      --     period, every period cell containing the padded region), for the region and each component, and the
      --     factorization a.s. under μ_{θ,L}
      (∃ L₀ : ℝ, ∀ θ : Fin t.d → ℝ, ∀ (L : ℝ) (hL : 0 < L), L₀ ≤ L → ∀ o : ℝ,
        ((F.choice k).region.paddedPatch : Set ℝ) ⊆ Set.Ioo o (o + L) →
        (∀ f : SmoothField (F.choice k).region.interiorPatch → ℝ, Measurable f → (∃ C : ℝ, ∀ v, ‖f v‖ ≤ C) →
          ∀ g : SmoothPeriodic L → ℝ, Measurable[SP01R4.circleExteriorSigma (F.choice k) L o] g →
            (∃ C : ℝ, ∀ u, ‖g u‖ ≤ C) →
            ∫ u, g u * f (SonnetBR3.restrictInterior (F.choice k) u.val) ∂(finiteTiltLaw' t θ L hL) =
              ∫ u, g u * (∫ v, f v ∂(K k (θ, SonnetBR3.restrictCollar (F.choice k) u.val)))
                ∂(finiteTiltLaw' t θ L hL)) ∧
        (∀ i : {x // x ∈ (F.choice k).region.components},
          ∀ f : SmoothField (SP01R4.componentRegion i.1).interiorPatch → ℝ, Measurable f →
          (∃ C : ℝ, ∀ v, ‖f v‖ ≤ C) →
          ∀ g : SmoothPeriodic L → ℝ, Measurable[SP01R4.circleExteriorSigma (componentChoice (F.choice k) i) L o] g →
            (∃ C : ℝ, ∀ u, ‖g u‖ ≤ C) →
            ∫ u, g u * f (componentInterior (F.choice k) i u.val) ∂(finiteTiltLaw' t θ L hL) =
              ∫ u, g u * (∫ v, f v ∂(Kc k i (θ, componentCollar (F.choice k) i u.val)))
                ∂(finiteTiltLaw' t θ L hL)) ∧
        ∀ᵐ u ∂(finiteTiltLaw' t θ L hL),
          Measure.map (SP01R4.componentInteriorTuple (F.choice k).region)
              (K k (θ, SonnetBR3.restrictCollar (F.choice k) u.val)) =
            Measure.pi (fun i => Kc k i (θ, SmoothField.restrict
              (SP01R4.componentRegion_collar_le (F.choice k).region i.2)
                (SonnetBR3.restrictCollar (F.choice k) u.val))))
    := @_root_.NlsGge.Pressure.parameter_continuous_specification t additional F A
end NlsGge.Pressure
end
end CP7FT_PR_08

section CP7FT_PR_09
noncomputable section
namespace NlsGge.Pressure
open MeasureTheory Filter Topology NlsGge.Signed NlsGge.Hierarchy.Positive NlsGge.InfiniteVolume NlsGge.Signed.Periodic
open scoped ENNReal
theorem _root_.CP7FinalTarget.PR_09 (t : FiniteTiltParameters)
    (θs : ℕ → Fin t.d → ℝ) (θ : Fin t.d → ℝ) (hθ : Tendsto θs atTop (𝓝 θ))
    (P : ℕ → ProbabilityMeasure SmoothLocal)
    (hP : (∀ n, P n = finiteTiltLineLaw t (θs n)) ∨
      ∃ (L : ℕ → ℝ) (hL : ∀ n, 0 < L n), Tendsto L atTop atTop ∧
        ∀ n, P n = periodicTiltLineView t (θs n) (L n) (hL n)) :
    -- weak convergence on the local smooth field space
    (∀ f : BoundedContinuousFunction SmoothLocal ℝ,
      Tendsto (fun n => ∫ u, f u ∂(P n : Measure SmoothLocal)) atTop
        (𝓝 (∫ u, f u ∂(finiteTiltLineLaw t θ : Measure SmoothLocal)))) ∧
    -- every bounded patch: bounded Borel tests converge, and the marginals converge in total variation
    (∀ U : TopologicalSpace.Opens ℝ, Bornology.IsBounded (U : Set ℝ) →
      (∀ g : SmoothField U → ℝ, Measurable g → (∃ C : ℝ, ∀ x, |g x| ≤ C) →
        Tendsto (fun n => ∫ x, g x ∂(patchMarginal (P n) U : Measure (SmoothField U))) atTop
          (𝓝 (∫ x, g x ∂(patchMarginal (finiteTiltLineLaw t θ) U : Measure (SmoothField U))))) ∧
      Tendsto (fun n => NlsGge.Probability.probabilityTV (patchMarginal (P n) U : Measure (SmoothField U))
          (patchMarginal (finiteTiltLineLaw t θ) U : Measure (SmoothField U))) atTop (𝓝 0)) ∧
    -- every fixed local differential-polynomial test: integrable under every law, and its expectations converge
    (∀ O : LocalPolynomialObservable,
      (∀ n, Integrable O.eval (P n : Measure SmoothLocal)) ∧
      Integrable O.eval (finiteTiltLineLaw t θ : Measure SmoothLocal) ∧
      Tendsto (fun n => ∫ u, O.eval u ∂(P n : Measure SmoothLocal)) atTop
        (𝓝 (∫ u, O.eval u ∂(finiteTiltLineLaw t θ : Measure SmoothLocal))))
    := @_root_.NlsGge.Pressure.varying_parameter_local_tv_limit t θs θ hθ P hP
end NlsGge.Pressure
end
end CP7FT_PR_09

section CP7FT_PR_10
noncomputable section
namespace NlsGge.Pressure
open MeasureTheory NlsGge.Signed NlsGge.Hierarchy.Positive NlsGge.InfiniteVolume NlsGge.Signed.Periodic
open scoped ENNReal
theorem _root_.CP7FinalTarget.PR_10 (t : FiniteTiltParameters)
    (K : Set (Fin t.d → ℝ)) (hK : IsCompact K) :
    ∃ LK : ℝ, ∃ cK : ℝ, 0 < cK ∧
      ∀ (L : ℝ) (hL : 0 < L), LK ≤ L → ∀ θ ∈ K, ∀ v : Fin t.d → ℝ,
        cK * L * ∑ ℓ : Fin t.d, v ℓ ^ 2 ≤
          ProbabilityTheory.variance (fun u : SmoothPeriodic L =>
            ∑ ℓ : Fin t.d, v ℓ * periodCharge (t.indices ℓ) L u.val.toFun) (finiteTiltLaw' t θ L hL)
    := @_root_.NlsGge.Pressure.extensive_charge_variance_lower_bound t K hK
end NlsGge.Pressure
end
end CP7FT_PR_10

section CP7FT_ST_03
noncomputable section
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Signed
open NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7FP01Probe
namespace NlsGge.Thermodynamic
/-- ST-03, full-sequence weighted convergence.  Fix the convexifying precision `S = W + a₀ + a₂ r²` and the Gevrey
cutoff system defining `X_{S,s,loc}`.  (i) For every `1/2 < s < 1 - 1/p`: `μ_W^∞` gives probability one to (the image
in `Ω` of) `X_{S,s,loc}`; it has exactly one Borel lift to `X_{S,s,loc}`; and for every family of fixed-period
canonical laws and every family of their periodic-extension lifts to `X_{S,s,loc}`, the lifts converge weakly in
`X_{S,s,loc}` to that lift as the positive real period tends to infinity.  (ii) One measurable event of
`μ_W^∞`-probability one lies in `X_{S,s,loc}` for every `s` in that range simultaneously. -/
theorem _root_.CP7FinalTarget.ST_03
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ)
    (hβ : IsAdmissible p b β) :
    ∀ (a₀ a₂ : ℝ), 0 ≤ a₀ → 0 ≤ a₂ →
    ∀ (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
      (σ : ℝ), 1 < σ → σ < p / 2 →
    ∀ (sys : GevreyCutoffSystem σ),
    (∀ (s : ℝ), 1 / 2 < s → s < 1 - 1 / p →
      let X := LocalWeighted (evenSeries (physicalCorrection β a₀ a₂))
        (IsConvexReference.evenSeries_pos (lt_trans two_pos hp) hsc) s sys
      (canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal)
          (Set.range (fun u : X => u.val)) = 1 ∧
      (∃! lamInf : ProbabilityMeasure X,
        lamInf.map (fun u : X => u.val) = canonicalStaticLaw p b hp hb β hβ) ∧
      ∀ lamInf : ProbabilityMeasure X,
        lamInf.map (fun u : X => u.val) = canonicalStaticLaw p b hp hb β hβ →
      ∀ ν : (L : {L : ℝ // 0 < L}) → ProbabilityMeasure (SmoothPeriodic L.val),
        (∀ L : {L : ℝ // 0 < L},
          IsFourierCanonicalLimit β L.val L.property (ν L : Measure (SmoothPeriodic L.val))) →
      ∀ lam : {L : ℝ // 0 < L} → ProbabilityMeasure X,
        (∀ L : {L : ℝ // 0 < L}, (lam L).map (fun u : X => u.val) =
          (ν L).map (fun u : SmoothPeriodic L.val => u.val)) →
        Tendsto lam atTop (𝓝 lamInf)) ∧
    ∃ E : Set SmoothLocal, MeasurableSet E ∧
      (canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal) E = 1 ∧
      ∀ (s : ℝ), 1 / 2 < s → s < 1 - 1 / p →
        E ⊆ Set.range (fun u : LocalWeighted (evenSeries (physicalCorrection β a₀ a₂))
          (IsConvexReference.evenSeries_pos (lt_trans two_pos hp) hsc) s sys => u.val)
    := @_root_.NlsGge.Thermodynamic.canonical_weighted_weak_convergence p b hp hb β hβ
end NlsGge.Thermodynamic
end
end CP7FT_ST_03

section CP7FT_ST_04
noncomputable section
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Signed
open NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7FP01Probe
namespace NlsGge.Thermodynamic
/-- ST-04, fixed-window total variation.  For every bounded open interval `I = (x₀, x₁)`, and every family of
fixed-period canonical laws `μ_{W,L}`: (a) `sup_{A ∈ 𝓑(Ω_I)} |(r_I)_*μ_{W,L}(A) - (r_I)_*μ_W^∞(A)| → 0` as the
positive real period L → ∞; (b) the same holds for the restriction augmented by all endpoint derivatives
`(u^{(k)}(x₀), u^{(k)}(x₁))_{k ∈ ℕ}` (the source's "endpoints and their derivatives can be included"). -/
theorem _root_.CP7FinalTarget.ST_04
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ)
    (hβ : IsAdmissible p b β) :
    ∀ (x₀ x₁ : ℝ), x₀ < x₁ →
    ∀ ν : (L : {L : ℝ // 0 < L}) → ProbabilityMeasure (SmoothPeriodic L.val),
      (∀ L : {L : ℝ // 0 < L},
        IsFourierCanonicalLimit β L.val L.property (ν L : Measure (SmoothPeriodic L.val))) →
    let I : TopologicalSpace.Opens ℝ := ⟨Set.Ioo x₀ x₁, isOpen_Ioo⟩
    let rI : SmoothLocal → SmoothField I := SmoothField.restrict (le_top : I ≤ ⊤)
    let eI : SmoothLocal → SmoothField I × (ℕ → ℂ × ℂ) := fun u =>
      (rI u, fun k : ℕ => (iteratedDeriv k u.toFun x₀, iteratedDeriv k u.toFun x₁))
    Tendsto (fun L : {L : ℝ // 0 < L} =>
        NlsGge.Probability.probabilityTV
          ((ν L).map (fun u : SmoothPeriodic L.val => rI u.val) : Measure (SmoothField I))
          ((canonicalStaticLaw p b hp hb β hβ).map rI : Measure (SmoothField I)))
      atTop (𝓝 0) ∧
    Tendsto (fun L : {L : ℝ // 0 < L} =>
        NlsGge.Probability.probabilityTV
          ((ν L).map (fun u : SmoothPeriodic L.val => eI u.val) :
            Measure (SmoothField I × (ℕ → ℂ × ℂ)))
          ((canonicalStaticLaw p b hp hb β hβ).map eI : Measure (SmoothField I × (ℕ → ℂ × ℂ))))
      atTop (𝓝 0)
    := @_root_.NlsGge.Thermodynamic.canonical_local_tv_convergence p b hp hb β hβ
end NlsGge.Thermodynamic
end
end CP7FT_ST_04

section CP7FT_HI_03
section P3StmtDraftsHI03v2
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
namespace NlsGge.InfiniteVolume.Hierarchy
open NlsGge.InfiniteVolume
/--
`positiveFactorialFour c` with the proved admissibility term. -/
theorem _root_.CP7FinalTarget.HI_03 :
  ∀ (c : ℕ → ℝ≥0) (cminus cplus : ℝ) (hcm : 0 < cminus)
    (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) (aH : ℝ) (haH : 2 < aH),
    MeasurableSet (canonicalDomain c aH) ∧
    Measurable evaluateZero ∧
    Set.BijOn evaluateZero (canonicalPathClass c aH) (canonicalDomain c aH) ∧
    Measurable (trajectory c cminus cplus hcm hc aH haH) ∧
    (∀ v : canonicalDomain c aH, trajectory c cminus cplus hcm hc aH haH v ∈ canonicalPathClass c aH ∧
      evaluateZero (trajectory c cminus cplus hcm hc aH haH v) = v.val) ∧
    (∀ (f : CompatiblePath) (hf : f ∈ canonicalPathClass c aH),
      trajectory c cminus cplus hcm hc aH haH ⟨evaluateZero f, f, hf, rfl⟩ = f) ∧
    (∀ y : ℝ, SmoothField.translate y '' canonicalDomain c aH = canonicalDomain c aH) ∧
    (NlsGge.Thermodynamic.canonicalStaticLaw 4 1 (by norm_num) one_pos
        (NlsGge.InfiniteVolume.Hierarchy.CP7HierarchyPeriodicR97.positiveFactorialFour c)
        (NlsGge.InfiniteVolume.Hierarchy.CP7HierarchyPeriodicR97.p2_positiveFactorialFour_admissible
          c cminus cplus hcm hc) : Measure SmoothLocal)
      (canonicalDomain c aH) = 1
    := _root_.NlsGge.InfiniteVolume.Hierarchy.borel_domain_and_trajectory_inverse
end NlsGge.InfiniteVolume.Hierarchy
end
end P3StmtDraftsHI03v2
end CP7FT_HI_03

section CP7FT_NS_03
section P3StmtDraftsNS03
noncomputable section
open MeasureTheory Filter Topology NlsGge.InfiniteVolume
open NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7FP01Probe
namespace NlsGge.InfiniteVolume.Nls
/-- Formal statement. -/
theorem _root_.CP7FinalTarget.NS_03 :
  ∀ (p a b : ℝ) (β : ℕ → ℝ)
    (hp : 2 < p) (hb : 0 < b) (ha₀ : p / 2 < a) (ha₁ : a < p - 1)
    (hβ : NlsGge.Signed.IsAdmissible p b β),
    MeasurableSet (canonicalDomain p a b) ∧
    Set.InjOn (evaluate 0) (borelPathClass p a b) ∧
    Measurable (fun u : borelPathClass p a b =>
      (⟨evaluate 0 u.1, u.1, u.2, rfl⟩ : canonicalDomain p a b)) ∧
    Measurable (fun v : canonicalDomain p a b => trajectory p a b v.1) ∧
    (∀ v ∈ canonicalDomain p a b,
      trajectory p a b v ∈ borelPathClass p a b ∧ evaluate 0 (trajectory p a b v) = v) ∧
    (∀ u ∈ borelPathClass p a b, trajectory p a b (evaluate 0 u) = u) ∧
    (NlsGge.Thermodynamic.canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal)
      (canonicalDomain p a b) = 1
    := _root_.NlsGge.InfiniteVolume.Nls.borel_domain_and_trajectory_inverse
end NlsGge.InfiniteVolume.Nls
end
end P3StmtDraftsNS03
end CP7FT_NS_03

section CP7FT_SP_01
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace NlsGge.Specification.SonnetBR3
open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Hierarchy.Positive
variable {C V : Type*} [MeasurableSpace C] [MeasurableSpace V]
open NlsGge.Signed.Periodic NlsGge.Specification
end NlsGge.Specification.SonnetBR3
namespace NlsGge.Specification.SP01R4
open MeasureTheory
open scoped ENNReal NNReal
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.PositiveEnergy NlsGge.Signed
open NlsGge.Specification.SonnetBR3
open NlsGge.Signed.Periodic
/-- Formal statement. -/
theorem _root_.CP7FinalTarget.SP_01
    {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    (β : ℕ → ℝ) (hβ : IsAdmissible p b β) {a₀ a₂ : ℝ} (ha₀ : 0 ≤ a₀) (ha₂ : 0 ≤ a₂)
    (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
    {additional : ℕ → ExteriorChoice} (F : ExteriorFamily additional)
    (A : AdmissibleExteriorFamily (sigmaStar p) F) :
    -- (1) good collar sets: full measure in the common local class, and `0 < Z < ∞` on them
    (∀ k : ℕ,
      (∀ P : Measure SmoothLocal, CommonLocalGaussianClass hp hb hsc P →
        P ((restrictCollar (F.choice k)) ⁻¹'
          (physicalGoodCollarSet hp hb hsc (F.choice k).region (A.cutoff k) (A.cell k))ᶜ) = 0) ∧
      (∀ c ∈ physicalGoodCollarSet hp hb hsc (F.choice k).region (A.cutoff k) (A.cell k),
        0 < collarNormalizer (gaussianCollarKernel hp hb hsc (F.choice k).region)
              (fun c v => localScalarPotential (F.choice k).region (A.cutoff k) (A.cell k)
                (physicalWeight hp hsc) β a₀ a₂ (c, v)) c ∧
        collarNormalizer (gaussianCollarKernel hp hb hsc (F.choice k).region)
              (fun c v => localScalarPotential (F.choice k).region (A.cutoff k) (A.cell k)
                (physicalWeight hp hsc) β a₀ a₂ (c, v)) c < ⊤)) ∧
    -- (2) finite-circle conditional interior law, for every sufficiently large period
    (∀ k : ℕ, ∃ L₀ : ℝ, ∀ (L : ℝ) (hL : 0 < L), L₀ ≤ L → ∀ o : ℝ,
      ((F.choice k).region.paddedPatch : Set ℝ) ⊆ Set.Ioo o (o + L) →
      ∀ μ : Measure (SmoothPeriodic L), IsProbabilityMeasure μ →
        CP7FP01Probe.IsFourierCanonicalLimit β L hL μ →
        ∀ f : SmoothField (F.choice k).region.interiorPatch → ℝ, Measurable f →
          (∃ C : ℝ, ∀ v, ‖f v‖ ≤ C) →
        ∀ g : SmoothPeriodic L → ℝ, Measurable[circleExteriorSigma (F.choice k) L o] g →
          (∃ C : ℝ, ∀ u, ‖g u‖ ≤ C) →
          ∫ u, g u * f (restrictInterior (F.choice k) u.val) ∂μ =
            ∫ u, g u * (∫ v, f v ∂(physicalCollarKernel hp hb hsc (F.choice k).region
              (A.cutoff k) (A.cell k) (restrictCollar (F.choice k) u.val))) ∂μ) ∧
    -- (3) finite unions: the kernel is the product of the component interior kernels
    (∀ k : ℕ,
      ∀ (χc : ∀ i : {c // c ∈ (F.choice k).region.components},
            (componentRegion i.1).CutoffData (sigmaStar p))
        (cellc : ∀ i : {c // c ∈ (F.choice k).region.components},
            (componentRegion i.1).AuxiliaryCellData (χc i)),
      ∀ P : Measure SmoothLocal, CommonLocalGaussianClass hp hb hsc P →
        ∀ᵐ u ∂P,
          Measure.map (componentInteriorTuple (F.choice k).region)
              (physicalCollarKernel hp hb hsc (F.choice k).region (A.cutoff k) (A.cell k)
                (restrictCollar (F.choice k) u)) =
            Measure.pi (fun i : {c // c ∈ (F.choice k).region.components} =>
              physicalCollarKernel hp hb hsc (componentRegion i.1) (χc i) (cellc i)
                (SmoothField.restrict (componentRegion_collar_le (F.choice k).region i.2)
                  (restrictCollar (F.choice k) u)))) ∧
    -- (4), (5) one Borel set `G` of full measure for every law of the common class
    (∃ G : Set SmoothLocal, MeasurableSet G ∧
      (∀ P : Measure SmoothLocal, CommonLocalGaussianClass hp hb hsc P → P Gᶜ = 0) ∧
      -- all specified kernels preserve the given exterior on G
      (∀ k : ℕ, ∀ u ∈ G,
        ∀ᵐ v ∂(physicalFullFieldKernel hp hb hsc (F.choice k).region (A.cutoff k) (A.cell k) u),
          SmoothField.restrict (le_top : (F.choice k).region.exteriorPatch ≤ ⊤) v =
            SmoothField.restrict (le_top : (F.choice k).region.exteriorPatch ≤ ⊤) u) ∧
      -- Π_B Π_A (u,·) = Π_B (u,·) for A ⊂ B (B acts first, then A)
      (∀ j k : ℕ, (F.choice j).region.interior ⊆ (F.choice k).region.interior → ∀ u ∈ G,
        (physicalFullFieldKernel hp hb hsc (F.choice j).region (A.cutoff j) (A.cell j) ∘ₖ
          physicalFullFieldKernel hp hb hsc (F.choice k).region (A.cutoff k) (A.cell k)) u =
        physicalFullFieldKernel hp hb hsc (F.choice k).region (A.cutoff k) (A.cell k) u) ∧
      -- alternate collars, cutoffs, auxiliary circles for the same region: same full-field kernel on G
      (∀ j k : ℕ, (F.choice j).region.interior = (F.choice k).region.interior → ∀ u ∈ G,
        physicalFullFieldKernel hp hb hsc (F.choice j).region (A.cutoff j) (A.cell j) u =
        physicalFullFieldKernel hp hb hsc (F.choice k).region (A.cutoff k) (A.cell k) u))
    := @_root_.NlsGge.Specification.SP05Grand.sp01_holds p b hp hb β hβ a₀ a₂ ha₀ ha₂ hsc additional F A
end NlsGge.Specification.SP01R4
end
end CP7FT_SP_01

section CP7FT_SP_05
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace NlsGge.Specification.SonnetBR3
open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Hierarchy.Positive
variable {C V : Type*} [MeasurableSpace C] [MeasurableSpace V]
open NlsGge.Signed.Periodic NlsGge.Specification
end NlsGge.Specification.SonnetBR3
namespace NlsGge.Specification.SP05R1
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.PositiveEnergy NlsGge.Signed NlsGge.Signed.Periodic
open NlsGge.Specification NlsGge.Specification.SonnetBR3
open scoped Classical
end NlsGge.Specification.SP05R1
namespace NlsGge.Specification.SP05R1
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.PositiveEnergy NlsGge.Signed NlsGge.Signed.Periodic
open NlsGge.Specification NlsGge.Specification.SonnetBR3
open scoped Classical
section Conclusions
variable {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {β : ℕ → ℝ} {a₀ a₂ : ℝ}
  (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
  {additional : ℕ → ExteriorChoice} (F : ExteriorFamily additional)
end Conclusions
end NlsGge.Specification.SP05R1
namespace NlsGge.Specification.SP05R1
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.PositiveEnergy NlsGge.Signed NlsGge.Signed.Periodic
open NlsGge.Specification NlsGge.Specification.SonnetBR3
open scoped Classical
/--
Standing data (source :1-8, :790): `p > 2`, `b > 0`, admissible `β`, the convex auxiliary reference `S`
(`hsc`, `S = physicalCorrection β a₀ a₂`), the fixed countable exterior family `F` with admissibility data `A`.
Fixed shape data of the conditioning patches (`n`, lengths `len`, collar width `δ`, reference cutoff profiles
`χ₀ cell₀`) and of the targets (`m`, lengths `ℓ'`, padding `δ'`) are quantified BEFORE all constants.
First conjunct: line laws (`J`, `a ∈ (p/2, p-1)`, `M`, weight exponent `s = a/p`); second conjunct: canonical
laws (any `s ∈ (1/2, 1-1/p)`, all sufficiently large periods `L ≥ L₀`, every cell offset `o`).
Constants are `∃` AFTER `(J,a,M)` resp. `(s)` and BEFORE the family `Fam`, the placements and `L`, `o`
("independent of translation, separation, and sufficiently large period"). -/
theorem _root_.CP7FinalTarget.SP_05
    {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    (β : ℕ → ℝ) (hβ : IsAdmissible p b β) {a₀ a₂ : ℝ} (ha₀ : 0 ≤ a₀) (ha₂ : 0 ≤ a₂)
    (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
    {additional : ℕ → ExteriorChoice} (F : ExteriorFamily additional)
    (A : AdmissibleExteriorFamily (sigmaStar p) F)
    (n : ℕ) (len : Fin n → ℚ) (hlen : ∀ j, 0 < len j) (δ : ℚ) (hδ : 0 < δ)
    (χ₀ : ∀ j, (componentRegion (shapeInterval 0 (len j) δ)).CutoffData (sigmaStar p))
    (cell₀ : ∀ j, (componentRegion (shapeInterval 0 (len j) δ)).AuxiliaryCellData (χ₀ j))
    (m : ℕ) (ℓ' : Fin m → ℝ) (hℓ' : ∀ j, 0 < ℓ' j) (δ' : ℝ) (hδ' : 0 < δ') :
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
    := @_root_.NlsGge.Specification.SP05Grand.sp05_unconditional p b hp hb β hβ a₀ a₂ ha₀ ha₂ hsc additional F A n len hlen δ hδ χ₀ cell₀ m ℓ' hℓ' δ' hδ'
end NlsGge.Specification.SP05R1
end
end CP7FT_SP_05

section CP7FT_FP_16
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
open MeasureTheory NlsGge.Signed
open scoped ENNReal
namespace NlsGge.Signed.Periodic
/-- thm:FP-16.  `r`-fold convolution power of `b_{L,N}` is read as the image of the product measure
`Measure.pi (fun _ : Fin r => b_{L,N})` under `x ↦ ∑ᵢ xᵢ`.  The conclusions are the source's
measure inequalities, the finiteness of all moments `M_{d,L}`, and the real product-measure
integral bound with integrability. -/
theorem _root_.CP7FinalTarget.FP_16
    (p b B_S η : ℝ) (hp : 2 < p) (hb : 0 < b) (hB : 0 < B_S) (hη : 0 < η) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (sc : ℕ → ℝ), (∀ j : ℕ, |sc j| ≤ B_S * factorialWeight p b j) →
        (∀ r : ℝ, η * factorialSymbol p b r ≤ evenSeries sc r) →
        ∀ (L : ℝ), 1 ≤ L → ∀ N : ℕ,
          -- all moments of b_L are finite
          (∀ d : ℕ, covarianceMoment (evenSeries sc) L d ≠ ∞) ∧
          -- b_L ∗ b_L ≤ C₀ b_L
          (halfLineCovarianceMeasure (evenSeries sc) L ∗ halfLineCovarianceMeasure (evenSeries sc) L ≤
              ENNReal.ofReal C₀ • halfLineCovarianceMeasure (evenSeries sc) L) ∧
          ∀ r : ℕ, 1 ≤ r →
            -- b_{L,N}^{*r} ≤ C₀^{r-1} b_L   (b^{*r} := image of the product measure under the sum)
            ((Measure.pi (fun _ : Fin r => absoluteCovarianceMeasure (evenSeries sc) L N)).map
                (fun x : Fin r → ℝ => ∑ i, x i) ≤
              ENNReal.ofReal (C₀ ^ (r - 1)) • halfLineCovarianceMeasure (evenSeries sc) L) ∧
            -- ∫ (x₁+…+x_r)^d ∏ db_{L,N}(x_ℓ) ≤ C₀^{r-1} M_{d,L}, a finite real integral
            (∀ d : ℕ, ∃ hfin : covarianceMoment (evenSeries sc) L d < ⊤,
              Integrable (fun x : Fin r → ℝ => (∑ i, x i) ^ d)
                  (Measure.pi (fun _ : Fin r => absoluteCovarianceMeasure (evenSeries sc) L N)) ∧
                ∫ x, (∑ i, x i) ^ d ∂(Measure.pi (fun _ : Fin r =>
                    absoluteCovarianceMeasure (evenSeries sc) L N)) ≤
                  C₀ ^ (r - 1) * covarianceMomentRealOf hfin)
    := @_root_.NlsGge.Signed.Periodic.covariance_convolution_bound p b B_S η hp hb hB hη
end NlsGge.Signed.Periodic
end CP7FT_FP_16

section CP7FT_IN_HIERARCHY_NORMAL_FORM
open NlsGge.Pilot NlsGge.GKDefinitionDesign NlsGge.Sobolev38 NlsGge.Birkhoff
open NlsGge.Signed.Periodic
open scoped ContDiff
noncomputable section
namespace NlsGge.InfiniteVolume.Hierarchy.CP7NormalFormProbe
end NlsGge.InfiniteVolume.Hierarchy.CP7NormalFormProbe
namespace NlsGge.InfiniteVolume.Hierarchy
open CP7NormalFormProbe
/--
threshold `m₀` and functionals `F m : h^m → ℝ` (the transforms `z ↦ Q_{2j,L}(Φ_L⁻¹ z)`) such that for every `m ≥ m₀`:
(i) the SAME transported chart `Φ_L` sends every smooth `L`-periodic field into `h^m`;
(ii) `F m (Φ_L u) = Q_{2j,L}(u)` for every smooth `L`-periodic `u` (one chart for every `j`);
(iii) `F m` is the unique continuous functional on `h^m` with (ii) (source characterization, no invented values);
(iv) `F m` is real-analytic on `h^m`;
(v) `F m` depends only on the actions `|z_n|²` (equivalently: invariant under coordinatewise phase rotations);
(vi) the maps at different Sobolev orders agree on common elements. -/
theorem _root_.CP7FinalTarget.IN_HIERARCHY_NORMAL_FORM :
    ∀ (L : ℝ), 0 < L → ∀ j : ℕ, ∃ m₀ : ℕ, ∃ F : (m : ℕ) → SobolevCarrier38 (m : ℝ) → ℝ,
      ∀ m : ℕ, m₀ ≤ m →
        (∀ u : SmoothPeriodic L, ∃ z : SobolevCarrier38 (m : ℝ),
          (sequenceSobolevEmbed m z : ℤ → ℂ) = physicalPhi L u) ∧
        (∀ (u : SmoothPeriodic L) (z : SobolevCarrier38 (m : ℝ)),
          (sequenceSobolevEmbed m z : ℤ → ℂ) = physicalPhi L u →
            F m z = NlsGge.Hierarchy.Positive.periodCharge j L u.val.toFun) ∧
        (∀ G : SobolevCarrier38 (m : ℝ) → ℝ, Continuous G →
          (∀ (u : SmoothPeriodic L) (z : SobolevCarrier38 (m : ℝ)),
            (sequenceSobolevEmbed m z : ℤ → ℂ) = physicalPhi L u →
              G z = NlsGge.Hierarchy.Positive.periodCharge j L u.val.toFun) →
          G = F m) ∧
        AnalyticOnNhd ℝ (F m) Set.univ ∧
        (∀ z w : SobolevCarrier38 (m : ℝ),
          (∀ n : ℤ, ‖sequenceSobolevEmbed m z n‖ = ‖sequenceSobolevEmbed m w n‖) →
            F m z = F m w) ∧
        (∀ m' : ℕ, m ≤ m' → ∀ (z : SobolevCarrier38 (m : ℝ)) (z' : SobolevCarrier38 (m' : ℝ)),
          sequenceSobolevEmbed m' z' = sequenceSobolevEmbed m z → F m' z' = F m z)
    := _root_.NlsGge.InfiniteVolume.Hierarchy.periodic_charges_depend_on_actions
end NlsGge.InfiniteVolume.Hierarchy
end
end CP7FT_IN_HIERARCHY_NORMAL_FORM

section CP7FT_PB_14
open MeasureTheory
open scoped CompactlySupported ENNReal
namespace NlsGge.InfiniteVolume.Probability
/--
The Borel and Polish structure of locally finite positive measures on the line,
the countable rational piecewise-linear determining tests, and the Borel
absolute-continuity locus with its countable rational-open-set criterion.
-/
theorem _root_.CP7FinalTarget.PB_14 :
    Nonempty (PolishSpace LocalPositiveMeasure) ∧
    (∀ μ : LocalPositiveMeasure, μ.1.Regular) ∧
    (rationalPLTestSpace : Set (C_c(ℝ, ℝ))).Countable ∧
    (∀ m : ℕ, 1 ≤ m → ∃ ψ : C_c(ℝ, ℝ),
      ψ ∈ (rationalPLTestSpace : Set (C_c(ℝ, ℝ))) ∧
      (∀ x ∈ Set.Icc (-(m : ℝ)) (m : ℝ), ψ x = 1) ∧
      (∀ x : ℝ, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧
      tsupport ψ ⊆ Set.Icc (-(m : ℝ) - 1) ((m : ℝ) + 1)) ∧
    vagueTopology = coordinateTopology (rationalPLTestSpace : Set (C_c(ℝ, ℝ))) ∧
    MeasurableSet {μ : LocalPositiveMeasure | μ.1 ≪ (volume : Measure ℝ)} ∧
    (∀ μ : LocalPositiveMeasure,
      (μ.1 ≪ (volume : Measure ℝ) ↔
        ∀ m k : ℕ, 1 ≤ m → 1 ≤ k →
          ∃ ℓ : ℕ, 1 ≤ ℓ ∧
            ∀ F : Finset (ℚ × ℚ),
              rationalIntervalUnion F ⊆ Set.Ioo (-(m : ℝ)) (m : ℝ) →
              volume (rationalIntervalUnion F) < ENNReal.ofReal (1 / (ℓ : ℝ)) →
              μ.1 (rationalIntervalUnion F) ≤ ENNReal.ofReal (1 / (k : ℝ)))) ∧
    (∀ F : Finset (ℚ × ℚ),
      Measurable fun μ : LocalPositiveMeasure => μ.1 (rationalIntervalUnion F))
    := _root_.NlsGge.InfiniteVolume.Probability.polish_localPositiveMeasures_and_borel_ac
end NlsGge.InfiniteVolume.Probability
end CP7FT_PB_14

section CP7FT_FP_14
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction ContDiff
namespace NlsGge.Signed.Periodic.FP14Stmt
open NlsGge.Signed NlsGge.Hierarchy.Positive NlsGge.Pilot NlsGge.GKDefinitionDesign NlsGge.SpectralFoundations
open NlsGge.Signed.Periodic.FiniteGap
/-- `thm:FP-14`.  `H = GaussianHilbert S L s` is the weighted field space `𝓕⁻¹𝓔_s` in orthonormal physical Fourier
coefficients; `Γ` the full Fourier Gaussian on it; `χ` a continuous `[0,1]`-valued cutoff on `H²` equal to `1` on the
ball of radius `R` and `0` outside the ball of radius `2R`. -/
theorem _root_.CP7FinalTarget.FP_14 (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ)
    (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L) (s : ℝ) (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p)
    (R : ℝ) (hR : 0 < R) (χ : PeriodicSobolev L 2 → ℝ) (hχc : Continuous χ)
    (hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (hχ1 : ∀ x, ‖x‖ ≤ R → χ x = 1) (hχ0 : ∀ x, 2 * R < ‖x‖ → χ x = 0) :
    letI : Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ) :=
      ⟨IsConvexReference.evenSeries_pos (by linarith) hσ⟩
    let coeff : GaussianHilbert (evenSeries σ) L s → ℤ → ℂ :=
      NlsGge.Probability.cmPhysicalCoefficients (evenSeries σ) L s
    let PN : ℕ → GaussianHilbert (evenSeries σ) L s →L[ℝ] GaussianHilbert (evenSeries σ) L s := fun N =>
      weightedRealProjectionContinuous (NlsGge.Probability.cmPhysicalAmbientWeight (evenSeries σ) L s)
        (symmetricModes N)
    ∃ (Γ : Measure (GaussianHilbert (evenSeries σ) L s))
      (ι₂ : GaussianHilbert (evenSeries σ) L s →L[ℝ] PeriodicSobolev L 2)
      (ℓ : GaussianHilbert (evenSeries σ) L s →L[ℝ] lp (fun _ : ℤ => ℂ) 2)
      (Ψ : GaussianHilbert (evenSeries σ) L s → GaussianHilbert (evenSeries σ) L s),
      IsProbabilityMeasure Γ ∧ Γ.map coeff = fourierCoordinateLaw (evenSeries σ) L ∧
      (∀ x n, (show WeightedHilbert (physicalSobolevWeight L 2) from ι₂ x) n = coeff x n) ∧ (∀ x n, (ℓ x : ℤ → ℂ) n = coeff x n) ∧
      Measurable Ψ ∧
      -- Ψ z = Fourier coefficients of the physical field Φ_L⁻¹ z (unit class Φ_1⁻¹(√L z))
      (∀ z n, coeff (Ψ z) n = -((Real.sqrt L : ℂ)⁻¹ *
        NlsGge.Birkhoff.fourierSeq38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) (-n))) ∧
      let Rz : GaussianHilbert (evenSeries σ) L s → ℝ := fun z =>
        remainderLFP (evenSeries σ) L (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z))
      let Z : ℝ := ∫ z, Real.exp (-Rz z) ∂Γ
      let μ : Measure (GaussianHilbert (evenSeries σ) L s) :=
        Measure.map Ψ ((ENNReal.ofReal Z)⁻¹ • Γ.withDensity fun z => ENNReal.ofReal (Real.exp (-Rz z)))
      -- FP-02 bridge (before `planeEnergy`'s tsum is used): the full charge series converges on every Fourier plane
      (∀ (N : ℕ) (c : FourierChart.Modes N → ℂ),
        Summable fun j : ℕ => σ j * periodCharge j L (FourierChart.fourierChart L hL N c).val.toFun) ∧
      -- the finite Fourier expectations are genuine: the lifted likelihood and every tested integrand are Γ-integrable
      (∀ N : ℕ, Integrable (fun u => liftedLikelihood σ L hL N (coeff u)) Γ) ∧
      (∀ (G : BoundedContinuousFunction (GaussianHilbert (evenSeries σ) L s) ℝ) (N : ℕ),
        Integrable (fun u => G (PN N u) * χ (ι₂ (PN N u)) * liftedLikelihood σ L hL N (coeff u)) Γ) ∧
      -- source identification of the remainder and of the limit law (FP-04 rev2): the remainder series is a genuine
      -- nonnegative absolutely convergent sum of interval-integrable terms on Γ-almost every input, Rz is measurable,
      -- `0 < Z ≤ 1`, and μ is the weak limit of the guarded finite-gap laws along every increasing exhaustion
      (∀ᵐ z ∂Γ, (∀ n : ℤ, IntervalIntegrable (fun x => (evenSeries σ (2 * x / L) - evenSeries σ (2 * Real.pi * n / L)) *
            actualGapHeightE02_38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) x) volume
          (actualGapLowerAllE02_38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) n)
          (actualGapUpperAllE02_38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) n)) ∧
        Summable (fun n : ℤ => |remainderTermFP (evenSeries σ) L
          (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) n|) ∧ 0 ≤ Rz z) ∧
      (Integrable (fun z => Real.exp (-Rz z)) Γ ∧ AEMeasurable Rz Γ ∧ 0 < Z ∧ Z ≤ 1) ∧
      (∀ Λ : Finset ℤ, ∃ hE : FiniteGapEnergySummable σ L hL Λ,
        0 < finiteGapPartition σ L hL Λ hE ∧ finiteGapPartition σ L hL Λ hE < ⊤) ∧
      (∀ Λ : Finset ℤ, (∃ e : (Λ → ℂ) → GaussianHilbert (evenSeries σ) L s,
          ∀ z n, coeff (e z) n = extZeroFun Λ z n) ∧
        ∀ e : (Λ → ℂ) → GaussianHilbert (evenSeries σ) L s, (∀ z n, coeff (e z) n = extZeroFun Λ z n) →
          ∀ z n, coeff (Ψ (e z)) n = smoothFourierCoefficients L (finiteGapChart L hL Λ z) n) ∧
      (∀ Λ : ℕ → Finset ℤ, Monotone Λ → (∀ n : ℤ, ∃ k, n ∈ Λ k) →
        ∀ (hE : ∀ k, FiniteGapEnergySummable σ L hL (Λ k))
          (hpos : ∀ k, 0 < finiteGapPartition σ L hL (Λ k) (hE k))
          (hfin : ∀ k, finiteGapPartition σ L hL (Λ k) (hE k) < ⊤)
          (e : ∀ k, (Λ k → ℂ) → GaussianHilbert (evenSeries σ) L s),
          (∀ k z n, coeff (e k z) n = extZeroFun (Λ k) z n) →
        Tendsto (fun k => finiteGapRelNorm σ L hL (Λ k) (hE k)) atTop (𝓝 Z) ∧
        (∀ G : BoundedContinuousFunction (GaussianHilbert (evenSeries σ) L s) ℝ,
          Tendsto (fun k => ∫ x, G x ∂(Measure.map (fun z => Ψ (e k z))
              (finiteGapCoordinateMeasure σ L hL (Λ k) (hE k) (hpos k) (hfin k))))
            atTop (𝓝 (∫ x, G x ∂μ)))) ∧
      -- (a) bounded continuous tests on the weighted space
      (∀ G : BoundedContinuousFunction (GaussianHilbert (evenSeries σ) L s) ℝ,
        Tendsto (fun N : ℕ => ∫ u, G (PN N u) * χ (ι₂ (PN N u)) *
            liftedLikelihood σ L hL N (coeff u) ∂Γ) atTop
          (𝓝 (Z * ∫ u, G u * χ (ι₂ u) ∂μ))) ∧
      -- (b) bounded continuous tests on every fixed Sobolev space
      (∀ m : ℕ, 1 ≤ m → ∃ ιm : GaussianHilbert (evenSeries σ) L s →L[ℝ] PeriodicSobolev L m,
        (∀ x n, (show WeightedHilbert (physicalSobolevWeight L m) from ιm x) n = coeff x n) ∧
        ∀ G : BoundedContinuousFunction (PeriodicSobolev L m) ℝ,
          (∀ N : ℕ, Integrable (fun u => G (ιm (PN N u)) * χ (ι₂ (PN N u)) *
              liftedLikelihood σ L hL N (coeff u)) Γ) ∧
          Tendsto (fun N : ℕ => ∫ u, G (ιm (PN N u)) * χ (ι₂ (PN N u)) *
              liftedLikelihood σ L hL N (coeff u) ∂Γ) atTop
            (𝓝 (Z * ∫ u, G (ιm u) * χ (ι₂ u) ∂μ)))
    := @_root_.NlsGge.Signed.Periodic.localized_fourier_identification p b hp hb σ hσ L hL s hs1 hs2 R hR χ hχc hχ01 hχ1 hχ0
end NlsGge.Signed.Periodic.FP14Stmt
end
end CP7FT_FP_14
