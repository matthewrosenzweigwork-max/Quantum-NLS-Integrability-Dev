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
import NlsGge.InfiniteVolume.Hierarchy.TemporalRoots

-- ===== BEGIN hc_r99_proof.lean body =====
section P2Inline_r99
noncomputable section



end


/-! CP7 DEF-HI-PERIODIC-LAWS RAW-STAGE definition probe (hard-chain, round 77).
rev2 after Terra r67 (convention ACCEPTED; reality now PROVED before real storage).  Definitions and their supporting lemmas only; no `sorry`.
Proposed convention (packet statement.md, blocker 1): Sobolev order `m = j+1` (the IN-HIERARCHY-NORMAL-FORM threshold);
Wirtinger quotient `ω_{j,k}(z) = −(D e_k + i D(i e_k))/2 / z_k`, PROVED real (`rawWirtinger_im`) before being stored real, `D = fderiv` of the approved transform
`chargeTransform L j (j+1)` (= `Q_{2j,L} ∘ Φ_L^{-1}` on `h^{j+1}`); `0` at `z_k = 0` (source: "set the frequency to zero at
a zero coordinate"); stored REAL only after `rawWirtinger_im` (Terra r67).  Level `n` uses carriers `h^{n+1}`.
Raw stage only (registry "staged construction"): the path is `L²`-valued in the IN-HIERARCHY-NORMAL-FORM `invField`
normalization (`Φ⁻¹(√L z)`, the unit-circle class of `L u(L·)`); smooth pointwise packaging is IN-HIERARCHY-PERIODIC. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory NlsGge.Pilot NlsGge.GKDefinitionDesign NlsGge.Sobolev38 NlsGge.Birkhoff
open NlsGge.Signed.Periodic NlsGge.ThirdConsultation
open scoped ContDiff

namespace NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsRawProbe

open NlsGge.InfiniteVolume.Hierarchy

/-- the coordinate vector `c e_k` in `h^m` -/
def coordVec (m : ℕ) (k : ℤ) (c : ℂ) : SobolevCarrier38 (m : ℝ) :=
  carrierMk38 (m : ℝ) (Pi.single k c) (finiteSupport_mem_seqSobolev38 _ _
    ((Set.finite_singleton k).subset fun n hn => by
      by_contra h
      have h' : n ≠ k := h
      exact hn (by simp [Pi.single_apply, h'])))

theorem carrierCoe38_add' (r : ℝ) (x y : SobolevCarrier38 r) :
    carrierCoe38 r (x + y) = carrierCoe38 r x + carrierCoe38 r y := rfl

theorem carrierCoe38_rsmul (r : ℝ) (a : ℝ) (x : SobolevCarrier38 r) :
    carrierCoe38 r (a • x) = (a : ℂ) • carrierCoe38 r x := rfl

theorem coordVec_decomp (m : ℕ) (k : ℤ) (c : ℂ) :
    coordVec m k c = c.re • coordVec m k 1 + c.im • coordVec m k Complex.I := by
  apply carrierCoe38_injective
  rw [carrierCoe38_add', carrierCoe38_rsmul, carrierCoe38_rsmul]
  funext n
  simp only [coordVec, carrierCoe38_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  split_ifs
  · conv_lhs => rw [← Complex.re_add_im c]
    ring
  · simp

open scoped Classical in
/-- the Wirtinger quotient `−(∂H/∂z̄_k)/z_k`, `∂H/∂z̄_k = (D e_k + i D(i e_k))/2` (complex; `0` at `z_k = 0`) -/
def rawWirtinger (L : ℝ) (j : ℕ) (k : ℤ) (z : SobolevCarrier38 ((j + 1 : ℕ) : ℝ)) : ℂ :=
  if carrierCoe38 _ z k = 0 then 0 else
    -((((fderiv ℝ (NormalFormIdentification.chargeTransform L j (j + 1)) z (coordVec (j + 1) k 1) : ℝ) : ℂ) +
        Complex.I * ((fderiv ℝ (NormalFormIdentification.chargeTransform L j (j + 1)) z
          (coordVec (j + 1) k Complex.I) : ℝ) : ℂ)) / 2) / carrierCoe38 _ z k

/-- rotation invariance kills the derivative in the rotation direction `i z_k e_k` -/
theorem fderiv_rotation_eq_zero (L : ℝ) (j : ℕ) (k : ℤ) (z : SobolevCarrier38 ((j + 1 : ℕ) : ℝ)) :
    fderiv ℝ (NormalFormIdentification.chargeTransform L j (j + 1)) z
      (coordVec (j + 1) k (Complex.I * carrierCoe38 _ z k)) = 0 := by
  set F := NormalFormIdentification.chargeTransform L j (j + 1) with hF
  set a := carrierCoe38 _ z k with ha
  set A := coordVec (j + 1) k a
  set B := coordVec (j + 1) k (Complex.I * a)
  set γ : ℝ → SobolevCarrier38 ((j + 1 : ℕ) : ℝ) := fun θ => z + ((Real.cos θ - 1) • A + Real.sin θ • B) with hγ
  have hγ0 : γ 0 = z := by simp [hγ]
  have hγd : HasDerivAt γ B 0 := by
    have h := ((((Real.hasDerivAt_cos 0).sub_const 1).smul_const A).add
      ((Real.hasDerivAt_sin 0).smul_const B)).const_add z
    simp only [Real.sin_zero, Real.cos_zero, neg_zero, zero_smul, one_smul, zero_add] at h
    exact h
  have hconst : ∀ θ, F (γ θ) = F z := by
    intro θ
    refine NormalFormIdentification.chargeTransform_action L j (j + 1) (by omega) (by omega) _ _ fun n => ?_
    rw [sequenceSobolevEmbed_coe, sequenceSobolevEmbed_coe]
    simp only [hγ, carrierCoe38_add', carrierCoe38_rsmul, A, B, coordVec, carrierCoe38_mk, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split_ifs with hn
    · subst hn
      have e : carrierCoe38 _ z n + (((Real.cos θ - 1 : ℝ) : ℂ) * carrierCoe38 _ z n +
          ((Real.sin θ : ℝ) : ℂ) * (Complex.I * carrierCoe38 _ z n)) =
          Complex.exp ((θ : ℂ) * Complex.I) * carrierCoe38 _ z n := by
        rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast; ring
      rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    · simp
  have hFd : HasFDerivAt F (fderiv ℝ F z) z :=
    ((NormalFormIdentification.chargeTransform_analytic L j (j + 1) (by omega) z (Set.mem_univ _)).differentiableAt).hasFDerivAt
  have hcomp : HasDerivAt (fun θ => F (γ θ)) (fderiv ℝ F z B) 0 := by
    have hFd' : HasFDerivAt F (fderiv ℝ F z) (γ 0) := by rw [hγ0]; exact hFd
    exact hFd'.comp_hasDerivAt (0 : ℝ) hγd
  have hc0 : HasDerivAt (fun θ => F (γ θ)) 0 0 := by
    have e : (fun θ => F (γ θ)) = fun _ => F z := funext hconst
    rw [e]; exact hasDerivAt_const _ _
  exact hcomp.unique hc0

/-- **the Wirtinger quotient is real** -/
theorem rawWirtinger_im (L : ℝ) (j : ℕ) (k : ℤ) (z : SobolevCarrier38 ((j + 1 : ℕ) : ℝ)) :
    (rawWirtinger L j k z).im = 0 := by
  unfold rawWirtinger
  split_ifs with h0
  · simp
  set D := fderiv ℝ (NormalFormIdentification.chargeTransform L j (j + 1)) z
  set a := carrierCoe38 _ z k
  have h := fderiv_rotation_eq_zero L j k z
  rw [coordVec_decomp, map_add, map_smul, map_smul] at h
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, smul_eq_mul] at h
  have hn : 0 < Complex.normSq a := Complex.normSq_pos.mpr h0
  rw [Complex.div_im]
  simp only [Complex.neg_re, Complex.neg_im, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  field_simp
  linarith

/-- the signed frequency, stored real AFTER `rawWirtinger_im` -/
def rawFrequency (L : ℝ) (j : ℕ) (k : ℤ) (z : SobolevCarrier38 ((j + 1 : ℕ) : ℝ)) : ℝ :=
  (rawWirtinger L j k z).re

theorem rawFrequency_eq (L : ℝ) (j : ℕ) (k : ℤ) (z : SobolevCarrier38 ((j + 1 : ℕ) : ℝ)) :
    ((rawFrequency L j k z : ℝ) : ℂ) = rawWirtinger L j k z :=
  Complex.ext (by simp [rawFrequency]) (by simp [rawWirtinger_im])

/-- the level-`n` carrier restricted to `h^{j+1}`, `j ≤ n` -/
def toGenerator (n : ℕ) (j : Fin (n + 1)) (z : SobolevCarrier38 ((n + 1 : ℕ) : ℝ)) :
    SobolevCarrier38 ((j.val + 1 : ℕ) : ℝ) :=
  carrierIncl38 (r := ((j.val + 1 : ℕ) : ℝ)) (s := ((n + 1 : ℕ) : ℝ)) (by
    have := j.isLt; exact_mod_cast (by omega : j.val + 1 ≤ n + 1)) z

/-- the rotated coordinates `exp(i Σ_{j≤n} t_j ω_{j,k}) z_k` -/
def rawRotationSeq (L : ℝ) (n : ℕ) (z : SobolevCarrier38 ((n + 1 : ℕ) : ℝ)) (t : Fin (n + 1) → ℝ) : ℤ → ℂ :=
  fun k => Complex.exp (((∑ j : Fin (n + 1), t j * rawFrequency L j.val k (toGenerator n j z) : ℝ) : ℂ) *
    Complex.I) * carrierCoe38 _ z k

theorem rawRotationSeq_mem (L : ℝ) (n : ℕ) (z : SobolevCarrier38 ((n + 1 : ℕ) : ℝ)) (t : Fin (n + 1) → ℝ) :
    rawRotationSeq L n z t ∈ seqSobolev38 ((n + 1 : ℕ) : ℝ) := by
  have hz : Memℓp (weightedCoordinates (sobolevModeWeight ((n + 1 : ℕ) : ℝ)) (carrierCoe38 _ z)) 2 :=
    carrierCoe38_mem _ z
  show Memℓp (weightedCoordinates (sobolevModeWeight ((n + 1 : ℕ) : ℝ)) (rawRotationSeq L n z t)) 2
  rw [← memℓp_norm_iff] at hz ⊢
  convert hz using 2
  simp only [weightedCoordinates, rawRotationSeq, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- the rotated carrier element -/
def rawRotation (L : ℝ) (n : ℕ) (z : SobolevCarrier38 ((n + 1 : ℕ) : ℝ)) (t : Fin (n + 1) → ℝ) :
    SobolevCarrier38 ((n + 1 : ℕ) : ℝ) :=
  carrierMk38 _ (rawRotationSeq L n z t) (rawRotationSeq_mem L n z t)

/-- initial coordinates `Φ_L(u) ∈ h^{n+1}` through the approved Sobolev restriction (`invField` normalization) -/
def rawInitial (L : ℝ) (n : ℕ) (u : SmoothPeriodic L) : SobolevCarrier38 ((n + 1 : ℕ) : ℝ) :=
  (Real.sqrt L)⁻¹ • birkhoffSobolev (n + 1) (physicalSobolevRecover (n + 1) (CP7NormalFormProbe.unitL2 L u))

/-- RAW level-`n` path, `L²`-valued: `t ↦ Φ⁻¹(√L · rotated z)` (unit-circle class of `L Ψ_L^n(u)(t, L ·)`) -/
def rawPathL2 (L : ℝ) (n : ℕ) (u : SmoothPeriodic L) (t : Fin (n + 1) → ℝ) : PhysicalL2 :=
  physicalInverseBirkhoff (sequenceSobolevEmbed (n + 1) (Real.sqrt L • rawRotation L n (rawInitial L n u) t))

/-- the Borel structure used for the raw path values -/
@[reducible] def l2Borel : MeasurableSpace PhysicalL2 := borel PhysicalL2

/-- the product Borel structure on raw path families `n ↦ (t ↦ L²-value)` (all levels jointly) -/
@[reducible] def rawPathFamilyMeasurable : MeasurableSpace ((n : ℕ) → (Fin (n + 1) → ℝ) → PhysicalL2) :=
  @MeasurableSpace.pi ℕ (fun n => (Fin (n + 1) → ℝ) → PhysicalL2) fun _ => @MeasurableSpace.pi _ _ fun _ => l2Borel

/-- RAW JOINT pushforward (Terra r70): ONE law from a single initial sample `u` across all levels,
`μ ↦ (u ↦ (n ↦ rawPathL2 L n u))_# μ` (no measurability, probability or `𝒞`-packaging asserted) -/
def rawPathLaw (L : ℝ) (μ : Measure (SmoothPeriodic L)) :
    @Measure ((n : ℕ) → (Fin (n + 1) → ℝ) → PhysicalL2) rawPathFamilyMeasurable :=
  @Measure.map _ _ _ rawPathFamilyMeasurable (fun u n t => rawPathL2 L n u t) μ

end NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsRawProbe


/-! ===== Packaging-step identifications (hard-chain, round 79; Terra r67/r68 gates) -/

namespace NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsRawProbe

open NlsGge.InfiniteVolume.Hierarchy

/-! ### (a) same transform and chart at every Sobolev order; derivative compatibility -/

theorem embed_incl {m m' : ℕ} (h : (m : ℝ) ≤ (m' : ℝ)) (z' : SobolevCarrier38 (m' : ℝ)) :
    sequenceSobolevEmbed m' z' = sequenceSobolevEmbed m (carrierIncl38 h z') := by
  apply lp.ext
  rw [sequenceSobolevEmbed_coe, sequenceSobolevEmbed_coe, carrierCoe38_incl38]

/-- `F_{m'} = F_m ∘ ι` (the same physical charge through the same chart at every order `m' ≥ m ≥ j`) -/
theorem chargeTransform_comp_incl (L : ℝ) (j m m' : ℕ) (hm : 1 ≤ m) (hmm : m ≤ m') (hj : j ≤ m) :
    NormalFormIdentification.chargeTransform L j m' =
      NormalFormIdentification.chargeTransform L j m ∘ carrierIncl38 (by exact_mod_cast hmm) := by
  funext z'
  exact NormalFormIdentification.chargeTransform_cross L j m m' hm hmm hj _ z' (embed_incl _ z')

theorem coordVec_incl {m m' : ℕ} (h : (m : ℝ) ≤ (m' : ℝ)) (k : ℤ) (c : ℂ) :
    carrierIncl38 h (coordVec m' k c) = coordVec m k c := by
  apply carrierCoe38_injective
  rw [carrierCoe38_incl38, coordVec, coordVec, carrierCoe38_mk, carrierCoe38_mk]

/-- **derivative compatibility under the carrier inclusions** -/
theorem fderiv_chargeTransform_incl (L : ℝ) (j m m' : ℕ) (hm : 1 ≤ m) (hmm : m ≤ m') (hj : j ≤ m)
    (z' v : SobolevCarrier38 (m' : ℝ)) :
    fderiv ℝ (NormalFormIdentification.chargeTransform L j m') z' v =
      fderiv ℝ (NormalFormIdentification.chargeTransform L j m) (carrierIncl38 (by exact_mod_cast hmm) z')
        (carrierIncl38 (by exact_mod_cast hmm) v) := by
  have hD : HasFDerivAt (NormalFormIdentification.chargeTransform L j m)
      (fderiv ℝ (NormalFormIdentification.chargeTransform L j m) (carrierIncl38 (by exact_mod_cast hmm) z'))
      (carrierIncl38 (by exact_mod_cast hmm) z') :=
    ((NormalFormIdentification.chargeTransform_analytic L j m hj _ (Set.mem_univ _)).differentiableAt).hasFDerivAt
  have hc := hD.comp z' (carrierIncl38 (r := (m : ℝ)) (s := (m' : ℝ)) (by exact_mod_cast hmm)).hasFDerivAt
  rw [chargeTransform_comp_incl L j m m' hm hmm hj, hc.fderiv]
  rfl

open scoped Classical in
/-- the Wirtinger quotient computed at an arbitrary order `m ≥ j+1` -/
def rawWirtingerAt (L : ℝ) (j m : ℕ) (k : ℤ) (z : SobolevCarrier38 (m : ℝ)) : ℂ :=
  if carrierCoe38 _ z k = 0 then 0 else
    -((((fderiv ℝ (NormalFormIdentification.chargeTransform L j m) z (coordVec m k 1) : ℝ) : ℂ) +
        Complex.I * ((fderiv ℝ (NormalFormIdentification.chargeTransform L j m) z
          (coordVec m k Complex.I) : ℝ) : ℂ)) / 2) / carrierCoe38 _ z k

/-- **the frequency does not depend on the differentiation order** (justifies `m = j+1`) -/
theorem rawWirtingerAt_eq (L : ℝ) (j m : ℕ) (hm : j + 1 ≤ m) (k : ℤ) (z : SobolevCarrier38 (m : ℝ)) :
    rawWirtingerAt L j m k z =
      rawWirtinger L j k (carrierIncl38 (r := ((j + 1 : ℕ) : ℝ)) (s := (m : ℝ)) (by exact_mod_cast hm) z) := by
  unfold rawWirtingerAt rawWirtinger
  rw [carrierCoe38_incl38, fderiv_chargeTransform_incl L j (j + 1) m (by omega) hm (by omega),
    fderiv_chargeTransform_incl L j (j + 1) m (by omega) hm (by omega), coordVec_incl, coordVec_incl]

/-! ### (b) the initial coordinates are the transported chart `Φ_L` on smooth fields -/

theorem fourierSeq38_unitL2_mem (L : ℝ) (m : ℕ) (u : SmoothPeriodic L) :
    fourierSeq38 (CP7NormalFormProbe.unitL2 L u) ∈ seqSobolev38 (m : ℝ) := by
  set w := CP7NormalFormProbe.unitL2 L u
  have hw : w = NlsGge.HierarchyRiccati.Core.smoothL2_38 (CP7NormalFormProbe.periodUnitize L u).val.toFun
      (smoothPeriodic_contDiff 1 (CP7NormalFormProbe.periodUnitize L u)) (CP7NormalFormProbe.periodUnitize L u).property :=
    NlsGge.InfiniteVolume.Hierarchy.NormalFormBridge.toLp_smoothCircle_one_eq_smoothL2 _
  obtain ⟨x, hx⟩ := NlsGge.HierarchyRiccati.Core.riccatiSmoothPeriodic_hasSobolevCarrierWithExactFourierCoefficientsRecovery30
    m (CP7NormalFormProbe.periodUnitize L u).val.toFun (smoothPeriodic_contDiff 1 (CP7NormalFormProbe.periodUnitize L u))
    (CP7NormalFormProbe.periodUnitize L u).property
  have hSS : SobolevSquareSummable (m : ℝ) (physicalFourier w) := by
    have hmem := (show WeightedHilbert (sobolevModeWeight (m : ℝ)) from x).2
    have h2 : (fun n => physicalFourier w n) ∈ NlsGge.Birkhoff.seqSobolev38 (m : ℝ) := by
      have : (show WeightedHilbert (sobolevModeWeight (m : ℝ)) from x).val = fun n => physicalFourier w n := by
        funext n; rw [hx n, hw]; rfl
      rw [← this]; exact hmem
    exact (NlsGge.Birkhoff.mem_seqSobolev38_iff _ _).1 h2
  exact (fourierSeq38_mem_iff (m : ℝ) w).2 hSS

theorem embed_recover_unitL2 (L : ℝ) (m : ℕ) (u : SmoothPeriodic L) :
    physicalSobolevEmbed m (physicalSobolevRecover m (CP7NormalFormProbe.unitL2 L u)) =
      CP7NormalFormProbe.unitL2 L u := by
  rw [physicalSobolevRecover, dif_pos (fourierSeq38_unitL2_mem L m u)]
  apply fourierSeq38_injective
  funext n
  rw [physicalSobolevEmbed_fourier]
  simp

/-- **`rawInitial = Φ_L` on smooth fields** (the same transported chart as IN-PHYSICAL-PERIOD / IN-HIERARCHY-NORMAL-FORM) -/
theorem rawInitial_eq_physicalPhi (L : ℝ) (n : ℕ) (u : SmoothPeriodic L) :
    carrierCoe38 _ (rawInitial L n u) = CP7NormalFormProbe.physicalPhi L u := by
  funext k
  have hB := ((birkhoffSobolev_inverse_compatible_all (n + 1)).2.2.1
    (physicalSobolevRecover (n + 1) (CP7NormalFormProbe.unitL2 L u))).2
  rw [embed_recover_unitL2] at hB
  have hk := congrArg (fun z : lp (fun _ : ℤ => ℂ) 2 => (z : ℤ → ℂ) k) hB
  simp only at hk
  rw [sequenceSobolevEmbed_coe] at hk
  have e1 : carrierCoe38 _ (rawInitial L n u) = (((Real.sqrt L)⁻¹ : ℝ) : ℂ) •
      carrierCoe38 _ (birkhoffSobolev (n + 1) (physicalSobolevRecover (n + 1) (CP7NormalFormProbe.unitL2 L u))) :=
    carrierCoe38_rsmul _ _ _
  rw [e1, Pi.smul_apply, smul_eq_mul, hk, Complex.ofReal_inv]
  rfl

end NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsRawProbe


/-! ===== Round 80: smooth representatives and cross-level compatibility of the raw path -/

namespace NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsRawProbe

open NlsGge.InfiniteVolume.Hierarchy

/-- a sequence with the same moduli as an `h^r` sequence is in `h^r` -/
theorem seq_mem_of_norm_eq {r : ℝ} {x y : ℤ → ℂ} (hx : x ∈ seqSobolev38 r) (h : ∀ k, ‖y k‖ = ‖x k‖) :
    y ∈ seqSobolev38 r := by
  have hx' : Memℓp (weightedCoordinates (sobolevModeWeight r) x) 2 := hx
  show Memℓp (weightedCoordinates (sobolevModeWeight r) y) 2
  rw [← memℓp_norm_iff] at hx' ⊢
  convert hx' using 2
  simp only [weightedCoordinates, norm_mul, h]

/-- the transported chart of a smooth field lies in every `h^k` -/
theorem physicalPhi_mem (L : ℝ) (k : ℕ) (u : SmoothPeriodic L) :
    CP7NormalFormProbe.physicalPhi L u ∈ seqSobolev38 (k : ℝ) := by
  have hB := ((birkhoffSobolev_inverse_compatible_all k).2.2.1
    (physicalSobolevRecover k (CP7NormalFormProbe.unitL2 L u))).1
  rw [embed_recover_unitL2] at hB
  exact (weightedSubmodule (sobolevModeWeight (k : ℝ))).smul_mem ((Real.sqrt L : ℂ)⁻¹) hB

/-- the rotated, rescaled raw coordinates lie in every `h^k` -/
theorem rawRotated_mem (L : ℝ) (n : ℕ) (u : SmoothPeriodic L) (t : Fin (n + 1) → ℝ) (k : ℕ) :
    (fun i => (Real.sqrt L : ℂ) * rawRotationSeq L n (rawInitial L n u) t i) ∈ seqSobolev38 (k : ℝ) := by
  have hphi := (weightedSubmodule (sobolevModeWeight (k : ℝ))).smul_mem (Real.sqrt L : ℂ) (physicalPhi_mem L k u)
  refine seq_mem_of_norm_eq hphi fun i => ?_
  simp only [rawRotationSeq, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    rawInitial_eq_physicalPhi]

theorem embed_rawPath_eq (L : ℝ) (n : ℕ) (u : SmoothPeriodic L) (t : Fin (n + 1) → ℝ) (k : ℕ) :
    sequenceSobolevEmbed (n + 1) (Real.sqrt L • rawRotation L n (rawInitial L n u) t) =
      sequenceSobolevEmbed k (carrierMk38 (k : ℝ) _ (rawRotated_mem L n u t k)) := by
  apply lp.ext
  rw [sequenceSobolevEmbed_coe, sequenceSobolevEmbed_coe, carrierCoe38_rsmul, carrierCoe38_mk]
  funext i
  simp [rawRotation, carrierCoe38_mk, Complex.real_smul]

/-- **smooth representatives**: every raw path value has an actual smooth periodic representative -/
theorem rawPathL2_smooth (L : ℝ) (n : ℕ) (u : SmoothPeriodic L) (t : Fin (n + 1) → ℝ) :
    NlsGge.ThirdConsultation.KO.SmoothPhysical (rawPathL2 L n u t) := by
  refine NlsGge.ThirdConsultation.KST.KST065S.smooth_of_mem _ fun k => ?_
  have h := ((birkhoffSobolev_inverse_compatible_all k).2.2.2 (carrierMk38 (k : ℝ) _ (rawRotated_mem L n u t k))).1
  rw [← embed_rawPath_eq] at h
  exact h

/-- the raw rotated sequence does not depend on the level beyond its active times -/
theorem rawRotationSeq_lastCases (L : ℝ) (n : ℕ) (u : SmoothPeriodic L) (t : Fin (n + 1) → ℝ) :
    rawRotationSeq L (n + 1) (rawInitial L (n + 1) u) (Fin.lastCases 0 t) =
      rawRotationSeq L n (rawInitial L n u) t := by
  have key : ∀ j : Fin (n + 1), toGenerator (n + 1) (Fin.castSucc j) (rawInitial L (n + 1) u) =
      toGenerator n j (rawInitial L n u) := by
    intro j
    apply carrierCoe38_injective
    simp only [toGenerator, carrierCoe38_incl38, rawInitial_eq_physicalPhi]
  have hsum : ∀ i : ℤ, (∑ j : Fin (n + 2), (Fin.lastCases 0 t : Fin (n + 2) → ℝ) j *
        rawFrequency L j.val i (toGenerator (n + 1) j (rawInitial L (n + 1) u))) =
      ∑ j : Fin (n + 1), t j * rawFrequency L j.val i (toGenerator n j (rawInitial L n u)) := by
    intro i
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.lastCases_last, zero_mul, add_zero, Fin.lastCases_castSucc]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [key j]
    rfl
  funext i
  simp only [rawRotationSeq, hsum i, rawInitial_eq_physicalPhi]

/-- **cross-level compatibility of the raw path**: level `n+1` at last time `0` is level `n` -/
theorem rawPathL2_lastCases (L : ℝ) (n : ℕ) (u : SmoothPeriodic L) (t : Fin (n + 1) → ℝ) :
    rawPathL2 L (n + 1) u (Fin.lastCases 0 t) = rawPathL2 L n u t := by
  unfold rawPathL2
  congr 1
  apply lp.ext
  rw [sequenceSobolevEmbed_coe, sequenceSobolevEmbed_coe, carrierCoe38_rsmul, carrierCoe38_rsmul]
  simp only [rawRotation, carrierCoe38_mk, rawRotationSeq_lastCases]

end NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsRawProbe


/-! ===== Round 81: Borel measurability of the frequencies; the Wirtinger/Riesz algebra for flow conjugation -/

namespace NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsRawProbe

open NlsGge.InfiniteVolume.Hierarchy

/-- the `if` branch is the division-by-zero value: `rawWirtinger` is the plain quotient -/
theorem rawWirtinger_eq_quotient (L : ℝ) (j : ℕ) (k : ℤ) (z : SobolevCarrier38 ((j + 1 : ℕ) : ℝ)) :
    rawWirtinger L j k z =
      -((((fderiv ℝ (NormalFormIdentification.chargeTransform L j (j + 1)) z (coordVec (j + 1) k 1) : ℝ) : ℂ) +
        Complex.I * ((fderiv ℝ (NormalFormIdentification.chargeTransform L j (j + 1)) z
          (coordVec (j + 1) k Complex.I) : ℝ) : ℂ)) / 2) / carrierCoe38 _ z k := by
  unfold rawWirtinger
  split_ifs with h
  · rw [h, div_zero]
  · rfl

/-- the differential of the analytic transform is continuous -/
theorem continuous_fderiv_chargeTransform (L : ℝ) (j m : ℕ) (hj : j ≤ m) :
    Continuous (fderiv ℝ (NormalFormIdentification.chargeTransform L j m)) :=
  ((NormalFormIdentification.chargeTransform_analytic L j m hj).contDiff (n := 1)).continuous_fderiv one_ne_zero

theorem continuous_rawWirtinger_numerator (L : ℝ) (j : ℕ) (k : ℤ) :
    Continuous (fun z : SobolevCarrier38 ((j + 1 : ℕ) : ℝ) =>
      -((((fderiv ℝ (NormalFormIdentification.chargeTransform L j (j + 1)) z (coordVec (j + 1) k 1) : ℝ) : ℂ) +
        Complex.I * ((fderiv ℝ (NormalFormIdentification.chargeTransform L j (j + 1)) z
          (coordVec (j + 1) k Complex.I) : ℝ) : ℂ)) / 2)) := by
  have hD := continuous_fderiv_chargeTransform L j (j + 1) (by omega)
  have h1 : Continuous (fun z : SobolevCarrier38 ((j + 1 : ℕ) : ℝ) =>
      fderiv ℝ (NormalFormIdentification.chargeTransform L j (j + 1)) z (coordVec (j + 1) k 1)) :=
    hD.clm_apply continuous_const
  have h2 : Continuous (fun z : SobolevCarrier38 ((j + 1 : ℕ) : ℝ) =>
      fderiv ℝ (NormalFormIdentification.chargeTransform L j (j + 1)) z (coordVec (j + 1) k Complex.I)) :=
    hD.clm_apply continuous_const
  exact (((Complex.continuous_ofReal.comp h1).add (continuous_const.mul (Complex.continuous_ofReal.comp h2))).div_const
    2).neg

theorem continuous_coord (r : ℝ) (k : ℤ) : Continuous (fun z : SobolevCarrier38 r => carrierCoe38 r z k) :=
  (continuous_apply k).comp (continuous_carrierCoe38 r)

/-- **the frequencies are Borel** (Borel structure of the carrier topology) -/
theorem measurable_rawFrequency (L : ℝ) (j : ℕ) (k : ℤ) :
    @Measurable _ _ (borel (SobolevCarrier38 ((j + 1 : ℕ) : ℝ))) _ (rawFrequency L j k) := by
  letI : MeasurableSpace (SobolevCarrier38 ((j + 1 : ℕ) : ℝ)) := borel _
  haveI : BorelSpace (SobolevCarrier38 ((j + 1 : ℕ) : ℝ)) := ⟨rfl⟩
  have hq : Measurable (rawWirtinger L j k) := by
    have e : rawWirtinger L j k = fun z => -((((fderiv ℝ (NormalFormIdentification.chargeTransform L j (j + 1)) z
        (coordVec (j + 1) k 1) : ℝ) : ℂ) + Complex.I * ((fderiv ℝ (NormalFormIdentification.chargeTransform L j (j + 1)) z
          (coordVec (j + 1) k Complex.I) : ℝ) : ℂ)) / 2) / carrierCoe38 _ z k :=
      funext (rawWirtinger_eq_quotient L j k)
    rw [e]
    exact (continuous_rawWirtinger_numerator L j k).measurable.div (continuous_coord _ k).measurable
  exact Complex.measurable_re.comp hq

/-- **Wirtinger/Riesz algebra** (flow conjugation, gate A): if the real differential in the direction `c e_k` is
`Re(c̄ g)` for every `c`, then `(D e_k + i D(i e_k))/2 = g/2`, so `rawWirtinger = −g/(2 z_k)` -/
theorem wirtinger_of_riesz {E : Type*} [AddCommGroup E] [Module ℝ E] (D : E →ₗ[ℝ] ℝ) (e : ℂ → E)
    (g : ℂ) (h : ∀ c : ℂ, D (e c) = ((starRingEnd ℂ) c * g).re) :
    (((D (e 1) : ℝ) : ℂ) + Complex.I * ((D (e Complex.I) : ℝ) : ℂ)) / 2 = g / 2 := by
  rw [h 1, h Complex.I]
  congr 1
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

end NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsRawProbe


end


/-! ===== Round 83: gate A step 2 — the chain rule through `Φ_L` (hard-chain).  Conditional ONLY on the exact approved
IN-BIRKHOFF statement, as the named Prop `INBirkhoffStatement` (its type copied by script from
-/

namespace NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsRawProbe

open NlsGge.Pilot NlsGge.Birkhoff NlsGge.GKDefinitionDesign NlsGge.ThirdConsultation
open NlsGge.Atomic.Common NlsGge.Sobolev38 NlsGge.SpectralFoundations
open NlsGge.InfiniteVolume.Hierarchy NlsGge.Signed.Periodic

-- [P2 AUTHORIZED DELETION (dispatch.log): duplicate INBirkhoffStatement docstring+def, hc_r99 lines 1277-1315, sha256 12dacdac036346aa39454ed7a971557c3b1c3ebf0f729c708af5584e836a8a22; byte-identical to the frozen GaussianJacobianPhysical declaration]

/-- the smooth periodic field `u + εφ` -/
def lineCombo (L : ℝ) (u φ : SmoothPeriodic L) (ε : ℝ) : SmoothPeriodic L :=
  ⟨NlsGge.InfiniteVolume.SmoothField.ofContDiff (fun x => u.val.toFun x + (ε : ℂ) * φ.val.toFun x)
    ((smoothPeriodic_contDiff L u).add (contDiff_const.mul (smoothPeriodic_contDiff L φ))), by
    intro x
    show u.val.toFun (x + L) + (ε : ℂ) * φ.val.toFun (x + L) = u.val.toFun x + (ε : ℂ) * φ.val.toFun x
    rw [u.property x, φ.property x]⟩

theorem unitL2_lineCombo (L : ℝ) (u φ : SmoothPeriodic L) (ε : ℝ) :
    CP7NormalFormProbe.unitL2 L (lineCombo L u φ ε) =
      CP7NormalFormProbe.unitL2 L u + (ε : ℂ) • CP7NormalFormProbe.unitL2 L φ := by
  have e : smoothCircle 1 (CP7NormalFormProbe.periodUnitize L (lineCombo L u φ ε)) =
      smoothCircle 1 (CP7NormalFormProbe.periodUnitize L u) +
        (ε : ℂ) • smoothCircle 1 (CP7NormalFormProbe.periodUnitize L φ) := by
    ext x
    induction x using QuotientAddGroup.induction_on with
    | H y =>
      simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smoothCircle_coe, smul_eq_mul]
      show (L : ℂ) * (u.val.toFun (L * y) + (ε : ℂ) * φ.val.toFun (L * y)) =
        (L : ℂ) * u.val.toFun (L * y) + (ε : ℂ) * ((L : ℂ) * φ.val.toFun (L * y))
      ring
  unfold CP7NormalFormProbe.unitL2
  rw [e, map_add, map_smul]
  rfl

theorem coe_fourierEquiv_recover (m : ℕ) (L : ℝ) (u : SmoothPeriodic L) :
    carrierCoe38 (m : ℝ) (physicalSobolevFourierEquiv38 (m : ℝ)
      (physicalSobolevRecover m (CP7NormalFormProbe.unitL2 L u))) =
      fourierSeq38 (CP7NormalFormProbe.unitL2 L u) := by
  rw [physicalSobolevRecover, dif_pos (fourierSeq38_unitL2_mem L m u), LinearIsometryEquiv.apply_symm_apply,
    carrierCoe38_mk]

/-- the recovered Sobolev curve is affine -/
theorem recover_lineCombo (m : ℕ) (L : ℝ) (u φ : SmoothPeriodic L) (ε : ℝ) :
    physicalSobolevRecover m (CP7NormalFormProbe.unitL2 L (lineCombo L u φ ε)) =
      physicalSobolevRecover m (CP7NormalFormProbe.unitL2 L u) +
        ε • physicalSobolevRecover m (CP7NormalFormProbe.unitL2 L φ) := by
  apply (physicalSobolevFourierEquiv38 (m : ℝ)).injective
  apply carrierCoe38_injective
  rw [map_add, map_smul, carrierCoe38_add', carrierCoe38_rsmul, coe_fourierEquiv_recover,
    coe_fourierEquiv_recover, coe_fourierEquiv_recover, unitL2_lineCombo]
  funext n
  simp only [fourierSeq38, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rfl

/-- `Φ_L` on the curve `u + εφ`, through the approved Sobolev restriction -/
noncomputable def phiCurve (L : ℝ) (m : ℕ) (u φ : SmoothPeriodic L) (ε : ℝ) : SobolevCarrier38 (m : ℝ) :=
  (Real.sqrt L)⁻¹ • birkhoffSobolev m (physicalSobolevRecover m (CP7NormalFormProbe.unitL2 L (lineCombo L u φ ε)))

/-- **chain rule (gate A step 2)**: `D F(Φ_L u)[DΦ_L(u) φ] = 2 Re ∫_0^L φ̄ (i P_j u)`, with
`DΦ_L(u) φ = (√L)⁻¹ · D(birkhoffSobolev m)(V_u)(V_φ)` -/
theorem chain_rule_charge (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (j m : ℕ) (hm : 1 ≤ m) (hj : j ≤ m)
    (u φ : SmoothPeriodic L) :
    HasDerivAt (phiCurve L m u φ)
        ((Real.sqrt L)⁻¹ • fderiv ℝ (birkhoffSobolev m) (physicalSobolevRecover m (CP7NormalFormProbe.unitL2 L u))
          (physicalSobolevRecover m (CP7NormalFormProbe.unitL2 L φ))) 0 ∧
      fderiv ℝ (NormalFormIdentification.chargeTransform L j m) (phiCurve L m u φ 0)
        ((Real.sqrt L)⁻¹ • fderiv ℝ (birkhoffSobolev m) (physicalSobolevRecover m (CP7NormalFormProbe.unitL2 L u))
          (physicalSobolevRecover m (CP7NormalFormProbe.unitL2 L φ))) =
        2 * (∫ x in (0 : ℝ)..L, (starRingEnd ℂ) (φ.val.toFun x) *
          (Complex.I * hiGenerator j u.val.toFun x)).re := by
  set Vu := physicalSobolevRecover m (CP7NormalFormProbe.unitL2 L u)
  set Vφ := physicalSobolevRecover m (CP7NormalFormProbe.unitL2 L φ)
  have hB : AnalyticOnNhd ℝ (birkhoffSobolev m) Set.univ := (hIN.2.1 m).1
  have hBd : HasFDerivAt (birkhoffSobolev m) (fderiv ℝ (birkhoffSobolev m) Vu) Vu :=
    (hB Vu (Set.mem_univ _)).differentiableAt.hasFDerivAt
  have hcurve : HasDerivAt (fun ε : ℝ => Vu + ε • Vφ) Vφ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const Vφ).const_add Vu
  have hpc : phiCurve L m u φ = fun ε => (Real.sqrt L)⁻¹ • birkhoffSobolev m (Vu + ε • Vφ) := by
    funext ε
    show (Real.sqrt L)⁻¹ • birkhoffSobolev m
      (physicalSobolevRecover m (CP7NormalFormProbe.unitL2 L (lineCombo L u φ ε))) = _
    rw [recover_lineCombo]
  have hz0 : Vu + (0 : ℝ) • Vφ = Vu := by simp
  have hd1 : HasDerivAt (phiCurve L m u φ) ((Real.sqrt L)⁻¹ • fderiv ℝ (birkhoffSobolev m) Vu Vφ) 0 := by
    rw [hpc]
    have hBd' : HasFDerivAt (birkhoffSobolev m) (fderiv ℝ (birkhoffSobolev m) Vu) (Vu + (0 : ℝ) • Vφ) := by
      rw [hz0]; exact hBd
    have h := (hBd'.comp_hasDerivAt (0 : ℝ) hcurve).const_smul ((Real.sqrt L)⁻¹)
    simpa only [Function.comp_def, Pi.smul_def] using h
  refine ⟨hd1, ?_⟩
  -- `F ∘ phiCurve = Q(u + εφ)` (IN-HIERARCHY-NORMAL-FORM (ii) and the IN-BIRKHOFF Sobolev compatibility)
  have hFQ : ∀ ε, NormalFormIdentification.chargeTransform L j m (phiCurve L m u φ ε) =
      NlsGge.Hierarchy.Positive.periodCharge j L (fun x => u.val.toFun x + (ε : ℂ) * φ.val.toFun x) := by
    intro ε
    set w := lineCombo L u φ ε
    have hcompat := (hIN.2.1 m).2.2.2.2.1 (physicalSobolevRecover m (CP7NormalFormProbe.unitL2 L w))
    rw [embed_recover_unitL2] at hcompat
    have hz : (sequenceSobolevEmbed m (phiCurve L m u φ ε) : ℤ → ℂ) = fun n => (Real.sqrt L : ℂ)⁻¹ *
        physicalBirkhoff (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ
          (smoothCircle 1 (CP7NormalFormProbe.periodUnitize L w))) n := by
      rw [sequenceSobolevEmbed_coe]
      funext n
      have h1 := congrArg (fun z : lp (fun _ : ℤ => ℂ) 2 => (z : ℤ → ℂ) n) hcompat
      simp only at h1
      rw [sequenceSobolevEmbed_coe] at h1
      simp only [phiCurve, carrierCoe38_rsmul, Pi.smul_apply, smul_eq_mul, Complex.ofReal_inv]
      rw [show lineCombo L u φ ε = w from rfl, h1]
      rfl
    rw [NormalFormIdentification.chargeTransform_smooth_unit L hL j m hm hj
      (CP7NormalFormProbe.periodUnitize L w) _ hz]
    have hsc := (NlsGge.Signed.Periodic.periodCharge_unit_scaling L hL w.val.toFun
      (smoothPeriodic_contDiff L w) j).2.2
    change (L ^ (2 * j + 1))⁻¹ * NlsGge.Hierarchy.Positive.periodCharge j 1
      (fun y => (L : ℂ) * w.val.toFun (L * y)) = _
    rw [hsc, inv_mul_cancel_left₀ (pow_ne_zero _ hL.ne')]
    rfl
  have hF : HasFDerivAt (NormalFormIdentification.chargeTransform L j m)
      (fderiv ℝ (NormalFormIdentification.chargeTransform L j m) (phiCurve L m u φ 0)) (phiCurve L m u φ 0) :=
    ((NormalFormIdentification.chargeTransform_analytic L j m hj _ (Set.mem_univ _)).differentiableAt).hasFDerivAt
  have hcomp := hF.comp_hasDerivAt (0 : ℝ) hd1
  have hvar := periodic_variational_identity j hL (smoothPeriodic_contDiff L u) (smoothPeriodic_contDiff L φ)
    u.property φ.property
  have e : (NormalFormIdentification.chargeTransform L j m ∘ phiCurve L m u φ) =
      fun ε : ℝ => NlsGge.Hierarchy.Positive.periodCharge j L (fun x => u.val.toFun x + (ε : ℂ) * φ.val.toFun x) :=
    funext hFQ
  rw [e] at hcomp
  exact hcomp.unique hvar

end NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsRawProbe




/-! ===== Round 85: gate A, G3 — invertibility of `D(birkhoffSobolev m)` (named conditional on `INBirkhoffStatement`) -/

namespace NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsRawProbe

open NlsGge.Pilot NlsGge.Birkhoff NlsGge.GKDefinitionDesign NlsGge.ThirdConsultation NlsGge.Atomic.Common NlsGge.Sobolev38

/-- **`D(birkhoffSobolev m)(V)` is a continuous linear isomorphism `H^m ≃ h^m`**, with inverse
`D(inverseBirkhoffSobolev m)(birkhoffSobolev m V)` (IN-BIRKHOFF clause 2: analytic map and inverse, left/right inverse) -/
theorem birkhoffSobolev_fderiv_equiv (hIN : INBirkhoffStatement) (m : ℕ) (V : PhysicalSobolev38 (m : ℝ)) :
    ∃ E : PhysicalSobolev38 (m : ℝ) ≃L[ℝ] SobolevCarrier38 (m : ℝ),
      (E : PhysicalSobolev38 (m : ℝ) →L[ℝ] SobolevCarrier38 (m : ℝ)) = fderiv ℝ (birkhoffSobolev m) V ∧
      (E.symm : SobolevCarrier38 (m : ℝ) →L[ℝ] PhysicalSobolev38 (m : ℝ)) =
        fderiv ℝ (inverseBirkhoffSobolev m) (birkhoffSobolev m V) := by
  obtain ⟨hB, hI, hL, hR, -⟩ := hIN.2.1 m
  set z := birkhoffSobolev m V with hz
  have hBd : ∀ W, HasFDerivAt (birkhoffSobolev m) (fderiv ℝ (birkhoffSobolev m) W) W := fun W =>
    (hB W (Set.mem_univ _)).differentiableAt.hasFDerivAt
  have hId : HasFDerivAt (inverseBirkhoffSobolev m) (fderiv ℝ (inverseBirkhoffSobolev m) z) z :=
    (hI z (Set.mem_univ _)).differentiableAt.hasFDerivAt
  have h1 : (fderiv ℝ (inverseBirkhoffSobolev m) z).comp (fderiv ℝ (birkhoffSobolev m) V) =
      ContinuousLinearMap.id ℝ _ := by
    have hc := hId.comp V (hBd V)
    have e : inverseBirkhoffSobolev m ∘ birkhoffSobolev m = id := funext hL
    rw [e] at hc
    exact hc.unique (hasFDerivAt_id V)
  have hzV : inverseBirkhoffSobolev m z = V := hL V
  have h2 : (fderiv ℝ (birkhoffSobolev m) V).comp (fderiv ℝ (inverseBirkhoffSobolev m) z) =
      ContinuousLinearMap.id ℝ _ := by
    have hB' : HasFDerivAt (birkhoffSobolev m) (fderiv ℝ (birkhoffSobolev m) V) (inverseBirkhoffSobolev m z) := by
      rw [hzV]; exact hBd V
    have hc := hB'.comp z hId
    have e : birkhoffSobolev m ∘ inverseBirkhoffSobolev m = id := funext hR
    rw [e] at hc
    exact hc.unique (hasFDerivAt_id z)
  refine ⟨ContinuousLinearEquiv.equivOfInverse (fderiv ℝ (birkhoffSobolev m) V)
    (fderiv ℝ (inverseBirkhoffSobolev m) z) (fun x => by
      have := congrArg (fun T : PhysicalSobolev38 (m : ℝ) →L[ℝ] PhysicalSobolev38 (m : ℝ) => T x) h1
      simpa using this) (fun y => by
      have := congrArg (fun T : SobolevCarrier38 (m : ℝ) →L[ℝ] SobolevCarrier38 (m : ℝ) => T y) h2
      simpa using this), rfl, rfl⟩

end NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsRawProbe




/-! ===== Round 86: gate A, G2 — the chain rule for all `H^m` directions (density of Fourier polynomials) -/

namespace NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsRawProbe

open NlsGge.Pilot NlsGge.Birkhoff NlsGge.GKDefinitionDesign NlsGge.ThirdConsultation NlsGge.Atomic.Common
open NlsGge.Sobolev38 NlsGge.InfiniteVolume.Hierarchy NlsGge.Signed.Periodic
open scoped ContDiff

theorem polynomial_fourierSeq_finite {r : ℝ} (p : PhysicalFourierPolynomial38 r) :
    {n : ℤ | fourierSeq38 (physicalFourierPolynomialField38 p) n ≠ 0}.Finite := by
  have hp0 := p.toPhysicalSubmodule.property
  change {n : ℤ | fourierSeq38 (p.toPhysicalSubmodule : PhysicalL2) n ≠ 0}.Finite at hp0
  simpa [physicalFourierPolynomialField38] using hp0

/-- every Fourier polynomial is the class of an actual smooth 1-periodic function -/
theorem polynomial_smooth {r : ℝ} (p : PhysicalFourierPolynomial38 r) :
    KO.SmoothPhysical (physicalFourierPolynomialField38 p) :=
  NlsGge.ThirdConsultation.KST.KST065S.smooth_of_mem _ fun k =>
    finiteSupport_mem_seqSobolev38 _ _ (polynomial_fourierSeq_finite p)

theorem smoothL2_38_congr {f g : ℝ → ℂ} (h : f = g) (hf : ContDiff ℝ ∞ f) (hpf : Function.Periodic f 1)
    (hg : ContDiff ℝ ∞ g) (hpg : Function.Periodic g 1) :
    NlsGge.HierarchyRiccati.Core.smoothL2_38 f hf hpf = NlsGge.HierarchyRiccati.Core.smoothL2_38 g hg hpg := by
  subst h; rfl

/-- **an explicit smooth `L`-periodic field for each Fourier polynomial**: `φ(x) = L⁻¹ U(x/L)` -/
theorem exists_smoothPeriodic_of_polynomial (L : ℝ) (hL : 0 < L) (m : ℕ) (p : PhysicalFourierPolynomial38 (m : ℝ)) :
    ∃ φ : SmoothPeriodic L, physicalSobolevRecover m (CP7NormalFormProbe.unitL2 L φ) = (p : PhysicalSobolev38 (m : ℝ)) := by
  obtain ⟨U, hU, hper, hUeq⟩ := polynomial_smooth p
  have hφs : ContDiff ℝ ∞ (fun x : ℝ => (L : ℂ)⁻¹ * U (x / L)) :=
    contDiff_const.mul (hU.comp (contDiff_id.div_const L))
  let φ : SmoothPeriodic L := ⟨NlsGge.InfiniteVolume.SmoothField.ofContDiff _ hφs, by
    intro x
    show (L : ℂ)⁻¹ * U ((x + L) / L) = (L : ℂ)⁻¹ * U (x / L)
    rw [show (x + L) / L = x / L + 1 by field_simp, hper]⟩
  refine ⟨φ, ?_⟩
  have hfun : (CP7NormalFormProbe.periodUnitize L φ).val.toFun = U := by
    funext y
    show (L : ℂ) * ((L : ℂ)⁻¹ * U (L * y / L)) = U y
    rw [show L * y / L = y by field_simp, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hL.ne'), one_mul]
  have hunit : CP7NormalFormProbe.unitL2 L φ = physicalFourierPolynomialField38 p := by
    show ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (smoothCircle 1 (CP7NormalFormProbe.periodUnitize L φ)) = _
    rw [NlsGge.InfiniteVolume.Hierarchy.NormalFormBridge.toLp_smoothCircle_one_eq_smoothL2, ← hUeq]
    exact smoothL2_38_congr hfun _ _ _ _
  have hmem : fourierSeq38 (physicalFourierPolynomialField38 p) ∈ seqSobolev38 (m : ℝ) :=
    finiteSupport_mem_seqSobolev38 _ _ (polynomial_fourierSeq_finite p)
  rw [hunit]
  apply (physicalSobolevFourierEquiv38 (m : ℝ)).injective
  rw [physicalSobolevFourierEquiv38_coe]
  apply carrierCoe38_injective
  rw [physicalSobolevRecover, dif_pos hmem, LinearIsometryEquiv.apply_symm_apply, carrierCoe38_mk]
  rfl

theorem lineCombo_zero (L : ℝ) (u φ : SmoothPeriodic L) : lineCombo L u φ 0 = u := by
  apply Subtype.ext
  apply NlsGge.InfiniteVolume.SmoothField.ext
  funext x
  show u.val.toFun x + ((0 : ℝ) : ℂ) * φ.val.toFun x = u.val.toFun x
  simp

/-- **G2**: the chain rule extends from smooth periodic directions to every `V ∈ H^m`, for any continuous linear
functional `B` that realizes the right-hand side on smooth directions (G4 constructs it) -/
theorem chain_rule_sobolev (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (j m : ℕ) (hm : 1 ≤ m) (hj : j ≤ m)
    (u : SmoothPeriodic L) (B : PhysicalSobolev38 (m : ℝ) →L[ℝ] ℝ)
    (hB : ∀ φ : SmoothPeriodic L, B (physicalSobolevRecover m (CP7NormalFormProbe.unitL2 L φ)) =
      2 * (∫ x in (0 : ℝ)..L, (starRingEnd ℂ) (φ.val.toFun x) * (Complex.I * hiGenerator j u.val.toFun x)).re)
    (V : PhysicalSobolev38 (m : ℝ)) :
    fderiv ℝ (NormalFormIdentification.chargeTransform L j m)
        ((Real.sqrt L)⁻¹ • birkhoffSobolev m (physicalSobolevRecover m (CP7NormalFormProbe.unitL2 L u)))
        ((Real.sqrt L)⁻¹ • fderiv ℝ (birkhoffSobolev m) (physicalSobolevRecover m (CP7NormalFormProbe.unitL2 L u)) V) =
      B V := by
  set z0 := (Real.sqrt L)⁻¹ • birkhoffSobolev m (physicalSobolevRecover m (CP7NormalFormProbe.unitL2 L u))
  set A : PhysicalSobolev38 (m : ℝ) →L[ℝ] ℝ := (fderiv ℝ (NormalFormIdentification.chargeTransform L j m) z0).comp
    ((Real.sqrt L)⁻¹ • fderiv ℝ (birkhoffSobolev m) (physicalSobolevRecover m (CP7NormalFormProbe.unitL2 L u)))
  have hAB : (A : PhysicalSobolev38 (m : ℝ) → ℝ) = B := by
    refine UniformSpace.Completion.ext A.continuous B.continuous fun p => ?_
    obtain ⟨φ, hφ⟩ := exists_smoothPeriodic_of_polynomial L hL m p
    rw [← hφ, hB φ]
    have hc := (chain_rule_charge hIN L hL j m hm hj u φ).2
    have hz : phiCurve L m u φ 0 = z0 := by
      show (Real.sqrt L)⁻¹ • birkhoffSobolev m
        (physicalSobolevRecover m (CP7NormalFormProbe.unitL2 L (lineCombo L u φ 0))) = z0
      rw [lineCombo_zero]
    rw [hz] at hc
    rw [← hc]
    rfl
  exact congrFun hAB V

end NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsRawProbe





/-! ===== Round 84: gate A step 3, first lemma (hard-chain).  From the exact IN-BIRKHOFF symplecticity clause alone:
`physicalBirkhoff` is (Fréchet) differentiable at every `u ∈ L²` — otherwise `fderiv = 0` and the clause would force
`Im⟨ξ, η⟩ = 0` for all `ξ, η`, which fails for `ξ = f`, `η = i f`, `f ≠ 0`. -/

namespace NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsRawProbe

open NlsGge.Pilot NlsGge.Birkhoff NlsGge.GKDefinitionDesign NlsGge.ThirdConsultation

theorem exists_ne_zero_L2 : ∃ f : PhysicalL2, f ≠ 0 := by
  by_contra h
  push_neg at h
  have hs : Subsingleton PhysicalL2 := ⟨fun a b => (h a).trans (h b).symm⟩
  have := (NlsGge.Pilot.reflectedFourierL2 : PhysicalL2 ≃ₗᵢ[ℂ] lp (fun _ : ℤ => ℂ) 2).symm.injective.subsingleton
  have e : (lp.single 2 (0 : ℤ) (1 : ℂ) : lp (fun _ : ℤ => ℂ) 2) = 0 := Subsingleton.elim _ _
  have := congrArg (fun z : lp (fun _ : ℤ => ℂ) 2 => (z : ℤ → ℂ) 0) e
  simp at this

/-- **differentiability of the Birkhoff map from the symplecticity clause** -/
theorem differentiableAt_physicalBirkhoff_of_symplectic
    (hsym : ∀ u ξ η : PhysicalL2,
      (inner ℂ (fderiv ℝ physicalBirkhoff u ξ) (fderiv ℝ physicalBirkhoff u η)).im = (inner ℂ ξ η).im)
    (u : PhysicalL2) : DifferentiableAt ℝ physicalBirkhoff u := by
  by_contra hnd
  obtain ⟨f, hf⟩ := exists_ne_zero_L2
  have h := hsym u f (Complex.I • f)
  rw [fderiv_zero_of_not_differentiableAt hnd] at h
  simp only [ContinuousLinearMap.zero_apply, inner_zero_left, Complex.zero_im] at h
  rw [inner_smul_right, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add,
    inner_self_eq_norm_sq_to_K] at h
  have hn : (0 : ℝ) < ‖f‖ ^ 2 := by positivity
  have h2 : ((‖f‖ : ℂ) ^ 2).re = ‖f‖ ^ 2 := by
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have h3 : (0 : ℝ) = ‖f‖ ^ 2 := h.trans (by exact_mod_cast h2)
  linarith

end NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsRawProbe



/-! ===== Round 87: gate A, G4 (the explicit continuous functional `B`) and G5 (flow conjugation).
G4: `B V = 2 Re⟪ι V, G⟫` with `ι = physicalSobolevEmbedCLM m`, `G = (i/L)·unitL2(P_j u)`; the hypothesis of
`chain_rule_sobolev` is discharged by the identification `⟪unitL2 φ, unitL2 ψ⟫ = L ∫₀ᴸ φ̄ ψ` (normalized Haar on
`AddCircle 1` = Lebesgue on `[0,1]`, then `x = L y`).
G5: with `ż := (√L)⁻¹ D birk(V_u)(V_P)` (the unit-transported variation in the direction `∂_t u = P_j u`),
`DF(z)[c e_k] = Re(c̄ · 2i ż_k)` (IN-BIRKHOFF symplecticity + compatibility), so by `wirtinger_of_riesz`
`(D e_k + i D(i e_k))/2 = i ż_k`, i.e. `ż_k = i ω_{j,k} z_k` with constant exactly `1` under the accepted (Terra r67)
convention `ω = −(D e_k + i D(i e_k))/(2 z_k)`; at `z_k = 0` both sides vanish (evenness from `chargeTransform_action`). -/

namespace NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsRawProbe

open MeasureTheory NlsGge.Pilot NlsGge.Birkhoff NlsGge.GKDefinitionDesign NlsGge.ThirdConsultation NlsGge.Atomic.Common
open NlsGge.Sobolev38 NlsGge.InfiniteVolume.Hierarchy NlsGge.Signed.Periodic
open scoped ContDiff ComplexConjugate

/-! ### G4 -/

theorem hiGenerator_periodic {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) {L : ℝ} (hp : Function.Periodic u L) (j : ℕ) :
    Function.Periodic (hiGenerator j u) L := fun x => by
  rw [hiGenerator_eq_eval hu, hiGenerator_eq_eval hu, jets_periodic hp]

/-- the generator `P_j u` as a smooth `L`-periodic field -/
noncomputable def Pfield (L : ℝ) (j : ℕ) (u : SmoothPeriodic L) : SmoothPeriodic L :=
  ⟨NlsGge.InfiniteVolume.SmoothField.ofContDiff (hiGenerator j u.val.toFun)
      (hiGenerator_smooth (smoothPeriodic_contDiff L u) j),
    hiGenerator_periodic (smoothPeriodic_contDiff L u) u.property j⟩

theorem Pfield_apply (L : ℝ) (j : ℕ) (u : SmoothPeriodic L) (x : ℝ) :
    (Pfield L j u).val.toFun x = hiGenerator j u.val.toFun x := rfl

/-- **the `L²`/`[0,1]` identification and the substitution `x = L y`** -/
theorem inner_unitL2 (L : ℝ) (hL : 0 < L) (φ ψ : SmoothPeriodic L) :
    inner ℂ (CP7NormalFormProbe.unitL2 L φ) (CP7NormalFormProbe.unitL2 L ψ) =
      (L : ℂ) * ∫ x in (0 : ℝ)..L, conj (φ.val.toFun x) * ψ.val.toFun x := by
  have h1 : inner ℂ (CP7NormalFormProbe.unitL2 L φ) (CP7NormalFormProbe.unitL2 L ψ) =
      ∫ t, smoothCircle 1 (CP7NormalFormProbe.periodUnitize L ψ) t *
        conj (smoothCircle 1 (CP7NormalFormProbe.periodUnitize L φ) t) ∂AddCircle.haarAddCircle :=
    ContinuousMap.inner_toLp (𝕜 := ℂ) AddCircle.haarAddCircle _ _
  rw [h1, AddCircle.integral_haarAddCircle, inv_one, one_smul,
    ← AddCircle.intervalIntegral_preimage (1 : ℝ) 0]
  have e : ∀ a : ℝ, smoothCircle 1 (CP7NormalFormProbe.periodUnitize L ψ) (a : AddCircle (1 : ℝ)) *
      conj (smoothCircle 1 (CP7NormalFormProbe.periodUnitize L φ) (a : AddCircle (1 : ℝ))) =
      (L : ℂ) ^ 2 * (conj (φ.val.toFun (L * a)) * ψ.val.toFun (L * a)) := by
    intro a
    rw [smoothCircle_coe, smoothCircle_coe]
    show (L : ℂ) * ψ.val.toFun (L * a) * conj ((L : ℂ) * φ.val.toFun (L * a)) = _
    rw [map_mul, Complex.conj_ofReal]
    ring
  rw [intervalIntegral.integral_congr (fun a _ => e a), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun x => conj (φ.val.toFun x) * ψ.val.toFun x) hL.ne',
    zero_add, mul_zero, mul_one, Complex.real_smul]
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  push_cast
  field_simp

/-- `G = (i/L) · unitL2(P_j u)` -/
noncomputable def Gvec (L : ℝ) (j : ℕ) (u : SmoothPeriodic L) : PhysicalL2 :=
  (Complex.I / (L : ℂ)) • CP7NormalFormProbe.unitL2 L (Pfield L j u)

/-- **the explicit continuous functional** `B V = 2 Re⟪ι V, G⟫` -/
noncomputable def Bfun (L : ℝ) (j m : ℕ) (u : SmoothPeriodic L) : PhysicalSobolev38 (m : ℝ) →L[ℝ] ℝ :=
  (2 : ℝ) • (Complex.reCLM.comp (((innerSL ℂ (Gvec L j u)).restrictScalars ℝ).comp
    (SobolevEmbedCLM.physicalSobolevEmbedCLM m)))

theorem Bfun_apply (L : ℝ) (j m : ℕ) (u : SmoothPeriodic L) (V : PhysicalSobolev38 (m : ℝ)) :
    Bfun L j m u V = 2 * (inner ℂ (physicalSobolevEmbed m V) (Gvec L j u)).re := by
  simp only [Bfun, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', innerSL_apply_apply, Complex.reCLM_apply, smul_eq_mul,
    SobolevEmbedCLM.physicalSobolevEmbedCLM_apply]
  congr 1
  exact inner_re_symm (𝕜 := ℂ) _ _

theorem Bfun_unitL2 (L : ℝ) (hL : 0 < L) (j m : ℕ) (u φ : SmoothPeriodic L) :
    Bfun L j m u (physicalSobolevRecover m (CP7NormalFormProbe.unitL2 L φ)) =
      2 * (∫ x in (0 : ℝ)..L, (starRingEnd ℂ) (φ.val.toFun x) * (Complex.I * hiGenerator j u.val.toFun x)).re := by
  rw [Bfun_apply, embed_recover_unitL2, Gvec, inner_smul_right, inner_unitL2 L hL]
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have h : Complex.I / (L : ℂ) * ((L : ℂ) * ∫ x in (0 : ℝ)..L, conj (φ.val.toFun x) * (Pfield L j u).val.toFun x) =
      ∫ x in (0 : ℝ)..L, (starRingEnd ℂ) (φ.val.toFun x) * (Complex.I * hiGenerator j u.val.toFun x) := by
    rw [← mul_assoc, div_mul_cancel₀ _ hL', ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [Pfield_apply]
    ring
  rw [h]

/-- **G4: the chain rule with the explicit functional** -/
theorem chain_rule_explicit (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (j m : ℕ) (hm : 1 ≤ m) (hj : j ≤ m)
    (u : SmoothPeriodic L) (V : PhysicalSobolev38 (m : ℝ)) :
    fderiv ℝ (NormalFormIdentification.chargeTransform L j m)
        ((Real.sqrt L)⁻¹ • birkhoffSobolev m (physicalSobolevRecover m (CP7NormalFormProbe.unitL2 L u)))
        ((Real.sqrt L)⁻¹ • fderiv ℝ (birkhoffSobolev m) (physicalSobolevRecover m (CP7NormalFormProbe.unitL2 L u)) V) =
      2 * (inner ℂ (physicalSobolevEmbed m V) (Gvec L j u)).re := by
  rw [chain_rule_sobolev hIN L hL j m hm hj u (Bfun L j m u) (fun φ => Bfun_unitL2 L hL j m u φ) V, Bfun_apply]

/-! ### G5 -/

/-- derivative compatibility `ι_seq ∘ D birk(V) = D Φ(ι V) ∘ ι` (IN-BIRKHOFF clauses 2 and 3) -/
theorem fderiv_birkhoff_compat (hIN : INBirkhoffStatement) (m : ℕ) (V W : PhysicalSobolev38 (m : ℝ)) :
    sequenceSobolevEmbed m (fderiv ℝ (birkhoffSobolev m) V W) =
      fderiv ℝ physicalBirkhoff (physicalSobolevEmbed m V) (physicalSobolevEmbed m W) := by
  have hb : DifferentiableAt ℝ (birkhoffSobolev m) V :=
    ((hIN.2.1 m).1 V (Set.mem_univ _)).differentiableAt
  have hp : DifferentiableAt ℝ physicalBirkhoff (SobolevEmbedCLM.physicalSobolevEmbedCLM m V) :=
    differentiableAt_physicalBirkhoff_of_symplectic hIN.2.2.1 _
  have hfun : (fun x => SobolevEmbedCLM.sequenceSobolevEmbedCLM m (birkhoffSobolev m x)) =
      fun x => physicalBirkhoff (SobolevEmbedCLM.physicalSobolevEmbedCLM m x) := by
    funext x
    rw [SobolevEmbedCLM.sequenceSobolevEmbedCLM_apply, SobolevEmbedCLM.physicalSobolevEmbedCLM_apply]
    exact (hIN.2.1 m).2.2.2.2.1 x
  have h1 : HasFDerivAt (fun x => SobolevEmbedCLM.sequenceSobolevEmbedCLM m (birkhoffSobolev m x))
      ((SobolevEmbedCLM.sequenceSobolevEmbedCLM m).comp (fderiv ℝ (birkhoffSobolev m) V)) V :=
    (SobolevEmbedCLM.sequenceSobolevEmbedCLM m).hasFDerivAt.comp V hb.hasFDerivAt
  have h2 : HasFDerivAt (fun x => physicalBirkhoff (SobolevEmbedCLM.physicalSobolevEmbedCLM m x))
      ((fderiv ℝ physicalBirkhoff (SobolevEmbedCLM.physicalSobolevEmbedCLM m V)).comp
        (SobolevEmbedCLM.physicalSobolevEmbedCLM m)) V :=
    hp.hasFDerivAt.comp V (SobolevEmbedCLM.physicalSobolevEmbedCLM m).hasFDerivAt
  rw [hfun] at h1
  have h := congrArg (fun T => T W) (h1.unique h2)
  simp only [ContinuousLinearMap.comp_apply, SobolevEmbedCLM.sequenceSobolevEmbedCLM_apply,
    SobolevEmbedCLM.physicalSobolevEmbedCLM_apply] at h
  exact h

theorem coordVec_rsmul (m : ℕ) (k : ℤ) (a : ℝ) (c : ℂ) :
    a • coordVec m k c = coordVec m k ((a : ℂ) * c) := by
  apply carrierCoe38_injective
  rw [carrierCoe38_rsmul]
  funext n
  simp only [coordVec, carrierCoe38_mk, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  split_ifs <;> simp

theorem seqEmbed_coordVec (m : ℕ) (k : ℤ) (c : ℂ) :
    sequenceSobolevEmbed m (coordVec m k c) = lp.single 2 k c := by
  apply lp.ext
  rw [sequenceSobolevEmbed_coe, lp.coeFn_single, coordVec, carrierCoe38_mk]

/-- **Riesz form of the coordinate derivative**: `DF(z)[c e_k] = Re(c̄ · 2i ż_k)` -/
theorem fderiv_coord_riesz (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (j m : ℕ) (hm : 1 ≤ m) (hj : j ≤ m)
    (u : SmoothPeriodic L) (k : ℤ) (c : ℂ) :
    fderiv ℝ (NormalFormIdentification.chargeTransform L j m)
        ((Real.sqrt L)⁻¹ • birkhoffSobolev m (physicalSobolevRecover m (CP7NormalFormProbe.unitL2 L u)))
        (coordVec m k c) =
      ((starRingEnd ℂ) c * (2 * Complex.I * carrierCoe38 _ ((Real.sqrt L)⁻¹ •
        fderiv ℝ (birkhoffSobolev m) (physicalSobolevRecover m (CP7NormalFormProbe.unitL2 L u))
          (physicalSobolevRecover m (CP7NormalFormProbe.unitL2 L (Pfield L j u)))) k)).re := by
  set Vu := physicalSobolevRecover m (CP7NormalFormProbe.unitL2 L u) with hVu
  set Vp := physicalSobolevRecover m (CP7NormalFormProbe.unitL2 L (Pfield L j u)) with hVp
  obtain ⟨E, hE, -⟩ := birkhoffSobolev_fderiv_equiv hIN m Vu
  have hs : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
  set V := E.symm (Real.sqrt L • coordVec m k c) with hV
  have hDV : fderiv ℝ (birkhoffSobolev m) Vu V = Real.sqrt L • coordVec m k c := by
    rw [← hE]
    exact E.apply_symm_apply _
  have hw : (Real.sqrt L)⁻¹ • fderiv ℝ (birkhoffSobolev m) Vu V = coordVec m k c := by
    rw [hDV, smul_smul, inv_mul_cancel₀ hs, one_smul]
  have h4 := chain_rule_explicit hIN L hL j m hm hj u V
  rw [hw] at h4
  rw [h4, Gvec, inner_smul_right, ← embed_recover_unitL2 L m (Pfield L j u), ← hVp]
  have hsym := hIN.2.2.1 (physicalSobolevEmbed m Vu) (physicalSobolevEmbed m V) (physicalSobolevEmbed m Vp)
  rw [← fderiv_birkhoff_compat hIN m Vu V, ← fderiv_birkhoff_compat hIN m Vu Vp, hDV, coordVec_rsmul,
    seqEmbed_coordVec, lp.inner_single_left, RCLike.inner_apply', sequenceSobolevEmbed_coe] at hsym
  set X := inner ℂ (physicalSobolevEmbed m V) (physicalSobolevEmbed m Vp)
  set Dk := carrierCoe38 _ (fderiv ℝ (birkhoffSobolev m) Vu Vp) k
  have hcoe : carrierCoe38 _ ((Real.sqrt L)⁻¹ • fderiv ℝ (birkhoffSobolev m) Vu Vp) k =
      (((Real.sqrt L)⁻¹ : ℝ) : ℂ) * Dk := by
    rw [carrierCoe38_rsmul]; rfl
  rw [hcoe]
  have hY : ((starRingEnd ℂ) ((Real.sqrt L : ℂ) * c) * Dk).im = Real.sqrt L * ((starRingEnd ℂ) c * Dk).im := by
    rw [map_mul, Complex.conj_ofReal, mul_assoc, Complex.im_ofReal_mul]
  rw [hY] at hsym
  have eL : Complex.I / (L : ℂ) = ((L⁻¹ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have eR : (starRingEnd ℂ) c * (2 * Complex.I * ((((Real.sqrt L)⁻¹ : ℝ) : ℂ) * Dk)) =
      ((2 * (Real.sqrt L)⁻¹ : ℝ) : ℂ) * (Complex.I * ((starRingEnd ℂ) c * Dk)) := by push_cast; ring
  rw [eL, eR, mul_assoc, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.I_mul_re, Complex.I_mul_re,
    ← hsym]
  have hk : L⁻¹ * Real.sqrt L = (Real.sqrt L)⁻¹ := by
    have hs' : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
    field_simp
    exact Real.sq_sqrt hL.le
  rw [← hk]
  ring

/-- at a zero coordinate the coordinate derivative vanishes (evenness, `chargeTransform_action`) -/
theorem fderiv_coord_eq_zero_of_zero (L : ℝ) (j m : ℕ) (hm : 1 ≤ m) (hj : j ≤ m) (k : ℤ)
    (z : SobolevCarrier38 (m : ℝ)) (h0 : carrierCoe38 _ z k = 0) (c : ℂ) :
    fderiv ℝ (NormalFormIdentification.chargeTransform L j m) z (coordVec m k c) = 0 := by
  set F := NormalFormIdentification.chargeTransform L j m with hF
  set v := coordVec m k c with hv
  have hFd : HasFDerivAt F (fderiv ℝ F z) z :=
    ((NormalFormIdentification.chargeTransform_analytic L j m hj z (Set.mem_univ _)).differentiableAt).hasFDerivAt
  have hFd0 : HasFDerivAt F (fderiv ℝ F z) (z + (0 : ℝ) • v) := by rw [zero_smul, add_zero]; exact hFd
  have hl : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have hl' : HasDerivAt (fun t : ℝ => z + (-t) • v) (-v) 0 := by
    simpa using ((hasDerivAt_neg (0 : ℝ)).smul_const v).const_add z
  have hg : HasDerivAt (fun t : ℝ => F (z + t • v)) (fderiv ℝ F z v) 0 := by
    have h := hFd0.comp_hasDerivAt (0 : ℝ) hl
    exact h
  have hFd0' : HasFDerivAt F (fderiv ℝ F z) (z + (-(0 : ℝ)) • v) := by rw [neg_zero]; exact hFd0
  have hg' : HasDerivAt (fun t : ℝ => F (z + (-t) • v)) (fderiv ℝ F z (-v)) 0 := by
    have h := hFd0'.comp_hasDerivAt (0 : ℝ) hl'
    exact h
  have heven : (fun t : ℝ => F (z + (-t) • v)) = fun t : ℝ => F (z + t • v) := by
    funext t
    refine NormalFormIdentification.chargeTransform_action L j m hm hj _ _ fun n => ?_
    rw [sequenceSobolevEmbed_coe, sequenceSobolevEmbed_coe]
    simp only [carrierCoe38_add', carrierCoe38_rsmul, hv, coordVec, carrierCoe38_mk, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split_ifs with hn
    · rw [hn, h0]
      simp
    · simp
  rw [heven, map_neg] at hg'
  have := hg.unique hg'
  linarith

/-- **G5 / gate A: flow conjugation** `ż_k = i ω_{j,k}(z) z_k` (constant exactly `1`), conditional on IN-BIRKHOFF.
`z = (√L)⁻¹ Φ(V_u)` is the normalized coordinate of `u`, `ż = (√L)⁻¹ DΦ(V_u)(V_P)` the transported variation in the
direction `∂_t u = P_j u` (`IsComponentSolution`), and `rawWirtingerAt` the accepted Wirtinger quotient. -/
theorem flow_conjugation (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (j m : ℕ) (hm : 1 ≤ m) (hj : j ≤ m)
    (u : SmoothPeriodic L) (k : ℤ) :
    carrierCoe38 _ ((Real.sqrt L)⁻¹ •
        fderiv ℝ (birkhoffSobolev m) (physicalSobolevRecover m (CP7NormalFormProbe.unitL2 L u))
          (physicalSobolevRecover m (CP7NormalFormProbe.unitL2 L (Pfield L j u)))) k =
      Complex.I * rawWirtingerAt L j m k
          ((Real.sqrt L)⁻¹ • birkhoffSobolev m (physicalSobolevRecover m (CP7NormalFormProbe.unitL2 L u))) *
        carrierCoe38 _ ((Real.sqrt L)⁻¹ • birkhoffSobolev m (physicalSobolevRecover m (CP7NormalFormProbe.unitL2 L u))) k := by
  set z := (Real.sqrt L)⁻¹ • birkhoffSobolev m (physicalSobolevRecover m (CP7NormalFormProbe.unitL2 L u)) with hz
  set zd := carrierCoe38 _ ((Real.sqrt L)⁻¹ •
        fderiv ℝ (birkhoffSobolev m) (physicalSobolevRecover m (CP7NormalFormProbe.unitL2 L u))
          (physicalSobolevRecover m (CP7NormalFormProbe.unitL2 L (Pfield L j u)))) k with hzd
  have hW := wirtinger_of_riesz (fderiv ℝ (NormalFormIdentification.chargeTransform L j m) z).toLinearMap
    (fun c => coordVec m k c) (2 * Complex.I * zd) (fun c => fderiv_coord_riesz hIN L hL j m hm hj u k c)
  simp only [ContinuousLinearMap.coe_coe] at hW
  have hX : (((fderiv ℝ (NormalFormIdentification.chargeTransform L j m) z (coordVec m k 1) : ℝ) : ℂ) +
      Complex.I * ((fderiv ℝ (NormalFormIdentification.chargeTransform L j m) z (coordVec m k Complex.I) : ℝ) : ℂ)) / 2 =
      Complex.I * zd := by
    rw [hW]; ring
  unfold rawWirtingerAt
  split_ifs with h0
  · rw [fderiv_coord_eq_zero_of_zero L j m hm hj k z h0, fderiv_coord_eq_zero_of_zero L j m hm hj k z h0] at hX
    have : Complex.I * zd = 0 := by rw [← hX]; simp
    have hzd0 : zd = 0 := by
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h Complex.I_ne_zero
      · exact h
    rw [hzd0, h0, mul_zero]
  · rw [hX, mul_assoc, div_mul_cancel₀ _ h0]
    linear_combination zd * Complex.I_sq

end NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsRawProbe



/-! ===== Round 88: gate A along actual trajectories.  For a family `u : ℝ → SmoothPeriodic L`, jointly `C¹` in
`(t, x)`, solving `∂_t u = P_j u` pointwise (the `IsComponentSolution` form), the curve `t ↦ unitL2 L (u t)` is
differentiable in `L²` with derivative `unitL2 L (P_j u t)` (uniform mean-value estimate on a compact, then the
continuous linear `toLp`), and the coordinates `z_k(t) = (√L)⁻¹ Φ(u t)_k` satisfy `ż_k(t) = i ω_{j,k}(z(t)) z_k(t)`. -/

namespace NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsRawProbe

open MeasureTheory NlsGge.Pilot NlsGge.Birkhoff NlsGge.GKDefinitionDesign NlsGge.ThirdConsultation NlsGge.Atomic.Common
open NlsGge.Sobolev38 NlsGge.InfiniteVolume.Hierarchy NlsGge.Signed.Periodic
open scoped ContDiff ComplexConjugate

/-- sup-norm time derivative of a 1-periodic family with jointly continuous time derivative -/
theorem hasDerivAt_continuousMap_of_uniform (c c' : ℝ → C(AddCircle (1 : ℝ), ℂ)) (g g' : ℝ → ℝ → ℂ)
    (hc : ∀ (s y : ℝ), c s (y : AddCircle (1 : ℝ)) = g s y) (hc' : ∀ (s y : ℝ), c' s (y : AddCircle (1 : ℝ)) = g' s y)
    (hgp : ∀ s, Function.Periodic (g s) 1) (hgp' : ∀ s, Function.Periodic (g' s) 1)
    (hcont : Continuous fun p : ℝ × ℝ => g' p.1 p.2)
    (hd : ∀ s y, HasDerivAt (fun r => g r y) (g' s y) s) (t : ℝ) :
    HasDerivAt c (c' t) t := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hK : IsCompact (Set.Icc (t - 1) (t + 1) ×ˢ Set.Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have huc := hK.uniformContinuousOn_of_continuous hcont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδε⟩ := huc ε hε
  have hδ' : 0 < min δ 1 := lt_min hδ one_pos
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ'] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro x
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  set y0 := Int.fract y with hy0
  have hper : ∀ f : ℝ → ℂ, Function.Periodic f 1 → f y = f y0 := fun f hf => by
    rw [← hf.sub_int_mul_eq ⌊y⌋, mul_one]
    rfl
  have hy0m : y0 ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg y, (Int.fract_lt_one y).le⟩
  have happ : (c (t + h) - c t - h • c' t) (y : AddCircle (1 : ℝ)) = g (t + h) y0 - g t y0 - h • g' t y0 := by
    rw [ContinuousMap.sub_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply]
    have e1 := hc (t + h) y
    have e2 := hc t y
    have e3 := hc' t y
    simp only [QuotientAddGroup.mk] at e1 e2 e3 ⊢
    rw [e1, e2, e3, hper _ (hgp (t + h)), hper _ (hgp t), hper _ (hgp' t)]
  rw [happ]
  set F : ℝ → ℂ := fun r => g r y0 - r • g' t y0 with hF
  have hFd : ∀ r ∈ Metric.ball t (min δ 1), HasDerivWithinAt F (g' r y0 - g' t y0) (Metric.ball t (min δ 1)) r := by
    intro r _
    have h1 := (hd r y0).sub ((hasDerivAt_id r).smul_const (g' t y0))
    rw [one_smul] at h1
    exact h1.hasDerivWithinAt
  have hbound : ∀ r ∈ Metric.ball t (min δ 1), ‖g' r y0 - g' t y0‖ ≤ ε := by
    intro r hr
    rw [Metric.mem_ball, Real.dist_eq] at hr
    have hr1 : |r - t| < δ := lt_of_lt_of_le hr (min_le_left _ _)
    have hr2 : |r - t| < 1 := lt_of_lt_of_le hr (min_le_right _ _)
    have hrm : (r, y0) ∈ Set.Icc (t - 1) (t + 1) ×ˢ Set.Icc (0 : ℝ) 1 := by
      refine ⟨⟨?_, ?_⟩, hy0m⟩ <;> [linarith [neg_abs_le (r - t)]; linarith [le_abs_self (r - t)]]
    have htm : (t, y0) ∈ Set.Icc (t - 1) (t + 1) ×ˢ Set.Icc (0 : ℝ) 1 := ⟨⟨by linarith, by linarith⟩, hy0m⟩
    have hdist : dist (r, y0) (t, y0) < δ := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq]
      exact max_lt hr1 hδ
    have := hδε (r, y0) hrm (t, y0) htm hdist
    rw [dist_eq_norm] at this
    exact this.le
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hFd hbound (convex_ball t (min δ 1))
    (Metric.mem_ball_self hδ') (show t + h ∈ Metric.ball t (min δ 1) by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left]; rwa [Real.norm_eq_abs] at hh)
  have e : F (t + h) - F t = g (t + h) y0 - g t y0 - h • g' t y0 := by
    simp only [hF, add_smul]
    abel
  rw [e, add_sub_cancel_left] at hmv
  exact hmv

/-- **the `L²` curve of an actual smooth solution is differentiable, with derivative the generator** -/
theorem hasDerivAt_unitL2_of_solution (L : ℝ) (j : ℕ) (u : ℝ → SmoothPeriodic L)
    (hU : ContDiff ℝ 1 (fun p : ℝ × ℝ => (u p.1).val.toFun p.2))
    (hsol : ∀ t x, HasDerivAt (fun s => (u s).val.toFun x) (hiGenerator j (u t).val.toFun x) t) (t : ℝ) :
    HasDerivAt (fun s => CP7NormalFormProbe.unitL2 L (u s)) (CP7NormalFormProbe.unitL2 L (Pfield L j (u t))) t := by
  have hP : Continuous fun p : ℝ × ℝ => hiGenerator j (u p.1).val.toFun p.2 := by
    have hfd : Continuous fun p : ℝ × ℝ => fderiv ℝ (fun p : ℝ × ℝ => (u p.1).val.toFun p.2) p (1, 0) :=
      (hU.continuous_fderiv one_ne_zero).clm_apply continuous_const
    refine hfd.congr fun p => ?_
    have hl : HasDerivAt (fun s : ℝ => (s, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    have h1 : HasDerivAt (fun s => (u s).val.toFun p.2)
        (fderiv ℝ (fun p : ℝ × ℝ => (u p.1).val.toFun p.2) (p.1, p.2) (1, 0)) p.1 := by
      have h := ((hU.differentiable one_ne_zero) (p.1, p.2)).hasFDerivAt.comp_hasDerivAt p.1 hl
      exact h
    exact h1.unique (hsol p.1 p.2)
  have hc := hasDerivAt_continuousMap_of_uniform
    (fun s => smoothCircle 1 (CP7NormalFormProbe.periodUnitize L (u s)))
    (fun s => smoothCircle 1 (CP7NormalFormProbe.periodUnitize L (Pfield L j (u s))))
    (fun s y => (L : ℂ) * (u s).val.toFun (L * y)) (fun s y => (L : ℂ) * hiGenerator j (u s).val.toFun (L * y))
    (fun s (y : ℝ) => smoothCircle_coe 1 _ y) (fun s (y : ℝ) => smoothCircle_coe 1 _ y)
    (fun s => (CP7NormalFormProbe.periodUnitize L (u s)).property)
    (fun s => (CP7NormalFormProbe.periodUnitize L (Pfield L j (u s))).property)
    (continuous_const.mul (hP.comp (continuous_fst.prodMk (continuous_const.mul continuous_snd))))
    (fun s y => (hsol s (L * y)).const_mul (L : ℂ)) t
  have h := ((ContinuousMap.toLp (E := ℂ) 2 (AddCircle.haarAddCircle (T := (1 : ℝ))) ℂ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hc
  exact h

/-- **gate A along trajectories**: `ż_k(t) = i ω_{j,k}(z(t)) z_k(t)` for `z(t) = (√L)⁻¹ Φ(u t)`, conditional on IN-BIRKHOFF -/
theorem coord_hasDerivAt_along_solution (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (j m : ℕ) (hm : 1 ≤ m)
    (hj : j ≤ m) (u : ℝ → SmoothPeriodic L)
    (hU : ContDiff ℝ 1 (fun p : ℝ × ℝ => (u p.1).val.toFun p.2))
    (hsol : ∀ t x, HasDerivAt (fun s => (u s).val.toFun x) (hiGenerator j (u t).val.toFun x) t) (k : ℤ) (t : ℝ) :
    HasDerivAt (fun s => carrierCoe38 _ ((Real.sqrt L)⁻¹ •
        birkhoffSobolev m (physicalSobolevRecover m (CP7NormalFormProbe.unitL2 L (u s)))) k)
      (Complex.I * rawWirtingerAt L j m k
          ((Real.sqrt L)⁻¹ • birkhoffSobolev m (physicalSobolevRecover m (CP7NormalFormProbe.unitL2 L (u t)))) *
        carrierCoe38 _ ((Real.sqrt L)⁻¹ •
          birkhoffSobolev m (physicalSobolevRecover m (CP7NormalFormProbe.unitL2 L (u t)))) k) t := by
  rw [← flow_conjugation hIN L hL j m hm hj (u t) k]
  have hfun : (fun s => carrierCoe38 _ ((Real.sqrt L)⁻¹ •
        birkhoffSobolev m (physicalSobolevRecover m (CP7NormalFormProbe.unitL2 L (u s)))) k) =
      fun s => (((Real.sqrt L)⁻¹ : ℝ) : ℂ) *
        lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 k (physicalBirkhoff (CP7NormalFormProbe.unitL2 L (u s))) := by
    funext s
    rw [carrierCoe38_rsmul, Pi.smul_apply, smul_eq_mul, ← sequenceSobolevEmbed_coe, (hIN.2.1 m).2.2.2.2.1,
      embed_recover_unitL2]
    rfl
  have hval : carrierCoe38 _ ((Real.sqrt L)⁻¹ • fderiv ℝ (birkhoffSobolev m)
        (physicalSobolevRecover m (CP7NormalFormProbe.unitL2 L (u t)))
        (physicalSobolevRecover m (CP7NormalFormProbe.unitL2 L (Pfield L j (u t))))) k =
      (((Real.sqrt L)⁻¹ : ℝ) : ℂ) * lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 k
        (fderiv ℝ physicalBirkhoff (CP7NormalFormProbe.unitL2 L (u t))
          (CP7NormalFormProbe.unitL2 L (Pfield L j (u t)))) := by
    rw [carrierCoe38_rsmul, Pi.smul_apply, smul_eq_mul, ← sequenceSobolevEmbed_coe, fderiv_birkhoff_compat hIN,
      embed_recover_unitL2, embed_recover_unitL2]
    rfl
  rw [hfun, hval]
  have hw := hasDerivAt_unitL2_of_solution L j u hU hsol t
  have hp := (differentiableAt_physicalBirkhoff_of_symplectic hIN.2.2.1
    (CP7NormalFormProbe.unitL2 L (u t))).hasFDerivAt
  have h1 := ((lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 k).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    (hp.comp_hasDerivAt t hw)
  have h2 := h1.const_mul (((Real.sqrt L)⁻¹ : ℝ) : ℂ)
  exact h2

end NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsRawProbe



/-! ===== Round 88: gate B, part 1 (hard-chain).  The rotated coordinates `t ↦ (e^{i t ω_k} z_k)` of a smooth
field form a `C¹` curve in `h^m` solving the coordinate ODE `ż_k = i ω_{j,k}(z) z_k` (frequency evaluated AT the
rotated point: rotation invariance of the Wirtinger quotient, `rawWirtingerAt_rot`).  Conditional on IN-BIRKHOFF. -/

namespace NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsRawProbe

open MeasureTheory Filter Topology NlsGge.Pilot NlsGge.Birkhoff NlsGge.GKDefinitionDesign NlsGge.ThirdConsultation
open NlsGge.Atomic.Common NlsGge.Sobolev38 NlsGge.InfiniteVolume.Hierarchy NlsGge.Signed.Periodic
open scoped ContDiff ComplexConjugate

/-- coordinatewise rotation `(e^{iθ_n} z_n)_n` on `h^m` -/
noncomputable def rotCarrier (m : ℕ) (θ : ℤ → ℝ) (z : SobolevCarrier38 (m : ℝ)) : SobolevCarrier38 (m : ℝ) :=
  carrierMk38 _ (fun n => Complex.exp ((θ n : ℂ) * Complex.I) * carrierCoe38 _ z n)
    (seq_mem_of_norm_eq (carrierCoe38_mem _ z) fun n => by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])

theorem rotCarrier_apply (m : ℕ) (θ : ℤ → ℝ) (z : SobolevCarrier38 (m : ℝ)) (n : ℤ) :
    carrierCoe38 _ (rotCarrier m θ z) n = Complex.exp ((θ n : ℂ) * Complex.I) * carrierCoe38 _ z n := rfl

theorem rotCarrier_add_smul (m : ℕ) (θ : ℤ → ℝ) (z v : SobolevCarrier38 (m : ℝ)) (s : ℝ) :
    rotCarrier m θ (z + s • v) = rotCarrier m θ z + s • rotCarrier m θ v := by
  apply carrierCoe38_injective
  rw [carrierCoe38_add', carrierCoe38_rsmul]
  funext n
  simp only [rotCarrier_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, carrierCoe38_add', carrierCoe38_rsmul]
  ring

theorem rotCarrier_coordVec (m : ℕ) (θ : ℤ → ℝ) (k : ℤ) (c : ℂ) :
    rotCarrier m θ (coordVec m k c) = coordVec m k (Complex.exp ((θ k : ℂ) * Complex.I) * c) := by
  apply carrierCoe38_injective
  funext n
  simp only [rotCarrier_apply, coordVec, carrierCoe38_mk, Pi.single_apply]
  split_ifs with h
  · rw [h]
  · simp

theorem chargeTransform_rot (L : ℝ) (j m : ℕ) (hm : 1 ≤ m) (hj : j ≤ m) (θ : ℤ → ℝ) (w : SobolevCarrier38 (m : ℝ)) :
    NormalFormIdentification.chargeTransform L j m (rotCarrier m θ w) =
      NormalFormIdentification.chargeTransform L j m w := by
  refine NormalFormIdentification.chargeTransform_action L j m hm hj _ _ fun n => ?_
  rw [sequenceSobolevEmbed_coe, sequenceSobolevEmbed_coe, rotCarrier_apply, norm_mul,
    Complex.norm_exp_ofReal_mul_I, one_mul]

theorem fderiv_rot (L : ℝ) (j m : ℕ) (hm : 1 ≤ m) (hj : j ≤ m) (θ : ℤ → ℝ) (z v : SobolevCarrier38 (m : ℝ)) :
    fderiv ℝ (NormalFormIdentification.chargeTransform L j m) (rotCarrier m θ z) (rotCarrier m θ v) =
      fderiv ℝ (NormalFormIdentification.chargeTransform L j m) z v := by
  set F := NormalFormIdentification.chargeTransform L j m with hF
  have hFa : ∀ w, HasFDerivAt F (fderiv ℝ F w) w := fun w =>
    ((NormalFormIdentification.chargeTransform_analytic L j m hj w (Set.mem_univ _)).differentiableAt).hasFDerivAt
  have hl : ∀ a b : SobolevCarrier38 (m : ℝ), HasDerivAt (fun s : ℝ => a + s • b) b 0 := fun a b => by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add a
  have line : ∀ a b : SobolevCarrier38 (m : ℝ), HasDerivAt (fun s : ℝ => F (a + s • b)) (fderiv ℝ F a b) 0 := by
    intro a b
    have hF0 : HasFDerivAt F (fderiv ℝ F a) (a + (0 : ℝ) • b) := by rw [zero_smul, add_zero]; exact hFa a
    have h := hF0.comp_hasDerivAt (0 : ℝ) (hl a b)
    exact h
  have h1 := line (rotCarrier m θ z) (rotCarrier m θ v)
  have heq : (fun s : ℝ => F (rotCarrier m θ z + s • rotCarrier m θ v)) = fun s => F (z + s • v) := by
    funext s
    rw [← rotCarrier_add_smul, hF, chargeTransform_rot L j m hm hj]
  rw [heq] at h1
  exact h1.unique (line z v)

/-- **rotation invariance of the Wirtinger quotient** (source: "rotation invariance makes each quotient depend
only on the actions") -/
theorem rawWirtingerAt_rot (L : ℝ) (j m : ℕ) (hm : 1 ≤ m) (hj : j ≤ m) (k : ℤ) (θ : ℤ → ℝ)
    (z : SobolevCarrier38 (m : ℝ)) :
    rawWirtingerAt L j m k (rotCarrier m θ z) = rawWirtingerAt L j m k z := by
  unfold rawWirtingerAt
  set a := Complex.exp ((θ k : ℂ) * Complex.I) with ha_def
  set p := Real.cos (θ k)
  set q := Real.sin (θ k)
  have ha : a = (p : ℂ) + (q : ℂ) * Complex.I := by
    rw [ha_def, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hpq : p ^ 2 + q ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ k)
  set F := NormalFormIdentification.chargeTransform L j m
  set A1 := fderiv ℝ F (rotCarrier m θ z) (coordVec m k 1)
  set Ai := fderiv ℝ F (rotCarrier m θ z) (coordVec m k Complex.I)
  set B1 := fderiv ℝ F z (coordVec m k 1)
  set Bi := fderiv ℝ F z (coordVec m k Complex.I)
  have hlin : ∀ c : ℂ, fderiv ℝ F (rotCarrier m θ z) (coordVec m k c) = c.re * A1 + c.im * Ai := by
    intro c
    rw [coordVec_decomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hA1 : p * A1 + q * Ai = B1 := by
    have h := fderiv_rot L j m hm hj θ z (coordVec m k 1)
    rw [rotCarrier_coordVec, ← ha_def, mul_one, hlin, ha] at h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, Complex.add_im, Complex.mul_im] at h
    linear_combination h
  have hAi : -q * A1 + p * Ai = Bi := by
    have h := fderiv_rot L j m hm hj θ z (coordVec m k Complex.I)
    rw [rotCarrier_coordVec, ← ha_def, hlin, ha] at h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, Complex.add_im, Complex.mul_im] at h
    linear_combination h
  have hA1' : A1 = p * B1 - q * Bi := by linear_combination p * hA1 - q * hAi - A1 * hpq
  have hAi' : Ai = q * B1 + p * Bi := by linear_combination q * hA1 + p * hAi - Ai * hpq
  have hg : ((A1 : ℂ) + Complex.I * (Ai : ℂ)) = a * ((B1 : ℂ) + Complex.I * (Bi : ℂ)) := by
    rw [hA1', hAi', ha]
    push_cast
    linear_combination (-(q : ℂ) * (Bi : ℂ)) * Complex.I_sq
  have hzk : carrierCoe38 _ (rotCarrier m θ z) k = a * carrierCoe38 _ z k := rfl
  have ha0 : a ≠ 0 := Complex.exp_ne_zero _
  rw [hzk]
  by_cases h0 : carrierCoe38 _ z k = 0
  · rw [if_pos (by rw [h0, mul_zero]), if_pos h0]
  · rw [if_neg (mul_ne_zero ha0 h0), if_neg h0, hg]
    field_simp

/-! ### the rotated curve in `h^m` -/

theorem tendsto_rotCarrier (m : ℕ) (fr : ℤ → ℝ) (y : SobolevCarrier38 (m : ℝ)) (t0 : ℝ) :
    Tendsto (fun t : ℝ => rotCarrier m (fun n => t * fr n) y) (𝓝 t0) (𝓝 (rotCarrier m (fun n => t0 * fr n) y)) := by
  refine NlsGge.NLS38.tendsto_carrier_of_dominated (m : ℝ) _ _
    (fun n => 4 * (sobolevModeWeight (m : ℝ) n * ‖carrierCoe38 (m : ℝ) y n‖ ^ 2))
    ((carrier_hasSum_norm_sq38 (m : ℝ) y).summable.mul_left 4) (Eventually.of_forall fun t n => ?_)
    (fun n => ?_)
  · have h1 : ‖carrierCoe38 _ (rotCarrier m (fun n => t * fr n) y) n -
        carrierCoe38 _ (rotCarrier m (fun n => t0 * fr n) y) n‖ ≤ 2 * ‖carrierCoe38 (m : ℝ) y n‖ := by
      rw [rotCarrier_apply, rotCarrier_apply, ← sub_mul, norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      calc _ ≤ ‖Complex.exp (((t * fr n : ℝ) : ℂ) * Complex.I)‖ +
            ‖Complex.exp (((t0 * fr n : ℝ) : ℂ) * Complex.I)‖ := norm_sub_le _ _
        _ = 2 := by rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]; norm_num
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hw := (sobolevModeWeight_pos (m : ℝ) n).le
    calc _ ≤ sobolevModeWeight (m : ℝ) n * (2 * ‖carrierCoe38 (m : ℝ) y n‖) ^ 2 :=
          mul_le_mul_of_nonneg_left h2 hw
      _ = _ := by ring
  · have hc : Continuous fun t : ℝ =>
        Complex.exp (((t * fr n : ℝ) : ℂ) * Complex.I) * carrierCoe38 (m : ℝ) y n := by fun_prop
    exact hc.tendsto t0

theorem hasDerivAt_rotCoord (fr : ℝ) (c : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (((s * fr : ℝ) : ℂ) * Complex.I) * c)
      (Complex.exp (((t * fr : ℝ) : ℂ) * Complex.I) * (Complex.I * (fr : ℂ) * c)) t := by
  have h1 : HasDerivAt (fun s : ℝ => ((s * fr : ℝ) : ℂ)) (fr : ℂ) t := by
    simpa using (((hasDerivAt_id t).mul_const fr).ofReal_comp)
  have h3 := ((h1.mul_const Complex.I).cexp).mul_const c
  exact h3.congr_deriv (by ring)

/-- the rotated curve is differentiable in `h^m` once the infinitesimal generator `W = (i fr_n w_n)` lies in `h^m` -/
theorem hasDerivAt_rotCarrier (m : ℕ) (fr : ℤ → ℝ) (w W : SobolevCarrier38 (m : ℝ))
    (hW : ∀ n, carrierCoe38 _ W n = Complex.I * (fr n : ℂ) * carrierCoe38 _ w n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => rotCarrier m (fun n => s * fr n) w) (rotCarrier m (fun n => t * fr n) W) t := by
  refine NlsGge.InfiniteVolume.Nls.PeriodicLawsConditional.hasDerivAt_of_coordinate_rhs (m : ℝ) _
    (fun s => rotCarrier m (fun n => s * fr n) W)
    (continuous_iff_continuousAt.2 fun t0 => tendsto_rotCarrier m fr W t0) (fun s n => ?_) t
  rw [rotCarrier_apply, hW]
  exact hasDerivAt_rotCoord (fr n) (carrierCoe38 _ w n) s

/-! ### gate B, part 1 -/

theorem rawWirtingerAt_im (L : ℝ) (j m : ℕ) (hm : j + 1 ≤ m) (k : ℤ) (z : SobolevCarrier38 (m : ℝ)) :
    (rawWirtingerAt L j m k z).im = 0 := by
  rw [rawWirtingerAt_eq L j m hm k z]
  exact rawWirtinger_im L j k _

/-- **gate B, part 1**: the rotated initial coordinates `z(t) = (e^{i t fr_k(z₀)} z₀_k)` of a smooth field form a
`C¹` curve in `h^m` whose derivative is the rotated transported generator and which satisfies
`ż_k(t) = i fr_{j,k}(z(t)) z_k(t)` with the frequency evaluated at `z(t)` -/
theorem rotated_coordinates_solve (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (j m : ℕ) (hm : j + 1 ≤ m)
    (u : SmoothPeriodic L) (t : ℝ) :
    HasDerivAt (fun s : ℝ => rotCarrier m (fun n => s * (rawWirtingerAt L j m n
          ((Real.sqrt L)⁻¹ • birkhoffSobolev m (physicalSobolevRecover m (CP7NormalFormProbe.unitL2 L u)))).re)
          ((Real.sqrt L)⁻¹ • birkhoffSobolev m (physicalSobolevRecover m (CP7NormalFormProbe.unitL2 L u))))
        (rotCarrier m (fun n => t * (rawWirtingerAt L j m n
          ((Real.sqrt L)⁻¹ • birkhoffSobolev m (physicalSobolevRecover m (CP7NormalFormProbe.unitL2 L u)))).re)
          ((Real.sqrt L)⁻¹ • fderiv ℝ (birkhoffSobolev m) (physicalSobolevRecover m (CP7NormalFormProbe.unitL2 L u))
            (physicalSobolevRecover m (CP7NormalFormProbe.unitL2 L (Pfield L j u))))) t ∧
    ∀ k : ℤ,
      carrierCoe38 _ (rotCarrier m (fun n => t * (rawWirtingerAt L j m n
          ((Real.sqrt L)⁻¹ • birkhoffSobolev m (physicalSobolevRecover m (CP7NormalFormProbe.unitL2 L u)))).re)
          ((Real.sqrt L)⁻¹ • fderiv ℝ (birkhoffSobolev m) (physicalSobolevRecover m (CP7NormalFormProbe.unitL2 L u))
            (physicalSobolevRecover m (CP7NormalFormProbe.unitL2 L (Pfield L j u))))) k =
        Complex.I * rawWirtingerAt L j m k (rotCarrier m (fun n => t * (rawWirtingerAt L j m n
          ((Real.sqrt L)⁻¹ • birkhoffSobolev m (physicalSobolevRecover m (CP7NormalFormProbe.unitL2 L u)))).re)
          ((Real.sqrt L)⁻¹ • birkhoffSobolev m (physicalSobolevRecover m (CP7NormalFormProbe.unitL2 L u)))) *
          carrierCoe38 _ (rotCarrier m (fun n => t * (rawWirtingerAt L j m n
          ((Real.sqrt L)⁻¹ • birkhoffSobolev m (physicalSobolevRecover m (CP7NormalFormProbe.unitL2 L u)))).re)
          ((Real.sqrt L)⁻¹ • birkhoffSobolev m (physicalSobolevRecover m (CP7NormalFormProbe.unitL2 L u)))) k := by
  set z0 := (Real.sqrt L)⁻¹ • birkhoffSobolev m (physicalSobolevRecover m (CP7NormalFormProbe.unitL2 L u)) with hz0
  set zd := (Real.sqrt L)⁻¹ • fderiv ℝ (birkhoffSobolev m) (physicalSobolevRecover m (CP7NormalFormProbe.unitL2 L u))
    (physicalSobolevRecover m (CP7NormalFormProbe.unitL2 L (Pfield L j u))) with hzd
  set fr : ℤ → ℝ := fun n => (rawWirtingerAt L j m n z0).re with hfr
  have hreal : ∀ n, ((fr n : ℝ) : ℂ) = rawWirtingerAt L j m n z0 := fun n =>
    Complex.ext (by simp [hfr]) (by simp [hfr, rawWirtingerAt_im L j m hm n z0])
  have hW : ∀ n, carrierCoe38 _ zd n = Complex.I * (fr n : ℂ) * carrierCoe38 _ z0 n := by
    intro n
    rw [hreal n, hzd, hz0]
    exact flow_conjugation hIN L hL j m (by omega) (by omega) u n
  refine ⟨hasDerivAt_rotCarrier m fr z0 zd hW t, fun k => ?_⟩
  rw [rawWirtingerAt_rot L j m (by omega) (by omega) k, rotCarrier_apply, rotCarrier_apply, hW, ← hreal k]
  ring

end NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsRawProbe


/-! ===== Round 89: gate B, part 2 (hard-chain).  Pull the rotated curve back through `Φ⁻¹`.
(1) `rotClass t = ι_m Φ_m⁻¹(√L z(t))` does not depend on the order `m` (inverse-compatibility clause), hence lies in
every `H^M`, hence is the class of a smooth 1-periodic function (KST065), hence `= unitL2 L (rotField t)` for an actual
smooth `L`-periodic field (transport `φ(x) = L⁻¹ U(x/L)`); its normalized coordinates are exactly `z(t)`.
(2) `t ↦ V(t) = recover_m(unitL2 L (rotField t))` is differentiable in `H^m` with derivative `V_P(rotField t)`
(chain rule through the analytic `Φ_m⁻¹`, G3 invertibility, `flow_conjugation` at `rotField t`, and part 1).
Conditional only on `INBirkhoffStatement`. -/

namespace NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsRawProbe

open MeasureTheory Filter Topology NlsGge.Pilot NlsGge.Birkhoff NlsGge.GKDefinitionDesign NlsGge.ThirdConsultation
open NlsGge.Atomic.Common NlsGge.Sobolev38 NlsGge.InfiniteVolume.Hierarchy NlsGge.Signed.Periodic
open scoped ContDiff ComplexConjugate

/-- normalized initial coordinates `z₀ = (√L)⁻¹ Φ_M(V_u) ∈ h^M` -/
noncomputable def zInit (L : ℝ) (M : ℕ) (u : SmoothPeriodic L) : SobolevCarrier38 (M : ℝ) :=
  (Real.sqrt L)⁻¹ • birkhoffSobolev M (physicalSobolevRecover M (CP7NormalFormProbe.unitL2 L u))

/-- transported generator `ż₀ = (√L)⁻¹ DΦ_m(V_u)(V_P)` -/
noncomputable def zDot (L : ℝ) (j m : ℕ) (u : SmoothPeriodic L) : SobolevCarrier38 (m : ℝ) :=
  (Real.sqrt L)⁻¹ • fderiv ℝ (birkhoffSobolev m) (physicalSobolevRecover m (CP7NormalFormProbe.unitL2 L u))
    (physicalSobolevRecover m (CP7NormalFormProbe.unitL2 L (Pfield L j u)))

/-- the real frequencies `ω_k(z₀)` -/
noncomputable def freqVec (L : ℝ) (j m : ℕ) (u : SmoothPeriodic L) : ℤ → ℝ :=
  fun n => (rawWirtingerAt L j m n (zInit L m u)).re

/-- the rotated coordinates `z(t) = (e^{i t ω_k} z₀_k)` -/
noncomputable def zRot (L : ℝ) (j m : ℕ) (u : SmoothPeriodic L) (t : ℝ) : SobolevCarrier38 (m : ℝ) :=
  rotCarrier m (fun n => t * freqVec L j m u n) (zInit L m u)

/-- the pulled-back `L²` class `ι_m Φ_m⁻¹(√L z(t))` -/
noncomputable def rotClass (L : ℝ) (j m : ℕ) (u : SmoothPeriodic L) (t : ℝ) : PhysicalL2 :=
  physicalSobolevEmbed m (inverseBirkhoffSobolev m (Real.sqrt L • zRot L j m u t))

theorem zInit_coord (hIN : INBirkhoffStatement) (L : ℝ) (M : ℕ) (u : SmoothPeriodic L) (i : ℤ) :
    carrierCoe38 _ (zInit L M u) i =
      (((Real.sqrt L)⁻¹ : ℝ) : ℂ) * physicalBirkhoff (CP7NormalFormProbe.unitL2 L u) i := by
  rw [zInit, carrierCoe38_rsmul, Pi.smul_apply, smul_eq_mul, ← sequenceSobolevEmbed_coe, (hIN.2.1 M).2.2.2.2.1,
    embed_recover_unitL2]

/-- the pulled-back class does not depend on the Sobolev order -/
theorem rot_class_indep (hIN : INBirkhoffStatement) (L : ℝ) (u : SmoothPeriodic L) (M m : ℕ) (θ : ℤ → ℝ) :
    physicalSobolevEmbed M (inverseBirkhoffSobolev M (Real.sqrt L • rotCarrier M θ (zInit L M u))) =
      physicalSobolevEmbed m (inverseBirkhoffSobolev m (Real.sqrt L • rotCarrier m θ (zInit L m u))) := by
  rw [(hIN.2.1 M).2.2.2.2.2, (hIN.2.1 m).2.2.2.2.2]
  congr 1
  apply lp.ext
  funext i
  rw [sequenceSobolevEmbed_coe, sequenceSobolevEmbed_coe, carrierCoe38_rsmul, carrierCoe38_rsmul]
  simp only [Pi.smul_apply, smul_eq_mul, rotCarrier_apply, zInit_coord hIN]

theorem rotClass_mem (hIN : INBirkhoffStatement) (L : ℝ) (j m : ℕ) (u : SmoothPeriodic L) (t : ℝ) (M : ℕ) :
    fourierSeq38 (rotClass L j m u t) ∈ seqSobolev38 (M : ℝ) := by
  rw [rotClass, zRot, ← rot_class_indep hIN L u M m]
  have e : ∀ V : PhysicalSobolev38 (M : ℝ), fourierSeq38 (physicalSobolevEmbed M V) =
      carrierCoe38 _ (physicalSobolevFourierEquiv38 (M : ℝ) V) := fun V => funext (physicalSobolevEmbed_fourier M V)
  rw [e]
  exact carrierCoe38_mem _ _

/-- every smooth `L²` class is `unitL2 L φ` of an actual smooth `L`-periodic field (`φ(x) = L⁻¹ U(x/L)`) -/
theorem exists_smoothPeriodic_of_smoothPhysical (L : ℝ) (hL : 0 < L) (w : PhysicalL2)
    (hw : KO.SmoothPhysical w) : ∃ φ : SmoothPeriodic L, CP7NormalFormProbe.unitL2 L φ = w := by
  obtain ⟨U, hU, hper, hUeq⟩ := hw
  have hφs : ContDiff ℝ ∞ (fun x : ℝ => (L : ℂ)⁻¹ * U (x / L)) :=
    contDiff_const.mul (hU.comp (contDiff_id.div_const L))
  let φ : SmoothPeriodic L := ⟨NlsGge.InfiniteVolume.SmoothField.ofContDiff _ hφs, by
    intro x
    show (L : ℂ)⁻¹ * U ((x + L) / L) = (L : ℂ)⁻¹ * U (x / L)
    rw [show (x + L) / L = x / L + 1 by field_simp, hper]⟩
  refine ⟨φ, ?_⟩
  have hfun : (CP7NormalFormProbe.periodUnitize L φ).val.toFun = U := by
    funext y
    show (L : ℂ) * ((L : ℂ)⁻¹ * U (L * y / L)) = U y
    rw [show L * y / L = y by field_simp, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hL.ne'), one_mul]
  show ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (smoothCircle 1 (CP7NormalFormProbe.periodUnitize L φ)) = _
  rw [NlsGge.InfiniteVolume.Hierarchy.NormalFormBridge.toLp_smoothCircle_one_eq_smoothL2, ← hUeq]
  exact smoothL2_38_congr hfun _ _ _ _

/-- **the pulled-back smooth field** `u(t)` (chosen; unique by its `L²` class) -/
noncomputable def rotField (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (j m : ℕ) (u : SmoothPeriodic L)
    (t : ℝ) : SmoothPeriodic L :=
  Classical.choose (exists_smoothPeriodic_of_smoothPhysical L hL (rotClass L j m u t)
    (NlsGge.ThirdConsultation.KST.KST065S.smooth_of_mem _ (rotClass_mem hIN L j m u t)))

theorem unitL2_rotField (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (j m : ℕ) (u : SmoothPeriodic L)
    (t : ℝ) : CP7NormalFormProbe.unitL2 L (rotField hIN L hL j m u t) = rotClass L j m u t :=
  Classical.choose_spec (exists_smoothPeriodic_of_smoothPhysical L hL (rotClass L j m u t)
    (NlsGge.ThirdConsultation.KST.KST065S.smooth_of_mem _ (rotClass_mem hIN L j m u t)))

theorem recover_rotField (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (j m : ℕ) (u : SmoothPeriodic L)
    (t : ℝ) : physicalSobolevRecover m (CP7NormalFormProbe.unitL2 L (rotField hIN L hL j m u t)) =
      inverseBirkhoffSobolev m (Real.sqrt L • zRot L j m u t) := by
  rw [unitL2_rotField, rotClass]
  exact (physicalSobolevEmbed_recover m).1 _

/-- **(1) the normalized coordinates of the pulled-back field are the rotated coordinates** -/
theorem zInit_rotField (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (j m : ℕ) (u : SmoothPeriodic L)
    (t : ℝ) : zInit L m (rotField hIN L hL j m u t) = zRot L j m u t := by
  have hs : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
  rw [zInit, recover_rotField, (hIN.2.1 m).2.2.2.1 (Real.sqrt L • zRot L j m u t), smul_smul,
    inv_mul_cancel₀ hs, one_smul]

/-- at `t = 0` the pulled-back field has the class of `u` -/
theorem unitL2_rotField_zero (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (j m : ℕ) (u : SmoothPeriodic L) :
    CP7NormalFormProbe.unitL2 L (rotField hIN L hL j m u 0) = CP7NormalFormProbe.unitL2 L u := by
  have hs : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
  have h0 : zRot L j m u 0 = zInit L m u := by
    apply carrierCoe38_injective
    funext n
    simp only [zRot, rotCarrier_apply, zero_mul, Complex.ofReal_zero, Complex.exp_zero, one_mul]
  rw [unitL2_rotField, rotClass, h0, zInit, smul_smul, mul_inv_cancel₀ hs, one_smul,
    (hIN.2.1 m).2.2.1, embed_recover_unitL2]

/-- **(2) the pulled-back curve solves the transported equation in `H^m`**: `V'(t) = V_P(u(t))` -/
theorem rotField_hasDerivAt (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (j m : ℕ) (hm : j + 1 ≤ m)
    (u : SmoothPeriodic L) (t : ℝ) :
    HasDerivAt (fun s => physicalSobolevRecover m (CP7NormalFormProbe.unitL2 L (rotField hIN L hL j m u s)))
      (physicalSobolevRecover m (CP7NormalFormProbe.unitL2 L (Pfield L j (rotField hIN L hL j m u t)))) t := by
  have hs : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
  have hfun : (fun s => physicalSobolevRecover m (CP7NormalFormProbe.unitL2 L (rotField hIN L hL j m u s))) =
      fun s => inverseBirkhoffSobolev m (Real.sqrt L • zRot L j m u s) := funext fun s => recover_rotField hIN L hL j m u s
  rw [hfun]
  have hR1 : HasDerivAt (fun s => zRot L j m u s) (rotCarrier m (fun n => t * freqVec L j m u n) (zDot L j m u)) t :=
    (rotated_coordinates_solve hIN L hL j m hm u t).1
  have hR2 : ∀ k, carrierCoe38 _ (rotCarrier m (fun n => t * freqVec L j m u n) (zDot L j m u)) k =
      Complex.I * rawWirtingerAt L j m k (zRot L j m u t) * carrierCoe38 _ (zRot L j m u t) k :=
    (rotated_coordinates_solve hIN L hL j m hm u t).2
  have hinv : HasFDerivAt (inverseBirkhoffSobolev m)
      (fderiv ℝ (inverseBirkhoffSobolev m) (Real.sqrt L • zRot L j m u t)) (Real.sqrt L • zRot L j m u t) :=
    ((hIN.2.1 m).2.1 _ (Set.mem_univ _)).differentiableAt.hasFDerivAt
  have hc := hinv.comp_hasDerivAt t (hR1.const_smul (Real.sqrt L))
  set Vt := physicalSobolevRecover m (CP7NormalFormProbe.unitL2 L (rotField hIN L hL j m u t)) with hVt
  set VP := physicalSobolevRecover m (CP7NormalFormProbe.unitL2 L (Pfield L j (rotField hIN L hL j m u t))) with hVP
  have hbirk : birkhoffSobolev m Vt = Real.sqrt L • zRot L j m u t := by
    rw [hVt, recover_rotField]
    exact (hIN.2.1 m).2.2.2.1 _
  obtain ⟨E, hE1, hE2⟩ := birkhoffSobolev_fderiv_equiv hIN m Vt
  have hcoord : (Real.sqrt L)⁻¹ • fderiv ℝ (birkhoffSobolev m) Vt VP =
      rotCarrier m (fun n => t * freqVec L j m u n) (zDot L j m u) := by
    apply carrierCoe38_injective
    funext k
    have h1 := flow_conjugation hIN L hL j m (by omega) (by omega) (rotField hIN L hL j m u t) k
    have hz : (Real.sqrt L)⁻¹ • birkhoffSobolev m
        (physicalSobolevRecover m (CP7NormalFormProbe.unitL2 L (rotField hIN L hL j m u t))) = zRot L j m u t :=
      zInit_rotField hIN L hL j m u t
    rw [hz] at h1
    exact h1.trans (hR2 k).symm
  have hEVP : E VP = Real.sqrt L • rotCarrier m (fun n => t * freqVec L j m u n) (zDot L j m u) := by
    have e1 : E VP = fderiv ℝ (birkhoffSobolev m) Vt VP := by rw [← hE1]; rfl
    rw [e1, ← hcoord, smul_smul, mul_inv_cancel₀ hs, one_smul]
  have hval : fderiv ℝ (inverseBirkhoffSobolev m) (Real.sqrt L • zRot L j m u t)
      (Real.sqrt L • rotCarrier m (fun n => t * freqVec L j m u n) (zDot L j m u)) = VP := by
    rw [← hbirk, ← hE2, ← hEVP]
    exact E.symm_apply_apply VP
  rw [hval] at hc
  exact hc

end NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsRawProbe



/-! ===== Round 89: gate B, part 3 (hard-chain).  The pulled-back field does not depend on the Sobolev order, so one
field `uField t` is `C¹` in every `H^M`; point evaluation `V ↦ serU(physical Fourier of ι_M V)(y)` is a continuous linear
functional on `H^M` (`M ≥ 1`), giving the POINTWISE equation `∂_t u(t,x) = P_j(u(t))(x)`, and joint continuity of
`u(t,x)` (via the existing `continuous_spatial_jets`).  Conditional only on `INBirkhoffStatement`. -/

namespace NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsRawProbe

open MeasureTheory Filter Topology NlsGge.Pilot NlsGge.Birkhoff NlsGge.GKDefinitionDesign NlsGge.ThirdConsultation
open NlsGge.Atomic.Common NlsGge.Sobolev38 NlsGge.InfiniteVolume.Hierarchy NlsGge.Signed.Periodic
open scoped ContDiff ComplexConjugate

theorem unitL2_injective (L : ℝ) (hL : 0 < L) {φ ψ : SmoothPeriodic L}
    (h : CP7NormalFormProbe.unitL2 L φ = CP7NormalFormProbe.unitL2 L ψ) : φ = ψ := by
  have hc : smoothCircle 1 (CP7NormalFormProbe.periodUnitize L φ) = smoothCircle 1 (CP7NormalFormProbe.periodUnitize L ψ) :=
    ContinuousMap.toLp_injective AddCircle.haarAddCircle h
  apply Subtype.ext
  apply NlsGge.InfiniteVolume.SmoothField.ext
  funext x
  have h1 := congrArg (fun f : C(AddCircle (1 : ℝ), ℂ) => f ((x / L : ℝ) : AddCircle (1 : ℝ))) hc
  simp only [smoothCircle_coe] at h1
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  change (L : ℂ) * φ.val.toFun (L * (x / L)) = (L : ℂ) * ψ.val.toFun (L * (x / L)) at h1
  rw [mul_div_cancel₀ x hL.ne'] at h1
  exact mul_left_cancel₀ hL' h1

theorem zInit_incl (hIN : INBirkhoffStatement) (L : ℝ) (j M : ℕ) (hM : j + 1 ≤ M) (u : SmoothPeriodic L) :
    carrierIncl38 (r := ((j + 1 : ℕ) : ℝ)) (s := (M : ℝ)) (by exact_mod_cast hM) (zInit L M u) = zInit L (j + 1) u := by
  apply carrierCoe38_injective
  funext i
  rw [carrierCoe38_incl38, zInit_coord hIN, zInit_coord hIN]

theorem freqVec_eq (hIN : INBirkhoffStatement) (L : ℝ) (j M : ℕ) (hM : j + 1 ≤ M) (u : SmoothPeriodic L) :
    freqVec L j M u = fun n => (rawWirtinger L j n (zInit L (j + 1) u)).re := by
  funext n
  rw [freqVec, rawWirtingerAt_eq L j M hM n, zInit_incl hIN L j M hM u]

theorem rotClass_indep (hIN : INBirkhoffStatement) (L : ℝ) (j M M' : ℕ) (hM : j + 1 ≤ M) (hM' : j + 1 ≤ M')
    (u : SmoothPeriodic L) (t : ℝ) : rotClass L j M u t = rotClass L j M' u t := by
  rw [rotClass, rotClass, zRot, zRot, freqVec_eq hIN L j M hM, freqVec_eq hIN L j M' hM']
  exact rot_class_indep hIN L u M M' _

theorem rotField_indep (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (j M M' : ℕ) (hM : j + 1 ≤ M)
    (hM' : j + 1 ≤ M') (u : SmoothPeriodic L) (t : ℝ) :
    rotField hIN L hL j M u t = rotField hIN L hL j M' u t :=
  unitL2_injective L hL (by rw [unitL2_rotField, unitL2_rotField, rotClass_indep hIN L j M M' hM hM'])

/-- **the canonical pulled-back field** (level `j+1`; equal to every level `M ≥ j+1`) -/
noncomputable def uField (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (j : ℕ) (u : SmoothPeriodic L) (t : ℝ) :
    SmoothPeriodic L :=
  rotField hIN L hL j (j + 1) u t

theorem uField_zero (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (j : ℕ) (u : SmoothPeriodic L) :
    uField hIN L hL j u 0 = u :=
  unitL2_injective L hL (unitL2_rotField_zero hIN L hL j (j + 1) u)

theorem uField_hasDerivAt (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (j M : ℕ) (hM : j + 1 ≤ M)
    (u : SmoothPeriodic L) (t : ℝ) :
    HasDerivAt (fun s => physicalSobolevRecover M (CP7NormalFormProbe.unitL2 L (uField hIN L hL j u s)))
      (physicalSobolevRecover M (CP7NormalFormProbe.unitL2 L (Pfield L j (uField hIN L hL j u t)))) t := by
  have e : ∀ s, uField hIN L hL j u s = rotField hIN L hL j M u s := fun s =>
    rotField_indep hIN L hL j (j + 1) M le_rfl hM u s
  simp only [e]
  exact rotField_hasDerivAt hIN L hL j M hM u t

/-- the smooth field from the convergent Fourier series of its unit-period class -/
theorem field_eq_serU (L : ℝ) (hL : 0 < L) (φ : SmoothPeriodic L) (x : ℝ) :
    φ.val.toFun x = (L : ℂ)⁻¹ *
      NlsGge.NLS38.serU (physicalFourier (CP7NormalFormProbe.unitL2 L φ)) (x / L) := by
  have h := NlsGge.Signed.Periodic.NlsFlow.unitClass_serU (CP7NormalFormProbe.periodUnitize L φ) (x / L)
  have e : NlsGge.Signed.Periodic.NlsFlow.unitClass (CP7NormalFormProbe.periodUnitize L φ) =
      CP7NormalFormProbe.unitL2 L φ := rfl
  rw [e] at h
  rw [h]
  change φ.val.toFun x = (L : ℂ)⁻¹ * ((L : ℂ) * φ.val.toFun (L * (x / L)))
  rw [mul_div_cancel₀ x hL.ne', ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hL.ne'), one_mul]

/-- the reflection `(x_n) ↦ (−x_{−n})` as a carrier-valued continuous real-linear map (norm preserving) -/
noncomputable def reflC (r : ℝ) : SobolevCarrier38 r →L[ℝ] SobolevCarrier38 r :=
  LinearMap.mkContinuous
    { toFun := fun x => carrierMk38 r (reflect38 (carrierCoe38 r x)) (reflect38_mem (carrierCoe38_mem r x))
      map_add' := fun x y => by
        apply carrierCoe38_injective
        funext n
        simp only [carrierCoe38_mk, carrierCoe38_add', reflect38, Pi.add_apply, neg_add]
      map_smul' := fun c x => by
        apply carrierCoe38_injective
        funext n
        simp only [carrierCoe38_mk, carrierCoe38_rsmul, reflect38, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          mul_neg] } 1
    (fun x => by
      have h1 := carrier_hasSum_norm_sq38 r x
      have h2 := carrier_hasSum_norm_sq38 r (carrierMk38 r (reflect38 (carrierCoe38 r x)) (reflect38_mem (carrierCoe38_mem r x)))
      have h3 : HasSum (fun n : ℤ => sobolevModeWeight r n * ‖carrierCoe38 r
          (carrierMk38 r (reflect38 (carrierCoe38 r x)) (reflect38_mem (carrierCoe38_mem r x))) n‖ ^ 2) (‖x‖ ^ 2) := by
        have := (Equiv.neg ℤ).hasSum_iff.mpr h1
        refine this.congr_fun fun n => ?_
        simp only [Function.comp_apply, Equiv.neg_apply, carrierCoe38_mk, reflect38, norm_neg, neg_neg,
          sobolevModeWeight_neg]
      have h4 := h2.unique h3
      have h5 := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h4
      show ‖carrierMk38 r (reflect38 (carrierCoe38 r x)) (reflect38_mem (carrierCoe38_mem r x))‖ ≤ 1 * ‖x‖
      rw [h5, one_mul])

theorem reflC_coord (r : ℝ) (x : SobolevCarrier38 r) (n : ℤ) :
    carrierCoe38 r (reflC r x) n = -carrierCoe38 r x (-n) := rfl

theorem reflect_equiv_coord (M : ℕ) (V : PhysicalSobolev38 (M : ℝ)) (n : ℤ) :
    carrierCoe38 (M : ℝ) (reflC (M : ℝ) (physicalSobolevFourierEquiv38 (M : ℝ) V)) n =
      physicalFourier (physicalSobolevEmbed M V) n := by
  rw [reflC_coord]
  show -carrierCoe38 (M : ℝ) (physicalSobolevFourierEquiv38 (M : ℝ) V) (-n) = _
  rw [← physicalSobolevEmbed_fourier, NlsGge.ThirdConsultation.G6024S.fourierSeq38_eq, neg_neg, neg_neg]

/-- point evaluation of the unit-period series as a continuous real-linear functional on `H^M`, `M ≥ 1` -/
noncomputable def evalSob (M : ℕ) (hM : 1 ≤ M) (y : ℝ) : PhysicalSobolev38 (M : ℝ) →L[ℝ] ℂ :=
  (NlsGge.NLS38.evC y).comp ((carrierIncl38 (r := ((1 : ℕ) : ℝ)) (s := (M : ℝ)) (by exact_mod_cast hM)).comp
    ((reflC (M : ℝ)).comp (physicalSobolevFourierEquiv38 (M : ℝ)).toContinuousLinearEquiv.toContinuousLinearMap))

theorem evalSob_apply (M : ℕ) (hM : 1 ≤ M) (y : ℝ) (V : PhysicalSobolev38 (M : ℝ)) :
    evalSob M hM y V = NlsGge.NLS38.serU (physicalFourier (physicalSobolevEmbed M V)) y := by
  rw [evalSob, ContinuousLinearMap.comp_apply, NlsGge.NLS38.evC_apply, ContinuousLinearMap.comp_apply,
    carrierCoe38_incl38]
  congr 1
  funext n
  exact reflect_equiv_coord M V n

theorem field_eq_evalSob (L : ℝ) (hL : 0 < L) (M : ℕ) (hM : 1 ≤ M) (φ : SmoothPeriodic L) (x : ℝ) :
    φ.val.toFun x = (L : ℂ)⁻¹ * evalSob M hM (x / L) (physicalSobolevRecover M (CP7NormalFormProbe.unitL2 L φ)) := by
  rw [evalSob_apply, embed_recover_unitL2, field_eq_serU L hL φ x]

/-- **gate B: the pulled-back field solves the hierarchy equation pointwise**, `∂_t u(t,x) = P_j(u(t))(x)` -/
theorem uField_solves (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (j : ℕ) (u : SmoothPeriodic L) (t x : ℝ) :
    HasDerivAt (fun s => (uField hIN L hL j u s).val.toFun x)
      (hiGenerator j (uField hIN L hL j u t).val.toFun x) t := by
  have hM : 1 ≤ j + 1 := by omega
  have hfun : (fun s => (uField hIN L hL j u s).val.toFun x) = fun s => (L : ℂ)⁻¹ *
      evalSob (j + 1) hM (x / L) (physicalSobolevRecover (j + 1) (CP7NormalFormProbe.unitL2 L (uField hIN L hL j u s))) :=
    funext fun s => field_eq_evalSob L hL (j + 1) hM _ x
  rw [hfun, ← Pfield_apply, field_eq_evalSob L hL (j + 1) hM (Pfield L j (uField hIN L hL j u t)) x]
  have h := (evalSob (j + 1) hM (x / L)).hasFDerivAt.comp_hasDerivAt t (uField_hasDerivAt hIN L hL j (j + 1) le_rfl u t)
  exact h.const_mul _

/-- the unit-period Fourier sequence of the pulled-back field, as a curve continuous in every `h^m` -/
theorem uField_seq_continuous (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (j : ℕ) (u : SmoothPeriodic L)
    (m : ℕ) (hmem : ∀ t, physicalFourier (CP7NormalFormProbe.unitL2 L (uField hIN L hL j u t)) ∈ seqSobolev38 (m : ℝ)) :
    Continuous fun t => carrierMk38 (m : ℝ) (physicalFourier (CP7NormalFormProbe.unitL2 L (uField hIN L hL j u t)))
      (hmem t) := by
  set M := max m (j + 1) with hMdef
  have hmM : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_left m (j + 1)
  have hcM : Continuous fun t => physicalSobolevRecover M (CP7NormalFormProbe.unitL2 L (uField hIN L hL j u t)) :=
    continuous_iff_continuousAt.2 fun t =>
      (uField_hasDerivAt hIN L hL j M (le_max_right m (j + 1)) u t).continuousAt
  have hc := ((carrierIncl38 hmM).comp ((reflC (M : ℝ)).comp
    (physicalSobolevFourierEquiv38 (M : ℝ)).toContinuousLinearEquiv.toContinuousLinearMap)).continuous.comp hcM
  refine hc.congr fun t => ?_
  apply carrierCoe38_injective
  funext n
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply]
  rw [carrierCoe38_incl38, carrierCoe38_mk]
  have := reflect_equiv_coord M (physicalSobolevRecover M (CP7NormalFormProbe.unitL2 L (uField hIN L hL j u t))) n
  rw [embed_recover_unitL2] at this
  exact this

theorem uField_fourier_mem (L : ℝ) (j : ℕ) (φ : SmoothPeriodic L) (m : ℕ) :
    physicalFourier (CP7NormalFormProbe.unitL2 L φ) ∈ seqSobolev38 (m : ℝ) :=
  (mem_seqSobolev38_iff _ _).mpr (NlsGge.Signed.Periodic.NlsFlow.unitClass_sobolev (CP7NormalFormProbe.periodUnitize L φ) m)

/-- **joint continuity of the pulled-back field** `(t, x) ↦ u(t, x)` -/
theorem uField_continuous (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (j : ℕ) (u : SmoothPeriodic L) :
    Continuous fun q : ℝ × ℝ => (uField hIN L hL j u q.1).val.toFun q.2 := by
  have hjet := NlsGge.InfiniteVolume.Nls.PeriodicLawsConditional.continuous_spatial_jets
    (fun t => physicalFourier (CP7NormalFormProbe.unitL2 L (uField hIN L hL j u t)))
    (fun t m => uField_fourier_mem L j _ m)
    (fun m _ => uField_seq_continuous hIN L hL j u m (fun t => uField_fourier_mem L j _ m)) 0
  simp only [iteratedDeriv_zero] at hjet
  have h2 : Continuous fun q : ℝ × ℝ => (L : ℂ)⁻¹ *
      NlsGge.NLS38.serU (physicalFourier (CP7NormalFormProbe.unitL2 L (uField hIN L hL j u q.1))) (q.2 / L) := by
    have h3 := hjet.comp (continuous_fst.prodMk (continuous_snd.div_const L))
    exact continuous_const.mul h3
  refine h2.congr fun q => ?_
  exact (field_eq_serU L hL _ q.2).symm

end NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsRawProbe



/-! ===== Round 90 (hard-chain).  (1) The pulled-back field IS the approved raw path along one time coordinate:
`rawPathL2 L n u (Pi.single j s) = unitL2 L (uField … j u s)`.  (2) Joint `C^∞` of `(t,x) ↦ uField t x`: time
derivatives of every spatial jet (CLM `evalSobK = evC ∘ dxL ∘ incl ∘ reflC ∘ Fourier`), the jet-polynomial form of
`∂_x^k P_j(u)` (existing `iteratedDeriv_eval_jetPoly`, `eval_evolutionPoly_false`, `jetDer`), and a bootstrap
(the existing `contDiff_of_spatial_evolution` argument with a general right-hand side).  Conditional only on
`INBirkhoffStatement`. -/

namespace NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsRawProbe

open MeasureTheory Filter Topology NlsGge.Pilot NlsGge.Birkhoff NlsGge.GKDefinitionDesign NlsGge.ThirdConsultation
open NlsGge.Atomic.Common NlsGge.Sobolev38 NlsGge.InfiniteVolume.Hierarchy NlsGge.Signed.Periodic
open scoped ContDiff ComplexConjugate

/-! ### (1) identification with the raw path -/

theorem toGenerator_rawInitial (hIN : INBirkhoffStatement) (L : ℝ) (n : ℕ) (j : Fin (n + 1)) (u : SmoothPeriodic L) :
    toGenerator n j (rawInitial L n u) = zInit L (j.val + 1) u := by
  apply carrierCoe38_injective
  funext i
  unfold toGenerator
  rw [carrierCoe38_incl38]
  exact (zInit_coord hIN L (n + 1) u i).trans (zInit_coord hIN L (j.val + 1) u i).symm

/-- **the pulled-back field is the raw path along the `j`-th time** -/
theorem rawPathL2_single (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (n : ℕ) (j : Fin (n + 1))
    (u : SmoothPeriodic L) (s : ℝ) :
    rawPathL2 L n u (Pi.single j s) = CP7NormalFormProbe.unitL2 L (uField hIN L hL j.val u s) := by
  rw [uField, unitL2_rotField, rotClass, (hIN.2.1 (j.val + 1)).2.2.2.2.2, rawPathL2]
  congr 1
  apply lp.ext
  funext i
  rw [sequenceSobolevEmbed_coe, sequenceSobolevEmbed_coe, carrierCoe38_rsmul, carrierCoe38_rsmul]
  simp only [Pi.smul_apply, smul_eq_mul, rawRotation, carrierCoe38_mk, rawRotationSeq, zRot, rotCarrier_apply]
  have hsum : (∑ i' : Fin (n + 1), (Pi.single j s : Fin (n + 1) → ℝ) i' *
      rawFrequency L i'.val i (toGenerator n i' (rawInitial L n u))) = s * freqVec L j.val (j.val + 1) u i := by
    rw [Finset.sum_eq_single j (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_mul])
      (fun h => absurd (Finset.mem_univ j) h), Pi.single_eq_same, toGenerator_rawInitial hIN,
      freqVec_eq hIN L j.val (j.val + 1) le_rfl]
    all_goals rfl
  have hc : carrierCoe38 _ (rawInitial L n u) i = carrierCoe38 _ (zInit L (j.val + 1) u) i :=
    (zInit_coord hIN L (n + 1) u i).trans (zInit_coord hIN L (j.val + 1) u i).symm
  rw [hsum, hc]

/-! ### (2) joint smoothness -/

theorem periodUnitize_jet (L : ℝ) (φ : SmoothPeriodic L) (k : ℕ) (y : ℝ) :
    iteratedDeriv k (CP7NormalFormProbe.periodUnitize L φ).val.toFun y =
      NlsGge.NLS38.serU (NlsGge.InfiniteVolume.Nls.PeriodicLawsConditional.dxIter k
        (physicalFourier (CP7NormalFormProbe.unitL2 L φ))) y := by
  have hW : (CP7NormalFormProbe.periodUnitize L φ).val.toFun =
      NlsGge.NLS38.serU (physicalFourier (CP7NormalFormProbe.unitL2 L φ)) :=
    funext fun y => (NlsGge.Signed.Periodic.NlsFlow.unitClass_serU (CP7NormalFormProbe.periodUnitize L φ) y).symm
  rw [hW, NlsGge.InfiniteVolume.Nls.PeriodicLawsConditional.spatial_jet_series k _
    (fun m => uField_fourier_mem L 0 φ m)]

theorem field_jet (L : ℝ) (hL : 0 < L) (φ : SmoothPeriodic L) (k : ℕ) (x : ℝ) :
    iteratedDeriv k φ.val.toFun x = (L : ℂ)⁻¹ *
      ((L⁻¹ ^ k : ℝ) • iteratedDeriv k (CP7NormalFormProbe.periodUnitize L φ).val.toFun (L⁻¹ * x)) := by
  have hφ : φ.val.toFun = fun x => (L : ℂ)⁻¹ * (CP7NormalFormProbe.periodUnitize L φ).val.toFun (L⁻¹ * x) := by
    funext x
    change φ.val.toFun x = (L : ℂ)⁻¹ * ((L : ℂ) * φ.val.toFun (L * (L⁻¹ * x)))
    rw [mul_inv_cancel_left₀ hL.ne', ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hL.ne'), one_mul]
  rw [hφ, iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_const_smul (contDiff_infty.mp (smoothPeriodic_contDiff 1 _) k)]

/-- `V ↦ ∂^k`(unit-period series of `ι_M V`)`(y)` as a continuous real-linear functional on `H^M`, `1+k ≤ M` -/
noncomputable def evalSobK (M k : ℕ) (hk : 1 + k ≤ M) (y : ℝ) : PhysicalSobolev38 (M : ℝ) →L[ℝ] ℂ :=
  (NlsGge.NLS38.evC y).comp ((NlsGge.InfiniteVolume.Nls.PeriodicLawsConditional.dxL 1 k).comp
    ((carrierIncl38 (r := ((1 + k : ℕ) : ℝ)) (s := (M : ℝ)) (by exact_mod_cast hk)).comp
      ((reflC (M : ℝ)).comp (physicalSobolevFourierEquiv38 (M : ℝ)).toContinuousLinearEquiv.toContinuousLinearMap)))

theorem evalSobK_apply (M k : ℕ) (hk : 1 + k ≤ M) (y : ℝ) (V : PhysicalSobolev38 (M : ℝ)) :
    evalSobK M k hk y V = NlsGge.NLS38.serU (NlsGge.InfiniteVolume.Nls.PeriodicLawsConditional.dxIter k
      (physicalFourier (physicalSobolevEmbed M V))) y := by
  have e : ∀ w : SobolevCarrier38 ((1 + k : ℕ) : ℝ),
      carrierCoe38 _ (NlsGge.InfiniteVolume.Nls.PeriodicLawsConditional.dxL 1 k w) =
        NlsGge.InfiniteVolume.Nls.PeriodicLawsConditional.dxIter k (carrierCoe38 _ w) := fun w => rfl
  simp only [evalSobK, ContinuousLinearMap.comp_apply]
  rw [NlsGge.NLS38.evC_apply, e, carrierCoe38_incl38]
  congr 2
  funext n
  exact reflect_equiv_coord M V n

/-- **time derivative of every spatial jet**: `∂_t ∂_x^k u = ∂_x^k P_j(u)` pointwise -/
theorem uField_jet_hasDerivAt (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (j : ℕ) (u : SmoothPeriodic L)
    (k : ℕ) (t x : ℝ) :
    HasDerivAt (fun s => iteratedDeriv k (uField hIN L hL j u s).val.toFun x)
      (iteratedDeriv k (hiGenerator j (uField hIN L hL j u t).val.toFun) x) t := by
  have hk : 1 + k ≤ max (1 + k) (j + 1) := le_max_left _ _
  have hj : j + 1 ≤ max (1 + k) (j + 1) := le_max_right _ _
  have hrep : ∀ φ : SmoothPeriodic L, iteratedDeriv k φ.val.toFun x = (L : ℂ)⁻¹ * ((L⁻¹ ^ k : ℝ) •
      evalSobK (max (1 + k) (j + 1)) k hk (L⁻¹ * x)
        (physicalSobolevRecover (max (1 + k) (j + 1)) (CP7NormalFormProbe.unitL2 L φ))) := by
    intro φ
    rw [evalSobK_apply, embed_recover_unitL2, field_jet L hL φ k x, periodUnitize_jet]
  have hfun : (fun s => iteratedDeriv k (uField hIN L hL j u s).val.toFun x) = fun s => (L : ℂ)⁻¹ *
      ((L⁻¹ ^ k : ℝ) • evalSobK (max (1 + k) (j + 1)) k hk (L⁻¹ * x)
        (physicalSobolevRecover (max (1 + k) (j + 1)) (CP7NormalFormProbe.unitL2 L (uField hIN L hL j u s)))) :=
    funext fun s => hrep _
  have hP : iteratedDeriv k (hiGenerator j (uField hIN L hL j u t).val.toFun) x = (L : ℂ)⁻¹ * ((L⁻¹ ^ k : ℝ) •
      evalSobK (max (1 + k) (j + 1)) k hk (L⁻¹ * x) (physicalSobolevRecover (max (1 + k) (j + 1))
        (CP7NormalFormProbe.unitL2 L (Pfield L j (uField hIN L hL j u t))))) :=
    hrep (Pfield L j (uField hIN L hL j u t))
  rw [hfun, hP]
  have h := (evalSobK (max (1 + k) (j + 1)) k hk (L⁻¹ * x)).hasFDerivAt.comp_hasDerivAt t
    (uField_hasDerivAt hIN L hL j (max (1 + k) (j + 1)) hj u t)
  exact (h.const_smul (L⁻¹ ^ k : ℝ)).const_mul _

/-- smoothness of polynomial evaluations of smooth families -/
theorem contDiff_eval_family (n : ℕ) (g : ℕ × Bool → ℝ × ℝ → ℂ) (hg : ∀ v, ContDiff ℝ n (g v))
    (P : MvPolynomial (ℕ × Bool) ℂ) : ContDiff ℝ n (fun z => MvPolynomial.eval (fun v => g v z) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.eval_C]; exact contDiff_const
  | add P Q hP hQ => simp only [map_add]; exact hP.add hQ
  | mul_X P v hP => simp only [map_mul, MvPolynomial.eval_X]; exact hP.mul (hg v)

/-- the `contDiff_of_spatial_evolution` bootstrap with a general right-hand side -/
theorem contDiff_of_evolution (F G : ℕ → ℝ × ℝ → ℂ) (hc : ∀ k, Continuous (F k))
    (hx : ∀ k t x, HasDerivAt (fun y => F k (t, y)) (F (k + 1) (t, x)) x)
    (ht : ∀ k t x, HasDerivAt (fun s => F k (s, x)) (G k (t, x)) t)
    (hG : ∀ n : ℕ, (∀ i, ContDiff ℝ n (F i)) → ∀ k, ContDiff ℝ n (G k)) :
    ∀ k, ContDiff ℝ ∞ (F k) := by
  have hall : ∀ n : ℕ, ∀ k, ContDiff ℝ n (F k) := by
    intro n
    induction n with
    | zero => intro k; exact contDiff_zero.mpr (hc k)
    | succ n ih =>
      intro k
      let A : ℝ × ℝ → ℝ →L[ℝ] ℂ := fun z => (1 : ℝ →L[ℝ] ℝ).smulRight (G k z)
      let B : ℝ × ℝ → ℝ →L[ℝ] ℂ := fun z => (1 : ℝ →L[ℝ] ℝ).smulRight (F (k + 1) z)
      let D : (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] ℂ := fun z =>
        (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (G k z) + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (F (k + 1) z)
      have hA : ContDiff ℝ n A :=
        (contDiff_const : ContDiff ℝ n (fun _ : ℝ × ℝ => (1 : ℝ →L[ℝ] ℝ))).smulRight (hG n ih k)
      have hB : ContDiff ℝ n B :=
        (contDiff_const : ContDiff ℝ n (fun _ : ℝ × ℝ => (1 : ℝ →L[ℝ] ℝ))).smulRight (ih (k + 1))
      have hD : ContDiff ℝ n D :=
        (contDiff_const.smulRight (hG n ih k)).add (contDiff_const.smulRight (ih (k + 1)))
      apply contDiff_succ_iff_hasFDerivAt.mpr
      refine ⟨D, hD, fun z => ?_⟩
      have hd := (hasStrictFDerivAt_uncurry_coprod (u := z) (f := fun t x => F k (t, x))
        (f₁ := fun t x => A (t, x)) (f₂ := fun t x => B (t, x))
        (Filter.Eventually.of_forall fun z => (ht k z.1 z.2).hasFDerivAt)
        (Filter.Eventually.of_forall fun z => (hx k z.1 z.2).hasFDerivAt)
        hA.continuous.continuousAt hB.continuous.continuousAt).hasFDerivAt
      have heD : D z = (A z).coprod (B z) := by
        apply ContinuousLinearMap.ext
        intro v
        rfl
      rw [heD]
      exact hd
  intro k
  exact contDiff_infty.mpr (fun n => hall n k)

/-- the spatial jets of the pulled-back field -/
noncomputable def uJet (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (j : ℕ) (u : SmoothPeriodic L) (k : ℕ) :
    ℝ × ℝ → ℂ :=
  fun q => iteratedDeriv k (uField hIN L hL j u q.1).val.toFun q.2

/-- the spatial jets of its generator -/
noncomputable def uGenJet (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (j : ℕ) (u : SmoothPeriodic L) (k : ℕ) :
    ℝ × ℝ → ℂ :=
  fun q => iteratedDeriv k (hiGenerator j (uField hIN L hL j u q.1).val.toFun) q.2

theorem uGenJet_eq (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (j : ℕ) (u : SmoothPeriodic L) (k : ℕ) :
    uGenJet hIN L hL j u k = fun z => MvPolynomial.eval
      (fun v : ℕ × Bool => if v.2 then conj (uJet hIN L hL j u v.1 z) else uJet hIN L hL j u v.1 z)
      ((jetDer^[k]) (NlsGge.InfiniteVolume.Hierarchy.TemporalSupport.evolutionPoly j false)) := by
  funext z
  have hu := smoothPeriodic_contDiff L (uField hIN L hL j u z.1)
  have hgen : hiGenerator j (uField hIN L hL j u z.1).val.toFun = fun y =>
      MvPolynomial.eval (jets (uField hIN L hL j u z.1).val.toFun (cf (uField hIN L hL j u z.1).val.toFun) y)
        (NlsGge.InfiniteVolume.Hierarchy.TemporalSupport.evolutionPoly j false) :=
    funext fun y => (NlsGge.InfiniteVolume.Hierarchy.TemporalSupport.eval_evolutionPoly_false hu j y).symm
  have hv : jets (uField hIN L hL j u z.1).val.toFun (cf (uField hIN L hL j u z.1).val.toFun) z.2 =
      fun v : ℕ × Bool => if v.2 then conj (uJet hIN L hL j u v.1 z) else uJet hIN L hL j u v.1 z := by
    funext v
    rcases v with ⟨i, b⟩
    cases b
    · simp only [jets, Bool.false_eq_true, if_false, uJet]
    · simp only [jets, if_true, uJet]
      exact congrFun (iteratedDeriv_conj _ hu i) z.2
  simp only [uGenJet]
  rw [hgen, NlsGge.InfiniteVolume.Hierarchy.TemporalSupport.iteratedDeriv_eval_jetPoly hu, hv]

/-- **gate B / C: the pulled-back field is jointly `C^∞` in `(t, x)`** -/
theorem uJet_contDiff (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (j : ℕ) (u : SmoothPeriodic L) :
    ∀ k, ContDiff ℝ ∞ (uJet hIN L hL j u k) := by
  refine contDiff_of_evolution (uJet hIN L hL j u) (uGenJet hIN L hL j u) ?_ ?_ ?_ ?_
  · intro k
    have hjet := NlsGge.InfiniteVolume.Nls.PeriodicLawsConditional.continuous_spatial_jets
      (fun t => physicalFourier (CP7NormalFormProbe.unitL2 L (uField hIN L hL j u t)))
      (fun t m => uField_fourier_mem L j _ m)
      (fun m _ => uField_seq_continuous hIN L hL j u m (fun t => uField_fourier_mem L j _ m)) k
    have h2 : Continuous fun q : ℝ × ℝ => (L : ℂ)⁻¹ * ((L⁻¹ ^ k : ℝ) • iteratedDeriv k
        (NlsGge.NLS38.serU (physicalFourier (CP7NormalFormProbe.unitL2 L (uField hIN L hL j u q.1)))) (L⁻¹ * q.2)) := by
      have h3 : Continuous fun q : ℝ × ℝ => iteratedDeriv k
          (NlsGge.NLS38.serU (physicalFourier (CP7NormalFormProbe.unitL2 L (uField hIN L hL j u q.1)))) (L⁻¹ * q.2) := by
        have h4 := hjet.comp (continuous_fst.prodMk
          (continuous_const.mul continuous_snd : Continuous fun q : ℝ × ℝ => L⁻¹ * q.2))
        exact h4
      exact continuous_const.mul (h3.const_smul (L⁻¹ ^ k : ℝ))
    refine h2.congr fun q => ?_
    have hW : (CP7NormalFormProbe.periodUnitize L (uField hIN L hL j u q.1)).val.toFun =
        NlsGge.NLS38.serU (physicalFourier (CP7NormalFormProbe.unitL2 L (uField hIN L hL j u q.1))) :=
      funext fun y => (NlsGge.Signed.Periodic.NlsFlow.unitClass_serU _ y).symm
    simp only [uJet]
    rw [field_jet L hL _ k q.2, hW]
  · intro k t x
    have hu := smoothPeriodic_contDiff L (uField hIN L hL j u t)
    simp only [uJet]
    rw [iteratedDeriv_succ]
    exact ((hu.differentiable_iteratedDeriv k (by exact_mod_cast WithTop.coe_lt_top _)) x).hasDerivAt
  · intro k t x
    exact uField_jet_hasDerivAt hIN L hL j u k t x
  · intro n ih k
    rw [uGenJet_eq]
    refine contDiff_eval_family n _ (fun v => ?_) _
    rcases v with ⟨i, b⟩
    cases b
    · simp only [Bool.false_eq_true, if_false]
      exact ih i
    · simp only [if_true]
      exact Complex.conjCLE.contDiff.comp (ih i)

theorem uField_contDiff (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (j : ℕ) (u : SmoothPeriodic L) :
    ContDiff ℝ ∞ (fun q : ℝ × ℝ => (uField hIN L hL j u q.1).val.toFun q.2) := by
  have h := uJet_contDiff hIN L hL j u 0
  have e : uJet hIN L hL j u 0 = fun q : ℝ × ℝ => (uField hIN L hL j u q.1).val.toFun q.2 := by
    funext q
    simp only [uJet, iteratedDeriv_zero]
  rw [e] at h
  exact h

end NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsRawProbe


/-! ===== Round 90 (3) (hard-chain): multi-time packaging.  `pathField L hL n u t` is the smooth field of the raw
level-`n` path value at `t ∈ ℝ^{n+1}` (unconditional choice, from `rawPathL2_smooth`).  Shifting the `j`-th time is
the single-time pulled-back flow from `pathField t` (`rawPath_shift`; frequencies unchanged by
`rawWirtingerAt_rot`), hence every component equation `∂_{t_j} f = P_j(f)` holds pointwise (`pathField_solves`).
Conditional only on `INBirkhoffStatement`. -/

namespace NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsRawProbe

open MeasureTheory Filter Topology NlsGge.Pilot NlsGge.Birkhoff NlsGge.GKDefinitionDesign NlsGge.ThirdConsultation
open NlsGge.Atomic.Common NlsGge.Sobolev38 NlsGge.InfiniteVolume.Hierarchy NlsGge.Signed.Periodic
open scoped ContDiff ComplexConjugate

/-- the smooth field of the raw path value -/
noncomputable def pathField (L : ℝ) (hL : 0 < L) (n : ℕ) (u : SmoothPeriodic L) (t : Fin (n + 1) → ℝ) :
    SmoothPeriodic L :=
  Classical.choose (exists_smoothPeriodic_of_smoothPhysical L hL _ (rawPathL2_smooth L n u t))

theorem unitL2_pathField (L : ℝ) (hL : 0 < L) (n : ℕ) (u : SmoothPeriodic L) (t : Fin (n + 1) → ℝ) :
    CP7NormalFormProbe.unitL2 L (pathField L hL n u t) = rawPathL2 L n u t :=
  Classical.choose_spec (exists_smoothPeriodic_of_smoothPhysical L hL _ (rawPathL2_smooth L n u t))

theorem zInit_pathField_coord (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (n M : ℕ) (u : SmoothPeriodic L)
    (t : Fin (n + 1) → ℝ) (k : ℤ) :
    carrierCoe38 _ (zInit L M (pathField L hL n u t)) k = rawRotationSeq L n (rawInitial L n u) t k := by
  have hs : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
  rw [zInit_coord hIN, unitL2_pathField, rawPathL2, hIN.1.2, sequenceSobolevEmbed_coe, carrierCoe38_rsmul,
    Pi.smul_apply, smul_eq_mul]
  simp only [rawRotation, carrierCoe38_mk]
  rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hs, Complex.ofReal_one, one_mul]

/-- the rotation phases of the raw path -/
noncomputable def rawPhase (L : ℝ) (n : ℕ) (u : SmoothPeriodic L) (t : Fin (n + 1) → ℝ) : ℤ → ℝ :=
  fun k => ∑ i : Fin (n + 1), t i * rawFrequency L i.val k (toGenerator n i (rawInitial L n u))

theorem zInit_pathField (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (n j : ℕ) (u : SmoothPeriodic L)
    (t : Fin (n + 1) → ℝ) :
    zInit L (j + 1) (pathField L hL n u t) = rotCarrier (j + 1) (rawPhase L n u t) (zInit L (j + 1) u) := by
  apply carrierCoe38_injective
  funext k
  rw [zInit_pathField_coord hIN, rotCarrier_apply]
  have hc : carrierCoe38 _ (rawInitial L n u) k = carrierCoe38 _ (zInit L (j + 1) u) k :=
    (zInit_coord hIN L (n + 1) u k).trans (zInit_coord hIN L (j + 1) u k).symm
  simp only [rawRotationSeq]
  rw [hc]
  rfl

theorem freqVec_pathField (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (n j : ℕ) (u : SmoothPeriodic L)
    (t : Fin (n + 1) → ℝ) : freqVec L j (j + 1) (pathField L hL n u t) = freqVec L j (j + 1) u := by
  funext k
  rw [freqVec, freqVec, zInit_pathField hIN, rawWirtingerAt_rot L j (j + 1) (by omega) (by omega) k]

/-- **shifting one time is the single-time pulled-back flow** -/
theorem rawPath_shift (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (n : ℕ) (j : Fin (n + 1))
    (u : SmoothPeriodic L) (t : Fin (n + 1) → ℝ) (s : ℝ) :
    rawPathL2 L n u (t + Pi.single j s) =
      CP7NormalFormProbe.unitL2 L (uField hIN L hL j.val (pathField L hL n u t) s) := by
  rw [uField, unitL2_rotField, rotClass, (hIN.2.1 (j.val + 1)).2.2.2.2.2, rawPathL2]
  congr 1
  apply lp.ext
  funext k
  rw [sequenceSobolevEmbed_coe, sequenceSobolevEmbed_coe, carrierCoe38_rsmul, carrierCoe38_rsmul]
  simp only [Pi.smul_apply, smul_eq_mul, zRot, rotCarrier_apply]
  rw [zInit_pathField_coord hIN, freqVec_pathField hIN]
  simp only [rawRotation, carrierCoe38_mk, rawRotationSeq]
  have hfreq : freqVec L j.val (j.val + 1) u k = rawFrequency L j.val k (toGenerator n j (rawInitial L n u)) := by
    rw [freqVec_eq hIN L j.val (j.val + 1) le_rfl, toGenerator_rawInitial hIN]
    rfl
  have hsum : (∑ i : Fin (n + 1), (t + Pi.single j s : Fin (n + 1) → ℝ) i * rawFrequency L i.val k (toGenerator n i (rawInitial L n u))) =
      (∑ i : Fin (n + 1), t i * rawFrequency L i.val k (toGenerator n i (rawInitial L n u))) +
        s * rawFrequency L j.val k (toGenerator n j (rawInitial L n u)) := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single j (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_mul])
      (fun h => absurd (Finset.mem_univ j) h), Pi.single_eq_same]
  rw [hsum, hfreq]
  push_cast
  rw [add_mul, Complex.exp_add]
  ring

theorem update_eq_add_single {n : ℕ} (t : Fin (n + 1) → ℝ) (j : Fin (n + 1)) (r : ℝ) :
    Function.update t j r = t + Pi.single j (r - t j) := by
  funext i
  by_cases h : i = j
  · subst h; simp
  · simp [Function.update_of_ne h, Pi.single_eq_of_ne h]

/-- **every component equation holds pointwise along the raw multi-time path** -/
theorem pathField_solves (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (n : ℕ) (j : Fin (n + 1))
    (u : SmoothPeriodic L) (t : Fin (n + 1) → ℝ) (x : ℝ) :
    HasDerivAt (fun r => (pathField L hL n u (Function.update t j r)).val.toFun x)
      (hiGenerator j.val (pathField L hL n u t).val.toFun x) (t j) := by
  have hfun : (fun r => (pathField L hL n u (Function.update t j r)).val.toFun x) =
      fun r => (uField hIN L hL j.val (pathField L hL n u t) (r - t j)).val.toFun x := by
    funext r
    have e : pathField L hL n u (Function.update t j r) = uField hIN L hL j.val (pathField L hL n u t) (r - t j) :=
      unitL2_injective L hL (by rw [unitL2_pathField, update_eq_add_single, rawPath_shift hIN])
    rw [e]
  rw [hfun]
  have h0 := uField_solves hIN L hL j.val (pathField L hL n u t) (t j - t j) x
  rw [sub_self, uField_zero] at h0
  have h1 := HasDerivAt.comp_sub_const (t j) (t j)
    (f := fun s => (uField hIN L hL j.val (pathField L hL n u t) s).val.toFun x) (by rw [sub_self]; exact h0)
  exact h1

/-- the zero-time slice is the initial field -/
theorem pathField_zero (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (n : ℕ) (u : SmoothPeriodic L) :
    pathField L hL n u 0 = u := by
  have hs : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
  apply unitL2_injective L hL
  rw [unitL2_pathField, rawPathL2]
  have he : sequenceSobolevEmbed (n + 1) (Real.sqrt L • rawRotation L n (rawInitial L n u) 0) =
      physicalBirkhoff (CP7NormalFormProbe.unitL2 L u) := by
    apply lp.ext
    funext k
    rw [sequenceSobolevEmbed_coe, carrierCoe38_rsmul, Pi.smul_apply, smul_eq_mul]
    simp only [rawRotation, carrierCoe38_mk, rawRotationSeq, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
      Complex.ofReal_zero, Complex.exp_zero, one_mul]
    rw [show carrierCoe38 _ (rawInitial L n u) k = _ from zInit_coord hIN L (n + 1) u k, ← mul_assoc,
      ← Complex.ofReal_mul, mul_inv_cancel₀ hs, Complex.ofReal_one, one_mul]
  rw [he]
  exact hIN.1.1 _

end NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsRawProbe



/-! ===== Round 91 (hard-chain): generic multi-variable calculus for the joint-smoothness bootstrap.
`hasFDerivAt_of_partials`: on `(Fin N → ℝ) × Y`, continuous coordinate partials in the `N` real directions and a
continuous Fréchet derivative in `Y` give the Fréchet derivative (induction on `N` via Mathlib's two-factor
`hasStrictFDerivAt_uncurry_coprod`).  `contDiff_of_multiEvolution`: the jet bootstrap with `N` time directions. -/

set_option autoImplicit false
open scoped ContDiff

namespace NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsRawProbe

/-- the derivative assembled from partials -/
noncomputable def pdCLM {N : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : Fin N → (Fin N → ℝ) × Y → ℂ) (B : (Fin N → ℝ) × Y → Y →L[ℝ] ℂ) (z : (Fin N → ℝ) × Y) :
    (Fin N → ℝ) × Y →L[ℝ] ℂ :=
  (∑ i, ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (Fin N → ℝ) Y)).smulRight (A i z)) +
    (B z).comp (ContinuousLinearMap.snd ℝ (Fin N → ℝ) Y)

theorem pdCLM_apply {N : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : Fin N → (Fin N → ℝ) × Y → ℂ) (B : (Fin N → ℝ) × Y → Y →L[ℝ] ℂ) (z v : (Fin N → ℝ) × Y) :
    pdCLM A B z v = (∑ i, v.1 i • A i z) + B z v.2 := by
  simp [pdCLM, ContinuousLinearMap.sum_apply]

theorem continuous_finCons {N : ℕ} {X : Type*} [TopologicalSpace X] {r : X → ℝ} {s : X → Fin N → ℝ}
    (hr : Continuous r) (hs : Continuous s) : Continuous fun x => (Fin.cons (r x) (s x) : Fin (N + 1) → ℝ) := by
  refine continuous_pi fun i => ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [Fin.cons_zero]; exact hr
  · simp only [Fin.cons_succ]; exact (continuous_apply i).comp hs

/-- **continuous partials give the Fréchet derivative** -/
theorem hasFDerivAt_of_partials : ∀ (N : ℕ) {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : (Fin N → ℝ) × Y → ℂ) (A : Fin N → (Fin N → ℝ) × Y → ℂ) (B : (Fin N → ℝ) × Y → Y →L[ℝ] ℂ),
    (∀ i, Continuous (A i)) → Continuous B →
    (∀ i z, HasDerivAt (fun r => f (Function.update z.1 i r, z.2)) (A i z) (z.1 i)) →
    (∀ z, HasFDerivAt (fun y => f (z.1, y)) (B z) z.2) →
    ∀ z, HasFDerivAt f (pdCLM A B z) z := by
  intro N
  induction N with
  | zero =>
    intro Y _ _ f A B _ _ _ hB z
    have hf : f = fun w => f (z.1, w.2) := by
      funext w
      exact congrArg f (Prod.ext (Subsingleton.elim _ _) rfl)
    have hd : pdCLM A B z = (B z).comp (ContinuousLinearMap.snd ℝ (Fin 0 → ℝ) Y) := by
      simp [pdCLM]
    rw [hd]
    have h := (hB z).comp z (hasFDerivAt_snd (p := z))
    rw [hf]
    exact h
  | succ N ih =>
    intro Y _ _ f A B hA hBc ht hB z
    -- g (s, (r, y)) = f (cons r s, y)
    set c : (Fin N → ℝ) × (ℝ × Y) → (Fin (N + 1) → ℝ) × Y := fun w => (Fin.cons w.2.1 w.1, w.2.2) with hc
    have hcc : Continuous c :=
      (continuous_finCons (continuous_fst.comp continuous_snd) continuous_fst).prodMk
        (continuous_snd.comp continuous_snd)
    set g : (Fin N → ℝ) × (ℝ × Y) → ℂ := fun w => f (c w) with hg
    set A' : Fin N → (Fin N → ℝ) × (ℝ × Y) → ℂ := fun i w => A i.succ (c w) with hA'
    set B' : (Fin N → ℝ) × (ℝ × Y) → (ℝ × Y) →L[ℝ] ℂ := fun w =>
      ((1 : ℝ →L[ℝ] ℝ).smulRight (A 0 (c w))).comp (ContinuousLinearMap.fst ℝ ℝ Y) +
        (B (c w)).comp (ContinuousLinearMap.snd ℝ ℝ Y) with hB'
    have hA'c : ∀ i, Continuous (A' i) := fun i => (hA i.succ).comp hcc
    have hB'c : Continuous B' := by
      have h1 : ContDiff ℝ 0 fun w => (1 : ℝ →L[ℝ] ℝ).smulRight (A 0 (c w)) :=
        contDiff_const.smulRight (contDiff_zero.mpr ((hA 0).comp hcc))
      have h2 : ContDiff ℝ 0 fun w => B (c w) := contDiff_zero.mpr (hBc.comp hcc)
      exact ((h1.clm_comp contDiff_const).add (h2.clm_comp contDiff_const)).continuous
    have ht' : ∀ i w, HasDerivAt (fun r => g (Function.update w.1 i r, w.2)) (A' i w) (w.1 i) := by
      intro i w
      have h := ht i.succ (c w)
      have e1 : (fun r => g (Function.update w.1 i r, w.2)) =
          fun r => f (Function.update (c w).1 i.succ r, (c w).2) := by
        funext r
        simp only [hg, hc, Fin.cons_update]
      have e2 : (c w).1 i.succ = w.1 i := by simp [hc]
      rw [e1]
      rw [e2] at h
      exact h
    have hy' : ∀ w, HasFDerivAt (fun y => g (w.1, y)) (B' w) w.2 := by
      intro w
      have h := hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := w.2)
        (f := fun r y => f (Fin.cons r w.1, y))
        (f₁ := fun r y => (1 : ℝ →L[ℝ] ℝ).smulRight (A 0 (Fin.cons r w.1, y)))
        (f₂ := fun r y => B (Fin.cons r w.1, y))
        (Filter.Eventually.of_forall fun v => by
          have h0 := ht 0 (Fin.cons v.1 w.1, v.2)
          simp only [Fin.update_cons_zero, Fin.cons_zero] at h0
          exact h0.hasFDerivAt)
        (Filter.Eventually.of_forall fun v => hB (Fin.cons v.1 w.1, v.2))
        ((contDiff_const.smulRight (contDiff_zero.mpr ((hA 0).comp
          ((continuous_finCons continuous_fst continuous_const).prodMk continuous_snd))) :
            ContDiff ℝ 0 _).continuous.continuousAt)
        ((hBc.comp ((continuous_finCons continuous_fst continuous_const).prodMk continuous_snd)).continuousAt)
      have hh := h.hasFDerivAt
      have hDw : B' w = ((1 : ℝ →L[ℝ] ℝ).smulRight (A 0 (Fin.cons w.2.1 w.1, w.2.2))).coprod
          (B (Fin.cons w.2.1 w.1, w.2.2)) := by
        apply ContinuousLinearMap.ext
        intro v
        simp only [hB', hc, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.coprod_apply]
      rw [hDw]
      exact hh
    have hgd := ih g A' B' hA'c hB'c ht' hy'
    -- f = g ∘ e
    set e : (Fin (N + 1) → ℝ) × Y →L[ℝ] (Fin N → ℝ) × (ℝ × Y) :=
      ((ContinuousLinearMap.pi fun i : Fin N => ContinuousLinearMap.proj i.succ).comp
        (ContinuousLinearMap.fst ℝ (Fin (N + 1) → ℝ) Y)).prod
      (((ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.fst ℝ (Fin (N + 1) → ℝ) Y)).prod
        (ContinuousLinearMap.snd ℝ (Fin (N + 1) → ℝ) Y)) with he
    have hce : ∀ v, c (e v) = v := by
      intro v
      simp only [hc, he, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.pi_apply,
        ContinuousLinearMap.proj_apply]
      exact Prod.ext (Fin.cons_self_tail v.1) rfl
    have hfe : f = fun v => g (e v) := funext fun v => by simp only [hg, hce]
    have h := (hgd (e z)).comp z e.hasFDerivAt
    have hD : (pdCLM A' B' (e z)).comp e = pdCLM A B z := by
      apply ContinuousLinearMap.ext
      intro v
      rw [ContinuousLinearMap.comp_apply, pdCLM_apply, pdCLM_apply, Fin.sum_univ_succ]
      simp only [hA', hB']
      rw [hce z]
      simp only [he, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.pi_apply,
        ContinuousLinearMap.proj_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.one_apply]
      abel
    rw [hfe, ← hD]
    exact h

/-- **the jet bootstrap with `N` time directions** -/
theorem contDiff_of_multiEvolution {N : ℕ} (F : ℕ → (Fin N → ℝ) × ℝ → ℂ) (G : Fin N → ℕ → (Fin N → ℝ) × ℝ → ℂ)
    (hc : ∀ k, Continuous (F k))
    (hx : ∀ k z, HasDerivAt (fun y => F k (z.1, y)) (F (k + 1) z) z.2)
    (ht : ∀ i k z, HasDerivAt (fun r => F k (Function.update z.1 i r, z.2)) (G i k z) (z.1 i))
    (hG : ∀ n : ℕ, (∀ k, ContDiff ℝ n (F k)) → ∀ i k, ContDiff ℝ n (G i k)) :
    ∀ k, ContDiff ℝ ∞ (F k) := by
  have hall : ∀ n : ℕ, ∀ k, ContDiff ℝ n (F k) := by
    intro n
    induction n with
    | zero => intro k; exact contDiff_zero.mpr (hc k)
    | succ n ih =>
      intro k
      have hGn := hG n ih
      apply contDiff_succ_iff_hasFDerivAt.mpr
      refine ⟨pdCLM (fun i => G i k) (fun z => (1 : ℝ →L[ℝ] ℝ).smulRight (F (k + 1) z)), ?_, ?_⟩
      · unfold pdCLM
        refine (ContDiff.sum fun i _ => contDiff_const.smulRight (hGn i k)).add ?_
        exact (contDiff_const.smulRight (ih (k + 1))).clm_comp contDiff_const
      · refine hasFDerivAt_of_partials N (F k) (fun i => G i k)
          (fun z => (1 : ℝ →L[ℝ] ℝ).smulRight (F (k + 1) z)) (fun i => (hGn i k).continuous)
          ((contDiff_const.smulRight (ih (k + 1))).continuous) (fun i z => ht i k z) (fun z => (hx k z).hasFDerivAt)
  intro k
  exact contDiff_infty.mpr (fun n => hall n k)

end NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsRawProbe



/-! ===== Round 91 (hard-chain): joint `C^∞` of the raw multi-time field, level compatibility, and the
`CompatiblePath` / `IsComponentSolution` packaging.  Conditional only on `INBirkhoffStatement`. -/

namespace NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsRawProbe

open MeasureTheory Filter Topology NlsGge.Pilot NlsGge.Birkhoff NlsGge.GKDefinitionDesign NlsGge.ThirdConsultation
open NlsGge.Atomic.Common NlsGge.Sobolev38 NlsGge.InfiniteVolume.Hierarchy NlsGge.Signed.Periodic
open scoped ContDiff ComplexConjugate

/-! ### base continuity -/

theorem continuous_rotCarrier_param {X : Type*} [TopologicalSpace X] (m : ℕ) (θ : X → ℤ → ℝ)
    (hθ : ∀ k, Continuous fun x => θ x k) (y : SobolevCarrier38 (m : ℝ)) :
    Continuous fun x => rotCarrier m (θ x) y := by
  refine continuous_iff_continuousAt.2 fun x0 => ?_
  refine NlsGge.NLS38.tendsto_carrier_of_dominated (m : ℝ) _ _
    (fun n => 4 * (sobolevModeWeight (m : ℝ) n * ‖carrierCoe38 (m : ℝ) y n‖ ^ 2))
    ((carrier_hasSum_norm_sq38 (m : ℝ) y).summable.mul_left 4) (Eventually.of_forall fun x n => ?_)
    (fun n => ?_)
  · have h1 : ‖carrierCoe38 _ (rotCarrier m (θ x) y) n - carrierCoe38 _ (rotCarrier m (θ x0) y) n‖ ≤
        2 * ‖carrierCoe38 (m : ℝ) y n‖ := by
      rw [rotCarrier_apply, rotCarrier_apply, ← sub_mul, norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      calc _ ≤ ‖Complex.exp ((θ x n : ℂ) * Complex.I)‖ + ‖Complex.exp ((θ x0 n : ℂ) * Complex.I)‖ :=
            norm_sub_le _ _
        _ = 2 := by rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]; norm_num
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hw := (sobolevModeWeight_pos (m : ℝ) n).le
    calc _ ≤ sobolevModeWeight (m : ℝ) n * (2 * ‖carrierCoe38 (m : ℝ) y n‖) ^ 2 :=
          mul_le_mul_of_nonneg_left h2 hw
      _ = _ := by ring
  · have hc : Continuous fun x => Complex.exp ((θ x n : ℂ) * Complex.I) * carrierCoe38 (m : ℝ) y n :=
      ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (hθ n)).mul continuous_const)).mul
        continuous_const)
    exact hc.continuousAt

theorem norm_evC_le (θ : ℝ) (w : SobolevCarrier38 ((1 : ℕ) : ℝ)) :
    ‖NlsGge.NLS38.evC θ w‖ ≤ NlsGge.NLS38.C1 * ‖w‖ := by
  have h := NlsGge.NLS38.isL1_of_h1_nat _ (carrierCoe38_mem _ w)
  have e : carrierMk38 _ (carrierCoe38 _ w) (carrierCoe38_mem _ w) = w := by
    apply carrierCoe38_injective
    exact carrierCoe38_mk _ _ _
  rw [NlsGge.NLS38.evC_apply]
  refine (NlsGge.NLS38.norm_serU_le h.1 θ).trans ?_
  have h2 := h.2
  rw [e] at h2
  exact h2

/-- joint continuity of point evaluation -/
theorem continuous_evC_joint {X : Type*} [TopologicalSpace X] (y : X → ℝ) (W : X → SobolevCarrier38 ((1 : ℕ) : ℝ))
    (hy : Continuous y) (hW : Continuous W) : Continuous fun x => NlsGge.NLS38.evC (y x) (W x) := by
  refine continuous_iff_continuousAt.2 fun x0 => ?_
  have e : (fun x => NlsGge.NLS38.evC (y x) (W x)) =
      fun x => NlsGge.NLS38.evC (y x) (W x - W x0) + NlsGge.NLS38.evC (y x) (W x0) := by
    funext x; rw [← map_add, sub_add_cancel]
  rw [ContinuousAt, e]
  have h1 : Tendsto (fun x => NlsGge.NLS38.evC (y x) (W x - W x0)) (𝓝 x0) (𝓝 0) := by
    refine squeeze_zero_norm (fun x => norm_evC_le (y x) (W x - W x0)) ?_
    have h := ((hW.tendsto x0).sub_const (W x0)).norm.const_mul NlsGge.NLS38.C1
    simpa using h
  have h2 : Tendsto (fun x => NlsGge.NLS38.evC (y x) (W x0)) (𝓝 x0) (𝓝 (NlsGge.NLS38.evC (y x0) (W x0))) := by
    simp only [NlsGge.NLS38.evC_apply]
    exact ((NlsGge.NLS38.continuous_serU (NlsGge.NLS38.isL1_of_h1_nat _ (carrierCoe38_mem _ (W x0))).1).comp hy).tendsto x0
  have h3 := h1.add h2
  rw [zero_add] at h3
  exact h3

theorem continuous_rawPhase (L : ℝ) (n : ℕ) (u : SmoothPeriodic L) (k : ℤ) :
    Continuous fun t : Fin (n + 1) → ℝ => rawPhase L n u t k := by
  unfold rawPhase
  exact continuous_finset_sum _ fun i _ => (continuous_apply i).mul continuous_const

theorem rawPathL2_eq_embed (hIN : INBirkhoffStatement) (L : ℝ) (n M : ℕ) (u : SmoothPeriodic L)
    (t : Fin (n + 1) → ℝ) :
    rawPathL2 L n u t = physicalSobolevEmbed M
      (inverseBirkhoffSobolev M (Real.sqrt L • rotCarrier M (rawPhase L n u t) (zInit L M u))) := by
  rw [(hIN.2.1 M).2.2.2.2.2, rawPathL2]
  congr 1
  apply lp.ext
  funext k
  rw [sequenceSobolevEmbed_coe, sequenceSobolevEmbed_coe, carrierCoe38_rsmul, carrierCoe38_rsmul]
  simp only [Pi.smul_apply, smul_eq_mul, rotCarrier_apply, rawRotation, carrierCoe38_mk, rawRotationSeq]
  have hc : carrierCoe38 _ (rawInitial L n u) k = carrierCoe38 _ (zInit L M u) k :=
    (zInit_coord hIN L (n + 1) u k).trans (zInit_coord hIN L M u k).symm
  rw [hc]
  rfl

theorem recover_pathField (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (n M : ℕ) (u : SmoothPeriodic L)
    (t : Fin (n + 1) → ℝ) :
    physicalSobolevRecover M (CP7NormalFormProbe.unitL2 L (pathField L hL n u t)) =
      inverseBirkhoffSobolev M (Real.sqrt L • rotCarrier M (rawPhase L n u t) (zInit L M u)) := by
  rw [unitL2_pathField, rawPathL2_eq_embed hIN L n M]
  exact (physicalSobolevEmbed_recover M).1 _

theorem continuous_recover_pathField (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (n M : ℕ)
    (u : SmoothPeriodic L) :
    Continuous fun t => physicalSobolevRecover M (CP7NormalFormProbe.unitL2 L (pathField L hL n u t)) := by
  simp only [recover_pathField hIN L hL n M u]
  have hinv : Continuous (inverseBirkhoffSobolev M) :=
    continuousOn_univ.mp ((hIN.2.1 M).2.1.continuousOn)
  exact hinv.comp ((continuous_rotCarrier_param M _ (continuous_rawPhase L n u) _).const_smul (Real.sqrt L))

/-! ### jets of the multi-time field -/

/-- spatial jets of the raw multi-time field -/
noncomputable def pJet (L : ℝ) (hL : 0 < L) (n : ℕ) (u : SmoothPeriodic L) (k : ℕ) :
    (Fin (n + 1) → ℝ) × ℝ → ℂ :=
  fun z => iteratedDeriv k (pathField L hL n u z.1).val.toFun z.2

/-- spatial jets of its generators -/
noncomputable def pGenJet (L : ℝ) (hL : 0 < L) (n : ℕ) (u : SmoothPeriodic L) (i : Fin (n + 1)) (k : ℕ) :
    (Fin (n + 1) → ℝ) × ℝ → ℂ :=
  fun z => iteratedDeriv k (hiGenerator i.val (pathField L hL n u z.1).val.toFun) z.2

theorem field_jet_evalSobK (L : ℝ) (hL : 0 < L) (k : ℕ) (φ : SmoothPeriodic L) (x : ℝ) :
    iteratedDeriv k φ.val.toFun x = (L : ℂ)⁻¹ * ((L⁻¹ ^ k : ℝ) •
      evalSobK (1 + k) k le_rfl (L⁻¹ * x) (physicalSobolevRecover (1 + k) (CP7NormalFormProbe.unitL2 L φ))) := by
  rw [evalSobK_apply, embed_recover_unitL2, field_jet L hL φ k x, periodUnitize_jet]

theorem continuous_pJet (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (n : ℕ) (u : SmoothPeriodic L) (k : ℕ) :
    Continuous (pJet L hL n u k) := by
  have e : pJet L hL n u k = fun z => (L : ℂ)⁻¹ * ((L⁻¹ ^ k : ℝ) •
      NlsGge.NLS38.evC (L⁻¹ * z.2) ((NlsGge.InfiniteVolume.Nls.PeriodicLawsConditional.dxL 1 k).comp
        ((carrierIncl38 (r := ((1 + k : ℕ) : ℝ)) (s := ((1 + k : ℕ) : ℝ)) le_rfl).comp
          ((reflC ((1 + k : ℕ) : ℝ)).comp
            (physicalSobolevFourierEquiv38 ((1 + k : ℕ) : ℝ)).toContinuousLinearEquiv.toContinuousLinearMap))
        (physicalSobolevRecover (1 + k) (CP7NormalFormProbe.unitL2 L (pathField L hL n u z.1))))) := by
    funext z
    exact field_jet_evalSobK L hL k _ z.2
  rw [e]
  have hc : Continuous fun z : (Fin (n + 1) → ℝ) × ℝ => NlsGge.NLS38.evC (L⁻¹ * z.2)
      ((NlsGge.InfiniteVolume.Nls.PeriodicLawsConditional.dxL 1 k).comp
        ((carrierIncl38 (r := ((1 + k : ℕ) : ℝ)) (s := ((1 + k : ℕ) : ℝ)) le_rfl).comp
          ((reflC ((1 + k : ℕ) : ℝ)).comp
            (physicalSobolevFourierEquiv38 ((1 + k : ℕ) : ℝ)).toContinuousLinearEquiv.toContinuousLinearMap))
        (physicalSobolevRecover (1 + k) (CP7NormalFormProbe.unitL2 L (pathField L hL n u z.1)))) :=
    continuous_evC_joint _ _ (continuous_const.mul continuous_snd)
      ((ContinuousLinearMap.continuous _).comp ((continuous_recover_pathField hIN L hL n (1 + k) u).comp continuous_fst))
  exact continuous_const.mul (hc.const_smul (L⁻¹ ^ k : ℝ))

theorem pathField_shift_eq (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (n : ℕ) (i : Fin (n + 1))
    (u : SmoothPeriodic L) (t : Fin (n + 1) → ℝ) (r : ℝ) :
    pathField L hL n u (Function.update t i r) = uField hIN L hL i.val (pathField L hL n u t) (r - t i) :=
  unitL2_injective L hL (by rw [unitL2_pathField, update_eq_add_single, rawPath_shift hIN])

theorem pJet_time (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (n : ℕ) (u : SmoothPeriodic L)
    (i : Fin (n + 1)) (k : ℕ) (z : (Fin (n + 1) → ℝ) × ℝ) :
    HasDerivAt (fun r => pJet L hL n u k (Function.update z.1 i r, z.2)) (pGenJet L hL n u i k z) (z.1 i) := by
  have hfun : (fun r => pJet L hL n u k (Function.update z.1 i r, z.2)) =
      fun r => iteratedDeriv k (uField hIN L hL i.val (pathField L hL n u z.1) (r - z.1 i)).val.toFun z.2 := by
    funext r
    simp only [pJet]
    rw [pathField_shift_eq hIN]
  rw [hfun]
  have h0 := uField_jet_hasDerivAt hIN L hL i.val (pathField L hL n u z.1) k (z.1 i - z.1 i) z.2
  rw [sub_self, uField_zero] at h0
  have h1 := HasDerivAt.comp_sub_const (z.1 i) (z.1 i)
    (f := fun s => iteratedDeriv k (uField hIN L hL i.val (pathField L hL n u z.1) s).val.toFun z.2)
    (by rw [sub_self]; exact h0)
  exact h1

theorem pJet_space (L : ℝ) (hL : 0 < L) (n : ℕ) (u : SmoothPeriodic L) (k : ℕ) (z : (Fin (n + 1) → ℝ) × ℝ) :
    HasDerivAt (fun y => pJet L hL n u k (z.1, y)) (pJet L hL n u (k + 1) z) z.2 := by
  have hu := smoothPeriodic_contDiff L (pathField L hL n u z.1)
  simp only [pJet]
  rw [iteratedDeriv_succ]
  exact ((hu.differentiable_iteratedDeriv k (by exact_mod_cast WithTop.coe_lt_top _)) z.2).hasDerivAt

theorem genJet_eq {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (j k : ℕ) (x : ℝ) :
    iteratedDeriv k (hiGenerator j φ) x = MvPolynomial.eval
      (fun v : ℕ × Bool => if v.2 then conj (iteratedDeriv v.1 φ x) else iteratedDeriv v.1 φ x)
      ((jetDer^[k]) (NlsGge.InfiniteVolume.Hierarchy.TemporalSupport.evolutionPoly j false)) := by
  have hgen : hiGenerator j φ = fun y => MvPolynomial.eval (jets φ (cf φ) y)
      (NlsGge.InfiniteVolume.Hierarchy.TemporalSupport.evolutionPoly j false) :=
    funext fun y => (NlsGge.InfiniteVolume.Hierarchy.TemporalSupport.eval_evolutionPoly_false hφ j y).symm
  have hv : jets φ (cf φ) x = fun v : ℕ × Bool => if v.2 then conj (iteratedDeriv v.1 φ x) else iteratedDeriv v.1 φ x := by
    funext v
    rcases v with ⟨i, b⟩
    cases b
    · simp only [jets, Bool.false_eq_true, if_false]
    · simp only [jets, if_true]
      exact congrFun (iteratedDeriv_conj _ hφ i) x
  rw [hgen, NlsGge.InfiniteVolume.Hierarchy.TemporalSupport.iteratedDeriv_eval_jetPoly hφ, hv]

theorem contDiff_eval_family' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℕ)
    (g : ℕ × Bool → E → ℂ) (hg : ∀ v, ContDiff ℝ m (g v))
    (P : MvPolynomial (ℕ × Bool) ℂ) : ContDiff ℝ m (fun z => MvPolynomial.eval (fun v => g v z) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.eval_C]; exact contDiff_const
  | add P Q hP hQ => simp only [map_add]; exact hP.add hQ
  | mul_X P v hP => simp only [map_mul, MvPolynomial.eval_X]; exact hP.mul (hg v)

/-- **(1) the raw multi-time field is jointly `C^∞` on `ℝ^{n+1} × ℝ`** -/
theorem pJet_contDiff (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (n : ℕ) (u : SmoothPeriodic L) :
    ∀ k, ContDiff ℝ ∞ (pJet L hL n u k) := by
  refine contDiff_of_multiEvolution (pJet L hL n u) (pGenJet L hL n u) (continuous_pJet hIN L hL n u)
    (pJet_space L hL n u) (pJet_time hIN L hL n u) ?_
  intro m ih i k
  have e : pGenJet L hL n u i k = fun z => MvPolynomial.eval
      (fun v : ℕ × Bool => if v.2 then conj (pJet L hL n u v.1 z) else pJet L hL n u v.1 z)
      ((jetDer^[k]) (NlsGge.InfiniteVolume.Hierarchy.TemporalSupport.evolutionPoly i.val false)) := by
    funext z
    exact genJet_eq (smoothPeriodic_contDiff L (pathField L hL n u z.1)) i.val k z.2
  rw [e]
  refine contDiff_eval_family' m _ (fun v => ?_) _
  rcases v with ⟨l, b⟩
  cases b
  · simp only [Bool.false_eq_true, if_false]
    exact ih l
  · simp only [if_true]
    exact Complex.conjCLE.contDiff.comp (ih l)

theorem pathField_contDiff (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (n : ℕ) (u : SmoothPeriodic L) :
    ContDiff ℝ ∞ (fun z : (Fin (n + 1) → ℝ) × ℝ => (pathField L hL n u z.1).val.toFun z.2) := by
  have h := pJet_contDiff hIN L hL n u 0
  have e : pJet L hL n u 0 = fun z : (Fin (n + 1) → ℝ) × ℝ => (pathField L hL n u z.1).val.toFun z.2 := by
    funext z
    simp only [pJet, iteratedDeriv_zero]
  rw [e] at h
  exact h

/-! ### (2) level compatibility and (3) packaging -/

theorem pathField_lastCases (L : ℝ) (hL : 0 < L) (n : ℕ) (u : SmoothPeriodic L) (t : Fin (n + 1) → ℝ) :
    pathField L hL (n + 1) u (Fin.lastCases 0 t) = pathField L hL n u t :=
  unitL2_injective L hL (by rw [unitL2_pathField, unitL2_pathField, rawPathL2_lastCases])

/-- the level-`n` smooth path -/
noncomputable def rawLevelPath (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (u : SmoothPeriodic L) (n : ℕ) :
    LevelPath n :=
  ⟨fun z => (pathField L hL n u z.1).val.toFun z.2, pathField_contDiff hIN L hL n u⟩

theorem rawLevelPath_compatible (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (u : SmoothPeriodic L) :
    IsCompatible (rawLevelPath hIN L hL u) := by
  intro n t x
  show (pathField L hL (n + 1) u (Fin.lastCases 0 t)).val.toFun x = (pathField L hL n u t).val.toFun x
  rw [pathField_lastCases]

/-- **the raw compatible path** -/
noncomputable def rawCompatiblePath (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (u : SmoothPeriodic L) :
    CompatiblePath :=
  ⟨rawLevelPath hIN L hL u, rawLevelPath_compatible hIN L hL u⟩

/-- **every component equation** (`IsComponentSolution`, exact admitted predicate) -/
theorem rawCompatiblePath_isComponentSolution (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L)
    (u : SmoothPeriodic L) : IsComponentSolution (rawCompatiblePath hIN L hL u) := by
  intro n j t x
  exact pathField_solves hIN L hL n j u t x

theorem rawCompatiblePath_evaluateZero (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (u : SmoothPeriodic L) :
    evaluateZero (rawCompatiblePath hIN L hL u) = u.val := by
  apply NlsGge.InfiniteVolume.SmoothField.ext
  funext x
  show (pathField L hL 0 u (fun _ => 0)).val.toFun x = u.val.toFun x
  have h0 : (fun _ : Fin 1 => (0 : ℝ)) = 0 := rfl
  rw [h0, pathField_zero hIN]

end NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsRawProbe


/-! ===== Round 91 (3) (hard-chain): the mixed-jet growth clause.  Every mixed jet of the raw level path is
continuous and `L`-periodic in `x`, hence bounded on `[-T,T]^{n+1} × ℝ`; the weight `(1+x²)^{-1/(2k)} ≤ 1`.  So the
raw compatible path lies in `mixedJetClass` (DEF-HI-GROWTH-CLASS).  Conditional only on `INBirkhoffStatement`. -/

namespace NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsRawProbe

open MeasureTheory Filter Topology NlsGge.Pilot NlsGge.Birkhoff NlsGge.GKDefinitionDesign NlsGge.ThirdConsultation
open NlsGge.Atomic.Common NlsGge.Sobolev38 NlsGge.InfiniteVolume.Hierarchy NlsGge.Signed.Periodic
open scoped ContDiff ComplexConjugate

theorem levelPath_jet_periodic {n : ℕ} (L : ℝ) (f : LevelPath n)
    (hper : ∀ t x, f.toFun (t, x + L) = f.toFun (t, x)) (α : LevelPath.JetIndex n) (t : Fin (n + 1) → ℝ) (x : ℝ) :
    LevelPath.jet α f (t, x + L) = LevelPath.jet α f (t, x) := by
  have hfun : (fun z : (Fin (n + 1) → ℝ) × ℝ => f.toFun (z + ((0 : Fin (n + 1) → ℝ), L))) = f.toFun := by
    funext z
    have e : z + ((0 : Fin (n + 1) → ℝ), L) = (z.1, z.2 + L) := by
      ext <;> simp
    rw [e, hper]
  have h := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := f.toFun) α.1 ((0 : Fin (n + 1) → ℝ), L) (t, x)
  rw [hfun] at h
  have e2 : (t, x) + ((0 : Fin (n + 1) → ℝ), L) = (t, x + L) := by ext <;> simp
  rw [e2] at h
  show iteratedFDeriv ℝ α.1 f.toFun (t, x + L) _ = iteratedFDeriv ℝ α.1 f.toFun (t, x) _
  rw [h]

/-- **the mixed-jet growth clause** (`HasMixedJetBounds`, exact admitted predicate) -/
theorem rawCompatiblePath_mixedJetBounds (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (u : SmoothPeriodic L) :
    HasMixedJetBounds (rawCompatiblePath hIN L hL u) := by
  intro n α T k _ hk
  set f := (rawCompatiblePath hIN L hL u).val n with hf
  have hper : ∀ t x, f.toFun (t, x + L) = f.toFun (t, x) := fun t x =>
    (pathField L hL n u t).property x
  have hK : IsCompact ((Set.univ.pi fun _ : Fin (n + 1) => Set.Icc (-(T : ℝ)) T) ×ˢ Set.Icc (0 : ℝ) L) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (LevelPath.jet α f).continuous.continuousOn
  refine ⟨⌈C⌉₊, fun R _ t ht x _ => ?_⟩
  have hg : Function.Periodic (fun y => LevelPath.jet α f (t, y)) L := fun y =>
    levelPath_jet_periodic L f hper α t y
  have hred := hg.sub_int_mul_eq ⌊x / L⌋ (x := x)
  have hx0 : 0 ≤ x - ⌊x / L⌋ * L := by
    have h1 : (⌊x / L⌋ : ℝ) ≤ x / L := Int.floor_le _
    have h2 := mul_le_mul_of_nonneg_right h1 hL.le
    rw [div_mul_cancel₀ x hL.ne'] at h2
    linarith
  have hx1 : x - ⌊x / L⌋ * L ≤ L := by
    have h1 : x / L < (⌊x / L⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have h2 := mul_lt_mul_of_pos_right h1 hL
    rw [div_mul_cancel₀ x hL.ne', add_mul, one_mul] at h2
    linarith
  have hmem : (t, x - ⌊x / L⌋ * L) ∈ (Set.univ.pi fun _ : Fin (n + 1) => Set.Icc (-(T : ℝ)) T) ×ˢ Set.Icc (0 : ℝ) L :=
    ⟨Set.mem_univ_pi.mpr ht, ⟨hx0, hx1⟩⟩
  have hb := hC _ hmem
  rw [hred] at hb
  have hw : (1 + x ^ 2) ^ (-(1 / (k : ℝ)) / 2) ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos
    · nlinarith [sq_nonneg x]
    · have : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
      linarith
  calc (1 + x ^ 2) ^ (-(1 / (k : ℝ)) / 2) * ‖LevelPath.jet α f (t, x)‖ ≤ 1 * ‖LevelPath.jet α f (t, x)‖ :=
        mul_le_mul_of_nonneg_right hw (norm_nonneg _)
    _ ≤ C := by rw [one_mul]; exact hb
    _ ≤ (⌈C⌉₊ : ℝ) := Nat.le_ceil C

/-- **the raw compatible path lies in DEF-HI-GROWTH-CLASS** -/
theorem rawCompatiblePath_mem_mixedJetClass (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L)
    (u : SmoothPeriodic L) : rawCompatiblePath hIN L hL u ∈ mixedJetClass :=
  ⟨rawCompatiblePath_isComponentSolution hIN L hL u, rawCompatiblePath_mixedJetBounds hIN L hL u⟩

end NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsRawProbe



/-! ===== Round 93 (hard-chain): the `canonicalPathClass` energy clause for the raw compatible path, from HI-10.
For admissible weights (`0 < c₋ ≤ c_k ≤ c₊`, `2 < a_H`), HI-10 (`timeBox_energy_controls_all_times`, second
assertion) converts a radius-one spacetime energy bound into the half-radius bound defining DEF-HI-COMMON-CLASS.
Mixed subpolynomiality and the joint-solution premise are discharged for the raw path (periodicity, `pathField_*`).
The one remaining input is stated explicitly (`RawRadiusOneEnergyBound`): a linear-in-window bound on the
radius-one time-box energy of the raw path.  Conditional on `INBirkhoffStatement`. -/

namespace NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsRawProbe

open MeasureTheory Set Filter Topology NlsGge.Pilot NlsGge.Birkhoff NlsGge.GKDefinitionDesign
open NlsGge.Sobolev38 NlsGge.InfiniteVolume.Hierarchy NlsGge.Signed.Periodic
open scoped ContDiff ComplexConjugate NNReal

/-- jets of a jointly smooth `x`-periodic function are bounded on every compact time box × ℝ -/
theorem periodic_iteratedFDeriv_bound {ι : Type} [Fintype ι] (F : (ι → ℝ) × ℝ → ℂ) (hF : ContDiff ℝ ∞ F)
    (L : ℝ) (hL : 0 < L) (hper : ∀ t x, F (t, x + L) = F (t, x)) (k : ℕ) (v : Fin k → (ι → ℝ) × ℝ)
    (a b : ι → ℝ) : ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x : ℝ, ‖iteratedFDeriv ℝ k F (t, x) v‖ ≤ C := by
  have hcont : Continuous fun z => iteratedFDeriv ℝ k F z v :=
    (continuous_eval_const v).comp (hF.continuous_iteratedFDeriv (by exact_mod_cast le_top))
  have hK : IsCompact (Icc a b ×ˢ Icc (0 : ℝ) L) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨C, fun t ht x => ?_⟩
  have hfun : (fun z : (ι → ℝ) × ℝ => F (z + ((0 : ι → ℝ), L))) = F := by
    funext z
    have e : z + ((0 : ι → ℝ), L) = (z.1, z.2 + L) := by ext <;> simp
    rw [e, hper]
  have hg : Function.Periodic (fun y => iteratedFDeriv ℝ k F (t, y) v) L := by
    intro y
    have h := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := F) k ((0 : ι → ℝ), L) (t, y)
    rw [hfun] at h
    have e2 : (t, y) + ((0 : ι → ℝ), L) = (t, y + L) := by ext <;> simp
    rw [e2] at h
    show iteratedFDeriv ℝ k F (t, y + L) v = iteratedFDeriv ℝ k F (t, y) v
    rw [h]
  have hred := hg.sub_int_mul_eq ⌊x / L⌋ (x := x)
  have hx0 : 0 ≤ x - ⌊x / L⌋ * L := by
    have h1 : (⌊x / L⌋ : ℝ) ≤ x / L := Int.floor_le _
    have h2 := mul_le_mul_of_nonneg_right h1 hL.le
    rw [div_mul_cancel₀ x hL.ne'] at h2
    linarith
  have hx1 : x - ⌊x / L⌋ * L ≤ L := by
    have h1 : x / L < (⌊x / L⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have h2 := mul_lt_mul_of_pos_right h1 hL
    rw [div_mul_cancel₀ x hL.ne', add_mul, one_mul] at h2
    linarith
  have hb := hC (t, x - ⌊x / L⌋ * L) ⟨ht, ⟨hx0, hx1⟩⟩
  rw [hred] at hb
  exact hb

/-- the raw level-`n` field as a function of `(t, x)` -/
noncomputable def rawLevelFun (L : ℝ) (hL : 0 < L) (n : ℕ) (u : SmoothPeriodic L) :
    (Fin (n + 1) → ℝ) → ℝ → ℂ :=
  fun t x => (pathField L hL n u t).val.toFun x

theorem rawLevelFun_jointSolution (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (n : ℕ)
    (u : SmoothPeriodic L) :
    CP7HI10Probe.IsJointSolution (fun j : Fin (n + 1) => j.val) (rawLevelFun L hL n u) :=
  ⟨pathField_contDiff hIN L hL n u, fun j t x => pathField_solves hIN L hL n j u t x⟩

theorem rawLevelFun_mixedSubpolynomial (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (n : ℕ)
    (u : SmoothPeriodic L) : CP7HI10Probe.MixedSubpolynomial (rawLevelFun L hL n u) := by
  intro k α a b _ ε hε
  obtain ⟨C, hC⟩ := periodic_iteratedFDeriv_bound (fun z => rawLevelFun L hL n u z.1 z.2)
    (pathField_contDiff hIN L hL n u) L hL (fun t x => (pathField L hL n u t).property x) k
    (fun i => CP7HI10Probe.coordinateDirection (α i)) a b
  refine ⟨C, fun t ht x => (hC t ht x).trans ?_⟩
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC t ht 0)
  have h1 : (1 : ℝ) ≤ (1 + x ^ 2) ^ (ε / 2) :=
    Real.one_le_rpow (by nlinarith [sq_nonneg x]) (by positivity)
  nlinarith

/-- **the remaining input**: a linear-in-window radius-one time-box energy bound for the raw path -/
def RawRadiusOneEnergyBound (c : ℕ → ℝ≥0) (aH L : ℝ) (hL : 0 < L) (u : SmoothPeriodic L) : Prop :=
  ∀ (n : ℕ) (T : ℝ), 1 ≤ T → ∃ D : ℝ, ∀ R : ℝ, 1 ≤ R →
    CP7HI10Probe.boxIntegral c aH 1 (rawLevelFun L hL n u) (fun _ => -T - 1) (fun _ => T + 1) R ≤
      ENNReal.ofReal (D * R)

theorem levelBoxEnergy_le_boxEnergy (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (u : SmoothPeriodic L)
    (c : ℕ → ℝ≥0) (aH : ℝ) (n T R N : ℕ) :
    levelBoxEnergy c aH (rawCompatiblePath hIN L hL u) n T R N ≤
      CP7HI10Probe.boxEnergy c aH (1 / 2) (rawLevelFun L hL n u) (fun _ => -(T : ℝ)) (fun _ => (T : ℝ)) R := by
  refine iSup₂_le fun t ht => ?_
  have htI : t ∈ Icc (fun _ => -(T : ℝ)) (fun _ => (T : ℝ)) :=
    ⟨fun i => (ht i).1, fun i => (ht i).2⟩
  refine le_iSup₂_of_le t htI ?_
  refine lintegral_mono fun x => ?_
  exact ENNReal.sum_le_tsum _

/-- **the energy clause of DEF-HI-COMMON-CLASS for the raw path, from HI-10** -/
theorem rawCompatiblePath_mem_canonicalPathClass (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L)
    (u : SmoothPeriodic L) (c : ℕ → ℝ≥0) (aH cminus cplus : ℝ) (haH : 2 < aH) (hcm : 0 < cminus)
    (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) (hE : RawRadiusOneEnergyBound c aH L hL u) :
    rawCompatiblePath hIN L hL u ∈ canonicalPathClass c aH := by
  refine ⟨rawCompatiblePath_mem_mixedJetClass hIN L hL u, fun n T k hT hk => ?_⟩
  have hT' : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hcc : cminus ≤ cplus := (hc 0).1.trans (hc 0).2
  obtain ⟨A, M, C, _, hmain⟩ := NlsGge.InfiniteVolume.Hierarchy.timeBox_energy_controls_all_times
    aH cminus cplus haH hcm hcc n T hT'
  have h2 := (hmain c hc (rawLevelFun L hL n u) (rawLevelFun_jointSolution hIN L hL n u)).2
    (rawLevelFun_mixedSubpolynomial hIN L hL n u) (fun δ hδ => by
      obtain ⟨D, hD⟩ := hE n T hT'
      refine ⟨max D 0, fun R hR => (hD R hR).trans (ENNReal.ofReal_le_ofReal ?_)⟩
      have h1 : R ≤ R ^ (1 + δ) := by
        have := Real.rpow_le_rpow_of_exponent_le hR (by linarith : (1 : ℝ) ≤ 1 + δ)
        rwa [Real.rpow_one] at this
      have h0 : (0 : ℝ) ≤ R := by linarith
      calc D * R ≤ max D 0 * R := mul_le_mul_of_nonneg_right (le_max_left _ _) h0
        _ ≤ max D 0 * R ^ (1 + δ) := mul_le_mul_of_nonneg_left h1 (le_max_right _ _))
    (1 / (k : ℝ)) (by have h0 : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega); positivity)
  obtain ⟨D', hD'⟩ := h2
  refine ⟨⌈D'⌉₊, fun R N hR => ?_⟩
  have hR' : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  refine (levelBoxEnergy_le_boxEnergy hIN L hL u c aH n T R N).trans ((hD' R hR').trans ?_)
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (Nat.le_ceil D') ?_)
  exact Real.rpow_nonneg (by linarith) _

end NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsRawProbe


/-! ===== hc_r96 BEGIN DEFINITION BLOCK =====
CP7 DEF-HI-PERIODIC-LAWS RAW STAGE, round 96 (hard-chain).  Repairs after Terra r67 / r69 / r70.
* r67: the frequency is stored real only THROUGH the proof of reality: `rawWirtingerReal` is the subtype
  `{w : ℂ // w.im = 0}` whose membership proof is `rawWirtinger_im`; `rawFrequency` reads it.
* r69: no definition in this block contains an `if`/`dite` branch of its own.  The initial coordinates are the
  IN-PHYSICAL-PERIOD chart `physicalPhi L u` itself (membership in `h^{n+1}` PROVED, `physicalPhi_mem`), so the
  `else 0` branches of `physicalSobolevRecover`/`birkhoffSobolev` are no longer in the definition.  The
  zero-coordinate rule of the source ("frequency zero at a zero coordinate") is the value of the quotient at
  `z_k = 0`, stated and proved as `rawWirtinger_of_coord_eq_zero`.
* r70: `rawPathLaw` is ONE pushforward of ONE sample `u` to the joint family over all levels.
Definitions and their supporting lemmas only; no `sorry`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory NlsGge.Pilot NlsGge.GKDefinitionDesign NlsGge.Sobolev38 NlsGge.Birkhoff
open NlsGge.Signed.Periodic NlsGge.ThirdConsultation
open scoped ContDiff

namespace NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsR96

open NlsGge.InfiniteVolume.Hierarchy

/-- the coordinate vector `c e_k` in `h^m` -/
def coordVec (m : ℕ) (k : ℤ) (c : ℂ) : SobolevCarrier38 (m : ℝ) :=
  carrierMk38 (m : ℝ) (Pi.single k c) (finiteSupport_mem_seqSobolev38 _ _
    ((Set.finite_singleton k).subset fun n hn => by
      by_contra h
      have h' : n ≠ k := h
      exact hn (by simp [Pi.single_apply, h'])))

theorem carrierCoe38_add' (r : ℝ) (x y : SobolevCarrier38 r) :
    carrierCoe38 r (x + y) = carrierCoe38 r x + carrierCoe38 r y := rfl

theorem carrierCoe38_rsmul (r : ℝ) (a : ℝ) (x : SobolevCarrier38 r) :
    carrierCoe38 r (a • x) = (a : ℂ) • carrierCoe38 r x := rfl

theorem coordVec_decomp (m : ℕ) (k : ℤ) (c : ℂ) :
    coordVec m k c = c.re • coordVec m k 1 + c.im • coordVec m k Complex.I := by
  apply carrierCoe38_injective
  rw [carrierCoe38_add', carrierCoe38_rsmul, carrierCoe38_rsmul]
  funext n
  simp only [coordVec, carrierCoe38_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  split_ifs
  · conv_lhs => rw [← Complex.re_add_im c]
    ring
  · simp

/-- the Wirtinger quotient `−(∂H/∂z̄_k)/z_k`, `∂H/∂z̄_k = (D e_k + i D(i e_k))/2`, `D = fderiv` of the approved
transform `chargeTransform L j (j+1)` (`= Q_{2j,L} ∘ Φ_L⁻¹` on `h^{j+1}`).  No branch: the source's zero-coordinate rule
is `rawWirtinger_of_coord_eq_zero`. -/
def rawWirtinger (L : ℝ) (j : ℕ) (k : ℤ) (z : SobolevCarrier38 ((j + 1 : ℕ) : ℝ)) : ℂ :=
  -((((fderiv ℝ (NormalFormIdentification.chargeTransform L j (j + 1)) z (coordVec (j + 1) k 1) : ℝ) : ℂ) +
      Complex.I * ((fderiv ℝ (NormalFormIdentification.chargeTransform L j (j + 1)) z
        (coordVec (j + 1) k Complex.I) : ℝ) : ℂ)) / 2) / carrierCoe38 _ z k

/-- source rule: the frequency is zero at a zero coordinate -/
theorem rawWirtinger_of_coord_eq_zero (L : ℝ) (j : ℕ) (k : ℤ) (z : SobolevCarrier38 ((j + 1 : ℕ) : ℝ))
    (h : carrierCoe38 _ z k = 0) : rawWirtinger L j k z = 0 := by
  rw [rawWirtinger, h, div_zero]

/-- rotation invariance kills the derivative in the rotation direction `i z_k e_k` -/
theorem fderiv_rotation_eq_zero (L : ℝ) (j : ℕ) (k : ℤ) (z : SobolevCarrier38 ((j + 1 : ℕ) : ℝ)) :
    fderiv ℝ (NormalFormIdentification.chargeTransform L j (j + 1)) z
      (coordVec (j + 1) k (Complex.I * carrierCoe38 _ z k)) = 0 := by
  set F := NormalFormIdentification.chargeTransform L j (j + 1) with hF
  set a := carrierCoe38 _ z k with ha
  set A := coordVec (j + 1) k a
  set B := coordVec (j + 1) k (Complex.I * a)
  set γ : ℝ → SobolevCarrier38 ((j + 1 : ℕ) : ℝ) := fun θ => z + ((Real.cos θ - 1) • A + Real.sin θ • B) with hγ
  have hγ0 : γ 0 = z := by simp [hγ]
  have hγd : HasDerivAt γ B 0 := by
    have h := ((((Real.hasDerivAt_cos 0).sub_const 1).smul_const A).add
      ((Real.hasDerivAt_sin 0).smul_const B)).const_add z
    simp only [Real.sin_zero, Real.cos_zero, neg_zero, zero_smul, one_smul, zero_add] at h
    exact h
  have hconst : ∀ θ, F (γ θ) = F z := by
    intro θ
    refine NormalFormIdentification.chargeTransform_action L j (j + 1) (by omega) (by omega) _ _ fun n => ?_
    rw [sequenceSobolevEmbed_coe, sequenceSobolevEmbed_coe]
    simp only [hγ, carrierCoe38_add', carrierCoe38_rsmul, A, B, coordVec, carrierCoe38_mk, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split_ifs with hn
    · subst hn
      have e : carrierCoe38 _ z n + (((Real.cos θ - 1 : ℝ) : ℂ) * carrierCoe38 _ z n +
          ((Real.sin θ : ℝ) : ℂ) * (Complex.I * carrierCoe38 _ z n)) =
          Complex.exp ((θ : ℂ) * Complex.I) * carrierCoe38 _ z n := by
        rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast; ring
      rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    · simp
  have hFd : HasFDerivAt F (fderiv ℝ F z) z :=
    ((NormalFormIdentification.chargeTransform_analytic L j (j + 1) (by omega) z (Set.mem_univ _)).differentiableAt).hasFDerivAt
  have hcomp : HasDerivAt (fun θ => F (γ θ)) (fderiv ℝ F z B) 0 := by
    have hFd' : HasFDerivAt F (fderiv ℝ F z) (γ 0) := by rw [hγ0]; exact hFd
    exact hFd'.comp_hasDerivAt (0 : ℝ) hγd
  have hc0 : HasDerivAt (fun θ => F (γ θ)) 0 0 := by
    have e : (fun θ => F (γ θ)) = fun _ => F z := funext hconst
    rw [e]; exact hasDerivAt_const _ _
  exact hcomp.unique hc0

/-- **the Wirtinger quotient is real** (proved BEFORE any real storage) -/
theorem rawWirtinger_im (L : ℝ) (j : ℕ) (k : ℤ) (z : SobolevCarrier38 ((j + 1 : ℕ) : ℝ)) :
    (rawWirtinger L j k z).im = 0 := by
  by_cases h0 : carrierCoe38 _ z k = 0
  · rw [rawWirtinger_of_coord_eq_zero L j k z h0, Complex.zero_im]
  unfold rawWirtinger
  set D := fderiv ℝ (NormalFormIdentification.chargeTransform L j (j + 1)) z
  set a := carrierCoe38 _ z k
  have h := fderiv_rotation_eq_zero L j k z
  rw [coordVec_decomp, map_add, map_smul, map_smul] at h
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, smul_eq_mul] at h
  have hn : 0 < Complex.normSq a := Complex.normSq_pos.mpr h0
  rw [Complex.div_im]
  simp only [Complex.neg_re, Complex.neg_im, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  field_simp
  linarith

/-- the Wirtinger quotient as an element of the real axis `{w : ℂ // w.im = 0}`; the membership proof IS
`rawWirtinger_im` (Terra r67: reality proved before real storage) -/
def rawWirtingerReal (L : ℝ) (j : ℕ) (k : ℤ) (z : SobolevCarrier38 ((j + 1 : ℕ) : ℝ)) : {w : ℂ // w.im = 0} :=
  ⟨rawWirtinger L j k z, rawWirtinger_im L j k z⟩

/-- the signed frequency `ω_{j,k}(z) ∈ ℝ`, read off the proved-real quotient -/
def rawFrequency (L : ℝ) (j : ℕ) (k : ℤ) (z : SobolevCarrier38 ((j + 1 : ℕ) : ℝ)) : ℝ :=
  (rawWirtingerReal L j k z).val.re

/-- no information is lost: `(ω : ℂ) = ` the Wirtinger quotient -/
theorem rawFrequency_eq (L : ℝ) (j : ℕ) (k : ℤ) (z : SobolevCarrier38 ((j + 1 : ℕ) : ℝ)) :
    ((rawFrequency L j k z : ℝ) : ℂ) = rawWirtinger L j k z :=
  Complex.ext (by simp [rawFrequency, rawWirtingerReal]) (by simp [rawWirtinger_im])

/-- the level-`n` carrier restricted to `h^{j+1}`, `j ≤ n` -/
def toGenerator (n : ℕ) (j : Fin (n + 1)) (z : SobolevCarrier38 ((n + 1 : ℕ) : ℝ)) :
    SobolevCarrier38 ((j.val + 1 : ℕ) : ℝ) :=
  carrierIncl38 (r := ((j.val + 1 : ℕ) : ℝ)) (s := ((n + 1 : ℕ) : ℝ)) (by
    have := j.isLt; exact_mod_cast (by omega : j.val + 1 ≤ n + 1)) z

/-- the rotated coordinates `exp(i Σ_{j≤n} t_j ω_{j,k}) z_k` -/
def rawRotationSeq (L : ℝ) (n : ℕ) (z : SobolevCarrier38 ((n + 1 : ℕ) : ℝ)) (t : Fin (n + 1) → ℝ) : ℤ → ℂ :=
  fun k => Complex.exp (((∑ j : Fin (n + 1), t j * rawFrequency L j.val k (toGenerator n j z) : ℝ) : ℂ) *
    Complex.I) * carrierCoe38 _ z k

theorem rawRotationSeq_mem (L : ℝ) (n : ℕ) (z : SobolevCarrier38 ((n + 1 : ℕ) : ℝ)) (t : Fin (n + 1) → ℝ) :
    rawRotationSeq L n z t ∈ seqSobolev38 ((n + 1 : ℕ) : ℝ) := by
  have hz : Memℓp (weightedCoordinates (sobolevModeWeight ((n + 1 : ℕ) : ℝ)) (carrierCoe38 _ z)) 2 :=
    carrierCoe38_mem _ z
  show Memℓp (weightedCoordinates (sobolevModeWeight ((n + 1 : ℕ) : ℝ)) (rawRotationSeq L n z t)) 2
  rw [← memℓp_norm_iff] at hz ⊢
  convert hz using 2
  simp only [weightedCoordinates, rawRotationSeq, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- the rotated carrier element -/
def rawRotation (L : ℝ) (n : ℕ) (z : SobolevCarrier38 ((n + 1 : ℕ) : ℝ)) (t : Fin (n + 1) → ℝ) :
    SobolevCarrier38 ((n + 1 : ℕ) : ℝ) :=
  carrierMk38 _ (rawRotationSeq L n z t) (rawRotationSeq_mem L n z t)

/-! membership of the IN-PHYSICAL-PERIOD chart in every `h^k` (theorems; used only as the membership proof) -/

theorem fourierSeq38_unitL2_mem (L : ℝ) (m : ℕ) (u : SmoothPeriodic L) :
    fourierSeq38 (CP7NormalFormProbe.unitL2 L u) ∈ seqSobolev38 (m : ℝ) := by
  set w := CP7NormalFormProbe.unitL2 L u
  have hw : w = NlsGge.HierarchyRiccati.Core.smoothL2_38 (CP7NormalFormProbe.periodUnitize L u).val.toFun
      (smoothPeriodic_contDiff 1 (CP7NormalFormProbe.periodUnitize L u)) (CP7NormalFormProbe.periodUnitize L u).property :=
    NlsGge.InfiniteVolume.Hierarchy.NormalFormBridge.toLp_smoothCircle_one_eq_smoothL2 _
  obtain ⟨x, hx⟩ := NlsGge.HierarchyRiccati.Core.riccatiSmoothPeriodic_hasSobolevCarrierWithExactFourierCoefficientsRecovery30
    m (CP7NormalFormProbe.periodUnitize L u).val.toFun (smoothPeriodic_contDiff 1 (CP7NormalFormProbe.periodUnitize L u))
    (CP7NormalFormProbe.periodUnitize L u).property
  have hSS : SobolevSquareSummable (m : ℝ) (physicalFourier w) := by
    have hmem := (show WeightedHilbert (sobolevModeWeight (m : ℝ)) from x).2
    have h2 : (fun n => physicalFourier w n) ∈ NlsGge.Birkhoff.seqSobolev38 (m : ℝ) := by
      have : (show WeightedHilbert (sobolevModeWeight (m : ℝ)) from x).val = fun n => physicalFourier w n := by
        funext n; rw [hx n, hw]; rfl
      rw [← this]; exact hmem
    exact (NlsGge.Birkhoff.mem_seqSobolev38_iff _ _).1 h2
  exact (fourierSeq38_mem_iff (m : ℝ) w).2 hSS

theorem embed_recover_unitL2 (L : ℝ) (m : ℕ) (u : SmoothPeriodic L) :
    physicalSobolevEmbed m (physicalSobolevRecover m (CP7NormalFormProbe.unitL2 L u)) =
      CP7NormalFormProbe.unitL2 L u := by
  rw [physicalSobolevRecover, dif_pos (fourierSeq38_unitL2_mem L m u)]
  apply fourierSeq38_injective
  funext n
  rw [physicalSobolevEmbed_fourier]
  simp

/-- the transported chart `Φ_L(u)` of a smooth field lies in every `h^k` -/
theorem physicalPhi_mem (L : ℝ) (k : ℕ) (u : SmoothPeriodic L) :
    CP7NormalFormProbe.physicalPhi L u ∈ seqSobolev38 (k : ℝ) := by
  have hB := ((birkhoffSobolev_inverse_compatible_all k).2.2.1
    (physicalSobolevRecover k (CP7NormalFormProbe.unitL2 L u))).1
  rw [embed_recover_unitL2] at hB
  exact (weightedSubmodule (sobolevModeWeight (k : ℝ))).smul_mem ((Real.sqrt L : ℂ)⁻¹) hB

/-- initial coordinates `z = Φ_L(u) ∈ h^{n+1}`: LITERALLY the IN-PHYSICAL-PERIOD chart `physicalPhi L u`
(`(√L)⁻¹ · physicalBirkhoff (unitL2 L u)`), with its proved membership; no branch of any restriction map -/
def rawInitial (L : ℝ) (n : ℕ) (u : SmoothPeriodic L) : SobolevCarrier38 ((n + 1 : ℕ) : ℝ) :=
  carrierMk38 _ (CP7NormalFormProbe.physicalPhi L u) (physicalPhi_mem L (n + 1) u)

theorem rawInitial_coe (L : ℝ) (n : ℕ) (u : SmoothPeriodic L) :
    carrierCoe38 _ (rawInitial L n u) = CP7NormalFormProbe.physicalPhi L u :=
  carrierCoe38_mk _ _ _

/-- RAW level-`n` path, `L²`-valued: `t ↦ Φ⁻¹(√L · rotated z)` (unit-circle class of `L Ψ_L^n(u)(t, L ·)`) -/
def rawPathL2 (L : ℝ) (n : ℕ) (u : SmoothPeriodic L) (t : Fin (n + 1) → ℝ) : PhysicalL2 :=
  physicalInverseBirkhoff (sequenceSobolevEmbed (n + 1) (Real.sqrt L • rawRotation L n (rawInitial L n u) t))

/-- the Borel structure used for the raw path values -/
@[reducible] def l2Borel : MeasurableSpace PhysicalL2 := borel PhysicalL2

/-- the product Borel structure on raw path families `n ↦ (t ↦ L²-value)` (all levels jointly) -/
@[reducible] def rawPathFamilyMeasurable : MeasurableSpace ((n : ℕ) → (Fin (n + 1) → ℝ) → PhysicalL2) :=
  @MeasurableSpace.pi ℕ (fun n => (Fin (n + 1) → ℝ) → PhysicalL2) fun _ => @MeasurableSpace.pi _ _ fun _ => l2Borel

/-- RAW JOINT pushforward (Terra r70): ONE law, image of ONE initial sample `u` under the map to the whole family
`(n ↦ (t ↦ rawPathL2 L n u t))` (not a product of marginals; no measurability/probability/`𝒞`-packaging asserted) -/
def rawPathLaw (L : ℝ) (μ : Measure (SmoothPeriodic L)) :
    @Measure ((n : ℕ) → (Fin (n + 1) → ℝ) → PhysicalL2) rawPathFamilyMeasurable :=
  @Measure.map _ _ _ rawPathFamilyMeasurable (fun u n t => rawPathL2 L n u t) μ

end NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsR96

end

/-! ===== hc_r96 END DEFINITION BLOCK ===== -/

/-! ===== hc_r96 BRIDGE: the r96 raw definitions agree with the r77–r93 probe objects, so every result proved there
(conditional only on the named `INBirkhoffStatement`) transfers.  Then the r67/r69/r70 identifications are restated
for the r96 objects. -/

noncomputable section
namespace NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsR96

open MeasureTheory NlsGge.Pilot NlsGge.Birkhoff NlsGge.GKDefinitionDesign NlsGge.ThirdConsultation NlsGge.Atomic.Common
open NlsGge.Sobolev38 NlsGge.InfiniteVolume.Hierarchy NlsGge.Signed.Periodic

/-! ### agreement with the earlier probe objects -/

theorem rawWirtinger_eq_old (L : ℝ) (j : ℕ) (k : ℤ) (z : SobolevCarrier38 ((j + 1 : ℕ) : ℝ)) :
    rawWirtinger L j k z = CP7PeriodicLawsRawProbe.rawWirtinger L j k z := by
  rw [CP7PeriodicLawsRawProbe.rawWirtinger_eq_quotient]
  rfl

theorem rawFrequency_eq_old (L : ℝ) (j : ℕ) (k : ℤ) (z : SobolevCarrier38 ((j + 1 : ℕ) : ℝ)) :
    rawFrequency L j k z = CP7PeriodicLawsRawProbe.rawFrequency L j k z := by
  show (rawWirtinger L j k z).re = (CP7PeriodicLawsRawProbe.rawWirtinger L j k z).re
  rw [rawWirtinger_eq_old]

theorem rawInitial_eq_old (L : ℝ) (n : ℕ) (u : SmoothPeriodic L) :
    rawInitial L n u = CP7PeriodicLawsRawProbe.rawInitial L n u := by
  apply carrierCoe38_injective
  rw [rawInitial_coe, CP7PeriodicLawsRawProbe.rawInitial_eq_physicalPhi]

theorem rawRotation_eq_old (L : ℝ) (n : ℕ) (z : SobolevCarrier38 ((n + 1 : ℕ) : ℝ)) (t : Fin (n + 1) → ℝ) :
    rawRotation L n z t = CP7PeriodicLawsRawProbe.rawRotation L n z t := by
  apply carrierCoe38_injective
  simp only [rawRotation, CP7PeriodicLawsRawProbe.rawRotation, carrierCoe38_mk]
  funext k
  simp only [rawRotationSeq, CP7PeriodicLawsRawProbe.rawRotationSeq, rawFrequency_eq_old]
  rfl

theorem rawPathL2_eq_old (L : ℝ) (n : ℕ) (u : SmoothPeriodic L) (t : Fin (n + 1) → ℝ) :
    rawPathL2 L n u t = CP7PeriodicLawsRawProbe.rawPathL2 L n u t := by
  rw [rawPathL2, CP7PeriodicLawsRawProbe.rawPathL2, rawInitial_eq_old, rawRotation_eq_old]

theorem rawPathLaw_eq_old (L : ℝ) (μ : Measure (SmoothPeriodic L)) :
    rawPathLaw L μ = CP7PeriodicLawsRawProbe.rawPathLaw L μ := by
  have e : (fun u (n : ℕ) (t : Fin (n + 1) → ℝ) => rawPathL2 L n u t) =
      fun u n t => CP7PeriodicLawsRawProbe.rawPathL2 L n u t := by
    funext u n t; exact rawPathL2_eq_old L n u t
  unfold rawPathLaw CP7PeriodicLawsRawProbe.rawPathLaw
  rw [e]

/-! ### r69: chart identification and branch activity -/

/-- the chart: `rawInitial` IS the IN-PHYSICAL-PERIOD `physicalPhi` (approved literal encoding, NlsGge.Signed) -/
theorem rawInitial_coe_signed (L : ℝ) (n : ℕ) (u : SmoothPeriodic L) :
    carrierCoe38 _ (rawInitial L n u) = NlsGge.Signed.Periodic.CP7PhysicalPeriodProbe.physicalPhi L u := by
  rw [rawInitial_coe]
  rfl

/-- the restriction maps take their main branch at the chart of a smooth field:
`Φ_L(u) = (√L)⁻¹ · birkhoffSobolev m (physicalSobolevRecover m (unitL2 L u))` for every `m` -/
theorem rawInitial_eq_restriction (L : ℝ) (n : ℕ) (u : SmoothPeriodic L) :
    rawInitial L n u = (Real.sqrt L)⁻¹ • birkhoffSobolev (n + 1)
      (physicalSobolevRecover (n + 1) (CP7NormalFormProbe.unitL2 L u)) :=
  rawInitial_eq_old L n u

/-- the inverse chart inside `chargeTransform` (through `inverseBirkhoffSobolev`) takes its main branch on all of `h^m` -/
theorem inverseBirkhoffSobolev_mainBranch (m : ℕ) (z : SobolevCarrier38 (m : ℝ)) :
    ∃ h : fourierSeq38 (physicalInverseBirkhoff (sequenceSobolevEmbed m z)) ∈ seqSobolev38 (m : ℝ),
      inverseBirkhoffSobolev m z =
        (physicalSobolevFourierEquiv38 (m : ℝ)).symm (carrierMk38 (m : ℝ) _ h) := by
  have hmem := ((birkhoffSobolev_inverse_compatible_all m).2.2.2 z).1
  exact ⟨hmem, by rw [inverseBirkhoffSobolev, physicalSobolevRecover, dif_pos hmem]⟩

/-- `physicalInverseBirkhoff = Function.invFun physicalBirkhoff` takes its main branch at every raw path value:
the value is the UNIQUE preimage of the rotated coordinates (under the named IN-BIRKHOFF statement) -/
theorem rawPathL2_birkhoff (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement) (L : ℝ) (n : ℕ)
    (u : SmoothPeriodic L) (t : Fin (n + 1) → ℝ) :
    physicalBirkhoff (rawPathL2 L n u t) =
        sequenceSobolevEmbed (n + 1) (Real.sqrt L • rawRotation L n (rawInitial L n u) t) ∧
      ∀ v : PhysicalL2, physicalBirkhoff v =
        sequenceSobolevEmbed (n + 1) (Real.sqrt L • rawRotation L n (rawInitial L n u) t) → v = rawPathL2 L n u t := by
  have h1 : physicalBirkhoff (rawPathL2 L n u t) =
      sequenceSobolevEmbed (n + 1) (Real.sqrt L • rawRotation L n (rawInitial L n u) t) := hIN.1.2 _
  refine ⟨h1, fun v hv => hIN.1.1.injective (hv.trans h1.symm)⟩

/-! ### r70: the stored frequency is the Hamiltonian frequency (both directions), conditional on `INBirkhoffStatement` -/

/-- **forward**: along any jointly `C¹` smooth solution of the `j`-th flow `∂_t u = P_j u`, the chart coordinates at
level `n ≥ j` satisfy `ż_k = i ω_{j,k}(z) z_k` with the STORED real frequency `rawFrequency` -/
theorem rawFrequency_hamiltonian (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement) (L : ℝ) (hL : 0 < L)
    (n : ℕ) (j : Fin (n + 1)) (u : ℝ → SmoothPeriodic L)
    (hU : ContDiff ℝ 1 (fun p : ℝ × ℝ => (u p.1).val.toFun p.2))
    (hsol : ∀ t x, HasDerivAt (fun s => (u s).val.toFun x) (hiGenerator j.val (u t).val.toFun x) t)
    (k : ℤ) (t : ℝ) :
    HasDerivAt (fun s => carrierCoe38 _ (rawInitial L n (u s)) k)
      (Complex.I * (rawFrequency L j.val k (toGenerator n j (rawInitial L n (u t))) : ℂ) *
        carrierCoe38 _ (rawInitial L n (u t)) k) t := by
  have hj := j.isLt
  have h := CP7PeriodicLawsRawProbe.coord_hasDerivAt_along_solution hIN L hL j.val (n + 1) (by omega) (by omega)
    u hU hsol k t
  have e1 : ∀ s, CP7PeriodicLawsRawProbe.rawInitial L n (u s) = rawInitial L n (u s) :=
    fun s => (rawInitial_eq_old L n (u s)).symm
  have hw : CP7PeriodicLawsRawProbe.rawWirtingerAt L j.val (n + 1) k (CP7PeriodicLawsRawProbe.rawInitial L n (u t)) =
      (rawFrequency L j.val k (toGenerator n j (rawInitial L n (u t))) : ℂ) := by
    rw [CP7PeriodicLawsRawProbe.rawWirtingerAt_eq L j.val (n + 1) (by omega), rawFrequency_eq, rawWirtinger_eq_old,
      ← e1 t]
    rfl
  change HasDerivAt (fun s => carrierCoe38 _ (CP7PeriodicLawsRawProbe.rawInitial L n (u s)) k)
    (Complex.I * CP7PeriodicLawsRawProbe.rawWirtingerAt L j.val (n + 1) k (CP7PeriodicLawsRawProbe.rawInitial L n (u t)) *
      carrierCoe38 _ (CP7PeriodicLawsRawProbe.rawInitial L n (u t)) k) t at h
  rw [hw, e1 t] at h
  simpa only [e1] using h

/-- **converse**: moving time `t_j` of the raw path is the `j`-th flow: there is a family of smooth `L`-periodic
fields whose unit classes are the raw values and which solves `∂_s v = P_j v` pointwise -/
theorem rawPathL2_flow (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (n : ℕ)
    (j : Fin (n + 1)) (u : SmoothPeriodic L) (t : Fin (n + 1) → ℝ) :
    ∃ v : ℝ → SmoothPeriodic L,
      (∀ s, rawPathL2 L n u (t + Pi.single j s) = CP7NormalFormProbe.unitL2 L (v s)) ∧
      (∀ s x, HasDerivAt (fun r => (v r).val.toFun x) (hiGenerator j.val (v s).val.toFun x) s) := by
  refine ⟨CP7PeriodicLawsRawProbe.uField hIN L hL j.val (CP7PeriodicLawsRawProbe.pathField L hL n u t),
    fun s => ?_, fun s x => CP7PeriodicLawsRawProbe.uField_solves hIN L hL j.val _ s x⟩
  rw [rawPathL2_eq_old]
  exact CP7PeriodicLawsRawProbe.rawPath_shift hIN L hL n j u t s

/-! ### transported raw-stage properties -/

theorem measurable_rawFrequency (L : ℝ) (j : ℕ) (k : ℤ) :
    @Measurable _ _ (borel (SobolevCarrier38 ((j + 1 : ℕ) : ℝ))) _ (rawFrequency L j k) := by
  have e : rawFrequency L j k = CP7PeriodicLawsRawProbe.rawFrequency L j k := funext (rawFrequency_eq_old L j k)
  rw [e]
  exact CP7PeriodicLawsRawProbe.measurable_rawFrequency L j k

theorem rawPathL2_smooth (L : ℝ) (n : ℕ) (u : SmoothPeriodic L) (t : Fin (n + 1) → ℝ) :
    NlsGge.ThirdConsultation.KO.SmoothPhysical (rawPathL2 L n u t) := by
  rw [rawPathL2_eq_old]
  exact CP7PeriodicLawsRawProbe.rawPathL2_smooth L n u t

theorem rawPathL2_lastCases (L : ℝ) (n : ℕ) (u : SmoothPeriodic L) (t : Fin (n + 1) → ℝ) :
    rawPathL2 L (n + 1) u (Fin.lastCases 0 t) = rawPathL2 L n u t := by
  rw [rawPathL2_eq_old, rawPathL2_eq_old]
  exact CP7PeriodicLawsRawProbe.rawPathL2_lastCases L n u t

/-- the joint law is ONE pushforward: each level's raw law is its coordinate image (given measurability of the
joint sample map) -/
theorem rawPathLaw_level (L : ℝ) (μ : Measure (SmoothPeriodic L)) (n : ℕ)
    (hmeas : @AEMeasurable _ _ rawPathFamilyMeasurable _ (fun u (n : ℕ) (t : Fin (n + 1) → ℝ) => rawPathL2 L n u t) μ) :
    @Measure.map _ _ rawPathFamilyMeasurable (@MeasurableSpace.pi _ _ fun _ => l2Borel) (fun F => F n)
        (rawPathLaw L μ) =
      @Measure.map _ _ _ (@MeasurableSpace.pi _ _ fun _ => l2Borel) (fun u t => rawPathL2 L n u t) μ := by
  have hpi := @measurable_pi_apply ℕ (fun n => (Fin (n + 1) → ℝ) → PhysicalL2)
    (fun _ => @MeasurableSpace.pi _ _ fun _ => l2Borel) n
  unfold rawPathLaw
  rw [AEMeasurable.map_map_of_aemeasurable hpi.aemeasurable hmeas]
  rfl

end NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsR96
end

/-! ===== IN-HIERARCHY-PERIODIC rev3 (hard-chain, round 97).  Packages the APPROVED DEF-HI-PERIODIC-LAWS raw stage
(block 082fb972, byte copy above, namespace `CP7PeriodicLawsR96`; unchanged).  `sorry` ONLY in the final probe theorem

`08_definitions.tex:1-10` (positive factorial-four class).

Packaging-stage objects (new, reviewable, no branch, no choice):
* `periodicPathSet L` / `PeriodicCompatiblePath L` — compatible paths all of whose components are `L`-periodic in space
  (closed in `𝒞`, hence Polish; Borel trace structure of `𝒞`).
* `sliceField L f n t` — the spatial slice `f_n(t,·)` as a smooth `L`-periodic field.
* `rawOfPeriodicPath L f` — `n ↦ t ↦ unitL2 L (f_n(t,·))`: the raw-stage coordinates of a periodic compatible path.
Packaging helpers PROVED here (sonnet-b notes 1-3):
* note 1: `measurable_rawSample` / `aemeasurable_rawSample` / `isProbabilityMeasure_rawPathLaw` (conditional only on
  `INBirkhoffStatement`, which is needed because `physicalInverseBirkhoff` is `Function.invFun`).
* note 2: `comap_rawOfPeriodicPath` — the cylinder σ-algebra `rawPathFamilyMeasurable`, pulled back by
  `rawOfPeriodicPath L`, IS the Borel trace σ-algebra of the periodic compatible paths (`0 < L`; unconditional).
* note 3: `hL` is taken exactly where needed (`unitL2_injective'`, the σ-algebra agreement, the theorem). -/

set_option autoImplicit false
noncomputable section

namespace NlsGge.InfiniteVolume.Hierarchy.CP7HierarchyPeriodicR97

open MeasureTheory Topology NlsGge.Pilot NlsGge.GKDefinitionDesign NlsGge.Sobolev38 NlsGge.Birkhoff
open NlsGge.Signed.Periodic NlsGge.ThirdConsultation NlsGge.InfiniteVolume NlsGge.InfiniteVolume.Hierarchy
open NlsGge.Atomic.Common
open NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsR96
open scoped ContDiff NNReal

/-! ### 1. continuity of the unit-circle `L²` class -/

/-- joint evaluation `(u, x) ↦ u(x)` on smooth `L`-periodic fields is continuous -/
theorem continuous_smoothPeriodic_apply (L : ℝ) :
    Continuous (fun p : SmoothPeriodic L × ℝ => p.1.val.toFun p.2) := by
  have h : Continuous (fun p : SmoothPeriodic L × ℝ => SmoothField.wholeJet 0 p.1.val p.2) :=
    ((SmoothField.continuous_wholeJet 0).comp continuous_subtype_val).fst'.eval continuous_snd
  refine h.congr fun p => ?_
  simp [SmoothField.wholeJet]

/-- `u ↦ unitL2 L u` (the `L²` class of `L u(L ·)` on the unit circle) is continuous on smooth `L`-periodic fields -/
theorem continuous_unitL2 (L : ℝ) : Continuous (CP7NormalFormProbe.unitL2 L) := by
  have hc : Continuous (fun u : SmoothPeriodic L => smoothCircle 1 (CP7NormalFormProbe.periodUnitize L u)) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    rw [← (IsOpenQuotientMap.id.prodMap (QuotientAddGroup.isOpenQuotientMap_mk
      (N := AddSubgroup.zmultiples (1 : ℝ)))).continuous_comp_iff]
    have hf : Continuous (fun p : SmoothPeriodic L × ℝ => (L : ℂ) * p.1.val.toFun (L * p.2)) :=
      continuous_const.mul ((continuous_smoothPeriodic_apply L).comp
        (continuous_fst.prodMk (continuous_const.mul continuous_snd)))
    refine hf.congr fun p => ?_
    show (L : ℂ) * p.1.val.toFun (L * p.2) =
      smoothCircle 1 (CP7NormalFormProbe.periodUnitize L p.1) ((p.2 : ℝ) : AddCircle (1 : ℝ))
    rw [smoothCircle_coe]
    rfl
  exact (ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ).continuous.comp hc

/-! ### 2. Borel measurability of the raw sample map (sonnet-b note 1) -/

/-- the restriction map `H^m`-recovery is the Fourier carrier followed by the inverse Fourier isometry -/
theorem physicalSobolevRecover_eq_physH38 (m : ℕ) (v : PhysicalL2) :
    physicalSobolevRecover m v = (physicalSobolevFourierEquiv38 (m : ℝ)).symm (physH38 m v) := by
  by_cases h : fourierSeq38 v ∈ seqSobolev38 (m : ℝ)
  · rw [physicalSobolevRecover, dif_pos h, physH38_of_mem m v h]
  · rw [physicalSobolevRecover, dif_neg h, physH38_of_not_mem m v h, map_zero]

/-- the chart value through the `L²` Birkhoff map, written with the approved order-0 restriction (main branch) -/
theorem physicalBirkhoff_unitL2_eq (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement) (L : ℝ) (u : SmoothPeriodic L) :
    physicalBirkhoff (CP7NormalFormProbe.unitL2 L u) =
      sequenceSobolevEmbed 0 (birkhoffSobolev 0 (physicalSobolevRecover 0 (CP7NormalFormProbe.unitL2 L u))) := by
  have h := (hIN.2.1 0).2.2.2.2.1 (physicalSobolevRecover 0 (CP7NormalFormProbe.unitL2 L u))
  rw [embed_recover_unitL2] at h
  exact h.symm

theorem continuous_coord' (r : ℝ) (k : ℤ) : Continuous (fun z : SobolevCarrier38 r => carrierCoe38 r z k) :=
  (continuous_apply k).comp (continuous_carrierCoe38 r)

/-- every chart coordinate `u ↦ Φ_L(u)_k` is Borel (under the named IN-BIRKHOFF input) -/
theorem measurable_physicalPhi_coord (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement) (L : ℝ) (k : ℤ) :
    Measurable (fun u : SmoothPeriodic L => CP7NormalFormProbe.physicalPhi L u k) := by
  letI : MeasurableSpace (SobolevCarrier38 ((0 : ℕ) : ℝ)) := borel _
  haveI : BorelSpace (SobolevCarrier38 ((0 : ℕ) : ℝ)) := ⟨rfl⟩
  have hB : Continuous (birkhoffSobolev 0) := continuousOn_univ.mp ((hIN.2.1 0).1.continuousOn)
  have hG : Continuous (fun x : SobolevCarrier38 ((0 : ℕ) : ℝ) =>
      carrierCoe38 _ (birkhoffSobolev 0 ((physicalSobolevFourierEquiv38 ((0 : ℕ) : ℝ)).symm x)) k) :=
    (continuous_coord' _ k).comp (hB.comp (physicalSobolevFourierEquiv38 ((0 : ℕ) : ℝ)).symm.continuous)
  have hM : Measurable (fun u : SmoothPeriodic L => physH38 0 (CP7NormalFormProbe.unitL2 L u)) :=
    (measurable_physH38 0).comp (continuous_unitL2 L).measurable
  have e : (fun u : SmoothPeriodic L => CP7NormalFormProbe.physicalPhi L u k) = fun u =>
      (Real.sqrt L : ℂ)⁻¹ * carrierCoe38 _ (birkhoffSobolev 0 ((physicalSobolevFourierEquiv38 ((0 : ℕ) : ℝ)).symm
        (physH38 0 (CP7NormalFormProbe.unitL2 L u)))) k := by
    funext u
    rw [CP7NormalFormProbe.physicalPhi, physicalBirkhoff_unitL2_eq hIN, ← physicalSobolevRecover_eq_physH38,
      sequenceSobolevEmbed_coe]
  rw [e]
  exact measurable_const.mul (hG.measurable.comp hM)

/-- the initial coordinates `u ↦ rawInitial L n u ∈ h^{n+1}` are Borel (under `INBirkhoffStatement`) -/
theorem measurable_rawInitial (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement) (L : ℝ) (n : ℕ) :
    @Measurable _ _ _ (borel (SobolevCarrier38 ((n + 1 : ℕ) : ℝ))) (rawInitial L n) := by
  letI : MeasurableSpace (SobolevCarrier38 ((n + 1 : ℕ) : ℝ)) := borel _
  haveI : BorelSpace (SobolevCarrier38 ((n + 1 : ℕ) : ℝ)) := ⟨rfl⟩
  rw [← (measurableEmbedding_carrierCoe38 ((n + 1 : ℕ) : ℝ)).measurable_comp_iff]
  have e : (carrierCoe38 _ ∘ rawInitial L n) = fun u => CP7NormalFormProbe.physicalPhi L u :=
    funext (rawInitial_coe L n)
  rw [e]
  exact Measurable.of_eval fun k => measurable_physicalPhi_coord hIN L k

/-- a stored frequency evaluated along a continuous map is Borel (unconditional) -/
theorem measurable_rawFrequency_comp {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (L : ℝ) (j : ℕ) (k : ℤ) (g : X → SobolevCarrier38 ((j + 1 : ℕ) : ℝ)) (hg : Continuous g) :
    Measurable (fun x => rawFrequency L j k (g x)) := by
  have hD : Continuous (fderiv ℝ (NormalFormIdentification.chargeTransform L j (j + 1))) :=
    ((NormalFormIdentification.chargeTransform_analytic L j (j + 1) (by omega)).contDiff (n := 1)).continuous_fderiv
      one_ne_zero
  have h1 : Continuous (fun z : SobolevCarrier38 ((j + 1 : ℕ) : ℝ) =>
      fderiv ℝ (NormalFormIdentification.chargeTransform L j (j + 1)) z (coordVec (j + 1) k 1)) :=
    hD.clm_apply continuous_const
  have h2 : Continuous (fun z : SobolevCarrier38 ((j + 1 : ℕ) : ℝ) =>
      fderiv ℝ (NormalFormIdentification.chargeTransform L j (j + 1)) z (coordVec (j + 1) k Complex.I)) :=
    hD.clm_apply continuous_const
  have hN : Continuous (fun z : SobolevCarrier38 ((j + 1 : ℕ) : ℝ) =>
      -((((fderiv ℝ (NormalFormIdentification.chargeTransform L j (j + 1)) z (coordVec (j + 1) k 1) : ℝ) : ℂ) +
        Complex.I * ((fderiv ℝ (NormalFormIdentification.chargeTransform L j (j + 1)) z
          (coordVec (j + 1) k Complex.I) : ℝ) : ℂ)) / 2)) :=
    (((Complex.continuous_ofReal.comp h1).add (continuous_const.mul (Complex.continuous_ofReal.comp h2))).div_const
      2).neg
  have hq : Measurable (fun x => rawWirtinger L j k (g x)) :=
    (hN.comp hg).measurable.div ((continuous_coord' _ k).comp hg).measurable
  exact Complex.measurable_re.comp hq

/-- the rotation `z ↦ rawRotation L n z t` is Borel on `h^{n+1}` (unconditional) -/
theorem measurable_rawRotation (L : ℝ) (n : ℕ) (t : Fin (n + 1) → ℝ) :
    @Measurable _ _ (borel (SobolevCarrier38 ((n + 1 : ℕ) : ℝ))) (borel (SobolevCarrier38 ((n + 1 : ℕ) : ℝ)))
      (fun z => rawRotation L n z t) := by
  letI : MeasurableSpace (SobolevCarrier38 ((n + 1 : ℕ) : ℝ)) := borel _
  haveI : BorelSpace (SobolevCarrier38 ((n + 1 : ℕ) : ℝ)) := ⟨rfl⟩
  rw [← (measurableEmbedding_carrierCoe38 ((n + 1 : ℕ) : ℝ)).measurable_comp_iff]
  have e : (carrierCoe38 _ ∘ fun z => rawRotation L n z t) = fun z => rawRotationSeq L n z t := by
    funext z
    exact carrierCoe38_mk _ _ _
  rw [e]
  refine Measurable.of_eval fun k => ?_
  have hs : Measurable (fun z : SobolevCarrier38 ((n + 1 : ℕ) : ℝ) =>
      ∑ j : Fin (n + 1), t j * rawFrequency L j.val k (toGenerator n j z)) :=
    Finset.measurable_sum _ fun j _ => measurable_const.mul
      (measurable_rawFrequency_comp L j.val k _ (carrierIncl38 _).continuous)
  exact (Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp hs).mul_const Complex.I)).mul
    (continuous_coord' _ k).measurable

theorem continuous_physicalSobolevEmbed (m : ℕ) : Continuous (physicalSobolevEmbed m) :=
  (NlsGge.ThirdConsultation.G6024S.physEmb m).continuous.congr fun u =>
    NlsGge.ThirdConsultation.G6024S.physEmb_apply m u

/-- each raw path value `u ↦ rawPathL2 L n u t` is Borel into `L²` (under `INBirkhoffStatement`) -/
theorem measurable_rawPathL2 (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement) (L : ℝ) (n : ℕ)
    (t : Fin (n + 1) → ℝ) : Measurable (fun u : SmoothPeriodic L => rawPathL2 L n u t) := by
  letI : MeasurableSpace (SobolevCarrier38 ((n + 1 : ℕ) : ℝ)) := borel _
  haveI : BorelSpace (SobolevCarrier38 ((n + 1 : ℕ) : ℝ)) := ⟨rfl⟩
  have hinv : Continuous (inverseBirkhoffSobolev (n + 1)) :=
    continuousOn_univ.mp ((hIN.2.1 (n + 1)).2.1.continuousOn)
  have hG : Continuous (fun z : SobolevCarrier38 ((n + 1 : ℕ) : ℝ) =>
      physicalSobolevEmbed (n + 1) (inverseBirkhoffSobolev (n + 1) (Real.sqrt L • z))) :=
    (continuous_physicalSobolevEmbed (n + 1)).comp (hinv.comp (continuous_const_smul (Real.sqrt L)))
  have e : (fun u : SmoothPeriodic L => rawPathL2 L n u t) = fun u =>
      physicalSobolevEmbed (n + 1) (inverseBirkhoffSobolev (n + 1) (Real.sqrt L • rawRotation L n (rawInitial L n u) t)) := by
    funext u
    rw [rawPathL2]
    exact ((hIN.2.1 (n + 1)).2.2.2.2.2 (Real.sqrt L • rawRotation L n (rawInitial L n u) t)).symm
  rw [e]
  exact hG.measurable.comp ((measurable_rawRotation L n t).comp (measurable_rawInitial hIN L n))

/-- **note 1 (measurability)**: the joint raw sample map `u ↦ (n ↦ t ↦ rawPathL2 L n u t)` is measurable for the
approved cylinder structure `rawPathFamilyMeasurable` -/
theorem measurable_rawSample (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement) (L : ℝ) :
    @Measurable _ _ _ rawPathFamilyMeasurable (fun u (n : ℕ) (t : Fin (n + 1) → ℝ) => rawPathL2 L n u t) :=
  Measurable.of_eval fun n => Measurable.of_eval fun t => measurable_rawPathL2 hIN L n t

theorem aemeasurable_rawSample (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement) (L : ℝ)
    (μ : Measure (SmoothPeriodic L)) :
    @AEMeasurable _ _ rawPathFamilyMeasurable _ (fun u (n : ℕ) (t : Fin (n + 1) → ℝ) => rawPathL2 L n u t) μ :=
  (measurable_rawSample hIN L).aemeasurable

/-- **note 1 (genuine pushforward)**: on every cylinder-measurable set the approved raw joint law is the
`μ`-probability of the preimage under the ONE sample map (so the totalized `Measure.map` takes its main branch) -/
theorem rawPathLaw_apply (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement) (L : ℝ)
    (μ : Measure (SmoothPeriodic L)) (s : Set ((n : ℕ) → (Fin (n + 1) → ℝ) → PhysicalL2))
    (hs : MeasurableSet[rawPathFamilyMeasurable] s) :
    rawPathLaw L μ s = μ ((fun u (n : ℕ) (t : Fin (n + 1) → ℝ) => rawPathL2 L n u t) ⁻¹' s) :=
  @Measure.map_apply _ _ _ rawPathFamilyMeasurable μ _ (measurable_rawSample hIN L) s hs

/-- **note 1 (mass one)**: the approved raw joint law of a probability is a probability, as a genuine pushforward
(total mass `μ univ = 1` through `rawPathLaw_apply`; NOT the pinned-Mathlib `Measure.map` convention for
non-measurable maps, which is a Dirac mass) -/
theorem isProbabilityMeasure_rawPathLaw (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement) (L : ℝ)
    (μ : Measure (SmoothPeriodic L)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (rawPathLaw L μ) :=
  ⟨by rw [rawPathLaw_apply hIN L μ Set.univ (@MeasurableSet.univ _ rawPathFamilyMeasurable), Set.preimage_univ,
    measure_univ]⟩

/-! ### 3. the σ-algebra agreement (sonnet-b note 2) -/

/-- compatible paths whose every component is `L`-periodic in space -/
def periodicPathSet (L : ℝ) : Set CompatiblePath :=
  {f | ∀ (n : ℕ) (t : Fin (n + 1) → ℝ) (x : ℝ), (f.val n).toFun (t, x + L) = (f.val n).toFun (t, x)}

abbrev PeriodicCompatiblePath (L : ℝ) := ↥(periodicPathSet L)

theorem isClosed_periodicPathSet (L : ℝ) : IsClosed (periodicPathSet L) := by
  simp only [periodicPathSet, Set.setOf_forall]
  refine isClosed_iInter fun n => isClosed_iInter fun t => isClosed_iInter fun x => isClosed_eq ?_ ?_
  · exact LevelPath.continuous_toFun_apply.comp
      (((continuous_apply n).comp continuous_subtype_val).prodMk continuous_const)
  · exact LevelPath.continuous_toFun_apply.comp
      (((continuous_apply n).comp continuous_subtype_val).prodMk continuous_const)

instance (L : ℝ) : PolishSpace (PeriodicCompatiblePath L) := (isClosed_periodicPathSet L).polishSpace

/-- the spatial slice `f_n(t, ·)` of a periodic compatible path, as a smooth `L`-periodic field -/
def sliceField (L : ℝ) (f : PeriodicCompatiblePath L) (n : ℕ) (t : Fin (n + 1) → ℝ) : SmoothPeriodic L :=
  ⟨SmoothField.ofContDiff (fun x => (f.val.val n).toFun (t, x))
    ((f.val.val n).contDiff.comp (contDiff_const.prodMk contDiff_id)), fun x => f.property n t x⟩

/-- the raw-stage coordinates of a periodic compatible path: `n ↦ t ↦ unitL2 L (f_n(t,·))` -/
def rawOfPeriodicPath (L : ℝ) (f : PeriodicCompatiblePath L) : (n : ℕ) → (Fin (n + 1) → ℝ) → PhysicalL2 :=
  fun n t => CP7NormalFormProbe.unitL2 L (sliceField L f n t)

theorem continuous_sliceField (L : ℝ) (n : ℕ) (t : Fin (n + 1) → ℝ) :
    Continuous (fun f : PeriodicCompatiblePath L => sliceField L f n t) := by
  apply Continuous.subtype_mk
  apply SmoothField.isEmbedding_wholeJet.continuous_iff.mpr
  apply continuous_pi
  intro k
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : PeriodicCompatiblePath L × ℝ =>
    iteratedDeriv k (fun x => (z.1.val.val n).toFun (t, x)) z.2)
  simp_rw [LevelPath.iteratedDeriv_spatial_slice]
  have hc : Continuous (fun z : PeriodicCompatiblePath L × ℝ => (z.1.val.val n, (t, z.2))) :=
    ((((continuous_apply n).comp (continuous_subtype_val :
      Continuous (fun f : CompatiblePath => f.val))).comp continuous_subtype_val).comp continuous_fst).prodMk
      (continuous_const.prodMk continuous_snd)
  have h := (LevelPath.continuous_jet_apply (n := n) ⟨k, fun _ => Fin.last (n + 1)⟩).comp hc
  simpa only [LevelPath.jet, ContinuousMap.coe_mk, LevelPath.coordinateDirection_last, Function.comp_def] using h

/-- the raw coordinates are measurable from the Borel trace structure into the approved cylinder structure -/
theorem measurable_rawOfPeriodicPath (L : ℝ) :
    @Measurable _ _ _ rawPathFamilyMeasurable (rawOfPeriodicPath L) :=
  Measurable.of_eval fun n => Measurable.of_eval fun t =>
    ((continuous_unitL2 L).comp (continuous_sliceField L n t)).measurable

/-- `unitL2 L` is injective for `0 < L` -/
theorem unitL2_injective' (L : ℝ) (hL : 0 < L) {φ ψ : SmoothPeriodic L}
    (h : CP7NormalFormProbe.unitL2 L φ = CP7NormalFormProbe.unitL2 L ψ) : φ = ψ := by
  have hc : smoothCircle 1 (CP7NormalFormProbe.periodUnitize L φ) =
      smoothCircle 1 (CP7NormalFormProbe.periodUnitize L ψ) :=
    ContinuousMap.toLp_injective AddCircle.haarAddCircle h
  apply Subtype.ext
  apply SmoothField.ext
  funext x
  have h1 := congrArg (fun f : C(AddCircle (1 : ℝ), ℂ) => f ((x / L : ℝ) : AddCircle (1 : ℝ))) hc
  simp only [smoothCircle_coe] at h1
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  change (L : ℂ) * φ.val.toFun (L * (x / L)) = (L : ℂ) * ψ.val.toFun (L * (x / L)) at h1
  rw [mul_div_cancel₀ x hL.ne'] at h1
  exact mul_left_cancel₀ hL' h1

/-- restriction to rational times followed by Fourier coordinates (countably separated target) -/
def rationalCoords (F : (n : ℕ) → (Fin (n + 1) → ℝ) → PhysicalL2) :
    (n : ℕ) → (Fin (n + 1) → ℚ) → ℤ → ℂ :=
  fun n q k => fourierSeq38 (F n (fun i => (q i : ℝ))) k

theorem measurable_rationalCoords :
    @Measurable _ _ rawPathFamilyMeasurable _ rationalCoords := by
  refine Measurable.of_eval fun n => Measurable.of_eval fun q => Measurable.of_eval fun k => ?_
  have h1 : @Measurable _ _ rawPathFamilyMeasurable l2Borel
      (fun F : (n : ℕ) → (Fin (n + 1) → ℝ) → PhysicalL2 => F n (fun i => (q i : ℝ))) :=
    (@measurable_pi_apply _ _ (fun _ => l2Borel) (fun i => (q i : ℝ))).comp
      (@measurable_pi_apply ℕ (fun n => (Fin (n + 1) → ℝ) → PhysicalL2)
        (fun _ => @MeasurableSpace.pi _ _ fun _ => l2Borel) n)
  exact (measurable_pi_apply k).comp (measurable_fourierSeq38.comp h1)

theorem injective_rationalCoords_comp (L : ℝ) (hL : 0 < L) :
    Function.Injective (rationalCoords ∘ rawOfPeriodicPath L) := by
  intro f g hfg
  have hslice : ∀ (n : ℕ) (q : Fin (n + 1) → ℚ) (x : ℝ),
      (f.val.val n).toFun ((fun i => (q i : ℝ)), x) = (g.val.val n).toFun ((fun i => (q i : ℝ)), x) := by
    intro n q x
    have h1 : fourierSeq38 (rawOfPeriodicPath L f n (fun i => (q i : ℝ))) =
        fourierSeq38 (rawOfPeriodicPath L g n (fun i => (q i : ℝ))) :=
      funext fun k => congrFun (congrFun (congrFun hfg n) q) k
    have h2 := unitL2_injective' L hL (fourierSeq38_injective h1)
    exact congrArg (fun w : SmoothPeriodic L => w.val.toFun x) h2
  have hdense : ∀ n : ℕ, DenseRange (fun q : Fin (n + 1) → ℚ => fun i => (q i : ℝ)) :=
    fun n => DenseRange.piMap fun _ => Rat.denseRange_cast
  apply Subtype.ext
  apply Subtype.ext
  funext n
  apply LevelPath.ext
  funext z
  obtain ⟨t, x⟩ := z
  have hf : Continuous (fun s : Fin (n + 1) → ℝ => (f.val.val n).toFun (s, x)) :=
    (f.val.val n).contDiff.continuous.comp (continuous_id.prodMk continuous_const)
  have hg : Continuous (fun s : Fin (n + 1) → ℝ => (g.val.val n).toFun (s, x)) :=
    (g.val.val n).contDiff.continuous.comp (continuous_id.prodMk continuous_const)
  have heq := (hdense n).equalizer hf hg (funext fun q => hslice n q x)
  exact congrFun heq t

/-- **note 2 (σ-algebra agreement)**: for `0 < L`, the approved cylinder σ-algebra `rawPathFamilyMeasurable`, pulled
back along the raw coordinates `rawOfPeriodicPath L`, is EXACTLY the Borel trace σ-algebra of the periodic compatible
paths in `𝒞`.  (Lusin–Souslin on the Polish space `PeriodicCompatiblePath L`.) -/
theorem comap_rawOfPeriodicPath (L : ℝ) (hL : 0 < L) :
    MeasurableSpace.comap (rawOfPeriodicPath L) rawPathFamilyMeasurable =
      (inferInstance : MeasurableSpace (PeriodicCompatiblePath L)) := by
  refine le_antisymm (measurable_rawOfPeriodicPath L).comap_le ?_
  have hm : Measurable (rationalCoords ∘ rawOfPeriodicPath L) :=
    measurable_rationalCoords.comp (measurable_rawOfPeriodicPath L)
  have hE := hm.measurableEmbedding (injective_rationalCoords_comp L hL)
  rw [← hE.comap_eq, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono measurable_rationalCoords.comap_le

end NlsGge.InfiniteVolume.Hierarchy.CP7HierarchyPeriodicR97

end
/-! ===== IN-HIERARCHY-PERIODIC rev3 statement (hard-chain, round 97).  `sorry` ONLY in `periodic_hierarchy_construction`. -/

noncomputable section

namespace NlsGge.InfiniteVolume.Hierarchy.CP7HierarchyPeriodicR97

open MeasureTheory NlsGge.Signed.Periodic NlsGge.InfiniteVolume NlsGge.InfiniteVolume.Hierarchy
open NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsR96 NlsGge.Signed.Periodic.CP7FP01Probe
open scoped NNReal

/-- joint measurability into `𝒞` is levelwise Borel measurability (rev2, unchanged) -/
theorem measurable_compatiblePath_iff {X : Type*} [MeasurableSpace X] (Ψ : X → CompatiblePath) :
    Measurable Ψ ↔ ∀ n : ℕ, Measurable (fun x => (Ψ x).val n) := by
  constructor
  · intro h n
    exact (measurable_pi_apply n).comp (measurable_subtype_coe.comp h)
  · intro h
    exact (measurable_pi_iff.mpr h).subtype_mk

/-- the measurable structure of the periodic compatible paths is the Borel structure of their (subspace) topology -/
instance (L : ℝ) : BorelSpace (PeriodicCompatiblePath L) := inferInstance

/-- the raw coordinates determine a periodic compatible path (`0 < L`): the packaged `Ψ` is UNIQUELY fixed by the
approved raw stage -/
theorem rawOfPeriodicPath_injective (L : ℝ) (hL : 0 < L) : Function.Injective (rawOfPeriodicPath L) :=
  fun _ _ h => injective_rationalCoords_comp L hL (congrArg rationalCoords h)

/-- the positive factorial-four coefficients `β_k = c_k/(k!)^4` (rev2, unchanged) -/
def positiveFactorialFour (c : ℕ → ℝ≥0) : ℕ → ℝ := fun k => (c k : ℝ) / ((k.factorial : ℝ) ^ 4)

end NlsGge.InfiniteVolume.Hierarchy.CP7HierarchyPeriodicR97

end

noncomputable section

/-! ===== IN-HIERARCHY-PERIODIC proof work, round 98 (hard-chain).  NO `sorry`.
Witness `Ψ u := rawCompatiblePath hIN L hL u` (r91, bridge probe).  Proved here:
* `pathField_add` (the raw multi-time flow property: frequencies are constant along the rotation, `freqVec_pathField`),
  `pathField_timeLift` (level compatibility through `compatible_eval`);
* the packaging clauses: periodicity (`hper`), the raw clause, Borel measurability (through
  `comap_rawOfPeriodicPath` + `measurable_rawSample`), initial sample, component solutions, finite compositions;
* the law clauses `IsProbabilityMeasure (μ.map Ψ)` and the raw joint law identity;
* the reduction of the time-marginal clause to invariance of `μ` under the hierarchy flow (`marginal_iff_flowInvariant`).
NOT proved (STOP, missing input): invariance of the FP-01 law under the hierarchy flow `periodicFlow` (see log.md). -/

namespace NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsRawProbe

open MeasureTheory NlsGge.Pilot NlsGge.Birkhoff NlsGge.GKDefinitionDesign NlsGge.ThirdConsultation
open NlsGge.Atomic.Common NlsGge.Sobolev38 NlsGge.InfiniteVolume.Hierarchy NlsGge.Signed.Periodic

theorem rawFrequency_toGenerator_rawInitial (hIN : INBirkhoffStatement) (L : ℝ) (m : ℕ) (i : Fin (m + 1))
    (v : SmoothPeriodic L) (k : ℤ) :
    rawFrequency L i.val k (toGenerator m i (rawInitial L m v)) = freqVec L i.val (i.val + 1) v k := by
  rw [freqVec_eq hIN L i.val (i.val + 1) le_rfl, toGenerator_rawInitial hIN]
  rfl

/-- **the raw multi-time flow property**: restarting the level-`m` path from its value at `a` and running for `s`
is the path at `s + a` -/
theorem pathField_add (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (m : ℕ) (u : SmoothPeriodic L)
    (a s : Fin (m + 1) → ℝ) :
    pathField L hL m (pathField L hL m u a) s = pathField L hL m u (s + a) := by
  apply unitL2_injective L hL
  rw [unitL2_pathField, unitL2_pathField, rawPathL2, rawPathL2]
  refine congrArg physicalInverseBirkhoff ?_
  apply lp.ext
  funext k
  rw [sequenceSobolevEmbed_coe, sequenceSobolevEmbed_coe, carrierCoe38_rsmul, carrierCoe38_rsmul]
  simp only [Pi.smul_apply, smul_eq_mul, rawRotation, carrierCoe38_mk, rawRotationSeq]
  have hz : carrierCoe38 _ (rawInitial L m (pathField L hL m u a)) k = rawRotationSeq L m (rawInitial L m u) a k :=
    zInit_pathField_coord hIN L hL m (m + 1) u a k
  rw [hz]
  simp only [rawRotationSeq, rawFrequency_toGenerator_rawInitial hIN, freqVec_pathField hIN]
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  push_cast
  rw [add_mul, Complex.exp_add]
  ring

/-- level compatibility of the raw smooth fields along zero padding -/
theorem pathField_timeLift (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) {n m : ℕ} (hnm : n ≤ m)
    (u : SmoothPeriodic L) (t : Fin (n + 1) → ℝ) :
    pathField L hL m u (timeLift n m t) = pathField L hL n u t := by
  apply Subtype.ext
  apply NlsGge.InfiniteVolume.SmoothField.ext
  funext x
  exact compatible_eval (rawCompatiblePath hIN L hL u) hnm t x

/-- the hierarchy flow on smooth periodic fields: `u ↦` the raw path value at the finite time `h`
(computed at the support level of `h`) -/
noncomputable def periodicFlow (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (h : FiniteTimes)
    (u : SmoothPeriodic L) : SmoothPeriodic L :=
  pathField L hL (FiniteTimes.supportBound h) u (fun i => h.val i.val)

theorem rawCompatiblePath_apply (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (u : SmoothPeriodic L) (n : ℕ)
    (t : Fin (n + 1) → ℝ) (x : ℝ) :
    ((rawCompatiblePath hIN L hL u).val n).toFun (t, x) = (pathField L hL n u t).val.toFun x := rfl

theorem periodicFlow_eq (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (h : FiniteTimes) (u : SmoothPeriodic L)
    {M : ℕ} (hd : FiniteTimes.supportBound h ≤ M) :
    periodicFlow hIN L hL h u = pathField L hL M u (fun i => h.val i.val) := by
  rw [periodicFlow, ← pathField_timeLift hIN L hL hd u, timeLift_translation h le_rfl]

theorem compatiblePath_ext' {f g : CompatiblePath}
    (H : ∀ (n : ℕ) (t : Fin (n + 1) → ℝ) (x : ℝ), (f.val n).toFun (t, x) = (g.val n).toFun (t, x)) : f = g :=
  Subtype.ext (funext fun n => LevelPath.ext (funext fun z => H n z.1 z.2))

theorem rawShift_rawCompatiblePath (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (h : FiniteTimes)
    (u : SmoothPeriodic L) (n M : ℕ) (hn : n ≤ M) (hd : FiniteTimes.supportBound h ≤ M)
    (t : Fin (n + 1) → ℝ) (x : ℝ) :
    rawShift h 0 (rawCompatiblePath hIN L hL u) n t x =
      (pathField L hL M u (timeLift n M t + fun i => h.val i.val)).val.toFun x := by
  rw [rawShift_eq_at_level h 0 _ n M hn hd t x, add_zero]
  exact rawCompatiblePath_apply hIN L hL u M _ x

theorem pathField_periodicFlow (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (h : FiniteTimes)
    (u : SmoothPeriodic L) (n M : ℕ) (hn : n ≤ M) (hd : FiniteTimes.supportBound h ≤ M) (t : Fin (n + 1) → ℝ) :
    pathField L hL n (periodicFlow hIN L hL h u) t = pathField L hL M u (timeLift n M t + fun i => h.val i.val) := by
  rw [periodicFlow_eq hIN L hL h u hd, ← pathField_timeLift hIN L hL hn _ t, pathField_add hIN]

theorem shift_rawCompatiblePath (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (h : FiniteTimes)
    (u : SmoothPeriodic L) :
    shift h 0 (rawCompatiblePath hIN L hL u) = rawCompatiblePath hIN L hL (periodicFlow hIN L hL h u) := by
  refine compatiblePath_ext' fun n t x => ?_
  have hn : n ≤ max n (FiniteTimes.supportBound h) := le_max_left _ _
  have hd : FiniteTimes.supportBound h ≤ max n (FiniteTimes.supportBound h) := le_max_right _ _
  rw [shift_apply, rawShift_rawCompatiblePath hIN L hL h u n _ hn hd t x, rawCompatiblePath_apply,
    pathField_periodicFlow hIN L hL h u n _ hn hd t]

theorem evaluateZero_shift_rawCompatiblePath (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (h : FiniteTimes)
    (u : SmoothPeriodic L) :
    evaluateZero (shift h 0 (rawCompatiblePath hIN L hL u)) = (periodicFlow hIN L hL h u).val := by
  rw [shift_rawCompatiblePath, rawCompatiblePath_evaluateZero]

theorem rawCompatiblePath_periodic (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (u : SmoothPeriodic L)
    (n : ℕ) (t : Fin (n + 1) → ℝ) (x : ℝ) :
    ((rawCompatiblePath hIN L hL u).val n).toFun (t, x + L) = ((rawCompatiblePath hIN L hL u).val n).toFun (t, x) :=
  (pathField L hL n u t).property x

end NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsRawProbe

namespace NlsGge.InfiniteVolume.Hierarchy.CP7HierarchyPeriodicR97

open MeasureTheory NlsGge.Signed.Periodic NlsGge.InfiniteVolume NlsGge.InfiniteVolume.Hierarchy
open NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsR96 NlsGge.Signed.Periodic.CP7FP01Probe
open scoped NNReal

open CP7PeriodicLawsRawProbe in
theorem rawCompatiblePath_mem (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (u : SmoothPeriodic L) :
    rawCompatiblePath hIN L hL u ∈ periodicPathSet L :=
  fun n t x => rawCompatiblePath_periodic hIN L hL u n t x

/-- the witness, packaged into the periodic compatible paths -/
noncomputable def rawPeriodicPath (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement) (L : ℝ) (hL : 0 < L)
    (u : SmoothPeriodic L) : PeriodicCompatiblePath L :=
  ⟨CP7PeriodicLawsRawProbe.rawCompatiblePath hIN L hL u, rawCompatiblePath_mem hIN L hL u⟩

/-- **raw clause** -/
theorem rawOfPeriodicPath_rawPeriodicPath (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement) (L : ℝ) (hL : 0 < L)
    (u : SmoothPeriodic L) :
    rawOfPeriodicPath L (rawPeriodicPath hIN L hL u) = fun n t => rawPathL2 L n u t := by
  funext n t
  have e : sliceField L (rawPeriodicPath hIN L hL u) n t = CP7PeriodicLawsRawProbe.pathField L hL n u t := by
    apply Subtype.ext
    apply NlsGge.InfiniteVolume.SmoothField.ext
    rfl
  rw [rawOfPeriodicPath, e, CP7PeriodicLawsRawProbe.unitL2_pathField, rawPathL2_eq_old]

/-- **Borel measurability into the periodic compatible paths** (σ-algebra agreement + raw sample measurability) -/
theorem measurable_rawPeriodicPath (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement) (L : ℝ) (hL : 0 < L) :
    Measurable (rawPeriodicPath hIN L hL) := by
  have h1 : @Measurable _ _ _ rawPathFamilyMeasurable (rawOfPeriodicPath L ∘ rawPeriodicPath hIN L hL) := by
    have e : rawOfPeriodicPath L ∘ rawPeriodicPath hIN L hL =
        fun u (n : ℕ) (t : Fin (n + 1) → ℝ) => rawPathL2 L n u t :=
      funext fun u => rawOfPeriodicPath_rawPeriodicPath hIN L hL u
    rw [e]
    exact measurable_rawSample hIN L
  refine measurable_iff_comap_le.mpr ?_
  have hc := comap_rawOfPeriodicPath L hL
  calc MeasurableSpace.comap (rawPeriodicPath hIN L hL) (inferInstance : MeasurableSpace (PeriodicCompatiblePath L))
      = MeasurableSpace.comap (rawPeriodicPath hIN L hL)
          (MeasurableSpace.comap (rawOfPeriodicPath L) rawPathFamilyMeasurable) := by rw [hc]
    _ = MeasurableSpace.comap (rawOfPeriodicPath L ∘ rawPeriodicPath hIN L hL) rawPathFamilyMeasurable :=
          MeasurableSpace.comap_comp
    _ ≤ _ := measurable_iff_comap_le.mp h1

theorem measurable_rawCompatiblePath (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement) (L : ℝ) (hL : 0 < L) :
    Measurable (CP7PeriodicLawsRawProbe.rawCompatiblePath hIN L hL) :=
  measurable_subtype_coe.comp (measurable_rawPeriodicPath hIN L hL)

/-- **raw joint law clause** -/
theorem map_rawOfPeriodicPath_eq (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement) (L : ℝ) (hL : 0 < L)
    (μ : Measure (SmoothPeriodic L)) :
    @Measure.map _ _ _ rawPathFamilyMeasurable (rawOfPeriodicPath L) (μ.map (rawPeriodicPath hIN L hL)) =
      rawPathLaw L μ := by
  rw [Measure.map_map (measurable_rawOfPeriodicPath L) (measurable_rawPeriodicPath hIN L hL)]
  have e : rawOfPeriodicPath L ∘ rawPeriodicPath hIN L hL =
      fun u (n : ℕ) (t : Fin (n + 1) → ℝ) => rawPathL2 L n u t :=
    funext fun u => rawOfPeriodicPath_rawPeriodicPath hIN L hL u
  rw [e]
  rfl

/-- **reduction of the time-marginal clause**: for the witness, the marginal clause at `h` is EXACTLY invariance of the
field law `μ.map val` under the hierarchy flow `periodicFlow h` -/
theorem marginal_iff_flowInvariant (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement) (L : ℝ) (hL : 0 < L)
    (μ : Measure (SmoothPeriodic L)) (h : FiniteTimes) :
    (μ.map (CP7PeriodicLawsRawProbe.rawCompatiblePath hIN L hL)).map (fun f => evaluateZero (shift h 0 f)) =
        μ.map (fun u => u.val) ↔
      μ.map (fun u => (CP7PeriodicLawsRawProbe.periodicFlow hIN L hL h u).val) = μ.map (fun u => u.val) := by
  have hm : Measurable (fun f : CompatiblePath => evaluateZero (shift h 0 f)) :=
    (continuous_evaluateZero.comp (continuous_shift h 0)).measurable
  rw [Measure.map_map hm (measurable_rawCompatiblePath hIN L hL)]
  have e : (fun f : CompatiblePath => evaluateZero (shift h 0 f)) ∘ CP7PeriodicLawsRawProbe.rawCompatiblePath hIN L hL =
      fun u => (CP7PeriodicLawsRawProbe.periodicFlow hIN L hL h u).val :=
    funext fun u => CP7PeriodicLawsRawProbe.evaluateZero_shift_rawCompatiblePath hIN L hL h u
  rw [e]

theorem periodicFlow_eq_sliceField (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement) (L : ℝ) (hL : 0 < L)
    (h : FiniteTimes) (u : SmoothPeriodic L) :
    CP7PeriodicLawsRawProbe.periodicFlow hIN L hL h u =
      sliceField L (rawPeriodicPath hIN L hL u) (FiniteTimes.supportBound h) (fun i => h.val i.val) := by
  apply Subtype.ext
  apply NlsGge.InfiniteVolume.SmoothField.ext
  rfl

theorem measurable_periodicFlow (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement) (L : ℝ) (hL : 0 < L)
    (h : FiniteTimes) : Measurable (CP7PeriodicLawsRawProbe.periodicFlow hIN L hL h) := by
  have e : CP7PeriodicLawsRawProbe.periodicFlow hIN L hL h = fun u =>
      sliceField L (rawPeriodicPath hIN L hL u) (FiniteTimes.supportBound h) (fun i => h.val i.val) :=
    funext fun u => periodicFlow_eq_sliceField hIN L hL h u
  rw [e]
  exact (continuous_sliceField L _ _).measurable.comp (measurable_rawPeriodicPath hIN L hL)

/-- **reduction of the time-shift invariance clause (`y = 0`)** to invariance of `μ` under the hierarchy flow -/
theorem shiftInvariant_of_flowInvariant (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement) (L : ℝ) (hL : 0 < L)
    (μ : Measure (SmoothPeriodic L)) (h : FiniteTimes)
    (hflow : μ.map (CP7PeriodicLawsRawProbe.periodicFlow hIN L hL h) = μ) :
    (μ.map (CP7PeriodicLawsRawProbe.rawCompatiblePath hIN L hL)).map (shift h 0) =
      μ.map (CP7PeriodicLawsRawProbe.rawCompatiblePath hIN L hL) := by
  rw [Measure.map_map (continuous_shift h 0).measurable (measurable_rawCompatiblePath hIN L hL)]
  have e : shift h 0 ∘ CP7PeriodicLawsRawProbe.rawCompatiblePath hIN L hL =
      CP7PeriodicLawsRawProbe.rawCompatiblePath hIN L hL ∘ CP7PeriodicLawsRawProbe.periodicFlow hIN L hL h :=
    funext fun u => CP7PeriodicLawsRawProbe.shift_rawCompatiblePath hIN L hL h u
  rw [e, ← Measure.map_map (measurable_rawCompatiblePath hIN L hL) (measurable_periodicFlow hIN L hL h), hflow]

/-- **all clauses of the approved statement except the two flow-invariance law clauses** (shift invariance and the
time marginal), for the SAME witness `Ψ = rawCompatiblePath`; the time marginal is reduced to flow invariance by
`marginal_iff_flowInvariant`. -/
theorem periodic_hierarchy_construction_partial (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement) :
    ∀ (L : ℝ) (hL : 0 < L), ∃ Ψ : SmoothPeriodic L → CompatiblePath, ∃ hper : ∀ u, Ψ u ∈ periodicPathSet L,
      Measurable Ψ ∧
      (∀ u : SmoothPeriodic L, rawOfPeriodicPath L ⟨Ψ u, hper u⟩ = fun n t => rawPathL2 L n u t) ∧
      (∀ u : SmoothPeriodic L, evaluateZero (Ψ u) = u.val) ∧
      (∀ u : SmoothPeriodic L, IsComponentSolution (Ψ u)) ∧
      (∀ (u : SmoothPeriodic L) (h : FiniteTimes), ∃ w : SmoothPeriodic L,
        w.val = evaluateZero (shift h 0 (Ψ u)) ∧ shift h 0 (Ψ u) = Ψ w) ∧
      (∀ μ : Measure (SmoothPeriodic L), IsProbabilityMeasure μ →
          IsProbabilityMeasure (μ.map Ψ) ∧
          @Measure.map _ _ _ rawPathFamilyMeasurable (rawOfPeriodicPath L)
              (μ.map (fun u => (⟨Ψ u, hper u⟩ : PeriodicCompatiblePath L))) = rawPathLaw L μ) := by
  intro L hL
  refine ⟨CP7PeriodicLawsRawProbe.rawCompatiblePath hIN L hL, rawCompatiblePath_mem hIN L hL,
    measurable_rawCompatiblePath hIN L hL, rawOfPeriodicPath_rawPeriodicPath hIN L hL,
    CP7PeriodicLawsRawProbe.rawCompatiblePath_evaluateZero hIN L hL,
    CP7PeriodicLawsRawProbe.rawCompatiblePath_isComponentSolution hIN L hL, ?_, ?_⟩
  · intro u h
    refine ⟨CP7PeriodicLawsRawProbe.periodicFlow hIN L hL h u, ?_, ?_⟩
    · exact (CP7PeriodicLawsRawProbe.evaluateZero_shift_rawCompatiblePath hIN L hL h u).symm
    · exact CP7PeriodicLawsRawProbe.shift_rawCompatiblePath hIN L hL h u
  · intro μ hμ
    exact ⟨(Measure.isProbabilityMeasure_map_iff (measurable_rawCompatiblePath hIN L hL).aemeasurable).mpr hμ,
      map_rawOfPeriodicPath_eq hIN L hL μ⟩

end NlsGge.InfiniteVolume.Hierarchy.CP7HierarchyPeriodicR97

/-! ===== IN-HIERARCHY-PERIODIC proof work, round 99 (hard-chain).  NO `sorry`.
Spatial covariance of the witness `Ψ = rawCompatiblePath`: `Ψ (τ_y u) = shift 0 y (Ψ u)`, with `τ_y` the admitted
production translation `NlsGge.Signed.Periodic.periodTranslate`.
Route (periodic smooth uniqueness, conditional only on the approved binder `hIN`): for ANY jointly `C¹` family of
smooth `L`-periodic fields solving `∂_s w = P_j w` pointwise, the normalized Birkhoff coordinates obey
`ż_k = i ω_{j,k}(z) z_k` (r88 `coord_hasDerivAt_along_solution`); `ω` is real (`rawWirtingerAt_im`), so every action
`|z_k|²` is conserved; hence `z(s)` is a rotation of `z(0)` and `ω(z(s)) = ω(z(0))` (`rawWirtingerAt_rot`);
hence `z_k(s) = e^{i s ω_k(z(0))} z_k(0)`, which are the coordinates of the constructed flow `uField`, and the
coordinates determine the field (IN-BIRKHOFF left inverse + `unitL2_injective`).  Translation commutes with each
local generator, so the translated constructed path is a solution from the translated datum. -/

namespace NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsRawProbe

open MeasureTheory NlsGge.Pilot NlsGge.Birkhoff NlsGge.GKDefinitionDesign NlsGge.ThirdConsultation
open NlsGge.Atomic.Common NlsGge.Sobolev38 NlsGge.InfiniteVolume.Hierarchy NlsGge.Signed.Periodic
open scoped ContDiff ComplexConjugate

/-! ### 1. the coordinates determine the field -/

theorem eq_of_zInit_eq (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (M : ℕ) {φ ψ : SmoothPeriodic L}
    (h : zInit L M φ = zInit L M ψ) : φ = ψ := by
  have hs : (((Real.sqrt L)⁻¹ : ℝ) : ℂ) ≠ 0 := by
    have : (Real.sqrt L)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hL).ne'
    exact_mod_cast this
  have hB : physicalBirkhoff (CP7NormalFormProbe.unitL2 L φ) = physicalBirkhoff (CP7NormalFormProbe.unitL2 L ψ) := by
    apply lp.ext
    funext i
    have hi := congrArg (fun z => carrierCoe38 _ z i) h
    simp only [zInit_coord hIN] at hi
    exact mul_left_cancel₀ hs hi
  apply unitL2_injective L hL
  rw [← hIN.1.1 (CP7NormalFormProbe.unitL2 L φ), ← hIN.1.1 (CP7NormalFormProbe.unitL2 L ψ), hB]

/-! ### 2. periodic smooth uniqueness for one generator -/

/-- conservation of every action along an actual smooth solution -/
theorem norm_coord_solution (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (j : ℕ) (w : ℝ → SmoothPeriodic L)
    (hU : ContDiff ℝ 1 (fun p : ℝ × ℝ => (w p.1).val.toFun p.2))
    (hsol : ∀ t x, HasDerivAt (fun s => (w s).val.toFun x) (hiGenerator j (w t).val.toFun x) t) (k : ℤ) (s : ℝ) :
    ‖carrierCoe38 _ (zInit L (j + 1) (w s)) k‖ = ‖carrierCoe38 _ (zInit L (j + 1) (w 0)) k‖ := by
  set c : ℝ → ℂ := fun s => carrierCoe38 _ (zInit L (j + 1) (w s)) k with hc
  have hd : ∀ t, HasDerivAt c (Complex.I * rawWirtingerAt L j (j + 1) k (zInit L (j + 1) (w t)) * c t) t :=
    fun t => coord_hasDerivAt_along_solution hIN L hL j (j + 1) (by omega) (by omega) w hU hsol k t
  have hf : ∀ t, HasDerivAt (fun s => c s * star (c s)) 0 t := by
    intro t
    have h1 := (hd t).mul (hd t).star
    convert h1 using 1
    set om := rawWirtingerAt L j (j + 1) k (zInit L (j + 1) (w t))
    have him : om.im = 0 := rawWirtingerAt_im L j (j + 1) le_rfl k _
    have hω : star om = om := by
      apply Complex.ext
      · simp
      · simp [him]
    simp only [star_mul', hω, Complex.star_def, Complex.conj_I]
    ring
  have hconst := is_const_of_deriv_eq_zero (fun t => (hf t).differentiableAt) (fun t => (hf t).deriv) s 0
  simp only [Complex.star_def, Complex.mul_conj] at hconst
  have h2 : Complex.normSq (c s) = Complex.normSq (c 0) := by exact_mod_cast hconst
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h2
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2

/-- along an actual smooth solution the coordinates are a rotation of the initial coordinates -/
theorem zInit_solution_rot (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (j : ℕ) (w : ℝ → SmoothPeriodic L)
    (hU : ContDiff ℝ 1 (fun p : ℝ × ℝ => (w p.1).val.toFun p.2))
    (hsol : ∀ t x, HasDerivAt (fun s => (w s).val.toFun x) (hiGenerator j (w t).val.toFun x) t) (s : ℝ) :
    ∃ θ : ℤ → ℝ, zInit L (j + 1) (w s) = rotCarrier (j + 1) θ (zInit L (j + 1) (w 0)) := by
  classical
  set c : ℤ → ℝ → ℂ := fun k s => carrierCoe38 _ (zInit L (j + 1) (w s)) k with hc
  refine ⟨fun k => if c k 0 = 0 then 0 else Complex.arg (c k s / c k 0), ?_⟩
  apply carrierCoe38_injective
  funext k
  rw [rotCarrier_apply]
  have hn := norm_coord_solution hIN L hL j w hU hsol k s
  change c k s = Complex.exp (((if c k 0 = 0 then 0 else Complex.arg (c k s / c k 0) : ℝ) : ℂ) * Complex.I) * c k 0
  change ‖c k s‖ = ‖c k 0‖ at hn
  by_cases h0 : c k 0 = 0
  · rw [h0, mul_zero]
    rw [h0, norm_zero] at hn
    exact norm_eq_zero.mp hn
  · rw [if_neg h0]
    have hq : ‖c k s / c k 0‖ = 1 := by
      rw [norm_div, hn, div_self (norm_ne_zero_iff.mpr h0)]
    have he : Complex.exp ((Complex.arg (c k s / c k 0) : ℂ) * Complex.I) = c k s / c k 0 := by
      have := Complex.norm_mul_exp_arg_mul_I (c k s / c k 0)
      rw [hq, Complex.ofReal_one, one_mul] at this
      exact this
    rw [he, div_mul_cancel₀ _ h0]

/-- **periodic smooth uniqueness (coordinates)**: `z_k(s) = e^{i s ω_k(z(0))} z_k(0)` along any actual smooth solution -/
theorem coord_solution (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (j : ℕ) (w : ℝ → SmoothPeriodic L)
    (hU : ContDiff ℝ 1 (fun p : ℝ × ℝ => (w p.1).val.toFun p.2))
    (hsol : ∀ t x, HasDerivAt (fun s => (w s).val.toFun x) (hiGenerator j (w t).val.toFun x) t) (k : ℤ) (s : ℝ) :
    carrierCoe38 _ (zInit L (j + 1) (w s)) k =
      Complex.exp (((s * freqVec L j (j + 1) (w 0) k : ℝ) : ℂ) * Complex.I) *
        carrierCoe38 _ (zInit L (j + 1) (w 0)) k := by
  set c : ℝ → ℂ := fun s => carrierCoe38 _ (zInit L (j + 1) (w s)) k with hc
  set ω0 := rawWirtingerAt L j (j + 1) k (zInit L (j + 1) (w 0)) with hω0
  have hωt : ∀ t, rawWirtingerAt L j (j + 1) k (zInit L (j + 1) (w t)) = ω0 := by
    intro t
    obtain ⟨θ, hθ⟩ := zInit_solution_rot hIN L hL j w hU hsol t
    rw [hθ, rawWirtingerAt_rot L j (j + 1) (by omega) (by omega) k]
  have hd : ∀ t, HasDerivAt c (Complex.I * ω0 * c t) t := by
    intro t
    have h : HasDerivAt c (Complex.I * rawWirtingerAt L j (j + 1) k (zInit L (j + 1) (w t)) * c t) t :=
      coord_hasDerivAt_along_solution hIN L hL j (j + 1) (by omega) (by omega) w hU hsol k t
    rw [hωt t] at h
    exact h
  set W := Complex.I * ω0 with hW
  have he : ∀ t : ℝ, HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * -W)) (Complex.exp ((t : ℂ) * -W) * -W) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * -W) (-W) t := by
      have := ((hasDerivAt_id' t).ofReal_comp).mul_const (-W)
      simpa using this
    exact h1.cexp
  have hg : ∀ t : ℝ, HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * -W) * c s) 0 t := by
    intro t
    convert (he t).mul (hd t) using 1
    rw [hW]
    ring
  have hconst := is_const_of_deriv_eq_zero (fun t => (hg t).differentiableAt) (fun t => (hg t).deriv) s 0
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] at hconst
  have him0 : ω0.im = 0 := rawWirtingerAt_im L j (j + 1) le_rfl k _
  have hreal : ((freqVec L j (j + 1) (w 0) k : ℝ) : ℂ) = ω0 := by
    apply Complex.ext
    · simp [freqVec, hω0]
    · simp [him0]
  have hexp : Complex.exp (((s * freqVec L j (j + 1) (w 0) k : ℝ) : ℂ) * Complex.I) = Complex.exp ((s : ℂ) * W) := by
    congr 1
    rw [hW, Complex.ofReal_mul, hreal]
    ring
  rw [hexp]
  change c s = Complex.exp ((s : ℂ) * W) * c 0
  rw [← hconst, ← mul_assoc, ← Complex.exp_add]
  simp

/-- **periodic smooth uniqueness**: an actual jointly `C¹` smooth periodic solution of the `j`-th equation is the
constructed single-time flow of its initial field -/
theorem eq_uField_of_solution (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (j : ℕ) (w : ℝ → SmoothPeriodic L)
    (hU : ContDiff ℝ 1 (fun p : ℝ × ℝ => (w p.1).val.toFun p.2))
    (hsol : ∀ t x, HasDerivAt (fun s => (w s).val.toFun x) (hiGenerator j (w t).val.toFun x) t) (s : ℝ) :
    w s = uField hIN L hL j (w 0) s := by
  apply eq_of_zInit_eq hIN L hL (j + 1)
  rw [uField, zInit_rotField]
  apply carrierCoe38_injective
  funext k
  rw [coord_solution hIN L hL j w hU hsol k s, zRot, rotCarrier_apply]

/-! ### 3. spatial covariance -/

theorem periodTranslate_apply (L y : ℝ) (u : SmoothPeriodic L) (x : ℝ) :
    (periodTranslate L y u).val.toFun x = u.val.toFun (x + y) := rfl

theorem jets_comp_add_const (f : ℝ → ℂ) (y x : ℝ) :
    NlsGge.InfiniteVolume.Hierarchy.jets (fun z => f (z + y))
        (NlsGge.InfiniteVolume.Hierarchy.cf (fun z => f (z + y))) x =
      NlsGge.InfiniteVolume.Hierarchy.jets f (NlsGge.InfiniteVolume.Hierarchy.cf f) (x + y) := by
  funext v
  rcases v with ⟨k, b⟩
  cases b
  · simp only [NlsGge.InfiniteVolume.Hierarchy.jets, Bool.false_eq_true, ↓reduceIte]
    exact congrFun (iteratedDeriv_comp_add_const k f y) x
  · simp only [NlsGge.InfiniteVolume.Hierarchy.jets, ↓reduceIte]
    exact congrFun (iteratedDeriv_comp_add_const k (NlsGge.InfiniteVolume.Hierarchy.cf f) y) x

/-- translation commutes with each local generator -/
theorem hiGenerator_comp_add_const {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (j : ℕ) (y x : ℝ) :
    hiGenerator j (fun z => f (z + y)) x = hiGenerator j f (x + y) := by
  have hf' : ContDiff ℝ ∞ (fun z => f (z + y)) := hf.comp (contDiff_id.add contDiff_const)
  rw [hiGenerator_eq_eval hf', hiGenerator_eq_eval hf, jets_comp_add_const]

theorem pathField_single (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (n : ℕ) (j : Fin (n + 1))
    (v : SmoothPeriodic L) (s : ℝ) :
    pathField L hL n v (Pi.single j s) = uField hIN L hL j.val v s := by
  apply unitL2_injective L hL
  have h := rawPath_shift hIN L hL n j v 0 s
  rw [zero_add, pathField_zero hIN] at h
  rw [unitL2_pathField, h]

theorem pathField_translate_single (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (n : ℕ) (y : ℝ)
    (j : Fin (n + 1)) (u : SmoothPeriodic L) (s : ℝ) :
    pathField L hL n (periodTranslate L y u) (Pi.single j s) =
      periodTranslate L y (pathField L hL n u (Pi.single j s)) := by
  set w : ℝ → SmoothPeriodic L := fun s => periodTranslate L y (pathField L hL n u (Pi.single j s)) with hw
  have hU : ContDiff ℝ 1 (fun p : ℝ × ℝ => (w p.1).val.toFun p.2) := by
    have hc := pathField_contDiff hIN L hL n u
    have hm : ContDiff ℝ ∞ (fun p : ℝ × ℝ => ((Pi.single j p.1 : Fin (n + 1) → ℝ), p.2 + y)) :=
      ((contDiff_single (F' := fun _ : Fin (n + 1) => ℝ) _ j).comp contDiff_fst).prodMk
        (contDiff_snd.add contDiff_const)
    exact (hc.comp hm).of_le (by exact_mod_cast le_top)
  have hsol : ∀ t x, HasDerivAt (fun s => (w s).val.toFun x) (hiGenerator j.val (w t).val.toFun x) t := by
    intro t x
    have h := pathField_solves hIN L hL n j u (Pi.single j t) (x + y)
    have e1 : ∀ r : ℝ, Function.update (Pi.single j t : Fin (n + 1) → ℝ) j r = Pi.single j r := by
      intro r
      rw [Pi.single, Function.update_idem]
      rfl
    simp only [e1, Pi.single_eq_same] at h
    rw [show (w t).val.toFun = fun z => (pathField L hL n u (Pi.single j t)).val.toFun (z + y) from rfl,
      hiGenerator_comp_add_const (smoothPeriodic_contDiff L _) j.val y x]
    exact h
  have h0 : w 0 = periodTranslate L y u := by
    simp only [hw, Pi.single_zero]
    rw [pathField_zero hIN]
  have := eq_uField_of_solution hIN L hL j.val w hU hsol s
  rw [h0, ← pathField_single hIN L hL n j] at this
  exact this.symm

/-- **spatial covariance of the raw multi-time field** -/
theorem pathField_translate (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (n : ℕ) (y : ℝ)
    (t : Fin (n + 1) → ℝ) : ∀ u : SmoothPeriodic L,
    pathField L hL n (periodTranslate L y u) t = periodTranslate L y (pathField L hL n u t) := by
  have ht : t = ∑ i : Fin (n + 1), Pi.single i (t i) := (Finset.univ_sum_single t).symm
  rw [ht]
  refine Finset.sum_induction _ (fun a => ∀ u : SmoothPeriodic L,
      pathField L hL n (periodTranslate L y u) a = periodTranslate L y (pathField L hL n u a)) ?_ ?_ ?_
  · intro a b ha hb u
    rw [← pathField_add hIN, hb u, ha, pathField_add hIN]
  · intro u
    rw [pathField_zero hIN, pathField_zero hIN]
  · intro i _ u
    exact pathField_translate_single hIN L hL n y i u (t i)

/-- **spatial covariance of the witness**: `Ψ (τ_y u) = Θ_{0,y} Ψ(u)` -/
theorem rawCompatiblePath_translate (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (y : ℝ)
    (u : SmoothPeriodic L) :
    rawCompatiblePath hIN L hL (periodTranslate L y u) = shift 0 y (rawCompatiblePath hIN L hL u) := by
  refine compatiblePath_ext' fun n t x => ?_
  have hz : FiniteTimes.supportBound 0 ≤ n := supportBound_le (h := 0) (d := n) (fun _ _ => rfl)
  rw [shift_apply, rawShift_eq_at_level 0 y _ n n le_rfl hz t x, rawCompatiblePath_apply,
    rawCompatiblePath_apply, timeLift_self, pathField_translate hIN L hL n y t u]
  have e : (t + fun i : Fin (n + 1) => (0 : FiniteTimes).val i.val) = t := by
    funext i
    simp
  rw [e]
  rfl

end NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsRawProbe

namespace NlsGge.InfiniteVolume.Hierarchy.CP7HierarchyPeriodicR97

open MeasureTheory NlsGge.Signed.Periodic NlsGge.InfiniteVolume NlsGge.InfiniteVolume.Hierarchy

theorem continuous_periodTranslate (L y : ℝ) : Continuous (periodTranslate L y) :=
  (NlsGge.InfiniteVolume.SmoothField.continuous_translate.comp
    (continuous_const.prodMk continuous_subtype_val)).subtype_mk _

theorem measurable_periodTranslate (L y : ℝ) : Measurable (periodTranslate L y) :=
  (continuous_periodTranslate L y).measurable

/-- **conditional reduction of the shift-invariance clause** (all `h, y`): flow invariance and translation invariance
of `μ` are hypotheses of THIS LEMMA ONLY (not of the target theorem) -/
theorem shiftInvariant_of_flowInvariant_and_translationInvariant
    (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement) (L : ℝ) (hL : 0 < L)
    (μ : Measure (SmoothPeriodic L)) (h : FiniteTimes) (y : ℝ)
    (hflow : μ.map (CP7PeriodicLawsRawProbe.periodicFlow hIN L hL h) = μ)
    (htrans : μ.map (periodTranslate L y) = μ) :
    (μ.map (CP7PeriodicLawsRawProbe.rawCompatiblePath hIN L hL)).map (shift h y) =
      μ.map (CP7PeriodicLawsRawProbe.rawCompatiblePath hIN L hL) := by
  have hcomp : shift h y = shift 0 y ∘ shift h 0 := by
    funext f
    rw [Function.comp_apply, shift_comp, zero_add, add_zero]
  rw [hcomp, ← Measure.map_map (continuous_shift 0 y).measurable (continuous_shift h 0).measurable,
    shiftInvariant_of_flowInvariant hIN L hL μ h hflow,
    Measure.map_map (continuous_shift 0 y).measurable (measurable_rawCompatiblePath hIN L hL)]
  have e : shift 0 y ∘ CP7PeriodicLawsRawProbe.rawCompatiblePath hIN L hL =
      CP7PeriodicLawsRawProbe.rawCompatiblePath hIN L hL ∘ periodTranslate L y :=
    funext fun u => (CP7PeriodicLawsRawProbe.rawCompatiblePath_translate hIN L hL y u).symm
  rw [e, ← Measure.map_map (measurable_rawCompatiblePath hIN L hL) (measurable_periodTranslate L y), htrans]

end NlsGge.InfiniteVolume.Hierarchy.CP7HierarchyPeriodicR97

end

end P2Inline_r99
-- ===== END hc_r99_proof.lean body =====
-- ===== BEGIN tail tail_T1.lean =====
/-! P2 IN-HP tail T1 (2026-11-23, author P2, unreviewed).
* `p2_translate_invariant`: remaining item (b), from the frozen FP-08 helper `Invariance.canonical_translate_invariant`
  (Fourier-cutoff route; no FP-01, no admissibility).
* `p2_positiveFactorialFour_admissible`: IsAdmissible 4 1 (positiveFactorialFour c) (input to FP-01 for item (a)).
* `periodic_hierarchy_construction_of_flowInvariance`: the APPROVED body (verbatim, hc_r97_statement af159f34), proved
  from hIN and the single NAMED remaining input `P2FlowInvarianceInput hIN` (item (a)); CONDITIONAL, not the root. -/
set_option autoImplicit false
noncomputable section
namespace NlsGge.InfiniteVolume.Hierarchy.CP7HierarchyPeriodicR97

open MeasureTheory NlsGge.Signed.Periodic NlsGge.InfiniteVolume NlsGge.InfiniteVolume.Hierarchy
open NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsR96 NlsGge.Signed.Periodic.CP7FP01Probe
open scoped NNReal

/-- item (b): translation invariance of every FP-01-characterized law (any β). -/
theorem p2_translate_invariant (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (μ : Measure (SmoothPeriodic L))
    (hμ : IsProbabilityMeasure μ) (hlim : IsFourierCanonicalLimit β L hL μ) (y : ℝ) :
    μ.map (NlsGge.Signed.Periodic.periodTranslate L y) = μ := by
  haveI := hμ
  exact (NlsGge.Signed.Periodic.Invariance.canonical_translate_invariant β L hL μ hlim y).2

/-- the positive factorial-four class is admissible with p = 4, b = 1 (B = cplus, κ = cminus, R = 0). -/
theorem p2_positiveFactorialFour_admissible (c : ℕ → ℝ≥0) (cminus cplus : ℝ) (hcm : 0 < cminus)
    (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) :
    NlsGge.Signed.IsAdmissible 4 1 (positiveFactorialFour c) := by
  have hw : ∀ j : ℕ, NlsGge.Signed.factorialWeight 4 1 j = 1 / ((j.factorial : ℝ) ^ 4) := by
    intro j
    unfold NlsGge.Signed.factorialWeight
    rw [one_pow, show ((4 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hfpos : ∀ j : ℕ, (0 : ℝ) < (j.factorial : ℝ) ^ 4 := fun j => by
    have : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
    positivity
  have hcp : 0 < cplus := lt_of_lt_of_le hcm ((hc 0).1.trans (hc 0).2)
  have hbound : ∀ j : ℕ, |positiveFactorialFour c j| ≤ cplus * NlsGge.Signed.factorialWeight 4 1 j := by
    intro j
    rw [hw, positiveFactorialFour, abs_of_nonneg (div_nonneg (NNReal.coe_nonneg (c j)) (hfpos j).le), mul_one_div]
    exact div_le_div_of_nonneg_right (hc j).2 (hfpos j).le
  refine ⟨cplus, cminus, 0, hcp, hcm, le_rfl, hbound, fun r _ => ?_⟩
  have hs1 : Summable (fun j : ℕ => NlsGge.Signed.factorialWeight 4 1 j * r ^ (2 * j)) :=
    NlsGge.Signed.factorialSymbol_summable (by norm_num) 1 r
  have hs2 : Summable (fun j : ℕ => positiveFactorialFour c j * r ^ (2 * j)) :=
    NlsGge.Signed.evenSeries_summable_of_bound (by norm_num) hbound r
  unfold NlsGge.Signed.factorialSymbol NlsGge.Signed.evenSeries
  rw [← hs1.tsum_mul_left]
  refine (hs1.mul_left cminus).tsum_le_tsum (fun j => ?_) hs2
  have hr : 0 ≤ r ^ (2 * j) := by rw [pow_mul]; positivity
  rw [← mul_assoc, hw, positiveFactorialFour, mul_one_div]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hc j).1 (hfpos j).le) hr

/-- the single remaining NAMED input (item (a)): invariance of every FP-01-characterized positive factorial-four law
under every periodic hierarchy flow `periodicFlow h`. NOT proved here. -/
def P2FlowInvarianceInput (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement) : Prop :=
  ∀ (c : ℕ → ℝ≥0) (cminus cplus : ℝ), 0 < cminus → (∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) →
    ∀ (L : ℝ) (hL : 0 < L) (μ : Measure (SmoothPeriodic L)), IsProbabilityMeasure μ →
      IsFourierCanonicalLimit (positiveFactorialFour c) L hL μ →
      ∀ h : FiniteTimes, μ.map (CP7PeriodicLawsRawProbe.periodicFlow hIN L hL h) = μ

/-- CONDITIONAL on `P2FlowInvarianceInput hIN`: the approved body (verbatim). -/
theorem periodic_hierarchy_construction_of_flowInvariance (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement)
    (hflow : P2FlowInvarianceInput hIN) :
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
              (μ.map (fun u => (⟨Ψ u, hper u⟩ : PeriodicCompatiblePath L))) = rawPathLaw L μ) := by
  intro c cminus cplus hcm hc L hL
  refine ⟨CP7PeriodicLawsRawProbe.rawCompatiblePath hIN L hL, rawCompatiblePath_mem hIN L hL,
    measurable_rawCompatiblePath hIN L hL, rawOfPeriodicPath_rawPeriodicPath hIN L hL,
    CP7PeriodicLawsRawProbe.rawCompatiblePath_evaluateZero hIN L hL,
    CP7PeriodicLawsRawProbe.rawCompatiblePath_isComponentSolution hIN L hL, ?_, ?_⟩
  · intro u h
    exact ⟨CP7PeriodicLawsRawProbe.periodicFlow hIN L hL h u,
      (CP7PeriodicLawsRawProbe.evaluateZero_shift_rawCompatiblePath hIN L hL h u).symm,
      CP7PeriodicLawsRawProbe.shift_rawCompatiblePath hIN L hL h u⟩
  · intro μ hμ hlim
    have hfl := hflow c cminus cplus hcm hc L hL μ hμ hlim
    refine ⟨(Measure.isProbabilityMeasure_map_iff (measurable_rawCompatiblePath hIN L hL).aemeasurable).mpr hμ,
      ?_, ?_, map_rawOfPeriodicPath_eq hIN L hL μ⟩
    · intro h y
      exact shiftInvariant_of_flowInvariant_and_translationInvariant hIN L hL μ h y (hfl h)
        (p2_translate_invariant _ L hL μ hμ hlim y)
    · intro h
      refine (marginal_iff_flowInvariant hIN L hL μ h).2 ?_
      have e : (μ.map (CP7PeriodicLawsRawProbe.periodicFlow hIN L hL h)).map (fun u : SmoothPeriodic L => u.val) =
          μ.map (fun u : SmoothPeriodic L => u.val) := by rw [hfl h]
      rw [Measure.map_map measurable_subtype_coe (measurable_periodicFlow hIN L hL h)] at e
      exact e

end NlsGge.InfiniteVolume.Hierarchy.CP7HierarchyPeriodicR97
end


-- ===== BEGIN tail tail_T2.lean =====
/-! P2 IN-HP tail T2 (2026-11-23, author P2, unreviewed): A2 (chart identification) and A3 (intertwining of the
periodic hierarchy flow with the action-dependent twist on finite-gap fields). Conditional only on hIN for A3. -/
set_option autoImplicit false
noncomputable section
namespace NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsRawProbe
open MeasureTheory NlsGge.Pilot NlsGge.Birkhoff NlsGge.GKDefinitionDesign NlsGge.ThirdConsultation
open NlsGge.Atomic.Common NlsGge.Sobolev38 NlsGge.InfiniteVolume.Hierarchy NlsGge.Signed.Periodic

/-- the normal-form chart's `L²` class of a finite-gap field is the unit-period chart field -/
theorem p2_unitL2_finiteGapChart (L : ℝ) (hL : 0 < L) (Λ : Finset ℤ) (z : Λ → ℂ) :
    CP7NormalFormProbe.unitL2 L (FiniteGap.finiteGapChart L hL Λ z) = FiniteGap.unitChartL2 L Λ z :=
  FiniteGap.toLp_unitize_finiteGapChart L hL Λ z _ (fun _ => rfl)

/-- **A2**: the transported Birkhoff coordinates `Φ_L` of a finite-gap field are its active coordinates,
extended by zero. -/
theorem p2_physicalPhi_finiteGapChart (L : ℝ) (hL : 0 < L) (Λ : Finset ℤ) (z : Λ → ℂ) (n : ℤ) :
    CP7NormalFormProbe.physicalPhi L (FiniteGap.finiteGapChart L hL Λ z) n = FiniteGap.extZeroFun Λ z n := by
  unfold CP7NormalFormProbe.physicalPhi
  rw [p2_unitL2_finiteGapChart]
  exact FiniteGap.chart_coordinates L hL Λ z n

/-- the hierarchy phases of the finite time vector `h` at the field `u` (frequencies at `Φ_L(u)`, all levels `≤` the
support bound of `h`): `θ_k = Σ_i h_i ω_{i,k}` -/
def p2FlowPhase (L : ℝ) (h : FiniteTimes) (u : SmoothPeriodic L) (k : ℤ) : ℝ :=
  ∑ i : Fin (FiniteTimes.supportBound h + 1), h.val i.val *
    rawFrequency L i.val k (toGenerator (FiniteTimes.supportBound h) i (rawInitial L (FiniteTimes.supportBound h) u))

/-- the action-dependent twist of active coordinates: `z_k ↦ e^{i θ_k} z_k`, phases at the chart field of `z` -/
def p2Twist (L : ℝ) (hL : 0 < L) (h : FiniteTimes) (Λ : Finset ℤ) (z : Λ → ℂ) : Λ → ℂ :=
  fun i => Complex.exp ((p2FlowPhase L h (FiniteGap.finiteGapChart L hL Λ z) i : ℂ) * Complex.I) * z i

/-- **A3**: on finite-gap fields the periodic hierarchy flow is the action-dependent twist of active coordinates. -/
theorem p2_periodicFlow_finiteGapChart (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (h : FiniteTimes)
    (Λ : Finset ℤ) (z : Λ → ℂ) :
    periodicFlow hIN L hL h (FiniteGap.finiteGapChart L hL Λ z) =
      FiniteGap.finiteGapChart L hL Λ (p2Twist L hL h Λ z) := by
  have hcoe : ∀ k : ℤ, carrierCoe38 _ (rawInitial L (FiniteTimes.supportBound h) (FiniteGap.finiteGapChart L hL Λ z)) k =
      FiniteGap.extZeroFun Λ z k := fun k => by
    rw [← p2_physicalPhi_finiteGapChart L hL Λ z k, CP7NormalFormProbe.physicalPhi, ← Complex.ofReal_inv]
    exact zInit_coord hIN L (FiniteTimes.supportBound h + 1) (FiniteGap.finiteGapChart L hL Λ z) k
  apply unitL2_injective L hL
  rw [periodicFlow, unitL2_pathField, p2_unitL2_finiteGapChart, rawPathL2, FiniteGap.unitChartL2]
  congr 1
  apply lp.ext
  funext k
  rw [sequenceSobolevEmbed_coe, carrierCoe38_rsmul, lp.coeFn_smul]
  simp only [Pi.smul_apply, smul_eq_mul]
  change ((Real.sqrt L : ℝ) : ℂ) * rawRotationSeq L _ (rawInitial L _ (FiniteGap.finiteGapChart L hL Λ z))
      (fun i => h.val i.val) k = (Real.sqrt L : ℂ) * FiniteGap.extZeroFun Λ (p2Twist L hL h Λ z) k
  congr 1
  simp only [rawRotationSeq]
  rw [hcoe]
  unfold FiniteGap.extZeroFun p2Twist p2FlowPhase
  split_ifs with hk
  · rfl
  · simp

end NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsRawProbe
end


-- ===== BEGIN tail tail_T3.lean =====
/-! P2 IN-HP tail T3 (2026-11-23, author P2, unreviewed): A4 (measurability + rotation invariance of the hierarchy
phases on finite-gap fields), A5 (finite-gap density invariance via IN-HIERARCHY-NORMAL-FORM), A6 (finite-gap
coordinate measure and finite-gap law invariant under every periodic hierarchy flow). Conditional only on hIN. -/
set_option autoImplicit false
noncomputable section
namespace NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsRawProbe
open MeasureTheory NlsGge.Pilot NlsGge.Birkhoff NlsGge.GKDefinitionDesign NlsGge.ThirdConsultation
open NlsGge.Atomic.Common NlsGge.Sobolev38 NlsGge.InfiniteVolume.Hierarchy NlsGge.Signed.Periodic

/-- the RawProbe and the approved R96 initial coordinates agree (hIN) -/
theorem p2_rawInitial_eq (hIN : INBirkhoffStatement) (L : ℝ) (n : ℕ) (u : SmoothPeriodic L) :
    rawInitial L n u = CP7PeriodicLawsR96.rawInitial L n u := by
  apply carrierCoe38_injective
  funext k
  rw [CP7PeriodicLawsR96.rawInitial_coe, CP7NormalFormProbe.physicalPhi, ← Complex.ofReal_inv]
  exact zInit_coord hIN L (n + 1) u k

/-- coordinates of the initial carrier of a finite-gap field -/
theorem p2_rawInitial_finiteGapChart_coe (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (n : ℕ)
    (Λ : Finset ℤ) (z : Λ → ℂ) (k : ℤ) :
    carrierCoe38 _ (rawInitial L n (FiniteGap.finiteGapChart L hL Λ z)) k = FiniteGap.extZeroFun Λ z k := by
  rw [← p2_physicalPhi_finiteGapChart L hL Λ z k, CP7NormalFormProbe.physicalPhi, ← Complex.ofReal_inv]
  exact zInit_coord hIN L (n + 1) (FiniteGap.finiteGapChart L hL Λ z) k

/-- active angles extended by zero -/
def p2ExtAngle (Λ : Finset ℤ) (θ : Λ → ℝ) : ℤ → ℝ := fun n => if h : n ∈ Λ then θ ⟨n, h⟩ else 0

/-- rotating active coordinates rotates the initial carrier -/
theorem p2_rawInitial_finiteGapChart_rot (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (n : ℕ)
    (Λ : Finset ℤ) (z : Λ → ℂ) (θ : Λ → ℝ) :
    rawInitial L n (FiniteGap.finiteGapChart L hL Λ (fun i => Complex.exp ((θ i : ℂ) * Complex.I) * z i)) =
      rotCarrier (n + 1) (p2ExtAngle Λ θ) (rawInitial L n (FiniteGap.finiteGapChart L hL Λ z)) := by
  apply carrierCoe38_injective
  funext k
  rw [rotCarrier_apply, p2_rawInitial_finiteGapChart_coe hIN, p2_rawInitial_finiteGapChart_coe hIN]
  unfold FiniteGap.extZeroFun p2ExtAngle
  split_ifs with hk
  · rfl
  · simp

/-- a stored frequency at level `j` read through the level-`n` carrier -/
theorem p2_rawFrequency_toGenerator (L : ℝ) (n : ℕ) (j : Fin (n + 1)) (k : ℤ)
    (w : SobolevCarrier38 ((n + 1 : ℕ) : ℝ)) :
    rawFrequency L j.val k (toGenerator n j w) = (rawWirtingerAt L j.val (n + 1) k w).re := by
  rw [rawWirtingerAt_eq L j.val (n + 1) (by have := j.isLt; omega) k w]
  rfl

/-- **A4 (rotation invariance)**: the hierarchy phases of a finite-gap field depend only on its actions -/
theorem p2FlowPhase_rot (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (h : FiniteTimes)
    (Λ : Finset ℤ) (z : Λ → ℂ) (θ : Λ → ℝ) (k : ℤ) :
    p2FlowPhase L h (FiniteGap.finiteGapChart L hL Λ (fun i => Complex.exp ((θ i : ℂ) * Complex.I) * z i)) k =
      p2FlowPhase L h (FiniteGap.finiteGapChart L hL Λ z) k := by
  unfold p2FlowPhase
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [p2_rawInitial_finiteGapChart_rot hIN, p2_rawFrequency_toGenerator, p2_rawFrequency_toGenerator,
    rawWirtingerAt_rot L j.val _ (by omega) (by have := j.isLt; omega)]

/-- the angle field of the hierarchy flow on active coordinates -/
def p2Kappa (L : ℝ) (hL : 0 < L) (h : FiniteTimes) (Λ : Finset ℤ) : (Λ → ℂ) → Λ → ℝ :=
  fun z i => p2FlowPhase L h (FiniteGap.finiteGapChart L hL Λ z) i

theorem p2Twist_eq (L : ℝ) (hL : 0 < L) (h : FiniteTimes) (Λ : Finset ℤ) :
    p2Twist L hL h Λ = NlsGge.NLS38.twist (p2Kappa L hL h Λ) := rfl

theorem p2Kappa_rot (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (h : FiniteTimes) (Λ : Finset ℤ) :
    ∀ (z : Λ → ℂ) (θ : Λ → ℝ),
      p2Kappa L hL h Λ (fun i => Complex.exp ((θ i : ℂ) * Complex.I) * z i) = p2Kappa L hL h Λ z :=
  fun z θ => funext fun i => p2FlowPhase_rot hIN L hL h Λ z θ i

/-- **A4 (measurability)** of each phase along the finite-gap chart -/
theorem p2_measurable_flowPhase (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (h : FiniteTimes)
    (Λ : Finset ℤ) (k : ℤ) :
    Measurable (fun z : Λ → ℂ => p2FlowPhase L h (FiniteGap.finiteGapChart L hL Λ z) k) := by
  have e : (fun z : Λ → ℂ => p2FlowPhase L h (FiniteGap.finiteGapChart L hL Λ z) k) = fun z =>
      ∑ i : Fin (FiniteTimes.supportBound h + 1), h.val i.val * rawFrequency L i.val k
        (toGenerator (FiniteTimes.supportBound h) i
          (CP7PeriodicLawsR96.rawInitial L (FiniteTimes.supportBound h) (FiniteGap.finiteGapChart L hL Λ z))) := by
    funext z
    unfold p2FlowPhase
    rw [p2_rawInitial_eq hIN]
  rw [e]
  refine Finset.measurable_sum _ fun i _ => measurable_const.mul ?_
  letI : MeasurableSpace (SobolevCarrier38 ((FiniteTimes.supportBound h + 1 : ℕ) : ℝ)) := borel _
  haveI : BorelSpace (SobolevCarrier38 ((FiniteTimes.supportBound h + 1 : ℕ) : ℝ)) := ⟨rfl⟩
  letI : MeasurableSpace (SobolevCarrier38 ((i.val + 1 : ℕ) : ℝ)) := borel _
  haveI : BorelSpace (SobolevCarrier38 ((i.val + 1 : ℕ) : ℝ)) := ⟨rfl⟩
  exact (measurable_rawFrequency L i.val k).comp ((carrierIncl38 _).continuous.measurable.comp
    ((CP7HierarchyPeriodicR97.measurable_rawInitial hIN L _).comp (FiniteGap.measurable_finiteGapChart L hL Λ)))

theorem p2_measurable_kappa (hIN : INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (h : FiniteTimes)
    (Λ : Finset ℤ) : Measurable (p2Kappa L hL h Λ) :=
  measurable_pi_iff.mpr fun i => p2_measurable_flowPhase hIN L hL h Λ i

/-- **A5 (charges)**: every charge of a finite-gap field is unchanged by rotating its active coordinates
(IN-HIERARCHY-NORMAL-FORM: charges depend only on the actions) -/
theorem p2_periodCharge_rot (L : ℝ) (hL : 0 < L) (Λ : Finset ℤ) (z : Λ → ℂ) (θ : Λ → ℝ) (j : ℕ) :
    NlsGge.Hierarchy.Positive.periodCharge j L
        (FiniteGap.finiteGapChart L hL Λ (fun i => Complex.exp ((θ i : ℂ) * Complex.I) * z i)).val.toFun =
      NlsGge.Hierarchy.Positive.periodCharge j L (FiniteGap.finiteGapChart L hL Λ z).val.toFun := by
  obtain ⟨m₀, F, hF⟩ := NlsGge.InfiniteVolume.Hierarchy.periodic_charges_depend_on_actions L hL j
  obtain ⟨hex, hval, -, -, hnorm, -⟩ := hF m₀ le_rfl
  obtain ⟨w₁, hw₁⟩ := hex (FiniteGap.finiteGapChart L hL Λ (fun i => Complex.exp ((θ i : ℂ) * Complex.I) * z i))
  obtain ⟨w₂, hw₂⟩ := hex (FiniteGap.finiteGapChart L hL Λ z)
  rw [← hval _ w₁ hw₁, ← hval _ w₂ hw₂]
  apply hnorm
  intro n
  have h1 := congrFun hw₁ n
  have h2 := congrFun hw₂ n
  rw [h1, h2, p2_physicalPhi_finiteGapChart, p2_physicalPhi_finiteGapChart]
  unfold FiniteGap.extZeroFun
  split_ifs with hn
  · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  · rfl

/-- **A5 (density)**: the finite-gap density is invariant under the hierarchy twist -/
theorem p2_finiteGapDensity_twist (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (Λ : Finset ℤ)
    (hE : FiniteGap.FiniteGapEnergySummable β L hL Λ) (h : FiniteTimes) (z : Λ → ℂ) :
    FiniteGap.finiteGapDensity β L hL Λ hE (p2Twist L hL h Λ z) = FiniteGap.finiteGapDensity β L hL Λ hE z := by
  have hc : ∀ j : ℕ, NlsGge.Hierarchy.Positive.periodCharge j L
      (FiniteGap.finiteGapChart L hL Λ (p2Twist L hL h Λ z)).val.toFun =
        NlsGge.Hierarchy.Positive.periodCharge j L (FiniteGap.finiteGapChart L hL Λ z).val.toFun :=
    fun j => p2_periodCharge_rot L hL Λ z (fun i => p2FlowPhase L h (FiniteGap.finiteGapChart L hL Λ z) i) j
  unfold FiniteGap.finiteGapDensity FiniteGap.finiteGapEnergy NlsGge.Signed.chargeEnergy
  simp only [hc]

/-- **A6 (coordinates)**: the finite-gap coordinate probability is invariant under the hierarchy twist -/
theorem p2_finiteGapCoordinateMeasure_twist (hIN : INBirkhoffStatement) (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L)
    (Λ : Finset ℤ) (hE : FiniteGap.FiniteGapEnergySummable β L hL Λ)
    (hp : 0 < FiniteGap.finiteGapPartition β L hL Λ hE) (hf : FiniteGap.finiteGapPartition β L hL Λ hE < ⊤)
    (h : FiniteTimes) :
    (FiniteGap.finiteGapCoordinateMeasure β L hL Λ hE hp hf).map (p2Twist L hL h Λ) =
      FiniteGap.finiteGapCoordinateMeasure β L hL Λ hE hp hf := by
  have hκ := p2_measurable_kappa hIN L hL h Λ
  unfold FiniteGap.finiteGapCoordinateMeasure
  rw [p2Twist_eq, Measure.map_smul _ (NlsGge.NLS38.measurable_twist _ hκ).aemeasurable]
  congr 1
  exact NlsGge.NLS38.map_withDensity_twist _ hκ (p2Kappa_rot hIN L hL h Λ) _
    (FiniteGap.measurable_finiteGapDensity_ofReal β L hL Λ hE)
    (fun z => congrArg ENNReal.ofReal (p2_finiteGapDensity_twist β L hL Λ hE h z))

/-- **A6 (law)**: every finite-gap canonical law is invariant under every periodic hierarchy flow -/
theorem p2_finiteGapLaw_periodicFlow (hIN : INBirkhoffStatement) (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L)
    (Λ : Finset ℤ) (hE : FiniteGap.FiniteGapEnergySummable β L hL Λ)
    (hp : 0 < FiniteGap.finiteGapPartition β L hL Λ hE) (hf : FiniteGap.finiteGapPartition β L hL Λ hE < ⊤)
    (h : FiniteTimes) :
    (FiniteGap.finiteGapLaw β L hL Λ hE hp hf).map (periodicFlow hIN L hL h) =
      FiniteGap.finiteGapLaw β L hL Λ hE hp hf := by
  have hT : Measurable (p2Twist L hL h Λ) := by
    rw [p2Twist_eq]; exact NlsGge.NLS38.measurable_twist _ (p2_measurable_kappa hIN L hL h Λ)
  unfold FiniteGap.finiteGapLaw
  rw [Measure.map_map (CP7HierarchyPeriodicR97.measurable_periodicFlow hIN L hL h)
    (FiniteGap.measurable_finiteGapChart L hL Λ)]
  have he : periodicFlow hIN L hL h ∘ FiniteGap.finiteGapChart L hL Λ =
      FiniteGap.finiteGapChart L hL Λ ∘ p2Twist L hL h Λ :=
    funext fun z => p2_periodicFlow_finiteGapChart hIN L hL h Λ z
  rw [he, ← Measure.map_map (FiniteGap.measurable_finiteGapChart L hL Λ) hT,
    p2_finiteGapCoordinateMeasure_twist hIN]

end NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsRawProbe
end


-- ===== BEGIN tail P5A7_tail.lean =====
/-! P5 (CP7, 2026-11-23) IN-HIERARCHY-PERIODIC lemma A7: a CONTINUOUS `H^m` extension of the hierarchy flow.
Tail part 1 (no `sorry`, no new axiom).  Uses ONLY: frozen-candidate modules, the approved DEF-HI-PERIODIC-LAWS raw-stage
block `CP7PeriodicLawsR96` (byte copy in the approved statement hc_r97 af159f34, lines 35-258, identical to hc_r99
0efbf72f lines 3535-3758) and the named input `CP7PeriodicLawsRawProbe.INBirkhoffStatement` (hc_r97 lines 268-306).
Sections:
1. a phase rotation `z ↦ (e^{iθ_k(z)} z_k)_k` of `h^r` is continuous as soon as each phase `θ_k` is continuous at the
   points with `z_k ≠ 0` (dominated convergence over `ℤ`, `tendsto_tsum_of_dominated_convergence`);
2. the reflected-index isometry of `h^r` and the continuous bridges `H^m_L ⇄ H^m` (Birkhoff domain on the unit circle),
   with their identities on smooth fields;
3. continuity of the approved stored frequencies at nonzero coordinates and of the approved rotation `rawRotation`;
4. `rawFlow_sobolev_extension`: for every level `n` and time `t` the raw flow `u ↦ (field with L² class rawPathL2 L n u t)`
   has a continuous extension to `H^{n+1}_L` (Birkhoff_{n+1}⁻¹ ∘ rotation ∘ Birkhoff_{n+1}, conditional on `hIN` only). -/

set_option autoImplicit false
noncomputable section

namespace NlsGge.InfiniteVolume.Hierarchy.P5A7

open Filter Topology NlsGge.Pilot NlsGge.Sobolev38 NlsGge.Birkhoff NlsGge.GKDefinitionDesign
open NlsGge.Signed.Periodic NlsGge.ThirdConsultation NlsGge.Atomic.Common

/-! ### 1. phase rotations of `h^r` -/

/-- the unimodular phase factor `e^{i a}` -/
def phaseFactor (a : ℝ) : ℂ := Complex.exp ((a : ℂ) * Complex.I)

theorem norm_phaseFactor (a : ℝ) : ‖phaseFactor a‖ = 1 := Complex.norm_exp_ofReal_mul_I a

theorem continuous_phaseFactor : Continuous phaseFactor :=
  Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)

theorem carrierCoe38_sub' (r : ℝ) (x y : SobolevCarrier38 r) :
    carrierCoe38 r (x - y) = carrierCoe38 r x - carrierCoe38 r y := rfl

/-- elementary estimate `|a' x' - a x|² ≤ 2|x' - x|² + 2|a' - a|²|x|²` for `|a'| = 1` -/
theorem phase_sq_le (a a' x x' : ℂ) (ha' : ‖a'‖ = 1) :
    ‖a' * x' - a * x‖ ^ 2 ≤ 2 * ‖x' - x‖ ^ 2 + 2 * (‖a' - a‖ ^ 2 * ‖x‖ ^ 2) := by
  have e : a' * x' - a * x = a' * (x' - x) + (a' - a) * x := by ring
  have h1 : ‖a' * x' - a * x‖ ≤ ‖x' - x‖ + ‖a' - a‖ * ‖x‖ := by
    rw [e]
    calc ‖a' * (x' - x) + (a' - a) * x‖ ≤ ‖a' * (x' - x)‖ + ‖(a' - a) * x‖ := norm_add_le _ _
      _ = ‖x' - x‖ + ‖a' - a‖ * ‖x‖ := by rw [norm_mul, norm_mul, ha', one_mul]
  have h2 : ‖a' * x' - a * x‖ ^ 2 ≤ (‖x' - x‖ + ‖a' - a‖ * ‖x‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖x' - x‖ - ‖a' - a‖ * ‖x‖)]

/-- **phase rotations are continuous on `h^r`**: if `R z = (e^{iθ_k(z)} z_k)_k` and every phase `θ_k` is continuous at
each point `z` with `z_k ≠ 0` (no condition where `z_k = 0`), then `R` is continuous.  Proof: the `h^r` norm is
`Σ_k w_k |·|²`; the moving part `Σ_k w_k |e^{iθ_k(y)} - e^{iθ_k(z)}|² |z_k|²` is dominated by `4 Σ_k w_k |z_k|² < ∞`
and tends to zero termwise (Tannery / dominated convergence over `ℤ`). -/
theorem continuous_of_phaseRotation (r : ℝ) (θ : ℤ → SobolevCarrier38 r → ℝ)
    (hθ : ∀ (k : ℤ) (z : SobolevCarrier38 r), carrierCoe38 r z k ≠ 0 → ContinuousAt (θ k) z)
    (R : SobolevCarrier38 r → SobolevCarrier38 r)
    (hR : ∀ (z : SobolevCarrier38 r) (k : ℤ), carrierCoe38 r (R z) k = phaseFactor (θ k z) * carrierCoe38 r z k) :
    Continuous R := by
  rw [continuous_iff_continuousAt]
  intro z
  obtain ⟨g, hg⟩ : ∃ g : SobolevCarrier38 r → ℤ → ℝ, g = fun y k => sobolevModeWeight r k *
      (‖phaseFactor (θ k y) - phaseFactor (θ k z)‖ ^ 2 * ‖carrierCoe38 r z k‖ ^ 2) := ⟨_, rfl⟩
  have hz := carrier_hasSum_norm_sq38 r z
  have hbound_sum : Summable (fun k => 4 * (sobolevModeWeight r k * ‖carrierCoe38 r z k‖ ^ 2)) :=
    hz.summable.mul_left 4
  have hg_nonneg : ∀ y k, 0 ≤ g y k := fun y k => by
    simp only [hg]
    exact mul_nonneg (sobolevModeWeight_pos r k).le (by positivity)
  have hg_le : ∀ y k, g y k ≤ 4 * (sobolevModeWeight r k * ‖carrierCoe38 r z k‖ ^ 2) := by
    intro y k
    have hd : ‖phaseFactor (θ k y) - phaseFactor (θ k z)‖ ≤ 2 := by
      calc ‖phaseFactor (θ k y) - phaseFactor (θ k z)‖ ≤ ‖phaseFactor (θ k y)‖ + ‖phaseFactor (θ k z)‖ :=
            norm_sub_le _ _
        _ = 2 := by rw [norm_phaseFactor, norm_phaseFactor]; norm_num
    have hd2 : ‖phaseFactor (θ k y) - phaseFactor (θ k z)‖ ^ 2 ≤ 4 := by
      nlinarith [norm_nonneg (phaseFactor (θ k y) - phaseFactor (θ k z))]
    have hw : 0 ≤ sobolevModeWeight r k := (sobolevModeWeight_pos r k).le
    have h3 := mul_le_mul_of_nonneg_right hd2 (sq_nonneg ‖carrierCoe38 r z k‖)
    simp only [hg]
    nlinarith [mul_le_mul_of_nonneg_left h3 hw]
  have hg_tend : ∀ k, Tendsto (fun y => g y k) (𝓝 z) (𝓝 0) := by
    intro k
    by_cases hk : carrierCoe38 r z k = 0
    · have e : (fun y => g y k) = fun _ => 0 := by
        funext y
        simp [hg, hk]
      rw [e]
      exact tendsto_const_nhds
    · have hc : ContinuousAt (fun y => phaseFactor (θ k y)) z :=
        continuous_phaseFactor.continuousAt.comp (hθ k z hk)
      have h1 : Tendsto (fun y => phaseFactor (θ k y) - phaseFactor (θ k z)) (𝓝 z) (𝓝 0) := by
        have := hc.tendsto.sub_const (phaseFactor (θ k z))
        simpa only [sub_self] using this
      have h2 := (tendsto_const_nhds (x := sobolevModeWeight r k)).mul
        (((h1.norm).pow 2).mul (tendsto_const_nhds (x := ‖carrierCoe38 r z k‖ ^ 2)))
      rw [hg]
      simpa only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
        mul_zero] using h2
  have hG : Tendsto (fun y => ∑' k, g y k) (𝓝 z) (𝓝 0) := by
    have := tendsto_tsum_of_dominated_convergence (f := g) (g := fun _ => (0 : ℝ)) hbound_sum hg_tend
      (Eventually.of_forall fun y k => by rw [Real.norm_of_nonneg (hg_nonneg y k)]; exact hg_le y k)
    simpa only [tsum_zero] using this
  have hest : ∀ y, ‖R y - R z‖ ^ 2 ≤ 2 * ‖y - z‖ ^ 2 + 2 * ∑' k, g y k := by
    intro y
    have h1 := carrier_hasSum_norm_sq38 r (R y - R z)
    have h2 := carrier_hasSum_norm_sq38 r (y - z)
    have h3 : Summable (g y) := Summable.of_nonneg_of_le (hg_nonneg y) (hg_le y) hbound_sum
    refine hasSum_le (fun k => ?_) h1 ((h2.mul_left 2).add (h3.hasSum.mul_left 2))
    show sobolevModeWeight r k * ‖carrierCoe38 r (R y - R z) k‖ ^ 2 ≤
      2 * (sobolevModeWeight r k * ‖carrierCoe38 r (y - z) k‖ ^ 2) + 2 * g y k
    rw [carrierCoe38_sub', carrierCoe38_sub', Pi.sub_apply, Pi.sub_apply, hR, hR]
    have h4 := phase_sq_le (phaseFactor (θ k z)) (phaseFactor (θ k y)) (carrierCoe38 r z k) (carrierCoe38 r y k)
      (norm_phaseFactor _)
    have hw : 0 ≤ sobolevModeWeight r k := (sobolevModeWeight_pos r k).le
    simp only [hg]
    nlinarith [mul_le_mul_of_nonneg_left h4 hw]
  have hsq : Tendsto (fun y => 2 * ‖y - z‖ ^ 2 + 2 * ∑' k, g y k) (𝓝 z) (𝓝 0) := by
    have h1 : Tendsto (fun y => ‖y - z‖) (𝓝 z) (𝓝 0) := tendsto_norm_sub_self z
    have := ((h1.pow 2).const_mul 2).add (hG.const_mul 2)
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] using this
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hs : Tendsto (fun y => Real.sqrt (2 * ‖y - z‖ ^ 2 + 2 * ∑' k, g y k)) (𝓝 z) (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hsq
    rw [Real.sqrt_zero] at this
    exact this
  refine squeeze_zero (fun y => norm_nonneg _) (fun y => ?_) hs
  rw [← Real.sqrt_sq (norm_nonneg (R y - R z))]
  exact Real.sqrt_le_sqrt (hest y)

/-! ### 2. the reflected-index isometry and the Sobolev bridges -/

theorem reflect_mem (r : ℝ) (x : ℤ → ℂ) (hx : x ∈ seqSobolev38 r) :
    (fun n => -x (-n)) ∈ seqSobolev38 r := by
  rw [mem_seqSobolev38_iff] at hx ⊢
  unfold SobolevSquareSummable at hx ⊢
  rw [← (Equiv.neg ℤ).summable_iff] at hx
  refine hx.congr fun n => ?_
  simp only [Function.comp_apply, Equiv.neg_apply, norm_neg]
  have hb : japaneseBracket (-n) = japaneseBracket n := by simp [japaneseBracket]
  rw [hb]

/-- the reflected-index map `x ↦ (-x_{-n})_n` on `h^r` -/
def reflC (r : ℝ) (x : SobolevCarrier38 r) : SobolevCarrier38 r :=
  carrierMk38 r (fun n => -carrierCoe38 r x (-n)) (reflect_mem r _ (carrierCoe38_mem r x))

theorem reflC_coe (r : ℝ) (x : SobolevCarrier38 r) (n : ℤ) :
    carrierCoe38 r (reflC r x) n = -carrierCoe38 r x (-n) := rfl

theorem reflC_reflC (r : ℝ) (x : SobolevCarrier38 r) : reflC r (reflC r x) = x := by
  apply carrierCoe38_injective
  funext n
  rw [reflC_coe, reflC_coe, neg_neg, neg_neg]

theorem norm_reflC (r : ℝ) (x : SobolevCarrier38 r) : ‖reflC r x‖ = ‖x‖ := by
  have h1 := carrier_hasSum_norm_sq38 r (reflC r x)
  have h2 : HasSum (fun n => sobolevModeWeight r n * ‖carrierCoe38 r (reflC r x) n‖ ^ 2) (‖x‖ ^ 2) := by
    have h := carrier_hasSum_norm_sq38 r x
    rw [← (Equiv.neg ℤ).hasSum_iff] at h
    have e : (fun n => sobolevModeWeight r n * ‖carrierCoe38 r (reflC r x) n‖ ^ 2) =
        (fun n => sobolevModeWeight r n * ‖carrierCoe38 r x n‖ ^ 2) ∘ (Equiv.neg ℤ) := by
      funext n
      simp only [Function.comp_apply, Equiv.neg_apply, reflC_coe, norm_neg, sobolevModeWeight_neg]
    rw [e]
    exact h
  have h3 := congrArg Real.sqrt (h1.unique h2)
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h3

theorem reflC_sub (r : ℝ) (x y : SobolevCarrier38 r) : reflC r x - reflC r y = reflC r (x - y) := by
  apply carrierCoe38_injective
  funext n
  rw [carrierCoe38_sub', Pi.sub_apply, reflC_coe, reflC_coe, reflC_coe, carrierCoe38_sub', Pi.sub_apply]
  ring

theorem continuous_reflC (r : ℝ) : Continuous (reflC r) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y => ?_).continuous
  have h : dist (reflC r x) (reflC r y) = dist x y := by
    rw [dist_eq_norm, dist_eq_norm, reflC_sub, norm_reflC]
  simpa only [NNReal.coe_one, one_mul] using h.le

/-- `H^m_L` (physical orthonormal coefficients at period `L`) into the Birkhoff domain `H^m` on the unit circle
(the class of `L u(L ·)`, reflected Fourier convention) -/
def toBirkhoffDomain (L : ℝ) (hL : 0 < L) (m : ℕ) (x : PeriodicSobolev L m) : PhysicalSobolev38 (m : ℝ) :=
  (physicalSobolevFourierEquiv38 (m : ℝ)).symm
    (reflC (m : ℝ) (NlsFlow.toUnitSobolev m (NlsFlow.toPhysicalUnitSobolev L hL m x)))

/-- back from the unit-circle Birkhoff domain to `H^m_L` -/
def fromBirkhoffDomain (L : ℝ) (hL : 0 < L) (m : ℕ) (w : PhysicalSobolev38 (m : ℝ)) : PeriodicSobolev L m :=
  NlsFlow.fromPhysicalUnitSobolev L hL m
    (NlsFlow.fromUnitSobolev m (reflC (m : ℝ) (physicalSobolevFourierEquiv38 (m : ℝ) w)))

theorem continuous_toBirkhoffDomain (L : ℝ) (hL : 0 < L) (m : ℕ) : Continuous (toBirkhoffDomain L hL m) :=
  (physicalSobolevFourierEquiv38 (m : ℝ)).symm.continuous.comp
    ((continuous_reflC _).comp ((NlsFlow.toUnitSobolev m).continuous.comp
      (NlsFlow.toPhysicalUnitSobolev L hL m).continuous))

theorem continuous_fromBirkhoffDomain (L : ℝ) (hL : 0 < L) (m : ℕ) : Continuous (fromBirkhoffDomain L hL m) :=
  (NlsFlow.fromPhysicalUnitSobolev L hL m).continuous.comp
    ((NlsFlow.continuous_fromUnitSobolev m).comp
      ((continuous_reflC _).comp (physicalSobolevFourierEquiv38 (m : ℝ)).continuous))

theorem fromUnit_toUnit (m : ℕ) (y : PeriodicSobolev 1 m) :
    NlsFlow.fromUnitSobolev m (NlsFlow.toUnitSobolev m y) = y := by
  apply Subtype.ext
  funext n
  rfl

theorem fromPhysical_toPhysical (L : ℝ) (hL : 0 < L) (m : ℕ) (x : PeriodicSobolev L m) :
    NlsFlow.fromPhysicalUnitSobolev L hL m (NlsFlow.toPhysicalUnitSobolev L hL m x) = x := by
  apply Subtype.ext
  funext n
  change (((Real.sqrt L)⁻¹ : ℝ) : ℂ) * (((Real.sqrt L : ℝ) : ℂ) * (show WeightedHilbert (physicalSobolevWeight L m)
    from x) n) = (show WeightedHilbert (physicalSobolevWeight L m) from x) n
  have hs : ((Real.sqrt L : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hL).ne'
  rw [Complex.ofReal_inv, inv_mul_cancel_left₀ hs]

theorem fromBirkhoffDomain_toBirkhoffDomain (L : ℝ) (hL : 0 < L) (m : ℕ) (x : PeriodicSobolev L m) :
    fromBirkhoffDomain L hL m (toBirkhoffDomain L hL m x) = x := by
  unfold fromBirkhoffDomain toBirkhoffDomain
  rw [LinearIsometryEquiv.apply_symm_apply, reflC_reflC, fromUnit_toUnit, fromPhysical_toPhysical]

/-- on smooth fields the bridge is the approved `H^m` recovery of the unit-circle class `unitL2 L u` -/
theorem toBirkhoffDomain_embedding (L : ℝ) (hL : 0 < L) (m : ℕ) (u : SmoothPeriodic L) :
    toBirkhoffDomain L hL m (physicalSobolevEmbedding L hL m u) =
      physicalSobolevRecover m (CP7NormalFormProbe.unitL2 L u) := by
  have hc : fourierSeq38 (CP7NormalFormProbe.unitL2 L u) = carrierCoe38 (m : ℝ)
      (reflC (m : ℝ) (NlsFlow.toUnitSobolev m (NlsFlow.toPhysicalUnitSobolev L hL m
        (physicalSobolevEmbedding L hL m u)))) := by
    funext n
    rw [fourierSeq38_apply, reflC_coe, NlsFlow.toPhysicalUnitSobolev_embedding]
    change -physicalFourier (CP7NormalFormProbe.unitL2 L u) (-n) =
      -smoothFourierCoefficients 1 (periodUnitize L u) (-n)
    rw [NlsFlow.smoothFourier_eq_physical]
    rfl
  have hmem : fourierSeq38 (CP7NormalFormProbe.unitL2 L u) ∈ seqSobolev38 (m : ℝ) := by
    rw [hc]
    exact carrierCoe38_mem _ _
  rw [physicalSobolevRecover, dif_pos hmem, toBirkhoffDomain]
  congr 1
  apply carrierCoe38_injective
  rw [carrierCoe38_mk]
  exact hc.symm

theorem fromBirkhoffDomain_recover (L : ℝ) (hL : 0 < L) (m : ℕ) (v : SmoothPeriodic L) :
    fromBirkhoffDomain L hL m (physicalSobolevRecover m (CP7NormalFormProbe.unitL2 L v)) =
      physicalSobolevEmbedding L hL m v := by
  rw [← toBirkhoffDomain_embedding, fromBirkhoffDomain_toBirkhoffDomain]

end NlsGge.InfiniteVolume.Hierarchy.P5A7

/-! ### 3. continuity of the approved frequencies and rotation (approved raw-stage definitions `CP7PeriodicLawsR96`) -/

namespace NlsGge.InfiniteVolume.Hierarchy.P5A7

open Filter Topology NlsGge.Pilot NlsGge.Sobolev38 NlsGge.Birkhoff NlsGge.GKDefinitionDesign
open NlsGge.Signed.Periodic NlsGge.ThirdConsultation NlsGge.Atomic.Common
open NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsR96

/-- the stored frequency `ω_{j,k}` is continuous at every point with `z_k ≠ 0` (it is the real part of the Wirtinger
quotient of the analytic transform `chargeTransform L j (j+1)`) -/
theorem continuousAt_rawFrequency (L : ℝ) (j : ℕ) (k : ℤ) (z : SobolevCarrier38 ((j + 1 : ℕ) : ℝ))
    (hz : carrierCoe38 _ z k ≠ 0) : ContinuousAt (rawFrequency L j k) z := by
  have hD : Continuous (fderiv ℝ (NormalFormIdentification.chargeTransform L j (j + 1))) :=
    ((NormalFormIdentification.chargeTransform_analytic L j (j + 1) (by omega)).contDiff (n := 1)).continuous_fderiv
      one_ne_zero
  have h1 : Continuous (fun z : SobolevCarrier38 ((j + 1 : ℕ) : ℝ) =>
      fderiv ℝ (NormalFormIdentification.chargeTransform L j (j + 1)) z (coordVec (j + 1) k 1)) :=
    hD.clm_apply continuous_const
  have h2 : Continuous (fun z : SobolevCarrier38 ((j + 1 : ℕ) : ℝ) =>
      fderiv ℝ (NormalFormIdentification.chargeTransform L j (j + 1)) z (coordVec (j + 1) k Complex.I)) :=
    hD.clm_apply continuous_const
  have hN : Continuous (fun z : SobolevCarrier38 ((j + 1 : ℕ) : ℝ) =>
      -((((fderiv ℝ (NormalFormIdentification.chargeTransform L j (j + 1)) z (coordVec (j + 1) k 1) : ℝ) : ℂ) +
        Complex.I * ((fderiv ℝ (NormalFormIdentification.chargeTransform L j (j + 1)) z
          (coordVec (j + 1) k Complex.I) : ℝ) : ℂ)) / 2)) :=
    (((Complex.continuous_ofReal.comp h1).add (continuous_const.mul (Complex.continuous_ofReal.comp h2))).div_const
      2).neg
  have hc : Continuous (fun z : SobolevCarrier38 ((j + 1 : ℕ) : ℝ) => carrierCoe38 _ z k) :=
    (continuous_apply k).comp (continuous_carrierCoe38 _)
  have hW : ContinuousAt (rawWirtinger L j k) z := hN.continuousAt.div hc.continuousAt hz
  exact Complex.continuous_re.continuousAt.comp hW

/-- **the approved rotation `z ↦ rawRotation L n z t` is continuous on `h^{n+1}`** -/
theorem continuous_rawRotation (L : ℝ) (n : ℕ) (t : Fin (n + 1) → ℝ) :
    Continuous (fun z => rawRotation L n z t) := by
  refine continuous_of_phaseRotation _
    (fun k z => ∑ j : Fin (n + 1), t j * rawFrequency L j.val k (toGenerator n j z)) (fun k z hz => ?_) _
    (fun z k => rfl)
  have hj : ∀ j : Fin (n + 1), ContinuousAt (fun z => t j * rawFrequency L j.val k (toGenerator n j z)) z := by
    intro j
    have hg : Continuous (toGenerator n j) := (carrierIncl38 _).continuous
    have hz' : carrierCoe38 _ (toGenerator n j z) k ≠ 0 := by
      rw [toGenerator, carrierCoe38_incl38]
      exact hz
    exact (continuousAt_const.mul ((continuousAt_rawFrequency L j.val k _ hz').comp hg.continuousAt))
  exact tendsto_finsetSum Finset.univ fun j _ => hj j

end NlsGge.InfiniteVolume.Hierarchy.P5A7

/-! ### 4. the continuous `H^{n+1}_L` extension of the raw flow (conditional only on `INBirkhoffStatement`) -/

namespace NlsGge.InfiniteVolume.Hierarchy.P5A7

open Filter Topology NlsGge.Pilot NlsGge.Sobolev38 NlsGge.Birkhoff NlsGge.GKDefinitionDesign
open NlsGge.Signed.Periodic NlsGge.ThirdConsultation NlsGge.Atomic.Common
open NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsR96

/-- the Birkhoff conjugate of the approved rotation, on the unit-circle Birkhoff domain `H^{n+1}` -/
def birkhoffRotation (L : ℝ) (n : ℕ) (t : Fin (n + 1) → ℝ) (w : PhysicalSobolev38 ((n + 1 : ℕ) : ℝ)) :
    PhysicalSobolev38 ((n + 1 : ℕ) : ℝ) :=
  inverseBirkhoffSobolev (n + 1)
    (Real.sqrt L • rawRotation L n ((Real.sqrt L)⁻¹ • birkhoffSobolev (n + 1) w) t)

/-- the continuous extension of the raw flow to `H^{n+1}_L` -/
def rawFlowSobolev (L : ℝ) (hL : 0 < L) (n : ℕ) (t : Fin (n + 1) → ℝ) (x : PeriodicSobolev L (n + 1)) :
    PeriodicSobolev L (n + 1) :=
  fromBirkhoffDomain L hL (n + 1) (birkhoffRotation L n t (toBirkhoffDomain L hL (n + 1) x))

theorem continuous_rawFlowSobolev (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (n : ℕ)
    (t : Fin (n + 1) → ℝ) : Continuous (rawFlowSobolev L hL n t) := by
  have hB : Continuous (birkhoffSobolev (n + 1)) := continuousOn_univ.mp ((hIN.2.1 (n + 1)).1.continuousOn)
  have hI : Continuous (inverseBirkhoffSobolev (n + 1)) :=
    continuousOn_univ.mp ((hIN.2.1 (n + 1)).2.1.continuousOn)
  exact (continuous_fromBirkhoffDomain L hL (n + 1)).comp (hI.comp ((continuous_const_smul (Real.sqrt L)).comp
    ((continuous_rawRotation L n t).comp ((continuous_const_smul (Real.sqrt L)⁻¹).comp
      (hB.comp (continuous_toBirkhoffDomain L hL (n + 1)))))))

/-- the rescaled Birkhoff coordinates of the recovered class of a smooth field are the approved initial coordinates -/
theorem birkhoff_recover_eq_rawInitial (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement) (L : ℝ) (n : ℕ)
    (u : SmoothPeriodic L) :
    (Real.sqrt L)⁻¹ • birkhoffSobolev (n + 1) (physicalSobolevRecover (n + 1) (CP7NormalFormProbe.unitL2 L u)) =
      rawInitial L n u := by
  have h1 := (hIN.2.1 (n + 1)).2.2.2.2.1 (physicalSobolevRecover (n + 1) (CP7NormalFormProbe.unitL2 L u))
  rw [embed_recover_unitL2] at h1
  apply carrierCoe38_injective
  funext k
  have h2 : carrierCoe38 _ (birkhoffSobolev (n + 1) (physicalSobolevRecover (n + 1)
      (CP7NormalFormProbe.unitL2 L u))) k = physicalBirkhoff (CP7NormalFormProbe.unitL2 L u) k := by
    rw [← sequenceSobolevEmbed_coe, h1]
  rw [carrierCoe38_rsmul, Pi.smul_apply, smul_eq_mul, h2, rawInitial_coe, CP7NormalFormProbe.physicalPhi,
    Complex.ofReal_inv]

/-- **A7 (raw form)**: the continuous extension intertwines the Sobolev embedding with the raw flow: whenever the smooth
field `v` has unit-circle class `rawPathL2 L n u t`, the extension sends the `H^{n+1}_L` image of `u` to that of `v` -/
theorem rawFlowSobolev_embedding (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (n : ℕ)
    (t : Fin (n + 1) → ℝ) (u v : SmoothPeriodic L) (hv : CP7NormalFormProbe.unitL2 L v = rawPathL2 L n u t) :
    rawFlowSobolev L hL n t (physicalSobolevEmbedding L hL (n + 1) u) = physicalSobolevEmbedding L hL (n + 1) v := by
  rw [rawFlowSobolev, toBirkhoffDomain_embedding, birkhoffRotation, birkhoff_recover_eq_rawInitial hIN]
  have e : inverseBirkhoffSobolev (n + 1) (Real.sqrt L • rawRotation L n (rawInitial L n u) t) =
      physicalSobolevRecover (n + 1) (rawPathL2 L n u t) := rfl
  rw [e, ← hv, fromBirkhoffDomain_recover]

/-- **A7 (raw form, packaged)** -/
theorem rawFlow_sobolev_extension (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement) (L : ℝ) (hL : 0 < L) (n : ℕ)
    (t : Fin (n + 1) → ℝ) :
    ∃ F : PeriodicSobolev L (n + 1) → PeriodicSobolev L (n + 1), Continuous F ∧
      ∀ u v : SmoothPeriodic L, CP7NormalFormProbe.unitL2 L v = rawPathL2 L n u t →
        F (physicalSobolevEmbedding L hL (n + 1) u) = physicalSobolevEmbedding L hL (n + 1) v :=
  ⟨rawFlowSobolev L hL n t, continuous_rawFlowSobolev hIN L hL n t, rawFlowSobolev_embedding hIN L hL n t⟩

end NlsGge.InfiniteVolume.Hierarchy.P5A7


/-! ### 5. consumer interface: the frozen limit-passage lemma at a general Sobolev order `m`
(proof text of frozen `NlsGge.Signed.Periodic.Invariance.map_eq_of_sobolev_test_limits`, PeriodicInvarianceLimit.lean,
with the order `1` replaced by `m`; all ingredients — `measurable_of_sobolev_model`, `measurableEmbedding_physicalSobolevEmbedding`,
`measure_eq_of_integral_comp_eq` — are already general in `m`) -/

namespace NlsGge.InfiniteVolume.Hierarchy.P5A7

open MeasureTheory Filter Topology NlsGge.Signed.Periodic NlsGge.Signed.Periodic.Invariance
open NlsGge.Signed.Periodic.CP7FP08Probe NlsGge.Signed.Periodic.ReferenceIndependence

theorem map_eq_of_sobolev_test_limits_m (L : ℝ) (hL : 0 < L) (m : ℕ)
    (μ : Measure (SmoothPeriodic L)) [IsFiniteMeasure μ]
    (ν : ℕ → Measure (SmoothPeriodic L))
    (T : SmoothPeriodic L → SmoothPeriodic L)
    (F : PeriodicSobolev L m → PeriodicSobolev L m) (hF : Continuous F)
    (hcompat : ∀ u, F (physicalSobolevEmbedding L hL m u) =
      physicalSobolevEmbedding L hL m (T u))
    (hinv : ∀ N, (ν N).map T = ν N)
    (hlim : ∀ G : BoundedContinuousFunction (PeriodicSobolev L m) ℝ,
      Tendsto (fun N => ∫ u, G (physicalSobolevEmbedding L hL m u) ∂ν N) atTop
        (𝓝 (∫ u, G (physicalSobolevEmbedding L hL m u) ∂μ))) : μ.map T = μ := by
  let : MeasurableSpace (PeriodicSobolev L m) := borel _
  let : BorelSpace (PeriodicSobolev L m) := ⟨rfl⟩
  have hT := measurable_of_sobolev_model L hL m T F hF hcompat
  apply measure_eq_of_integral_comp_eq (physicalSobolevEmbedding L hL m)
    (measurable_physicalSobolevEmbedding L hL m)
    (measurableEmbedding_physicalSobolevEmbedding L hL m).comap_eq
  intro G
  let H : BoundedContinuousFunction (PeriodicSobolev L m) ℝ := G.compContinuous ⟨F, hF⟩
  have he (ρ : Measure (SmoothPeriodic L)) :
      (∫ u, H (physicalSobolevEmbedding L hL m u) ∂ρ) =
      ∫ u, G (physicalSobolevEmbedding L hL m u) ∂ρ.map T := by
    calc
      _ = ∫ u, G (physicalSobolevEmbedding L hL m (T u)) ∂ρ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun u => congrArg G (hcompat u)
      _ = _ := (integral_map_of_stronglyMeasurable hT
        (G.continuous.stronglyMeasurable.comp_measurable
          (measurable_physicalSobolevEmbedding L hL m))).symm
  have heN (N : ℕ) : (∫ u, H (physicalSobolevEmbedding L hL m u) ∂ν N) =
      ∫ u, G (physicalSobolevEmbedding L hL m u) ∂ν N := by rw [he, hinv]
  have hH := hlim H
  simp_rw [heN] at hH
  rw [← he]
  exact tendsto_nhds_unique hH (hlim G)

end NlsGge.InfiniteVolume.Hierarchy.P5A7

end

-- ===== BEGIN tail P5A7_tail2.lean =====
/-! P5 (CP7, 2026-11-23) IN-HIERARCHY-PERIODIC lemma A7, tail part 2 (full hc_r99 environment; appended after
P5A7_tail.lean).  The final A7 statement for the approved hierarchy flow `CP7PeriodicLawsRawProbe.periodicFlow`
(hc_r99 0efbf72f line 4325): at the Sobolev order `m = supportBound h + 1` the flow has a continuous extension to
`H^m_L`.  Uses only `rawFlow_sobolev_extension` (tail part 1) and the r99 facts `unitL2_pathField`,
`CP7PeriodicLawsR96.rawPathL2_eq_old`. -/

set_option autoImplicit false
noncomputable section

namespace NlsGge.InfiniteVolume.Hierarchy.P5A7

open NlsGge.Signed.Periodic NlsGge.InfiniteVolume NlsGge.InfiniteVolume.Hierarchy

/-- **A7**: the hierarchy flow `periodicFlow hIN L hL h` extends to a continuous self-map of the physical Sobolev
space `H^m_L`, `m = supportBound h + 1` (the carrier of its frequencies), through the Sobolev embedding of smooth
`L`-periodic fields.  Conditional only on the approved named input `hIN`. -/
theorem periodicFlow_sobolev_extension (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement) (L : ℝ) (hL : 0 < L)
    (h : FiniteTimes) :
    ∃ F : PeriodicSobolev L (FiniteTimes.supportBound h + 1) → PeriodicSobolev L (FiniteTimes.supportBound h + 1),
      Continuous F ∧
      ∀ u : SmoothPeriodic L,
        F (physicalSobolevEmbedding L hL (FiniteTimes.supportBound h + 1) u) =
          physicalSobolevEmbedding L hL (FiniteTimes.supportBound h + 1)
            (CP7PeriodicLawsRawProbe.periodicFlow hIN L hL h u) := by
  obtain ⟨F, hF, hc⟩ := rawFlow_sobolev_extension hIN L hL (FiniteTimes.supportBound h) (fun i => h.val i.val)
  refine ⟨F, hF, fun u => hc u _ ?_⟩
  rw [CP7PeriodicLawsR96.rawPathL2_eq_old]
  exact CP7PeriodicLawsRawProbe.unitL2_pathField L hL _ u _

end NlsGge.InfiniteVolume.Hierarchy.P5A7

end

-- ===== BEGIN tail tail_T4.lean =====
/-! P2 IN-HP tail T4 (2026-11-23, author P2, unreviewed): A8 assembly and the ROOT.
* `p2_flowInvarianceInput`: the named input `P2FlowInvarianceInput hIN` (item (a)) PROVED, from
  - FP-01 signed (finite-gap exhaustion clause; term `signed_fixed_period_identification_signed_of_FP05` applied to
    the FP-05 root term built from fp04Statement_holds, FP06ChainD1.fp06_holds and FP06ChainD1.fp11_holds; Lane-free),
    with `p2_positiveFactorialFour_admissible` (p = 4, b = 1);
  - A6 `p2_finiteGapLaw_periodicFlow` (tail T3);
  - P5's A7 `P5A7.periodicFlow_sobolev_extension` and `P5A7.map_eq_of_sobolev_test_limits_m` (p5-inhp-a7 tails, verbatim),
    at Sobolev order `supportBound h + 1`.
  ROUTE DEVIATION D-17 (FP-08-style finite-gap twist route instead of PB-09 conditional Haar); separate route review.
* `periodic_hierarchy_construction`: the APPROVED theorem (header VERBATIM, hc_r97_statement af159f34), from
  `periodic_hierarchy_construction_of_flowInvariance` and `p2_flowInvarianceInput`. Only binder: hIN, as approved. -/
set_option autoImplicit false
noncomputable section
namespace NlsGge.InfiniteVolume.Hierarchy.CP7HierarchyPeriodicR97

open MeasureTheory NlsGge.Signed.Periodic NlsGge.InfiniteVolume NlsGge.InfiniteVolume.Hierarchy
open NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsR96 NlsGge.Signed.Periodic.CP7FP01Probe
open scoped NNReal

/-- the proved signed FP-01 statement (Lane-free composition of frozen roots) -/
theorem p2_fp01Signed : NlsGge.Signed.Periodic.FP01SignedStatement :=
  NlsGge.Signed.Periodic.signed_fixed_period_identification_signed_of_FP05
    (NlsGge.Signed.Periodic.FP05Root1121.FP05_of_FP04_FP06_FP11 NlsGge.Signed.Periodic.fp04Statement_holds
      NlsGge.Signed.Periodic.FP06ChainD1.fp06_holds NlsGge.Signed.Periodic.FP06ChainD1.fp11_holds)

/-- **A8**: the flow-invariance input (item (a)) holds. -/
theorem p2_flowInvarianceInput (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement) : P2FlowInvarianceInput hIN := by
  intro c cminus cplus hcm hc L hL μ hμ hlim h
  haveI := hμ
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
    ((p2_fp01Signed 4 1 (by norm_num) one_pos (positiveFactorialFour c)
      (p2_positiveFactorialFour_admissible c cminus cplus hcm hc) L hL).2.2.2 μ hμ hlim).1
      NlsGge.Pilot.symmetricModes hmon hexh
  obtain ⟨F, hF, hcompat⟩ := P5A7.periodicFlow_sobolev_extension hIN L hL h
  exact P5A7.map_eq_of_sobolev_test_limits_m L hL (FiniteTimes.supportBound h + 1) μ
    (fun N => FiniteGap.finiteGapLaw (positiveFactorialFour c) L hL (NlsGge.Pilot.symmetricModes N) (hE N) (hpos N)
      (hfin N))
    (CP7PeriodicLawsRawProbe.periodicFlow hIN L hL h) F hF hcompat
    (fun N => CP7PeriodicLawsRawProbe.p2_finiteGapLaw_periodicFlow hIN _ L hL _ (hE N) (hpos N) (hfin N) h)
    (htests _ (by omega))

/-- **ROOT** (approved name and header, VERBATIM from hc_r97_statement.lean af159f34). -/
theorem periodic_hierarchy_construction (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement) :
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
              (μ.map (fun u => (⟨Ψ u, hper u⟩ : PeriodicCompatiblePath L))) = rawPathLaw L μ) :=
  periodic_hierarchy_construction_of_flowInvariance hIN (p2_flowInvarianceInput hIN)

end NlsGge.InfiniteVolume.Hierarchy.CP7HierarchyPeriodicR97
end


-- ===== BEGIN tail tail_T5.lean =====
/-! P2 IN-HP tail T5 (2026-11-23): identity pins after the AUTHORIZED deletion of the duplicate INBirkhoffStatement
(EDITS_v2.tsv) and pp.all dumps for the two-environment comparison.
(1) literal approved INBirkhoffStatement (hc_r97_statement af159f34 lines 262-308, namespace renamed to P2INBLit) and
    `example : P2INBLit.INBirkhoffStatement = CP7PeriodicLawsRawProbe.INBirkhoffStatement := rfl`;
(2) `example (hIN) : <approved af159f34 body verbatim> := periodic_hierarchy_construction hIN`, under the approved
    statement's own `open`s (hc_r97 lines 636-640);
(3) pp.all dumps of the root type and of the INBirkhoffStatement definition (compared with the approved file built in
    its own inlined environment, `--base statement`). -/
noncomputable section
namespace NlsGge.InfiniteVolume.Hierarchy.P2INBLit

open NlsGge.Pilot NlsGge.Birkhoff NlsGge.GKDefinitionDesign NlsGge.ThirdConsultation
open NlsGge.Atomic.Common NlsGge.Sobolev38 NlsGge.SpectralFoundations
open NlsGge.InfiniteVolume.Hierarchy NlsGge.Signed.Periodic

def INBirkhoffStatement : Prop :=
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


end NlsGge.InfiniteVolume.Hierarchy.P2INBLit
end

example : NlsGge.InfiniteVolume.Hierarchy.P2INBLit.INBirkhoffStatement =
    NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsRawProbe.INBirkhoffStatement := rfl

set_option autoImplicit false
noncomputable section
namespace NlsGge.InfiniteVolume.Hierarchy.CP7HierarchyPeriodicR97

open MeasureTheory NlsGge.Signed.Periodic NlsGge.InfiniteVolume NlsGge.InfiniteVolume.Hierarchy
open NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsR96 NlsGge.Signed.Periodic.CP7FP01Probe
open scoped NNReal

example (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement) :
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
              (μ.map (fun u => (⟨Ψ u, hper u⟩ : PeriodicCompatiblePath L))) = rawPathLaw L μ) :=
  periodic_hierarchy_construction hIN

end NlsGge.InfiniteVolume.Hierarchy.CP7HierarchyPeriodicR97
end
