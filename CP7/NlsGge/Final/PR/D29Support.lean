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
import NlsGge.Final.SP06aPart1

section P12D29ChainWrap

-- ===== INLINE p2-pr08/m2/PR08SupportM2.lean cbcd402b92fac17f391af52fc20a69e69e43065c64078ca844142f92fe685808 =====

/-!
AUTHOR artifact; independent review required.  No source statement is changed and no hypothesis is added.


* FA = NlsGge/InfiniteVolume/Specification/SP01FullAssembly.lean, sha256 4ee94911…c440ceb7
* RI = NlsGge/InfiniteVolume/Specification/RelativePotentialLocalIncrement.lean, sha256 a723ad23…8f7dc6d

Contents.
* (M1) `localChargeIncrement` = H_j(c,v) = Q_{2j,T_A}(g_A(c,v)) on the admissible pair set, `0` on its complement
  (pattern of `localScalarPotential` FA:242-249 with `relativeScalarTotal β a₀ a₂` replaced by `periodCharge j`);
  `_of_not_mem` / `_of_mem` (copies of FA:251-272 with the same substitution); Borel measurability
  (proof pattern of `measurable_actualPotential` FA:518-524 with `measurable_periodCharge` KernelDefinitions:557).
  `tiltedLocalPotential` = Φ_{W,A} + Σ_ℓ θ_ℓ H_{j_ℓ} (source 06:139-146), with measurability.
* (M4a) `chargeLocalIdentity`: VERBATIM extraction of `have hPC` (RI:1437-1452) inside
  `SP04O2C.relativeScalar_local_identity`, with its preamble `hζu hζh hFcell hF'cell` (RI:1413-1417) verbatim.
* (M4b) `chargeCellShift`: VERBATIM extraction of `hF hG hGper hH hev hdens` (FA:20534-20553) and `hchg`
  (FA:20563-20564) inside `SP05C2.scalar_shift`.
* (M4c) `charge_decompP`: Q_{j,L}(W) − Q_{j,L}(M) = Q_{j,T}(F_W) − Q_{j,T}(F_M) for M = W on the open cell exterior.
  Copy-and-adapt of `SP05C2.sp04_decompP` (FA:20597-20696): the field decomposition steps are copied; the
  weighted-circle/summability steps are dropped; the increment identity is `chargeLocalIdentity` and the shift is
  `chargeCellShift`.
* (M4d) `sp04_decompP_signFree`, `scalar_decomp_ae_signFree`: copies of `sp04_decompP` (FA:20597-20696) and
  `scalar_decomp_ae` (FA:21355-21393) WITHOUT the binders `hβ`, `ha₀`, `ha₂` (FiniteTiltParameters has no sign on
  a₀, a₂).  The only edit in `sp04_decompP`: the call of `relative_potential_local_increment` (FA:20654-20659) and its
  `obtain` are replaced by direct calls of the sign-free lemmas it is assembled from (call pattern of RI:1550-1569:
  `SP04O3H.huSum_hasRelativeScalar`, `SP04O3H.hUPlusHSum_hasRelativeScalar`, `SP04O4B.auxU_hasRelativeScalar`,
  `SP04O4B.auxUPlusH_hasRelativeScalar`, `SP04O2C.relativeScalar_local_identity`); the sign is used only by the
  mixed-increment conjunct (RI:1575), which is not needed.  `hT` (FA:20660) stays in place.  In
  `scalar_decomp_ae` the only edit is the call `sp04_decompP …` → `sp04_decompP_signFree …` without `hβ ha₀ ha₂`.
-/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ContDiff ENNReal
noncomputable section

namespace NlsGge.Specification.PR08Support

/-! ### M1: localized charges and the tilted local potential -/
section M1
open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Hierarchy.Positive
open NlsGge.Specification NlsGge.Specification.SonnetBR3

open Classical in
/-- `H_j(c,v) = Q_{2j,T_A}(g_A(c,v))` on the admissible compatible pairs (the cutoff cell field of the unique
compatible witness), `0` on the Borel complement. -/
noncomputable def localChargeIncrement (r : CollaredRegion) {σ : ℝ} (χ : r.CutoffData σ)
    (cell : r.AuxiliaryCellData χ) (w : PositiveWeight) (j : ℕ) :
    SmoothField r.collarPatch × SmoothField r.interiorPatch → ℝ := fun z =>
  if h : ∃ s : r.collarCompatibility,
      s ∈ r.compatibleWeightedDomain χ cell.origin cell.period w ∧ s.1 = z then
    (fun d : r.compatibleWeightedDomain χ cell.origin cell.period w =>
      periodCharge j cell.period (r.compatibleCutoffField χ cell.origin d.1).toFun)
      ⟨Classical.choose h, (Classical.choose_spec h).1⟩ else 0

theorem localChargeIncrement_of_not_mem (r : CollaredRegion) {σ : ℝ} (χ : r.CutoffData σ)
    (cell : r.AuxiliaryCellData χ) (w : PositiveWeight) (j : ℕ)
    {z : SmoothField r.collarPatch × SmoothField r.interiorPatch}
    (hz : z ∉ r.admissibleCollarPairs χ cell w) :
    localChargeIncrement r χ cell w j z = 0 := by
  unfold localChargeIncrement
  rw [dif_neg]
  rintro ⟨s, hs, rfl⟩
  exact hz ⟨s, hs, rfl⟩

theorem localChargeIncrement_of_mem (r : CollaredRegion) {σ : ℝ} (χ : r.CutoffData σ)
    (cell : r.AuxiliaryCellData χ) (w : PositiveWeight) (j : ℕ)
    (s : r.collarCompatibility) (hs : s ∈ r.compatibleWeightedDomain χ cell.origin cell.period w) :
    localChargeIncrement r χ cell w j s.1 =
      periodCharge j cell.period (r.compatibleCutoffField χ cell.origin s).toFun := by
  have h : ∃ s' : r.collarCompatibility,
      s' ∈ r.compatibleWeightedDomain χ cell.origin cell.period w ∧ s'.1 = s.1 := ⟨s, hs, rfl⟩
  unfold localChargeIncrement
  rw [dif_pos h]
  have : Classical.choose h = s := Subtype.ext (Classical.choose_spec h).2
  simp only [this]

theorem measurable_localChargeIncrement (r : CollaredRegion) {σ : ℝ} (χ : r.CutoffData σ)
    (cell : r.AuxiliaryCellData χ) (w : PositiveWeight) (j : ℕ) :
    Measurable (localChargeIncrement r χ cell w j) :=
  measurable_extend_by_zero_image r.measurableSet_collarCompatibility
    (r.measurableSet_compatibleWeightedDomain χ cell.origin cell.period w)
    ((NlsGge.Specification.measurable_periodCharge cell.period j).comp
      ((r.measurable_compatibleCutoffField χ cell.origin).comp measurable_subtype_coe))

/-- `Φ_θ = Φ_{W,A} + Σ_ℓ θ_ℓ H_{j_ℓ}` (source 06:139-146): the exponent of the tilted weight `w_θ = e^{-Φ_θ}`. -/
noncomputable def tiltedLocalPotential (r : CollaredRegion) {σ : ℝ} (χ : r.CutoffData σ)
    (cell : r.AuxiliaryCellData χ) (w : PositiveWeight) (β : ℕ → ℝ) (a₀ a₂ : ℝ) {d : ℕ} (idx : Fin d → ℕ)
    (θ : Fin d → ℝ) : SmoothField r.collarPatch × SmoothField r.interiorPatch → ℝ := fun z =>
  localScalarPotential r χ cell w β a₀ a₂ z + ∑ ℓ : Fin d, θ ℓ * localChargeIncrement r χ cell w (idx ℓ) z

theorem measurable_tiltedLocalPotential (r : CollaredRegion) {σ : ℝ} (χ : r.CutoffData σ)
    (cell : r.AuxiliaryCellData χ) (w : PositiveWeight) (β : ℕ → ℝ) (a₀ a₂ : ℝ) {d : ℕ} (idx : Fin d → ℕ)
    (θ : Fin d → ℝ) :
    Measurable (tiltedLocalPotential r χ cell w β a₀ a₂ idx θ) :=
  (measurable_actualPotential r χ cell w β a₀ a₂).add
    (Finset.measurable_sum _ fun ℓ _ => measurable_const.mul (measurable_localChargeIncrement r χ cell w (idx ℓ)))

end M1

/-! ### M4a: charge locality (verbatim extraction of `hPC`, RI:1437-1452) -/
section M4a
open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Hierarchy.Positive NlsGge.Specification
open NlsGge.Specification.SP04O2A NlsGge.Specification.SP04O2B

/-- The one-period increment of every graded charge `Q_{2j}` under a single cell change `h` equals the auxiliary
circle increment, for a cutoff `ζ` equal to one near `tsupport h`. -/
theorem chargeLocalIdentity (j : ℕ) {L a : ℝ} (hL : 0 < L)
    (u : ℝ → ℂ) (hu : ContDiff ℝ ∞ u) (huper : Function.Periodic u L)
    (h : ℝ → ℂ) (hh : ContDiff ℝ ∞ h) (hhcell : tsupport h ⊆ Set.Ioo a (a + L))
    (ζ : ℝ → ℝ) (hζc : ContDiff ℝ ∞ ζ) (hζ1 : ∀ x ∈ tsupport h, ζ =ᶠ[𝓝 x] 1)
    {auxOrigin auxPeriod : ℝ} (hAux : 0 < auxPeriod)
    (hζcell : tsupport ζ ⊆ Set.Ioo auxOrigin (auxOrigin + auxPeriod))
    (hhaux : tsupport h ⊆ Set.Ioo auxOrigin (auxOrigin + auxPeriod)) :
    periodCharge j L (fun y => u y + cellPeriodicLift L a hL h y) - periodCharge j L u =
      periodCharge j auxPeriod
          (cellPeriodicLift auxPeriod auxOrigin hAux (fun y => (ζ y : ℂ) * u y + h y))
        - periodCharge j auxPeriod
          (cellPeriodicLift auxPeriod auxOrigin hAux (fun y => (ζ y : ℂ) * u y)) := by
  have hζu : ContDiff ℝ ∞ (fun y => (ζ y : ℂ) * u y) :=
    (Complex.ofRealCLM.contDiff.comp hζc).mul hu
  have hζh : ContDiff ℝ ∞ (fun y => (ζ y : ℂ) * u y + h y) := hζu.add hh
  have hFcell := tsupport_zeta_mul_subset ζ u hζcell
  have hF'cell := tsupport_zeta_mul_add_subset ζ u h hζcell hhaux
  have hPC : ∀ j : ℕ,
      periodCharge j L (fun y => u y + cellPeriodicLift L a hL h y) - periodCharge j L u =
      periodCharge j auxPeriod
          (cellPeriodicLift auxPeriod auxOrigin hAux (fun y => (ζ y : ℂ) * u y + h y))
        - periodCharge j auxPeriod
          (cellPeriodicLift auxPeriod auxOrigin hAux (fun y => (ζ y : ℂ) * u y)) := by
    intro j
    rw [periodCharge_diff_phys j hL u hu h hh hhcell,
      periodCharge_diff_aux j hAux _ _ hζu hζh hFcell hF'cell]
    exact gen_diff
      ({ Φ := fun F x => density j F x
         congr := fun F G x hF hG hjet =>
           NlsGge.Specification.SP04O3.density_congr_of_jet (j := j) hF hG hjet
         per := fun F T hF => density_periodic hF j
         cont := fun F hF => NlsGge.Specification.SP04O3.continuous_density (j := j) hF })
      hL hAux u hu huper h hh hhcell ζ hζ1 hζu hζh hFcell hF'cell hhaux
  exact hPC j

end M4a

/-! ### M4b: charge cell shift (verbatim extraction from `scalar_shift`, FA:20534-20553 and FA:20563-20564) -/
section M4b
open NlsGge.InfiniteVolume NlsGge.Hierarchy.Positive NlsGge.Specification.SonnetBR3 NlsGge.Specification.SP05C2

/-- `Q_{2j,T}(g(·+a)) = Q_{2j,T}(lift_T g)` for a smooth `g` supported in the cell `(a, a+T)`. -/
theorem chargeCellShift (T : ℝ) (hT : 0 < T) (a : ℝ) (g : ℝ → ℂ) (hg : ContDiff ℝ ∞ g)
    (hs : tsupport g ⊆ Set.Ioo a (a + T)) (j : ℕ) :
    periodCharge j T (fun x => g (x + a)) = periodCharge j T (cellPeriodicLift T a hT g) := by
  have hF : ContDiff ℝ ∞ (fun x => g (x + a)) := hg.comp (contDiff_id.add contDiff_const)
  have hG : ContDiff ℝ ∞ (cellPeriodicLift T a hT g) :=
    NlsGge.Specification.SP04O3E.contDiff_cellPeriodicLift T a hT g hg hs
  have hGper := cellPeriodicLift_periodic T a hT g
  have hH : ContDiff ℝ ∞ (fun x => (cellPeriodicLift T a hT g) (x + a)) := hG.comp (contDiff_id.add contDiff_const)
  -- local agreement on the open cell
  have hev : ∀ x ∈ Set.Ioo (0 : ℝ) T, (fun y => g (y + a)) =ᶠ[𝓝 x] fun y => (cellPeriodicLift T a hT g) (y + a) := by
    intro x hx
    have hopen : IsOpen {y : ℝ | y + a ∈ Set.Ioo a (a + T)} :=
      isOpen_Ioo.preimage (continuous_id.add continuous_const)
    filter_upwards [hopen.mem_nhds (show x + a ∈ Set.Ioo a (a + T) from ⟨by linarith [hx.1], by linarith [hx.2]⟩)] with y hy
    exact (cellPeriodicLift_eq_of_mem_Ioo T a hT g hy).symm
  have hdens : ∀ j : ℕ, ∫ x in (0 : ℝ)..T, density j (fun y => g (y + a)) x =
      ∫ x in (0 : ℝ)..T, density j (cellPeriodicLift T a hT g) x := by
    intro j
    refine int_shift_aux (a := a) (NlsGge.Specification.SP04O3.continuous_density hF)
      (NlsGge.Specification.SP04O3.continuous_density hG)
      (NlsGge.Specification.SP04O2A.density_periodic hGper j) hT (fun x hx => ?_)
    rw [NlsGge.Specification.SP04O3.density_congr_of_jet hF hH (fun n => (hev x hx).iteratedDeriv_eq n),
      density_comp_add]
  have hchg : ∀ j : ℕ, periodCharge j T (fun x => g (x + a)) = periodCharge j T (cellPeriodicLift T a hT g) :=
    fun j => hdens j
  exact hchg j

end M4b

/-! ### M4c: charge decomposition (copy-and-adapt of `sp04_decompP`, FA:20597-20696) -/
section M4c
open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Hierarchy.Positive
open NlsGge.Specification NlsGge.Specification.SonnetBR3 NlsGge.Specification.SP05R1 NlsGge.Specification.SP05C2

/-- For `M = W` on the open exterior of the cell `(a, a+L)` (both `L`-periodic smooth fields), the increment of every
graded charge is the increment of the charge of the cutoff cell field `F_ν(x) = ζ(x+o) ν(x+o)` on the auxiliary
circle. -/
theorem charge_decompP {σ : ℝ} (r : CollaredRegion) (χ : r.CutoffData σ) (cell : r.AuxiliaryCellData χ)
    {L : ℝ} (a : ℝ) (hL : 0 < L) (hP : r.padded ⊆ Set.Ioo a (a + L))
    (W M : SmoothPeriodic L)
    (hv : ∀ x ∈ (cellExtO r.interior a L : Set ℝ), M.val.toFun x = W.val.toFun x) (j : ℕ) :
    periodCharge j L W.val.toFun - periodCharge j L M.val.toFun =
      periodCharge j cell.period
          (fun x => ((χ.toFun (x + cell.origin) : ℝ) : ℂ) * W.val.toFun (x + cell.origin)) -
        periodCharge j cell.period
          (fun x => ((χ.toFun (x + cell.origin) : ℝ) : ℂ) * M.val.toFun (x + cell.origin)) := by
  have hAint : closure r.interior ⊆ Set.Ioo a (a + L) :=
    r.closure_interior_subset_padded.trans hP
  have hper : Function.Periodic (fun x => W.val.toFun x - M.val.toFun x) L := fun x => by
    show W.val.toFun (x + L) - M.val.toFun (x + L) = W.val.toFun x - M.val.toFun x
    rw [W.property x, M.property x]
  have hz := diff_zero_at_endpointO hAint W M hv hL
  have hdec : ∀ x, W.val.toFun x = M.val.toFun x +
      cellPeriodicLift L a hL (hcellO a L W M) x := by
    intro x
    have := cellPeriodicLift_diffO L a hL (fun x => W.val.toFun x - M.val.toFun x) hper hz x
    have h2 : cellPeriodicLift L a hL (hcellO a L W M) x = W.val.toFun x - M.val.toFun x := this
    rw [h2]; ring
  have hh_cd := hcellO_contDiff hAint W M hv
  have hsupp := hcellO_support hAint W M hv
  have hhcell : tsupport (hcellO a L W M) ⊆ Set.Ioo a (a + L) :=
    NlsGge.Specification.SP04O3H.tsupport_subset_of_closure_bound hsupp hAint
  have hT : 0 < cell.period := by linarith [cell.period_ge_one]
  have hζ1 : ∀ x ∈ tsupport (hcellO a L W M), χ.toFun =ᶠ[𝓝 x] 1 := fun x hx =>
    χ.one_near x (closure_minimal hsupp isClosed_closure hx)
  have hhaux : tsupport (hcellO a L W M) ⊆ Set.Ioo cell.origin (cell.origin + cell.period) :=
    NlsGge.Specification.SP04O2B.tsupport_subset_aux_of_zeta_one χ.one_near cell.support_in_cell hsupp
  have hid := chargeLocalIdentity j hL M.val.toFun (smoothPeriodic_contDiff L M) M.property
    (hcellO a L W M) hh_cd hhcell χ.toFun χ.gevrey.1 hζ1 hT cell.support_in_cell hhaux
  have hfun : (fun x => M.val.toFun x + cellPeriodicLift L a hL (hcellO a L W M) x) = W.val.toFun :=
    (funext hdec).symm
  have hzeta : (fun x => ((χ.toFun x : ℝ) : ℂ) * M.val.toFun x + hcellO a L W M x) =
      fun x => ((χ.toFun x : ℝ) : ℂ) * W.val.toFun x := by
    funext x
    by_cases hx : x ∈ closure r.interior
    · have h1 : χ.toFun x = 1 := (χ.one_near x hx).self_of_nhds
      have h2 : x ∈ Set.Ioo a (a + L) := hAint hx
      simp only [hcellO, h2, if_true, h1]
      simp
    · have h0 : hcellO a L W M x = 0 := hcellO_eq_zero_off hAint W M hv x hx
      rw [h0, add_zero]
      by_cases hc : x ∈ Set.Ioo a (a + L)
      · rw [hv x ⟨hc, hx⟩]
      · have : χ.toFun x = 0 :=
          image_eq_zero_of_notMem_tsupport (fun h => hc (hP (χ.support_subset h)))
        simp [this]
  have hζc : ContDiff ℝ ∞ (fun y => ((χ.toFun y : ℝ) : ℂ)) := Complex.ofRealCLM.contDiff.comp χ.gevrey.1
  have hgW : ContDiff ℝ ∞ (fun y => ((χ.toFun y : ℝ) : ℂ) * W.val.toFun y) := hζc.mul (smoothPeriodic_contDiff L W)
  have hgM : ContDiff ℝ ∞ (fun y => ((χ.toFun y : ℝ) : ℂ) * M.val.toFun y) := hζc.mul (smoothPeriodic_contDiff L M)
  have hsW : tsupport (fun y => ((χ.toFun y : ℝ) : ℂ) * W.val.toFun y) ⊆ Set.Ioo cell.origin (cell.origin + cell.period) :=
    (closure_mono (fun y hy => by
      intro h0
      exact hy (by simp [h0]))).trans cell.support_in_cell
  have hsM : tsupport (fun y => ((χ.toFun y : ℝ) : ℂ) * M.val.toFun y) ⊆ Set.Ioo cell.origin (cell.origin + cell.period) :=
    (closure_mono (fun y hy => by
      intro h0
      exact hy (by simp [h0]))).trans cell.support_in_cell
  have e1 := chargeCellShift cell.period hT cell.origin _ hgW hsW j
  have e2 := chargeCellShift cell.period hT cell.origin _ hgM hsM j
  rw [hfun, hzeta] at hid
  rw [e1, e2]
  exact hid

end M4c

/-! ### M4d: sign-free copies of `sp04_decompP` (FA:20597-20696) and `scalar_decomp_ae` (FA:21355-21393) -/
section M4d
open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Hierarchy.Positive
open NlsGge.Specification NlsGge.Specification.SonnetBR3 NlsGge.Specification.SP05R1 NlsGge.Specification.SP05C2

theorem sp04_decompP_signFree {p b : ℝ} (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ)
    (a₀ a₂ : ℝ) (hS : IsConvexReference p b (physicalCorrection β a₀ a₂))
    (s : ℝ) (hs₁ : 1 / 2 < s) (hs₂ : s < 1 - 1 / p)
    (r : CollaredRegion) (χ : r.CutoffData (sigmaStar p)) (cell : r.AuxiliaryCellData χ)
    {L : ℝ} (a : ℝ) (hL : 0 < L) (hP : r.padded ⊆ Set.Ioo a (a + L))
    (W M : SmoothPeriodic L)
    (cM cW : WeightedCircle (convexSobolevWeight (lt_trans (by norm_num) hp) hS s) L)
    (hcM : ∀ n, (cM : ℤ → ℂ) n = periodicFourierCoeff L M.val.toFun n)
    (hcW : ∀ n, (cW : ℤ → ℂ) n = periodicFourierCoeff L W.val.toFun n)
    (hv : ∀ x ∈ (cellExtO r.interior a L : Set ℝ), M.val.toFun x = W.val.toFun x) :
    ∃ (hW : HasRelativeScalar (physicalCorrection β a₀ a₂) L W.val.toFun)
      (hM : HasRelativeScalar (physicalCorrection β a₀ a₂) L M.val.toFun),
      relativeScalarOnDomain β a₀ a₂ L W.val.toFun hW - relativeScalarOnDomain β a₀ a₂ L M.val.toFun hM =
        relativeScalarTotal β a₀ a₂ cell.period
          (fun x => ((χ.toFun (x + cell.origin) : ℝ) : ℂ) * W.val.toFun (x + cell.origin)) -
        relativeScalarTotal β a₀ a₂ cell.period
          (fun x => ((χ.toFun (x + cell.origin) : ℝ) : ℂ) * M.val.toFun (x + cell.origin)) := by
  obtain ⟨hσ1, hσp⟩ := sigmaStar_bounds' hp
  have hAint : closure r.interior ⊆ Set.Ioo a (a + L) :=
    r.closure_interior_subset_padded.trans hP
  have hAcell : closure r.interior ⊆ Set.Ioo a (a + L) := by
    exact hAint
  have hper : Function.Periodic (fun x => W.val.toFun x - M.val.toFun x) L := fun x => by
    show W.val.toFun (x + L) - M.val.toFun (x + L) = W.val.toFun x - M.val.toFun x
    rw [W.property x, M.property x]
  have hz := diff_zero_at_endpointO hAint W M hv hL
  have hdec : ∀ x, W.val.toFun x = M.val.toFun x +
      cellPeriodicLift L a hL (hcellO a L W M) x := by
    intro x
    have := cellPeriodicLift_diffO L a hL (fun x => W.val.toFun x - M.val.toFun x) hper hz x
    have h2 : cellPeriodicLift L a hL (hcellO a L W M) x = W.val.toFun x - M.val.toFun x := this
    rw [h2]; ring
  have hh_cd := hcellO_contDiff hAint W M hv
  have hsupp := hcellO_support hAint W M hv
  have hhcell : Function.support (hcellO a L W M) ⊆ Set.Ioo a (a + L) := by
    exact hsupp.trans hAint
  have hlift_cd : ContDiff ℝ ∞ (cellPeriodicLift L a hL (hcellO a L W M)) := by
    refine NlsGge.Specification.SP04O3E.contDiff_cellPeriodicLift L a hL _ hh_cd ?_
    exact (closure_minimal hsupp isClosed_closure).trans hAint
  have hMc : Continuous M.val.toFun := (smoothPeriodic_contDiff L M).continuous
  have hcoeff : ∀ n : ℤ, periodicFourierCoeff L W.val.toFun n =
      periodicFourierCoeff L M.val.toFun n +
        periodicFourierCoeff L (cellPeriodicLift L a hL (hcellO a L W M)) n := by
    intro n
    have hfun : W.val.toFun = fun x => M.val.toFun x + cellPeriodicLift L a hL (hcellO a L W M) x :=
      funext hdec
    rw [hfun]
    exact NlsGge.Specification.SP04Draft.periodicFourierCoeff_add_of_continuous L _ _ hMc hlift_cd.continuous n
  have hch : ∀ n : ℤ, ((cW - cM : WeightedCircle (convexSobolevWeight (lt_trans (by norm_num) hp) hS s) L) : ℤ → ℂ) n =
      cellFourierCoeff L (hcellO a L W M) n := by
    intro n
    rw [← periodicFourierCoeff_cellPeriodicLift L a hL (hcellO a L W M) hhcell n]
    have h1 := hcoeff n
    rw [← hcW n, ← hcM n] at h1
    show (cW : ℤ → ℂ) n - (cM : ℤ → ℂ) n = _
    rw [h1]; ring
  -- sign-free replacement of the `relative_potential_local_increment` call (call pattern of RI:1550-1569)
  have hT : 0 < cell.period := by linarith [cell.period_ge_one]
  have hhcell' : tsupport (hcellO a L W M) ⊆ Set.Ioo a (a + L) :=
    NlsGge.Specification.SP04O3H.tsupport_subset_of_closure_bound hsupp hAcell
  have huSum : HasRelativeScalar (physicalCorrection β a₀ a₂) L M.val.toFun :=
    NlsGge.Specification.SP04O3H.huSum_hasRelativeScalar hp hb β a₀ a₂ hS s hs₁ hs₂ L hL M.val.toFun
      (smoothPeriodic_contDiff L M) M.property cM hcM
  have hUPlusHSum : HasRelativeScalar (physicalCorrection β a₀ a₂) L
      (fun x => M.val.toFun x + cellPeriodicLift L a hL (hcellO a L W M) x) :=
    NlsGge.Specification.SP04O3H.hUPlusHSum_hasRelativeScalar hp hb β a₀ a₂ hS s hs₁ hs₂ L a hL M.val.toFun
      (smoothPeriodic_contDiff L M) M.property cM hcM (hcellO a L W M) hh_cd hhcell' (cW - cM) hch
  have hAuxUSum : HasRelativeScalar (physicalCorrection β a₀ a₂) cell.period
      (cellPeriodicLift cell.period cell.origin hT (fun x => ((χ.toFun x : ℝ) : ℂ) * M.val.toFun x)) :=
    NlsGge.Specification.SP04O4B.auxU_hasRelativeScalar hp hb hσ1 hσp β a₀ a₂ hS s hs₁ hs₂ χ.toFun
      χ.gevrey χ.compact cell.origin cell.period hT cell.support_in_cell L hL M.val.toFun
      (smoothPeriodic_contDiff L M) M.property cM hcM
  have hAuxUPlusHSum : HasRelativeScalar (physicalCorrection β a₀ a₂) cell.period
      (cellPeriodicLift cell.period cell.origin hT
        (fun x => ((χ.toFun x : ℝ) : ℂ) * M.val.toFun x + hcellO a L W M x)) :=
    NlsGge.Specification.SP04O4B.auxUPlusH_hasRelativeScalar hp hb hσ1 hσp β a₀ a₂ hS s hs₁ hs₂ r
      χ.toFun χ.gevrey χ.compact χ.one_near cell.origin cell.period hT cell.support_in_cell hL hAcell
      M.val.toFun (smoothPeriodic_contDiff L M) M.property cM hcM (hcellO a L W M) hh_cd hsupp (cW - cM) hch
  have hζ1 : ∀ x ∈ tsupport (hcellO a L W M), χ.toFun =ᶠ[𝓝 x] 1 := fun x hx =>
    χ.one_near x (closure_minimal hsupp isClosed_closure hx)
  have hhaux : tsupport (hcellO a L W M) ⊆ Set.Ioo cell.origin (cell.origin + cell.period) :=
    NlsGge.Specification.SP04O2B.tsupport_subset_aux_of_zeta_one χ.one_near cell.support_in_cell hsupp
  have hid := NlsGge.Specification.SP04O2C.relativeScalar_local_identity β a₀ a₂ hL M.val.toFun
    (smoothPeriodic_contDiff L M) M.property (hcellO a L W M) hh_cd hhcell' χ.toFun χ.gevrey.1 hζ1 hT
    cell.support_in_cell hhaux hUPlusHSum huSum hAuxUPlusHSum hAuxUSum
  -- from here on verbatim (FA:20661-20696)
  have hfun : (fun x => M.val.toFun x + cellPeriodicLift L a hL (hcellO a L W M) x) = W.val.toFun :=
    (funext hdec).symm
  have hzeta : (fun x => ((χ.toFun x : ℝ) : ℂ) * M.val.toFun x + hcellO a L W M x) =
      fun x => ((χ.toFun x : ℝ) : ℂ) * W.val.toFun x := by
    funext x
    by_cases hx : x ∈ closure r.interior
    · have h1 : χ.toFun x = 1 := (χ.one_near x hx).self_of_nhds
      have h2 : x ∈ Set.Ioo a (a + L) := hAint hx
      simp only [hcellO, h2, if_true, h1]
      simp
    · have h0 : hcellO a L W M x = 0 := hcellO_eq_zero_off hAint W M hv x hx
      rw [h0, add_zero]
      by_cases hc : x ∈ Set.Ioo a (a + L)
      · rw [hv x ⟨hc, hx⟩]
      · have : χ.toFun x = 0 :=
          image_eq_zero_of_notMem_tsupport (fun h => hc (hP (χ.support_subset h)))
        simp [this]
  have hζc : ContDiff ℝ ∞ (fun y => ((χ.toFun y : ℝ) : ℂ)) := Complex.ofRealCLM.contDiff.comp χ.gevrey.1
  have hgW : ContDiff ℝ ∞ (fun y => ((χ.toFun y : ℝ) : ℂ) * W.val.toFun y) := hζc.mul (smoothPeriodic_contDiff L W)
  have hgM : ContDiff ℝ ∞ (fun y => ((χ.toFun y : ℝ) : ℂ) * M.val.toFun y) := hζc.mul (smoothPeriodic_contDiff L M)
  have hsW : tsupport (fun y => ((χ.toFun y : ℝ) : ℂ) * W.val.toFun y) ⊆ Set.Ioo cell.origin (cell.origin + cell.period) :=
    (closure_mono (fun y hy => by
      intro h0
      exact hy (by simp [h0]))).trans cell.support_in_cell
  have hsM : tsupport (fun y => ((χ.toFun y : ℝ) : ℂ) * M.val.toFun y) ⊆ Set.Ioo cell.origin (cell.origin + cell.period) :=
    (closure_mono (fun y hy => by
      intro h0
      exact hy (by simp [h0]))).trans cell.support_in_cell
  have e1 := scalar_shift β a₀ a₂ cell.period hT cell.origin _ hgW hsW
  have e2 := scalar_shift β a₀ a₂ cell.period hT cell.origin _ hgM hsM
  simp only [relativeScalarOnDomain_eq_total] at hid
  rw [hfun, hzeta] at hid
  refine ⟨hfun ▸ hUPlusHSum, huSum, ?_⟩
  rw [relativeScalarOnDomain_eq_total, relativeScalarOnDomain_eq_total]
  rw [e1, e2]
  exact hid

end M4d

section M4d2
open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Probability
open NlsGge.Thermodynamic.GaussianLocalization NlsGge.Specification NlsGge.Specification.SonnetBR3
open NlsGge.Specification.SP05R1 NlsGge.Specification.SP05C2

theorem scalar_decomp_ae_signFree {p b : ℝ} (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ)
    (a₀ a₂ : ℝ) (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
    (R : CollaredRegion) (χ : R.CutoffData (sigmaStar p)) (cell : R.AuxiliaryCellData χ)
    (L : ℝ) (hL : 0 < L) (o : ℝ) (hpad : (R.paddedPatch : Set ℝ) ⊆ Set.Ioo o (o + L))
    (f : SmoothPeriodic L → ℝ)
    (hfae : ∀ᵐ u ∂(physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc L hL),
      ∃ h : HasRelativeScalar (physicalCorrection β a₀ a₂) L ((u : SmoothPeriodic L).val.toFun),
        f u = Real.exp (-relativeScalarOnDomain β a₀ a₂ L ((u : SmoothPeriodic L).val.toFun) h)) :
    ∀ᵐ u ∂(physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc L hL),
      f u = Real.exp (-(relativeScalarTotal β a₀ a₂ cell.period (FldC χ cell u) +
        Rpot hp hb β a₀ a₂ hsc R χ cell L hL (sStar p) o u)) := by
  letI : Fact (∀ ξ : ℝ, 0 < evenSeries (physicalCorrection β a₀ a₂) ξ) :=
    ⟨hsc.evenSeries_pos (lt_trans (by norm_num) hp)⟩
  obtain ⟨hs₁, hs₂⟩ := sStar_bounds hp
  have hv := condMeanS_eq_on_open p b hp hb (physicalCorrection β a₀ a₂) hsc L hL (sStar p) hs₁
    (cellExtO R.interior o L)
  have hrep := NlsGge.Signed.Periodic.ScalarLikelihood.ae_weighted_representative p b hp hb
    (physicalCorrection β a₀ a₂) hsc L hL (sStar p) hs₁
  filter_upwards [hfae, hv, hrep] with u hu hvu hcu
  obtain ⟨h, hf⟩ := hu
  obtain ⟨cW, hcWu⟩ := hcu
  obtain ⟨cM, hcM⟩ := condMeanS_coeff hp hb (physicalCorrection β a₀ a₂) hsc L hL (sStar p)
    (cellExtO R.interior o L) u
  have hcW : ∀ n, (cW : ℤ → ℂ) n = periodicFourierCoeff L u.val.toFun n := fun n => by
    rw [← hcWu]
    exact (periodicFourierCoeff_convexFieldOfCoeffs (lt_trans (by norm_num) hp) hb hsc (sStar p) hL cW n).symm
  obtain ⟨hω, hM, heq⟩ := sp04_decompP_signFree hp hb β a₀ a₂ hsc (sStar p) hs₁ hs₂ R χ cell o hL hpad u
    (condMeanS p b hp hb (physicalCorrection β a₀ a₂) hsc L hL (sStar p) (cellExtO R.interior o L) u)
    cM cW hcM hcW hvu
  have e1 := relativeScalarOnDomain_eq_total β a₀ a₂ L u.val.toFun h
  have e2 := relativeScalarOnDomain_eq_total β a₀ a₂ L u.val.toFun hω
  have e3 := relativeScalarOnDomain_eq_total β a₀ a₂ L
    (condMeanS p b hp hb (physicalCorrection β a₀ a₂) hsc L hL (sStar p) (cellExtO R.interior o L) u).val.toFun hM
  rw [e2, e3] at heq
  rw [hf, e1]
  unfold Rpot
  congr 2
  unfold FldC
  linarith [heq]

end M4d2

end NlsGge.Specification.PR08Support


/-!
review required.  Appended by `tools/build_m4e.py` to the byte-identical stage-M1+M4 file (sha 06a565e6…).
* `Rcharge j`: the exterior remainder `Q_{2j,L}(M u) − Q_{2j,T}(F_{M u})` of the level-`s` conditional mean `M`
  (pattern of `SP05C2.Rpot` FA:21344-21353, `relativeScalarTotal` → `periodCharge j`), and its `circSig`-measurability
  (copies of `FldC_measurable` FA:21542-21560 / `Rpot_measurable` FA:21562-21587, `measurable_relativeScalarTotal` →
  `measurable_periodCharge`).
* `charge_decomp_ae`: γ_{S,L}-a.s. `Q_{2j,L}(u) = Q_{2j,T}(F_u) + Rcharge j u` (from `charge_decompP` and
  `condMeanS_eq_on_open`, as in `scalar_decomp_ae`).
* `scalar_total_decomp_ae`: γ_{S,L}-a.s. `V_{W|S,L}(u) = V_{W|S,T}(F_u) + Rpot u`, the `hfae`-free form of
  `scalar_decomp_ae_signFree` (same proof; the summability witness is the one produced by `sp04_decompP_signFree`).
* `localChargeIncrement_eq_aux` (copy of `Phi_eq_aux` FA:21418-21437 for `H_j`, any weight) and `tiltedPotential_eq_aux`.
* `tilted_decomp_ae`: γ_{S,L}-a.s. `V_{W|S,L}(u) + Σθ_ℓ Q_{2j_ℓ,L}(u) = (Rpot u + Σθ_ℓ Rcharge j_ℓ u) + Φ_θ(pairOf u)`.
  Its hypotheses `hpad` (cell `(o,o+L)` contains the padded patch) and `hcellL` (`PatchInCell`) are the geometric data
  that `gk_exterior_large` supplies in `clause2_of_FP01`; no sign of `a₀, a₂` is used. ===== -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ContDiff ENNReal
noncomputable section

namespace NlsGge.Specification.PR08Support

section M4e
open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Probability NlsGge.Hierarchy.Positive
open NlsGge.Thermodynamic.GaussianLocalization NlsGge.Specification NlsGge.Specification.SonnetBR3
open NlsGge.Specification.SP05R1 NlsGge.Specification.SP05C2

local notation "CS[" R "," L "," o "]" => NlsGge.Specification.SP05C2CircCopy.circSig R L o

/-- `RQ_j(u) = Q_{2j,L}(M u) − Q_{2j,T}(F_{M u})` for the level-`s` conditional mean `M` given the open exterior of the
cell `(o, o+L)`. -/
def Rcharge {p b : ℝ} (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (a₀ a₂ : ℝ)
    (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂)) (R : CollaredRegion)
    (χ : R.CutoffData (sigmaStar p)) (cell : R.AuxiliaryCellData χ) (L : ℝ) (hL : 0 < L) (s o : ℝ) (j : ℕ)
    (u : SmoothPeriodic L) : ℝ :=
  letI : Fact (∀ ξ : ℝ, 0 < evenSeries (physicalCorrection β a₀ a₂) ξ) :=
    ⟨hsc.evenSeries_pos (lt_trans (by norm_num) hp)⟩
  periodCharge j L (condMeanS p b hp hb (physicalCorrection β a₀ a₂) hsc L hL s
      (cellExtO R.interior o L) u).val.toFun -
    periodCharge j cell.period (FldC χ cell (condMeanS p b hp hb (physicalCorrection β a₀ a₂) hsc L hL s
      (cellExtO R.interior o L) u))

theorem FldC_charge_measurable {σ : ℝ} {R : CollaredRegion} (χ : R.CutoffData σ) (cell : R.AuxiliaryCellData χ)
    (L : ℝ) (T : ℝ) (j : ℕ) :
    Measurable (fun ν : SmoothPeriodic L => periodCharge j T (FldC χ cell ν)) := by
  have hsub : tsupport χ.toFun ⊆ ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ) := by simp
  have hfun : ∀ u : SmoothLocal, (cutoffCellField ⊤ χ.toFun χ.gevrey.1 hsub cell.origin u).toFun =
      fun x => (χ.toFun (x + cell.origin) : ℂ) * u.toFun (x + cell.origin) := fun u => by
    funext x
    simp only [cutoffCellField, SmoothField.translate, cutoffPatchField, SmoothField.ofContDiff]
  have h1 := (NlsGge.Specification.measurable_periodCharge T j).comp
    ((measurable_cutoffCellField ⊤ χ.toFun χ.gevrey.1 hsub cell.origin).comp
      (measurable_subtype_coe : Measurable (Subtype.val : SmoothPeriodic L → SmoothLocal)))
  have : (fun ν : SmoothPeriodic L => periodCharge j T (FldC χ cell ν)) =
      (fun u : SmoothLocal => periodCharge j T u.toFun) ∘
        ((cutoffCellField ⊤ χ.toFun χ.gevrey.1 hsub cell.origin) ∘ (Subtype.val : SmoothPeriodic L → SmoothLocal)) := by
    funext ν
    simp only [Function.comp_apply, hfun]
    rfl
  rw [this]
  exact h1

theorem Rcharge_measurable {p b : ℝ} (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (a₀ a₂ : ℝ)
    (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂)) (R : CollaredRegion)
    (χ : R.CutoffData (sigmaStar p)) (cell : R.AuxiliaryCellData χ) (L : ℝ) (hL : 0 < L) (s o : ℝ) (j : ℕ)
    (hO : ∀ x ∈ ((cellExtO R.interior o L : TopologicalSpace.Opens ℝ) : Set ℝ),
      x ∈ Set.Ico o (o + L) ∧ x ∉ R.interior) :
    @Measurable (SmoothPeriodic L) ℝ CS[R, L, o] _
      (Rcharge hp hb β a₀ a₂ hsc R χ cell L hL s o j) := by
  letI : Fact (∀ ξ : ℝ, 0 < evenSeries (physicalCorrection β a₀ a₂) ξ) :=
    ⟨hsc.evenSeries_pos (lt_trans (by norm_num) hp)⟩
  have hle : smoothRestrictionSigma L (cellExtO R.interior o L) ≤ CS[R, L, o] :=
    (NlsGge.Specification.SP05C2CircCopy.measurable_restrict_circSig R L o _ hO).comap_le
  have hM : @Measurable (SmoothPeriodic L) (SmoothPeriodic L) CS[R, L, o] (borel (SmoothPeriodic L))
      (condMeanS p b hp hb (physicalCorrection β a₀ a₂) hsc L hL s (cellExtO R.interior o L)) :=
    (measurable_condMeanS p b hp hb (physicalCorrection β a₀ a₂) hsc L hL s (cellExtO R.interior o L)).mono hle le_rfl
  have hM' : @Measurable (SmoothPeriodic L) (SmoothPeriodic L) CS[R, L, o] Subtype.instMeasurableSpace
      (condMeanS p b hp hb (physicalCorrection β a₀ a₂) hsc L hL s (cellExtO R.interior o L)) :=
    hM.mono le_rfl (BorelSpace.measurable_eq (α := SmoothPeriodic L)).le
  have h1 : @Measurable (SmoothPeriodic L) ℝ CS[R, L, o] _ (fun u => periodCharge j L
      (condMeanS p b hp hb (physicalCorrection β a₀ a₂) hsc L hL s (cellExtO R.interior o L) u).val.toFun) :=
    ((NlsGge.Specification.measurable_periodCharge L j).comp (measurable_subtype_coe)).comp hM'
  have h2 : @Measurable (SmoothPeriodic L) ℝ CS[R, L, o] _ (fun u => periodCharge j cell.period
      (FldC χ cell (condMeanS p b hp hb (physicalCorrection β a₀ a₂) hsc L hL s (cellExtO R.interior o L) u))) :=
    (FldC_charge_measurable χ cell L cell.period j).comp hM'
  exact h1.sub h2

/-- γ_{S,L}-a.s. charge decomposition `Q_{2j,L}(u) = Q_{2j,T}(F_u) + RQ_j(u)`. -/
theorem charge_decomp_ae {p b : ℝ} (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ)
    (a₀ a₂ : ℝ) (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
    (R : CollaredRegion) (χ : R.CutoffData (sigmaStar p)) (cell : R.AuxiliaryCellData χ)
    (L : ℝ) (hL : 0 < L) (o : ℝ) (hpad : (R.paddedPatch : Set ℝ) ⊆ Set.Ioo o (o + L)) (j : ℕ) :
    ∀ᵐ u ∂(physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc L hL),
      periodCharge j L (u : SmoothPeriodic L).val.toFun =
        periodCharge j cell.period (FldC χ cell u) + Rcharge hp hb β a₀ a₂ hsc R χ cell L hL (sStar p) o j u := by
  letI : Fact (∀ ξ : ℝ, 0 < evenSeries (physicalCorrection β a₀ a₂) ξ) :=
    ⟨hsc.evenSeries_pos (lt_trans (by norm_num) hp)⟩
  obtain ⟨hs₁, -⟩ := sStar_bounds hp
  have hv := condMeanS_eq_on_open p b hp hb (physicalCorrection β a₀ a₂) hsc L hL (sStar p) hs₁
    (cellExtO R.interior o L)
  filter_upwards [hv] with u hvu
  have heq := charge_decompP R χ cell o hL hpad u
    (condMeanS p b hp hb (physicalCorrection β a₀ a₂) hsc L hL (sStar p) (cellExtO R.interior o L) u) hvu j
  unfold Rcharge
  unfold FldC
  linarith [heq]

/-- γ_{S,L}-a.s. scalar decomposition `V_{W|S,L}(u) = V_{W|S,T}(F_u) + R(u)`, no sign on `a₀, a₂` and no density. -/
theorem scalar_total_decomp_ae {p b : ℝ} (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ)
    (a₀ a₂ : ℝ) (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
    (R : CollaredRegion) (χ : R.CutoffData (sigmaStar p)) (cell : R.AuxiliaryCellData χ)
    (L : ℝ) (hL : 0 < L) (o : ℝ) (hpad : (R.paddedPatch : Set ℝ) ⊆ Set.Ioo o (o + L)) :
    ∀ᵐ u ∂(physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc L hL),
      relativeScalarTotal β a₀ a₂ L (u : SmoothPeriodic L).val.toFun =
        relativeScalarTotal β a₀ a₂ cell.period (FldC χ cell u) + Rpot hp hb β a₀ a₂ hsc R χ cell L hL (sStar p) o u := by
  letI : Fact (∀ ξ : ℝ, 0 < evenSeries (physicalCorrection β a₀ a₂) ξ) :=
    ⟨hsc.evenSeries_pos (lt_trans (by norm_num) hp)⟩
  obtain ⟨hs₁, hs₂⟩ := sStar_bounds hp
  have hv := condMeanS_eq_on_open p b hp hb (physicalCorrection β a₀ a₂) hsc L hL (sStar p) hs₁
    (cellExtO R.interior o L)
  have hrep := NlsGge.Signed.Periodic.ScalarLikelihood.ae_weighted_representative p b hp hb
    (physicalCorrection β a₀ a₂) hsc L hL (sStar p) hs₁
  filter_upwards [hv, hrep] with u hvu hcu
  obtain ⟨cW, hcWu⟩ := hcu
  obtain ⟨cM, hcM⟩ := condMeanS_coeff hp hb (physicalCorrection β a₀ a₂) hsc L hL (sStar p)
    (cellExtO R.interior o L) u
  have hcW : ∀ n, (cW : ℤ → ℂ) n = periodicFourierCoeff L u.val.toFun n := fun n => by
    rw [← hcWu]
    exact (periodicFourierCoeff_convexFieldOfCoeffs (lt_trans (by norm_num) hp) hb hsc (sStar p) hL cW n).symm
  obtain ⟨hω, hM, heq⟩ := sp04_decompP_signFree hp hb β a₀ a₂ hsc (sStar p) hs₁ hs₂ R χ cell o hL hpad u
    (condMeanS p b hp hb (physicalCorrection β a₀ a₂) hsc L hL (sStar p) (cellExtO R.interior o L) u)
    cM cW hcM hcW hvu
  have e2 := relativeScalarOnDomain_eq_total β a₀ a₂ L u.val.toFun hω
  have e3 := relativeScalarOnDomain_eq_total β a₀ a₂ L
    (condMeanS p b hp hb (physicalCorrection β a₀ a₂) hsc L hL (sStar p) (cellExtO R.interior o L) u).val.toFun hM
  rw [e2, e3] at heq
  unfold Rpot
  unfold FldC
  linarith [heq]

/-- On admissible pairs `H_j(pairOf u) = Q_{2j,T}(F_u)` (copy of `Phi_eq_aux`, any weight). -/
theorem localChargeIncrement_eq_aux (R : CollaredRegion) {σ : ℝ} (χ : R.CutoffData σ) (cell : R.AuxiliaryCellData χ)
    (w : PositiveWeight) (j : ℕ) {L : ℝ} (u : SmoothPeriodic L)
    (hadm : NlsGge.Specification.SP05G1as.pairOf R u.val ∈ R.admissibleCollarPairs χ cell w) :
    localChargeIncrement R χ cell w j (NlsGge.Specification.SP05G1as.pairOf R u.val) =
      periodCharge j cell.period (FldC χ cell u) := by
  obtain ⟨cv, hcv, hcvz⟩ := hadm
  have hz : NlsGge.Specification.SP05G1as.pairOf R u.val ∈ R.collarCompatibility :=
    NlsGge.Specification.SP05G1as.pairOf_mem_compat R u.val
  have hcv' : (⟨NlsGge.Specification.SP05G1as.pairOf R u.val, hz⟩ : R.collarCompatibility) ∈
      R.compatibleWeightedDomain χ cell.origin cell.period w := by
    have : cv = ⟨NlsGge.Specification.SP05G1as.pairOf R u.val, hz⟩ := Subtype.ext hcvz
    rw [← this]; exact hcv
  rw [localChargeIncrement_of_mem R χ cell w j _ hcv']
  congr 1
  funext x
  exact NlsGge.Specification.SP05G1as.compatibleCutoffField_pairOf R χ cell u.val x

/-- On admissible pairs `Φ_θ(pairOf u) = V_{W|S,T}(F_u) + Σθ_ℓ Q_{2j_ℓ,T}(F_u)`. -/
theorem tiltedPotential_eq_aux {p b : ℝ} (hp : 2 < p) {β : ℕ → ℝ} (a₀ a₂ : ℝ)
    (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂)) (R : CollaredRegion)
    (χ : R.CutoffData (sigmaStar p)) (cell : R.AuxiliaryCellData χ) {d : ℕ} (idx : Fin d → ℕ) (θ : Fin d → ℝ)
    {L : ℝ} (u : SmoothPeriodic L)
    (hadm : NlsGge.Specification.SP05G1as.pairOf R u.val ∈ R.admissibleCollarPairs χ cell (physicalWeight hp hsc)) :
    tiltedLocalPotential R χ cell (physicalWeight hp hsc) β a₀ a₂ idx θ (NlsGge.Specification.SP05G1as.pairOf R u.val) =
      relativeScalarTotal β a₀ a₂ cell.period (FldC χ cell u) +
        ∑ ℓ : Fin d, θ ℓ * periodCharge (idx ℓ) cell.period (FldC χ cell u) := by
  unfold tiltedLocalPotential
  rw [Phi_eq_aux hp a₀ a₂ hsc R χ cell u hadm]
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [localChargeIncrement_eq_aux R χ cell (physicalWeight hp hsc) (idx ℓ) u hadm]

/-- **Tilted decomposition** (source 06:186-198 input): γ_{S,L}-a.s.
`V_{W|S,L}(u) + Σθ_ℓ Q_{2j_ℓ,L}(u) = (R(u) + Σθ_ℓ RQ_{j_ℓ}(u)) + Φ_θ(pairOf u)`, the exterior part being
`circSig`-measurable (`Rpot_measurable`, `Rcharge_measurable`). -/
theorem tilted_decomp_ae {p b : ℝ} (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ)
    (a₀ a₂ : ℝ) (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
    (R : CollaredRegion) (χ : R.CutoffData (sigmaStar p)) (cell : R.AuxiliaryCellData χ)
    {d : ℕ} (idx : Fin d → ℕ) (θ : Fin d → ℝ)
    (L : ℝ) (hL : 0 < L) (o : ℝ) (hpad : (R.paddedPatch : Set ℝ) ⊆ Set.Ioo o (o + L))
    (hcellL : PatchInCell R.paddedPatch L) :
    ∀ᵐ u ∂(physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc L hL),
      relativeScalarTotal β a₀ a₂ L (u : SmoothPeriodic L).val.toFun +
          ∑ ℓ : Fin d, θ ℓ * periodCharge (idx ℓ) L (u : SmoothPeriodic L).val.toFun =
        (Rpot hp hb β a₀ a₂ hsc R χ cell L hL (sStar p) o u +
            ∑ ℓ : Fin d, θ ℓ * Rcharge hp hb β a₀ a₂ hsc R χ cell L hL (sStar p) o (idx ℓ) u) +
          tiltedLocalPotential R χ cell (physicalWeight hp hsc) β a₀ a₂ idx θ
            (NlsGge.Specification.SP05G1as.pairOf R u.val) := by
  have hS := scalar_total_decomp_ae hp hb β a₀ a₂ hsc R χ cell L hL o hpad
  have hQ : ∀ᵐ u ∂(physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc L hL), ∀ ℓ : Fin d,
      periodCharge (idx ℓ) L (u : SmoothPeriodic L).val.toFun =
        periodCharge (idx ℓ) cell.period (FldC χ cell u) +
          Rcharge hp hb β a₀ a₂ hsc R χ cell L hL (sStar p) o (idx ℓ) u :=
    ae_all_iff.2 fun ℓ => charge_decomp_ae hp hb β a₀ a₂ hsc R χ cell L hL o hpad (idx ℓ)
  have hadm := admissible_ae hp hb hsc R χ cell L hL hcellL
  filter_upwards [hS, hQ, hadm] with u h1 h2 h3
  rw [tiltedPotential_eq_aux hp a₀ a₂ hsc R χ cell idx θ u h3, h1]
  simp only [h2, mul_add, Finset.sum_add_distrib]
  ring

end M4e

end NlsGge.Specification.PR08Support


/-!
review required.  Appended by `tools/build_m2.py` to the byte-identical stage-M4(e) file.
"SP-01 with finite correction" (source 06:147-153, 186-198), as a re-instantiation of the GENERIC SP-01 Bayes lemmas
(`fibre_ae` FA:21614, `SP05C2P7.normalizer_pos_finite_ae` FA:20827, `SP05C2P6.density_conditioning` FA:20720,
`SP05C2P7b.real_of_enn` FA:21001) at the fixed reference `S = physicalCorrection β a₀ a₂`, potential
`Φ_θ = tiltedLocalPotential` and density `e^{-(V_{W|S,L} + Σθ_ℓ Q_{2j_ℓ,L})}`.
* `tiltedCollarKernel`, `tiltedGoodCollarSet`: `normalizedCollarKernel` / `goodCollarSet` (generic, FA:158 / KD:65)
  at `Φ_θ` (pattern of `physicalCollarKernel` FA:586 / `physicalGoodCollarSet` FA:619).
* `tilted_circle_identity`: copy-and-adapt of `SP05C2.clause2_of_FP01` (FA:21643-21775).  ∃ L₀ BEFORE ∀ θ
  (`L₀ = T₀ + 1` from `gk_exterior_large`, Gaussian only).  The law is any finite `μ = c • γ_{S,L}.withDensity F_θ`
  (the literal form of `finiteTiltLaw'`); the FP-01 density step (`fp09_density_form`) is replaced by this literal
  form, `scalar_decomp_ae`/`Phi_eq_aux` by `tilted_decomp_ae` (stage M4e), `hFfin` (∫ F_θ dγ < ∞) is an explicit
  hypothesis realized in assembly by `fixedReferencePartition_lt_top` (p4-tiltZ/TiltZFinite.lean:30).  No sign of
  `a₀, a₂`, no admissibility of `β`, no FP-01.
* `tilted_gaussian_good_ae_large`, `tilted_gaussCollarLaw_good_compl`, `tilted_good_full`: copies of
  `SP01CL15.gaussian_good_ae_large` (FA:22941-23024), `gaussCollarLaw_good_compl` (FA:23037-23054),
  `good_full_of_FP01` (FA:23057-23067) for the tilted good set at one fixed θ (the θ-independent set is PR-08's own
  rational-vertex step).  `tiltedGood_normalizer`: on the good set `0 < Z_θ < ∞`. ===== -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ContDiff ENNReal
noncomputable section

namespace NlsGge.Specification.PR08Support

section M2
open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Probability NlsGge.Hierarchy.Positive
open NlsGge.Specification NlsGge.Specification.SonnetBR3 NlsGge.Specification.SP05R1 NlsGge.Specification.SP05C2
open NlsGge.Specification.SP01R4

local notation "CS[" R "," L "," o "]" => NlsGge.Specification.SP05C2CircCopy.circSig R L o

/-- The tilted density `e^{-(V_{W|S,L}(u) + Σθ_ℓ Q_{2j_ℓ,L}(u))}` on the circle of length `L`. -/
def tiltedDensity (β : ℕ → ℝ) (a₀ a₂ : ℝ) {d : ℕ} (idx : Fin d → ℕ) (θ : Fin d → ℝ) (L : ℝ)
    (u : SmoothPeriodic L) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(relativeScalarTotal β a₀ a₂ L u.val.toFun +
    ∑ ℓ : Fin d, θ ℓ * periodCharge (idx ℓ) L u.val.toFun)))

theorem measurable_tiltedDensity (β : ℕ → ℝ) (a₀ a₂ : ℝ) {d : ℕ} (idx : Fin d → ℕ) (θ : Fin d → ℝ) (L : ℝ) :
    Measurable (tiltedDensity β a₀ a₂ idx θ L) := by
  have hV : Measurable (fun u : SmoothPeriodic L => relativeScalarTotal β a₀ a₂ L u.val.toFun) :=
    (measurable_relativeScalarTotal β a₀ a₂ L).comp measurable_subtype_coe
  have hQ : Measurable (fun u : SmoothPeriodic L => ∑ ℓ : Fin d, θ ℓ * periodCharge (idx ℓ) L u.val.toFun) :=
    Finset.measurable_sum _ fun ℓ _ =>
      measurable_const.mul ((NlsGge.Specification.measurable_periodCharge L (idx ℓ)).comp measurable_subtype_coe)
  exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hV.add hQ).neg)

/-- The S-relative tilted collar kernel `K_θ = (Z_θ)^{-1} q_A(c,·).withDensity e^{-Φ_θ(c,·)}` on good collars. -/
def tiltedCollarKernel {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {β : ℕ → ℝ} {a₀ a₂ : ℝ}
    (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂)) (r : CollaredRegion)
    (χ : r.CutoffData (sigmaStar p)) (cell : r.AuxiliaryCellData χ) {d : ℕ} (idx : Fin d → ℕ) (θ : Fin d → ℝ) :
    Kernel (SmoothField r.collarPatch) (SmoothField r.interiorPatch) :=
  normalizedCollarKernel (gaussianCollarKernel hp hb hsc r)
    (fun c v => tiltedLocalPotential r χ cell (physicalWeight hp hsc) β a₀ a₂ idx θ (c, v))
    (measurable_tiltedLocalPotential r χ cell (physicalWeight hp hsc) β a₀ a₂ idx θ)
    (r.admissibleCollarPairs χ cell (physicalWeight hp hsc))
    (r.measurableSet_admissibleCollarPairs χ cell (physicalWeight hp hsc))
    (fun _ => Set.univ) (fun _ => MeasurableSet.univ) (zeroSmoothField r.interiorPatch)

instance tiltedCollarKernel_isMarkov {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {β : ℕ → ℝ} {a₀ a₂ : ℝ}
    (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂)) (r : CollaredRegion)
    (χ : r.CutoffData (sigmaStar p)) (cell : r.AuxiliaryCellData χ) {d : ℕ} (idx : Fin d → ℕ) (θ : Fin d → ℝ) :
    IsMarkovKernel (tiltedCollarKernel hp hb hsc r χ cell idx θ) :=
  normalizedCollarKernel_isMarkov _ _ _ _ _ _ _ _

/-- The good collar set of the tilted kernel at `θ`. -/
def tiltedGoodCollarSet {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {β : ℕ → ℝ} {a₀ a₂ : ℝ}
    (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂)) (r : CollaredRegion)
    (χ : r.CutoffData (sigmaStar p)) (cell : r.AuxiliaryCellData χ) {d : ℕ} (idx : Fin d → ℕ) (θ : Fin d → ℝ) :
    Set (SmoothField r.collarPatch) :=
  goodCollarSet (gaussianCollarKernel hp hb hsc r)
    (fun c v => tiltedLocalPotential r χ cell (physicalWeight hp hsc) β a₀ a₂ idx θ (c, v))
    (r.admissibleCollarPairs χ cell (physicalWeight hp hsc)) (fun _ => Set.univ)

theorem measurableSet_tiltedGood {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {β : ℕ → ℝ} {a₀ a₂ : ℝ}
    (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂)) (R : CollaredRegion)
    (χ : R.CutoffData (sigmaStar p)) (cell : R.AuxiliaryCellData χ) {d : ℕ} (idx : Fin d → ℕ) (θ : Fin d → ℝ) :
    MeasurableSet (tiltedGoodCollarSet hp hb hsc R χ cell idx θ) :=
  measurableSet_goodCollarSet' (gaussianCollarKernel hp hb hsc R)
    (fun c v => tiltedLocalPotential R χ cell (physicalWeight hp hsc) β a₀ a₂ idx θ (c, v))
    (measurable_tiltedLocalPotential R χ cell (physicalWeight hp hsc) β a₀ a₂ idx θ) _
    (R.measurableSet_admissibleCollarPairs χ cell (physicalWeight hp hsc)) _ (fun _ => MeasurableSet.univ)

/-- On the tilted good set the normalizer is positive and finite and the kernel is the normalized tilted measure. -/
theorem tiltedGood_normalizer {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {β : ℕ → ℝ} {a₀ a₂ : ℝ}
    (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂)) (R : CollaredRegion)
    (χ : R.CutoffData (sigmaStar p)) (cell : R.AuxiliaryCellData χ) {d : ℕ} (idx : Fin d → ℕ) (θ : Fin d → ℝ)
    (c : SmoothField R.collarPatch) (hc : c ∈ tiltedGoodCollarSet hp hb hsc R χ cell idx θ) :
    0 < collarNormalizer (gaussianCollarKernel hp hb hsc R)
        (fun (c : SmoothField R.collarPatch) (v : SmoothField R.interiorPatch) =>
          tiltedLocalPotential R χ cell (physicalWeight hp hsc) β a₀ a₂ idx θ (c, v)) c ∧
      collarNormalizer (gaussianCollarKernel hp hb hsc R)
        (fun (c : SmoothField R.collarPatch) (v : SmoothField R.interiorPatch) =>
          tiltedLocalPotential R χ cell (physicalWeight hp hsc) β a₀ a₂ idx θ (c, v)) c < ⊤ ∧
      tiltedCollarKernel hp hb hsc R χ cell idx θ c =
        (collarNormalizer (gaussianCollarKernel hp hb hsc R)
          (fun (c : SmoothField R.collarPatch) (v : SmoothField R.interiorPatch) =>
            tiltedLocalPotential R χ cell (physicalWeight hp hsc) β a₀ a₂ idx θ (c, v)) c)⁻¹ •
          ((gaussianCollarKernel hp hb hsc R) c).withDensity (collarWeight
            (fun (c : SmoothField R.collarPatch) (v : SmoothField R.interiorPatch) =>
              tiltedLocalPotential R χ cell (physicalWeight hp hsc) β a₀ a₂ idx θ (c, v)) c) := by
  refine ⟨hc.2.1, hc.2.2.1, ?_⟩
  exact normalizedCollarMeasure_of_good _ _ _ _ _ hc

/-- Common data of the circle at `L`, cell `(o, o+L)`: the a.s. density factorization
`F_θ = e^{-R_θ} · w_θ(collar, interior)` with `R_θ = R + Σθ_ℓ RQ_{j_ℓ}` exterior-measurable. -/
theorem tilted_density_factor {p b : ℝ} (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (a₀ a₂ : ℝ)
    (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
    (R : CollaredRegion) (χ : R.CutoffData (sigmaStar p)) (cell : R.AuxiliaryCellData χ)
    {d : ℕ} (idx : Fin d → ℕ) (θ : Fin d → ℝ)
    (L : ℝ) (hL : 0 < L) (o : ℝ) (hpad : (R.paddedPatch : Set ℝ) ⊆ Set.Ioo o (o + L))
    (hcellL : PatchInCell R.paddedPatch L) :
    tiltedDensity β a₀ a₂ idx θ L =ᵐ[physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc L hL]
      fun u => ENNReal.ofReal (Real.exp (-(Rpot hp hb β a₀ a₂ hsc R χ cell L hL (sStar p) o u +
          ∑ ℓ : Fin d, θ ℓ * Rcharge hp hb β a₀ a₂ hsc R χ cell L hL (sStar p) o (idx ℓ) u))) *
        collarWeight (fun (c : SmoothField R.collarPatch) (v : SmoothField R.interiorPatch) =>
          tiltedLocalPotential R χ cell (physicalWeight hp hsc) β a₀ a₂ idx θ (c, v))
          (SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u.val)
          (SmoothField.restrict (le_top : R.interiorPatch ≤ ⊤) u.val) := by
  filter_upwards [tilted_decomp_ae hp hb β a₀ a₂ hsc R χ cell idx θ L hL o hpad hcellL] with u h1
  show _ = _ * ENNReal.ofReal (Real.exp (-tiltedLocalPotential R χ cell (physicalWeight hp hsc) β a₀ a₂ idx θ
      (NlsGge.Specification.SP05G1as.pairOf R u.val)))
  unfold tiltedDensity
  rw [h1, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  ring

theorem tilted_exterior_measurable {p b : ℝ} (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (a₀ a₂ : ℝ)
    (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
    (R : CollaredRegion) (χ : R.CutoffData (sigmaStar p)) (cell : R.AuxiliaryCellData χ)
    {d : ℕ} (idx : Fin d → ℕ) (θ : Fin d → ℝ) (L : ℝ) (hL : 0 < L) (o : ℝ)
    (hO : ∀ x ∈ ((cellExtO R.interior o L : TopologicalSpace.Opens ℝ) : Set ℝ),
      x ∈ Set.Ico o (o + L) ∧ x ∉ R.interior) :
    @Measurable (SmoothPeriodic L) ℝ CS[R, L, o] _ (fun u => Rpot hp hb β a₀ a₂ hsc R χ cell L hL (sStar p) o u +
      ∑ ℓ : Fin d, θ ℓ * Rcharge hp hb β a₀ a₂ hsc R χ cell L hL (sStar p) o (idx ℓ) u) := by
  have h1 := Rpot_measurable hp hb β a₀ a₂ hsc R χ cell L hL (sStar p) o hO
  have h2 : @Measurable (SmoothPeriodic L) ℝ CS[R, L, o] _
      (fun u => ∑ ℓ : Fin d, θ ℓ * Rcharge hp hb β a₀ a₂ hsc R χ cell L hL (sStar p) o (idx ℓ) u) :=
    Finset.measurable_sum (m := CS[R, L, o]) _ fun ℓ _ =>
      measurable_const.mul (Rcharge_measurable hp hb β a₀ a₂ hsc R χ cell L hL (sStar p) o (idx ℓ) hO)
  exact h1.add h2

/-- **SP-01 clause (2) with finite correction** (source 06:186-198): one threshold `L₀` for all `θ`; for every
`L ≥ L₀`, every cell `(o, o+L)` containing the padded patch and every finite law `μ = c • γ_{S,L}.withDensity F_θ`
(with `∫ F_θ dγ_{S,L} < ∞`), the tilted kernel is a version of the conditional law of the interior given the
circle exterior of the region. -/
theorem tilted_circle_identity {p b : ℝ} (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (a₀ a₂ : ℝ)
    (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
    (R : CollaredRegion) (χ : R.CutoffData (sigmaStar p)) (cell : R.AuxiliaryCellData χ)
    {d : ℕ} (idx : Fin d → ℕ) :
    ∃ L₀ : ℝ, ∀ θ : Fin d → ℝ, ∀ (L : ℝ) (hL : 0 < L), L₀ ≤ L → ∀ o : ℝ,
      (R.paddedPatch : Set ℝ) ⊆ Set.Ioo o (o + L) →
      ∫⁻ u, tiltedDensity β a₀ a₂ idx θ L u ∂(physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc L hL) < ⊤ →
      ∀ (μ : Measure (SmoothPeriodic L)) [IsFiniteMeasure μ] (c : ℝ≥0∞),
        μ = c • (physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc L hL).withDensity
          (tiltedDensity β a₀ a₂ idx θ L) →
      ∀ f : SmoothField R.interiorPatch → ℝ, Measurable f → (∃ C : ℝ, ∀ v, ‖f v‖ ≤ C) →
      ∀ g : SmoothPeriodic L → ℝ, @Measurable (SmoothPeriodic L) ℝ CS[R, L, o] _ g → (∃ C : ℝ, ∀ u, ‖g u‖ ≤ C) →
        ∫ u, g u * f (SmoothField.restrict (le_top : R.interiorPatch ≤ ⊤) u.val) ∂μ =
          ∫ u, g u * (∫ v, f v ∂(tiltedCollarKernel hp hb hsc R χ cell idx θ
            (SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u.val))) ∂μ := by
  obtain ⟨T₀, hT₀, hTk⟩ := NlsGge.Specification.SP05B5.gk_exterior_large hp hb hsc R
  refine ⟨T₀ + 1, fun θ L hL hLL o hpad hFfin μ _ c hμeq f hf hfb g hg hgb => ?_⟩
  obtain ⟨hcellL, hE⟩ := hTk L hL (by linarith)
  haveI hγprob : IsProbabilityMeasure (physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc L hL) :=
    (physicalGaussianLaw_characterization p b hp hb _ hsc L hL).1
  have hpc : (R.paddedPatch : Set ℝ) ⊆ Set.Ioo (-(L / 2)) (L / 2) := subset_closure.trans hcellL
  have hmle : CS[R, L, o] ≤ NlsGge.Specification.SP05B5.circExt R L :=
    circSig_le_circExt R L o hL hpad hpc
  have hmle' : CS[R, L, o] ≤ (inferInstance : MeasurableSpace (SmoothPeriodic L)) :=
    hmle.trans (NlsGge.Specification.SP05B5.circExt_le R L)
  have hOcell : ∀ x ∈ ((cellExtO R.interior o L : TopologicalSpace.Opens ℝ) : Set ℝ),
      x ∈ Set.Ico o (o + L) ∧ x ∉ R.interior := fun x hx =>
    ⟨Set.Ioo_subset_Ico_self hx.1, fun hi => hx.2 (subset_closure hi)⟩
  have hOcol : ∀ x ∈ ((R.collarPatch : TopologicalSpace.Opens ℝ) : Set ℝ),
      x ∈ Set.Ico o (o + L) ∧ x ∉ R.interior := fun x hx =>
    ⟨Set.Ioo_subset_Ico_self (hpad (SetLike.coe_subset_coe.mpr R.collars_subset_padded hx)),
      fun hi => (NlsGge.Specification.SP05G4.collarPatch_le_exteriorPatch R hx) (subset_closure hi)⟩
  have hfm := measurable_tiltedDensity β a₀ a₂ idx θ L
  have hX : Measurable fun u : SmoothPeriodic L => SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u.val :=
    (measurable_restrict_collar R).comp measurable_subtype_coe
  have hY : Measurable fun u : SmoothPeriodic L => SmoothField.restrict (le_top : R.interiorPatch ≤ ⊤) u.val :=
    (NlsGge.InfiniteVolume.smooth_structure_maps_measurable.1 (le_top : R.interiorPatch ≤ ⊤)).comp
      measurable_subtype_coe
  have hXm : @Measurable (SmoothPeriodic L) _ CS[R, L, o] _
      (fun u : SmoothPeriodic L => SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u.val) :=
    NlsGge.Specification.SP05C2CircCopy.measurable_restrict_circSig R L o R.collarPatch hOcol
  have hE' : ∀ E : Set (SmoothPeriodic L), MeasurableSet[CS[R, L, o]] E → ∀ D, MeasurableSet D →
      physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc L hL
        (E ∩ (fun u : SmoothPeriodic L => SmoothField.restrict (le_top : R.interiorPatch ≤ ⊤) u.val) ⁻¹' D) =
      ∫⁻ u in E, gaussianCollarKernel hp hb hsc R
        (SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u.val) D
        ∂(physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc L hL) :=
    fun E hEm D hD => hE E (hmle E hEm) D hD
  have hΦ : Measurable (Function.uncurry fun (c : SmoothField R.collarPatch) (v : SmoothField R.interiorPatch) =>
      tiltedLocalPotential R χ cell (physicalWeight hp hsc) β a₀ a₂ idx θ (c, v)) :=
    measurable_tiltedLocalPotential R χ cell (physicalWeight hp hsc) β a₀ a₂ idx θ
  have hRm := tilted_exterior_measurable hp hb β a₀ a₂ hsc R χ cell idx θ L hL o hOcell
  have hadm := admissible_ae hp hb hsc R χ cell L hL hcellL
  have hFw := tilted_density_factor hp hb β a₀ a₂ hsc R χ cell idx θ L hL o hpad hcellL
  have hFpos : ∀ᵐ u ∂(physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc L hL),
      0 < tiltedDensity β a₀ a₂ idx θ L u :=
    Filter.Eventually.of_forall fun u => ENNReal.ofReal_pos.2 (Real.exp_pos _)
  have hfib := fibre_ae CS[R, L, o] hmle' _ _ hX hXm _ hY _ hE'
    (R.admissibleCollarPairs χ cell (physicalWeight hp hsc))
    (R.measurableSet_admissibleCollarPairs χ cell (physicalWeight hp hsc)) hadm
  have hnorm := NlsGge.Specification.SP05C2P7.normalizer_pos_finite_ae CS[R, L, o] hmle' _ _ hX hXm _ hY _ hE'
    (fun (c : SmoothField R.collarPatch) (v : SmoothField R.interiorPatch) =>
      tiltedLocalPotential R χ cell (physicalWeight hp hsc) β a₀ a₂ idx θ (c, v)) hΦ _ hRm _ hfm hFw hFpos hFfin
  have hgood : ∀ᵐ u ∂(physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc L hL),
      SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u.val ∈ tiltedGoodCollarSet hp hb hsc R χ cell idx θ := by
    filter_upwards [hfib, hnorm] with u h1 h2
    simp only [tiltedGoodCollarSet, goodCollarSet, Set.mem_setOf_eq, Set.mem_univ, implies_true, and_true]
    exact ⟨h1, h2.1, h2.2⟩
  have hKg := tiltedGood_normalizer hp hb hsc R χ cell idx θ
  have hid : ∀ G₀ : SmoothPeriodic L → ℝ≥0∞, Measurable[CS[R, L, o]] G₀ → ∀ T₀ : SmoothField R.interiorPatch → ℝ≥0∞,
      Measurable T₀ →
      ∫⁻ u, G₀ u * T₀ (SmoothField.restrict (le_top : R.interiorPatch ≤ ⊤) u.val) ∂μ =
        ∫⁻ u, G₀ u * (∫⁻ v, T₀ v ∂(tiltedCollarKernel hp hb hsc R χ cell idx θ
          (SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u.val))) ∂μ := by
    intro G₀ hG T₀ hT
    rw [hμeq, lintegral_smul_measure, lintegral_smul_measure]
    congr 1
    exact NlsGge.Specification.SP05C2P6.density_conditioning CS[R, L, o] hmle' _ _ hX hXm _ hY _ hE' _ hΦ _ hRm
      _ hfm hFw _ _ hKg hgood G₀ hG T₀ hT
  obtain ⟨Cf, hCf⟩ := hfb
  obtain ⟨Cg, hCg⟩ := hgb
  exact NlsGge.Specification.SP05C2P7b.real_of_enn CS[R, L, o] hmle' μ _ hX _ hY _ hid g hg Cg
    (fun u => by rw [← Real.norm_eq_abs]; exact hCg u) f hf Cf (fun v => by rw [← Real.norm_eq_abs]; exact hCf v)

/-- At one large centered circle the Gaussian collar is a.s. tilted-good (copy of `gaussian_good_ae_large`). -/
theorem tilted_gaussian_good_ae_large {p b : ℝ} (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (a₀ a₂ : ℝ)
    (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
    (R : CollaredRegion) (χ : R.CutoffData (sigmaStar p)) (cell : R.AuxiliaryCellData χ)
    {d : ℕ} (idx : Fin d → ℕ) (θ : Fin d → ℝ)
    (hFfin : ∀ (L : ℝ) (hL : 0 < L),
      ∫⁻ u, tiltedDensity β a₀ a₂ idx θ L u ∂(physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc L hL) < ⊤) :
    ∃ (L : ℝ) (hL : 0 < L), PatchInCell R.paddedPatch L ∧
      ∀ᵐ u ∂(physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc L hL),
        SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u.val ∈ tiltedGoodCollarSet hp hb hsc R χ cell idx θ := by
  obtain ⟨T₀, hT₀, hTk⟩ := NlsGge.Specification.SP05B5.gk_exterior_large hp hb hsc R
  have hL : 0 < T₀ + 1 := by linarith
  refine ⟨T₀ + 1, hL, ?_⟩
  obtain ⟨hcellL, hE⟩ := hTk (T₀ + 1) hL (by linarith)
  refine ⟨hcellL, ?_⟩
  set L : ℝ := T₀ + 1 with hLdef
  set o : ℝ := -(L / 2) with ho
  have hpc : (R.paddedPatch : Set ℝ) ⊆ Set.Ioo (-(L / 2)) (L / 2) := subset_closure.trans hcellL
  have hpad : (R.paddedPatch : Set ℝ) ⊆ Set.Ioo o (o + L) := by
    have h2 : o + L = L / 2 := by rw [ho]; ring
    rw [h2]
    exact hpc
  haveI hγprob : IsProbabilityMeasure (physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc L hL) :=
    (physicalGaussianLaw_characterization p b hp hb _ hsc L hL).1
  have hmle : CS[R, L, o] ≤ NlsGge.Specification.SP05B5.circExt R L :=
    NlsGge.Specification.SP05C2.circSig_le_circExt R L o hL hpad hpc
  have hmle' : CS[R, L, o] ≤ (inferInstance : MeasurableSpace (SmoothPeriodic L)) :=
    hmle.trans (NlsGge.Specification.SP05B5.circExt_le R L)
  have hOcell : ∀ x ∈ ((cellExtO R.interior o L : TopologicalSpace.Opens ℝ) : Set ℝ),
      x ∈ Set.Ico o (o + L) ∧ x ∉ R.interior := fun x hx =>
    ⟨Set.Ioo_subset_Ico_self hx.1, fun hi => hx.2 (subset_closure hi)⟩
  have hOcol : ∀ x ∈ ((R.collarPatch : TopologicalSpace.Opens ℝ) : Set ℝ),
      x ∈ Set.Ico o (o + L) ∧ x ∉ R.interior := fun x hx =>
    ⟨Set.Ioo_subset_Ico_self (hpad (SetLike.coe_subset_coe.mpr R.collars_subset_padded hx)),
      fun hi => (NlsGge.Specification.SP05G4.collarPatch_le_exteriorPatch R hx) (subset_closure hi)⟩
  have hfm := measurable_tiltedDensity β a₀ a₂ idx θ L
  have hX : Measurable fun u : SmoothPeriodic L => SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u.val :=
    (measurable_restrict_collar R).comp measurable_subtype_coe
  have hY : Measurable fun u : SmoothPeriodic L => SmoothField.restrict (le_top : R.interiorPatch ≤ ⊤) u.val :=
    (NlsGge.InfiniteVolume.smooth_structure_maps_measurable.1 (le_top : R.interiorPatch ≤ ⊤)).comp
      measurable_subtype_coe
  have hXm : @Measurable (SmoothPeriodic L) _ CS[R, L, o] _
      (fun u : SmoothPeriodic L => SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u.val) :=
    NlsGge.Specification.SP05C2CircCopy.measurable_restrict_circSig R L o R.collarPatch hOcol
  have hE' : ∀ E : Set (SmoothPeriodic L), MeasurableSet[CS[R, L, o]] E → ∀ D, MeasurableSet D →
      physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc L hL
        (E ∩ (fun u : SmoothPeriodic L => SmoothField.restrict (le_top : R.interiorPatch ≤ ⊤) u.val) ⁻¹' D) =
      ∫⁻ u in E, gaussianCollarKernel hp hb hsc R
        (SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u.val) D
        ∂(physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc L hL) :=
    fun E hEm D hD => hE E (hmle E hEm) D hD
  have hΦ : Measurable (Function.uncurry fun (c : SmoothField R.collarPatch) (v : SmoothField R.interiorPatch) =>
      tiltedLocalPotential R χ cell (physicalWeight hp hsc) β a₀ a₂ idx θ (c, v)) :=
    measurable_tiltedLocalPotential R χ cell (physicalWeight hp hsc) β a₀ a₂ idx θ
  have hRm := tilted_exterior_measurable hp hb β a₀ a₂ hsc R χ cell idx θ L hL o hOcell
  have hadm := admissible_ae hp hb hsc R χ cell L hL hcellL
  have hFw := tilted_density_factor hp hb β a₀ a₂ hsc R χ cell idx θ L hL o hpad hcellL
  have hFpos : ∀ᵐ u ∂(physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc L hL),
      0 < tiltedDensity β a₀ a₂ idx θ L u :=
    Filter.Eventually.of_forall fun u => ENNReal.ofReal_pos.2 (Real.exp_pos _)
  have hfib := fibre_ae CS[R, L, o] hmle' _ _ hX hXm _ hY _ hE'
    (R.admissibleCollarPairs χ cell (physicalWeight hp hsc))
    (R.measurableSet_admissibleCollarPairs χ cell (physicalWeight hp hsc)) hadm
  have hnorm := NlsGge.Specification.SP05C2P7.normalizer_pos_finite_ae CS[R, L, o] hmle' _ _ hX hXm _ hY _ hE'
    (fun (c : SmoothField R.collarPatch) (v : SmoothField R.interiorPatch) =>
      tiltedLocalPotential R χ cell (physicalWeight hp hsc) β a₀ a₂ idx θ (c, v)) hΦ _ hRm _ hfm hFw hFpos
    (hFfin L hL)
  filter_upwards [hfib, hnorm] with u h1 h2
  simp only [tiltedGoodCollarSet, goodCollarSet, Set.mem_setOf_eq, Set.mem_univ, implies_true, and_true]
  exact ⟨h1, h2.1, h2.2⟩

/-- The canonical-period reference collar law gives the complement of the tilted good set measure zero
(copy of `gaussCollarLaw_good_compl`). -/
theorem tilted_gaussCollarLaw_good_compl {p b : ℝ} (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (a₀ a₂ : ℝ)
    (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
    (R : CollaredRegion) (χ : R.CutoffData (sigmaStar p)) (cell : R.AuxiliaryCellData χ)
    {d : ℕ} (idx : Fin d → ℕ) (θ : Fin d → ℝ)
    (hFfin : ∀ (L : ℝ) (hL : 0 < L),
      ∫⁻ u, tiltedDensity β a₀ a₂ idx θ L u ∂(physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc L hL) < ⊤) :
    NlsGge.Specification.SP05GoodCollar.gaussCollarLaw hp hb hsc R
      (tiltedGoodCollarSet hp hb hsc R χ cell idx θ)ᶜ = 0 := by
  obtain ⟨L, hL, hcell, hae⟩ := tilted_gaussian_good_ae_large hp hb β a₀ a₂ hsc R χ cell idx θ hFfin
  have hGm := measurableSet_tiltedGood hp hb hsc R χ cell idx θ
  have hXL : Measurable (NlsGge.SP03.T27.collarObs R L) := NlsGge.SP03.T27.measurable_collarObs R L
  have h1 : ((physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc L hL).map
      (NlsGge.SP03.T27.collarObs R L)) (tiltedGoodCollarSet hp hb hsc R χ cell idx θ)ᶜ = 0 := by
    rw [Measure.map_apply hXL hGm.compl]
    exact ae_iff.1 hae
  have hcan := patchInCell_canonicalPatchPeriod R.paddedPatch (NlsGge.Specification.SP05M2.isBounded_padded R)
  have hac := NlsGge.SP03.SolInterimIntegration.collar_marginal_ac p b hp hb _ hsc R
    (canonicalPatchPeriod R.paddedPatch) L (canonicalPatchPeriod_pos R.paddedPatch) hL hcan hcell
  exact hac h1

/-- Every law of the common local S-Gaussian class gives the complement of the tilted good collar set measure zero
(copy of `good_full_of_FP01`). -/
theorem tilted_good_full {p b : ℝ} (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (a₀ a₂ : ℝ)
    (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
    (R : CollaredRegion) (χ : R.CutoffData (sigmaStar p)) (cell : R.AuxiliaryCellData χ)
    {d : ℕ} (idx : Fin d → ℕ) (θ : Fin d → ℝ)
    (hFfin : ∀ (L : ℝ) (hL : 0 < L),
      ∫⁻ u, tiltedDensity β a₀ a₂ idx θ L u ∂(physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc L hL) < ⊤)
    (P : Measure SmoothLocal) (hP : CommonLocalGaussianClass hp hb hsc P) :
    P ((SmoothField.restrict (le_top : R.collarPatch ≤ ⊤)) ⁻¹'
      (tiltedGoodCollarSet hp hb hsc R χ cell idx θ)ᶜ) = 0 := by
  have hGm := measurableSet_tiltedGood hp hb hsc R χ cell idx θ
  have h2 := tilted_gaussCollarLaw_good_compl hp hb β a₀ a₂ hsc R χ cell idx θ hFfin
  have h3 := NlsGge.Specification.SP05GoodCollar.collarLaw_ac hp hb hsc R P hP.2 h2
  rwa [Measure.map_apply (SmoothField.continuous_restrict _).measurable hGm.compl] at h3

end M2

end NlsGge.Specification.PR08Support


-- ===== INLINE p4-pr07/d29s1/PR07SupportFN.lean 82073dc670657ae9794369499aa538bd04aeafb5d4ea6211f8a2e9ae422152ce =====

/-!
ball bounds (supporting lemmas of PR-07, namespace `PR07Support`).
Source 06_pressure_parameters.tex:79-95 (eq. pressure-local-parameter-potential): the relative local potential at θ is
Φ_{W,A} + Σ_ℓ θ_ℓ Q_{2j_ℓ,T_A}; "each additional full charge and its derivative are bounded on norm balls ...
boundedness of θ makes both bounds common on K".
The Q_j ball-bound question (j ≥ 2) is SETTLED without a new analytic estimate: on the weighted circle the full charge
splits EXACTLY as `Q_{j,T}(u_c) = R_{j,T}(c) + ∫₀ᵀ|u_c^{(j)}|²` (`chargeCirc_split`, definitional), where
* `R_{j,T} = remainderOn` is FP-10 clause (3) (`G3.summed_contDiff_bounds`, FA) with the single-coefficient sequence
  e_j (majorant e_j ≤ ω_j⁻¹ ω_i), and
* `∫|u^{(j)}|² = G3.qForm j` is the bounded real quadratic form `G3.qBil … j` (`G3.qForm_eq`, `G3.quad_bounds`, FA),
  defined for EVERY order j.
Bounds then add: Fcirc (FA `G3.Fcirc_contDiff_bounds`) + Σ_ℓ |θ_ℓ| (R + q bounds), uniform for |θ_ℓ| ≤ Θ; the product
version copies FA `SP05M1k.hBd_uniform` (finitely many reference periods) with `SP05M1b.ball_bounds_sum`. -/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Specification.PR07Support

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ContDiff
open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Specification
open NlsGge.Specification.SP05R1 NlsGge.Specification.SonnetBR3 NlsGge.Specification.SP05G4
open NlsGge.Specification.SP05Cond NlsGge.Specification.SP05M1c
open NlsGge.Signed.Periodic.CP7FP10Probe NlsGge.Hierarchy.Positive

section Circle

variable {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {β : ℕ → ℝ} {a₀ a₂ : ℝ}
  (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂)) (s : ℝ)

/-- the weighted circle `X_{S,s,T}` -/
abbrev WC (T : ℝ) : Type := WeightedCircle (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s) T

/-- the full charge `Q_{j,T}` of the Fourier-series field of a point of the weighted circle -/
def chargeCirc (T : ℝ) (j : ℕ) (c : WC hp hsc s T) : ℝ :=
  periodCharge j T (fourierSeriesTsum T (c : ℤ → ℂ))

/-- exact split `Q_{j,T} = R_{j,T} + ∫|u^{(j)}|²` (DEF-SPECTRAL-REMAINDER) -/
theorem chargeCirc_split (T : ℝ) (j : ℕ) (c : WC hp hsc s T) :
    chargeCirc hp hsc s T j c =
      remainderOn (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s) T j c +
        G3.qForm (lt_trans (by norm_num) hp) hsc s j c := by
  unfold chargeCirc remainderOn scalarRemainder G3.qForm
  ring

include hb in
/-- FP-10 clause (3) for one remainder `R_{j,T}` -/
theorem remainderOn_contDiff_bounds (hs₁ : 1 / 2 < s) (hs₂ : s < 1 - 1 / p) {T : ℝ} (hT : 1 ≤ T) (j : ℕ) :
    ContDiff ℝ 1 (remainderOn (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s) T j) ∧
    ∀ M : ℝ, ∃ K : ℝ, ∀ c : WC hp hsc s T, ‖c‖ ≤ M →
      |remainderOn (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s) T j c| ≤ K ∧
      ‖fderiv ℝ (remainderOn (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s) T j) c‖ ≤ K := by
  let e : ℕ → ℝ := fun i => if i = j then 1 else 0
  have he0 : ∀ i, 0 ≤ e i := fun i => by simp only [e]; split_ifs <;> norm_num
  have hfw : 0 < factorialWeight p b j := factorialWeight_pos (p := p) hb j
  have heB : ∀ i, e i ≤ (factorialWeight p b j)⁻¹ * factorialWeight p b i := fun i => by
    simp only [e]
    split_ifs with h
    · subst h; rw [inv_mul_cancel₀ hfw.ne']
    · exact mul_nonneg (inv_nonneg.mpr hfw.le) (factorialWeight_pos (p := p) hb i).le
  have heabs : ∀ i, |e i| ≤ e i := fun i => (abs_of_nonneg (he0 i)).le
  have hsum : summedRemainder (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s) T e =
      remainderOn (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s) T j := by
    funext c
    unfold summedRemainder
    rw [tsum_eq_single j (fun i hi => by simp [e, hi])]
    simp [e]
  have h := G3.summed_contDiff_bounds hp hb hsc s hs₁ hs₂ hT he0 heB heabs
  rw [hsum] at h
  exact h

include hb in
/-- the quadratic part `∫|u^{(j)}|²` for every order `j` -/
theorem qForm_contDiff_bounds {T : ℝ} (hT : 1 ≤ T) (j : ℕ) :
    ContDiff ℝ 1 (G3.qForm (lt_trans (by norm_num) hp) hsc s j : WC hp hsc s T → ℝ) ∧
    ∀ M : ℝ, ∃ K : ℝ, ∀ c : WC hp hsc s T, ‖c‖ ≤ M →
      |G3.qForm (lt_trans (by norm_num) hp) hsc s j c| ≤ K ∧
      ‖fderiv ℝ (G3.qForm (lt_trans (by norm_num) hp) hsc s j : WC hp hsc s T → ℝ) c‖ ≤ K := by
  have hT0 : 0 < T := by linarith
  set Bq := G3.qBil (lt_trans (by norm_num) hp) hb hsc s hT0 j with hBq
  have heq : (G3.qForm (lt_trans (by norm_num) hp) hsc s j : WC hp hsc s T → ℝ) = fun c => Bq c c :=
    funext fun c => G3.qForm_eq (lt_trans (by norm_num) hp) hb hsc s hT0 j c
  obtain ⟨hcd, hbd⟩ := G3.quad_bounds Bq
  rw [heq]
  refine ⟨hcd, fun M => ⟨‖Bq‖ * M ^ 2 + 2 * ‖Bq‖ * |M|, fun c hc => ?_⟩⟩
  obtain ⟨h1, h2⟩ := hbd c
  have hc0 : 0 ≤ ‖c‖ := norm_nonneg c
  have hB := norm_nonneg Bq
  have hsq : ‖c‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hc0 hc 2
  have hM : ‖c‖ ≤ |M| := hc.trans (le_abs_self M)
  have hA : 0 ≤ ‖Bq‖ * M ^ 2 := mul_nonneg hB (sq_nonneg M)
  have hC : 0 ≤ 2 * ‖Bq‖ * |M| := by positivity
  constructor
  · calc |Bq c c| ≤ ‖Bq‖ * ‖c‖ ^ 2 := h1
      _ ≤ ‖Bq‖ * M ^ 2 := mul_le_mul_of_nonneg_left hsq hB
      _ ≤ _ := le_add_of_nonneg_right hC
  · calc ‖fderiv ℝ (fun c => Bq c c) c‖ ≤ 2 * ‖Bq‖ * ‖c‖ := h2
      _ ≤ 2 * ‖Bq‖ * |M| := mul_le_mul_of_nonneg_left hM (by positivity)
      _ ≤ _ := le_add_of_nonneg_left hA

include hb in
/-- one full charge on the weighted circle: `C¹`, bounded with its derivative on balls -/
theorem chargeCirc_contDiff_bounds (hs₁ : 1 / 2 < s) (hs₂ : s < 1 - 1 / p) {T : ℝ} (hT : 1 ≤ T) (j : ℕ) :
    ContDiff ℝ 1 (chargeCirc hp hsc s T j) ∧
    ∀ M : ℝ, ∃ K : ℝ, ∀ c : WC hp hsc s T, ‖c‖ ≤ M →
      |chargeCirc hp hsc s T j c| ≤ K ∧ ‖fderiv ℝ (chargeCirc hp hsc s T j) c‖ ≤ K := by
  obtain ⟨hr, hrb⟩ := remainderOn_contDiff_bounds hp hb hsc s hs₁ hs₂ hT j
  obtain ⟨hq, hqb⟩ := qForm_contDiff_bounds hp hb hsc s hT j
  have heq : chargeCirc hp hsc s T j = fun c =>
      remainderOn (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s) T j c +
        G3.qForm (lt_trans (by norm_num) hp) hsc s j c :=
    funext (chargeCirc_split hp hsc s T j)
  rw [heq]
  refine ⟨hr.add hq, fun M => ?_⟩
  obtain ⟨K1, hK1⟩ := hrb M
  obtain ⟨K2, hK2⟩ := hqb M
  refine ⟨K1 + K2, fun c hc => ?_⟩
  obtain ⟨a1, b1⟩ := hK1 c hc
  obtain ⟨a2, b2⟩ := hK2 c hc
  refine ⟨(abs_add_le _ _).trans (add_le_add a1 a2), ?_⟩
  have hd : HasFDerivAt (fun c => remainderOn (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s) T j c +
        G3.qForm (lt_trans (by norm_num) hp) hsc s j c)
      (fderiv ℝ (remainderOn (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s) T j) c +
        fderiv ℝ (G3.qForm (lt_trans (by norm_num) hp) hsc s j : WC hp hsc s T → ℝ) c) c :=
    (hr.differentiable one_ne_zero c).hasFDerivAt.add (hq.differentiable one_ne_zero c).hasFDerivAt
  rw [hd.fderiv]
  exact (norm_add_le _ _).trans (add_le_add b1 b2)

/-- the tilted circle potential `F_{W|S,T} + Σ_ℓ θ_ℓ Q_{j_ℓ,T}` -/
def FcircT {q : ℕ} (idx : Fin q → ℕ) (θ : Fin q → ℝ) (T : ℝ) (c : WC hp hsc s T) : ℝ :=
  G3.Fcirc hp hsc s T c + ∑ ℓ, θ ℓ * chargeCirc hp hsc s T (idx ℓ) c

include hb in
theorem FcircT_contDiff (hs₁ : 1 / 2 < s) (hs₂ : s < 1 - 1 / p) {T : ℝ} (hT : 1 ≤ T) {q : ℕ}
    (idx : Fin q → ℕ) (θ : Fin q → ℝ) : ContDiff ℝ 1 (FcircT hp hsc s idx θ T) :=
  (G3.Fcirc_contDiff_bounds hp hb hsc s hs₁ hs₂ hT).1.add
    (ContDiff.sum fun ℓ _ => contDiff_const.mul (chargeCirc_contDiff_bounds hp hb hsc s hs₁ hs₂ hT (idx ℓ)).1)

include hb in
/-- θ-uniform ball bounds of the tilted circle potential for `|θ_ℓ| ≤ Θ` (constant chosen before θ) -/
theorem FcircT_bounds (hs₁ : 1 / 2 < s) (hs₂ : s < 1 - 1 / p) {T : ℝ} (hT : 1 ≤ T) {q : ℕ}
    (idx : Fin q → ℕ) (Θ M : ℝ) : ∃ K : ℝ, ∀ θ : Fin q → ℝ, (∀ ℓ, |θ ℓ| ≤ Θ) →
      ∀ c : WC hp hsc s T, ‖c‖ ≤ M →
        |FcircT hp hsc s idx θ T c| ≤ K ∧ ‖fderiv ℝ (FcircT hp hsc s idx θ T) c‖ ≤ K := by
  obtain ⟨hF, hFb⟩ := G3.Fcirc_contDiff_bounds hp hb hsc s hs₁ hs₂ hT
  have hQ := fun ℓ => chargeCirc_contDiff_bounds hp hb hsc s hs₁ hs₂ hT (idx ℓ)
  obtain ⟨KF, hKF⟩ := hFb M
  choose KQ hKQ using fun ℓ => (hQ ℓ).2 M
  refine ⟨KF + ∑ ℓ, |Θ| * KQ ℓ, fun θ hθ c hc => ?_⟩
  have hθ' : ∀ ℓ, |θ ℓ| ≤ |Θ| := fun ℓ => (hθ ℓ).trans (le_abs_self Θ)
  have hKQ0 : ∀ ℓ, 0 ≤ KQ ℓ := fun ℓ => (abs_nonneg _).trans (hKQ ℓ c hc).1
  have hd : HasFDerivAt (FcircT hp hsc s idx θ T)
      (fderiv ℝ (G3.Fcirc hp hsc s T) c +
        ∑ ℓ, θ ℓ • fderiv ℝ (chargeCirc hp hsc s T (idx ℓ)) c) c := by
    have h1 := (hF.differentiable one_ne_zero c).hasFDerivAt
    have h2 : HasFDerivAt (fun c => ∑ ℓ, θ ℓ * chargeCirc hp hsc s T (idx ℓ) c)
        (∑ ℓ, θ ℓ • fderiv ℝ (chargeCirc hp hsc s T (idx ℓ)) c) c :=
      (HasFDerivAt.sum (u := Finset.univ) fun ℓ _ =>
        (((hQ ℓ).1.differentiable one_ne_zero c).hasFDerivAt).const_mul (θ ℓ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y => by simp [Finset.sum_apply])
    exact h1.add h2
  constructor
  · unfold FcircT
    calc |G3.Fcirc hp hsc s T c + ∑ ℓ, θ ℓ * chargeCirc hp hsc s T (idx ℓ) c|
        ≤ |G3.Fcirc hp hsc s T c| + ∑ ℓ, |θ ℓ * chargeCirc hp hsc s T (idx ℓ) c| :=
          (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
      _ ≤ KF + ∑ ℓ, |Θ| * KQ ℓ := by
          refine add_le_add (hKF c hc).1 (Finset.sum_le_sum fun ℓ _ => ?_)
          rw [abs_mul]
          exact mul_le_mul (hθ' ℓ) (hKQ ℓ c hc).1 (abs_nonneg _) (abs_nonneg _)
  · rw [hd.fderiv]
    calc ‖fderiv ℝ (G3.Fcirc hp hsc s T) c + ∑ ℓ, θ ℓ • fderiv ℝ (chargeCirc hp hsc s T (idx ℓ)) c‖
        ≤ ‖fderiv ℝ (G3.Fcirc hp hsc s T) c‖ + ∑ ℓ, ‖θ ℓ • fderiv ℝ (chargeCirc hp hsc s T (idx ℓ)) c‖ :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
      _ ≤ KF + ∑ ℓ, |Θ| * KQ ℓ := by
          refine add_le_add (hKF c hc).2 (Finset.sum_le_sum fun ℓ _ => ?_)
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (hθ' ℓ) (hKQ ℓ c hc).2 (norm_nonneg _) (abs_nonneg _)

end Circle

section Product

variable {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {β : ℕ → ℝ} {a₀ a₂ : ℝ}
  (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂)) (s' : ℝ)
  {n : ℕ} (len : Fin n → ℚ) (δ : ℚ)
  (χ₀ : ∀ j, (componentRegion (shapeInterval 0 (len j) δ)).CutoffData (sigmaStar p))
  (cell₀ : ∀ j, (componentRegion (shapeInterval 0 (len j) δ)).AuxiliaryCellData (χ₀ j))

/-- the tilted product potential `Fθ(h) = Σ_d [F_{W|S,T_d}(h_d) + Σ_ℓ θ_ℓ Q_{j_ℓ,T_d}(h_d)]` -/
def FNθ (r : CollaredRegion)
    (χc : ∀ j : {d // d ∈ r.components}, (componentRegion j.1).CutoffData (sigmaStar p))
    (cellc : ∀ j : {d // d ∈ r.components}, (componentRegion j.1).AuxiliaryCellData (χc j))
    {q : ℕ} (idx : Fin q → ℕ) (θ : Fin q → ℝ)
    (h : HN r χc cellc (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s')) : ℝ :=
  ∑ d, FcircT hp hsc s' idx θ (cellc d).period (h d)

include hb in
theorem contDiff_FNθ (hs₁ : 1 / 2 < s') (hs₂ : s' < 1 - 1 / p) (r : CollaredRegion)
    (χc : ∀ j : {d // d ∈ r.components}, (componentRegion j.1).CutoffData (sigmaStar p))
    (cellc : ∀ j : {d // d ∈ r.components}, (componentRegion j.1).AuxiliaryCellData (χc j))
    {q : ℕ} (idx : Fin q → ℕ) (θ : Fin q → ℝ) :
    ContDiff ℝ 1 (FNθ hp hsc s' r χc cellc idx θ) :=
  NlsGge.Specification.SP05M1b.contDiff_sum_piLp _
    (fun d => FcircT_contDiff hp hb hsc s' hs₁ hs₂ (cellc d).period_ge_one idx θ)

include hb in
/-- **θ-uniform `hBd`** (copy of FA `SP05M1k.hBd_uniform`): `Bd` is chosen from the reference periods and `Θ`
BEFORE θ; it bounds `|Fθ|` and `‖DFθ‖` on every radius-`R` ball, for every `θ` with `|θ_ℓ| ≤ Θ`. -/
theorem hBd_uniformθ (hs₁ : 1 / 2 < s') (hs₂ : s' < 1 - 1 / p) {q : ℕ} (idx : Fin q → ℕ) (Θ : ℝ) :
    ∃ Bd : ℝ → ℝ, ∀ θ : Fin q → ℝ, (∀ ℓ, |θ ℓ| ≤ Θ) → ∀ (r : CollaredRegion)
      (χc : ∀ j : {d // d ∈ r.components}, (componentRegion j.1).CutoffData (sigmaStar p))
      (cellc : ∀ j : {d // d ∈ r.components}, (componentRegion j.1).AuxiliaryCellData (χc j)),
      Fintype.card {d // d ∈ r.components} ≤ n →
      (∀ d : {d // d ∈ r.components}, ∃ j : Fin n, (cellc d).period = (cell₀ j).period) →
      ∀ (R : ℝ) (y : HN r χc cellc (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s')),
        ‖y‖ ≤ R → |FNθ hp hsc s' r χc cellc idx θ y| ≤ Bd R ∧
          ‖fderiv ℝ (FNθ hp hsc s' r χc cellc idx θ) y‖ ≤ Bd R := by
  classical
  have hb' : ∀ (j : Fin n) (R : ℝ), ∃ K : ℝ, ∀ θ : Fin q → ℝ, (∀ ℓ, |θ ℓ| ≤ Θ) →
      ∀ c : WC hp hsc s' (cell₀ j).period, ‖c‖ ≤ R →
      |FcircT hp hsc s' idx θ (cell₀ j).period c| ≤ K ∧
      ‖fderiv ℝ (FcircT hp hsc s' idx θ (cell₀ j).period) c‖ ≤ K :=
    fun j R => FcircT_bounds hp hb hsc s' hs₁ hs₂ (cell₀ j).period_ge_one idx Θ R
  obtain ⟨Kj, hKj⟩ := Classical.axiomOfChoice (fun jR : Fin n × ℝ => hb' jR.1 jR.2)
  refine ⟨fun R => n * ∑ j : Fin n, |Kj (j, R)|, fun θ hθ r χc cellc hcard hper R y hy => ?_⟩
  obtain ⟨jd, hjd⟩ := Classical.axiomOfChoice hper
  have hcomp : ∀ (d : {d // d ∈ r.components}) (T : ℝ), T = (cell₀ (jd d)).period →
      ∀ c : WC hp hsc s' T, ‖c‖ ≤ R →
        |FcircT hp hsc s' idx θ T c| ≤ |Kj (jd d, R)| ∧
          ‖fderiv ℝ (FcircT hp hsc s' idx θ T) c‖ ≤ |Kj (jd d, R)| := by
    intro d T hT
    subst hT
    intro c hc
    have h := hKj (jd d, R) θ hθ c hc
    exact ⟨h.1.trans (le_abs_self _), h.2.trans (le_abs_self _)⟩
  have hball := NlsGge.Specification.SP05M1b.ball_bounds_sum
    (fun d c => FcircT hp hsc s' idx θ (cellc d).period c)
    (fun d => FcircT_contDiff hp hb hsc s' hs₁ hs₂ (cellc d).period_ge_one idx θ)
    (fun d => |Kj (jd d, R)|) R (fun d c hc => hcomp d _ (hjd d) c hc) y hy
  have hsum : ∑ d : {d // d ∈ r.components}, |Kj (jd d, R)| ≤ n * ∑ j : Fin n, |Kj (j, R)| := by
    calc ∑ d : {d // d ∈ r.components}, |Kj (jd d, R)|
        ≤ ∑ _d : {d // d ∈ r.components}, ∑ j : Fin n, |Kj (j, R)| :=
          Finset.sum_le_sum fun d _ =>
            Finset.single_le_sum (f := fun j : Fin n => |Kj (j, R)|) (fun j _ => abs_nonneg _)
              (Finset.mem_univ (jd d))
      _ = (Fintype.card {d // d ∈ r.components} : ℝ) * ∑ j : Fin n, |Kj (j, R)| := by simp
      _ ≤ n * ∑ j : Fin n, |Kj (j, R)| :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.2 hcard)
            (Finset.sum_nonneg fun j _ => abs_nonneg _)
  exact ⟨hball.1.trans hsum, hball.2.trans hsum⟩

end Product

end NlsGge.Specification.PR07Support


-- ===== INLINE p4-pr07/d29s2/PR07SupportLik.lean 3df64da5fa917f979d5dd4a9fbbd16c248907f150cbc0893fc996436c605e4e2 =====

/-!
PR-07, namespace `PR07Support`).  Source 06_pressure_parameters.tex:79-84: at parameter θ the relative local
potential is Φ_{W,A}(c,v) + Σ_ℓ θ_ℓ Q_{2j_ℓ,T_A}(g_A(c,v)).
* `chargeIncrement_eq_chargeCirc`: on an admissible compatible pair with finite localized norm, P2's localized charge
  `PR08Support.localChargeIncrement` (M1, H_j(c,v) = Q_{j,T_A}(g_A(c,v))) equals the circle charge `chargeCirc`
  (stage 1) of the localized Hilbert coordinate.  Copy of FA `localScalarPotential_eq_Fcirc` (good case), with the
  FA adapter `compatibleCutoffField_cellToCircleAdapter` and FA `smoothPeriodic_periodCharge_eq_of_eqOn_openCell`;
  the adapter is used only for its coefficient/realization conclusions, instantiated sign-free (β := 0, a₀ = a₂ := 0;
  the β/a-part of the adapter concerns only its summability conjuncts, which are discarded).
* `chargeIncrement_weights_agree`: copy of FA `potential_weights_agree` for charges.
* `FNθ_eq_FN_add_charges_ae`: (π⊗Γ)-a.e., `Fθ(Y) = F(Y) + Σ_i Σ_ℓ θ_ℓ H_{j_ℓ}(c_i, v_i)` (physical weight), the tilted
  analogue of FA `FN_eq_Fsum_ae'` for the charge part; sign-free (uses only FA `component_ae_both'`).
Combining with FA `FN_eq_Fsum_ae'` (F(Y) = Fsum = Σ_i Φ_{W,A_i}) gives Fθ(Y) = Σ_i tiltedLocalPotential (P2 M1);
that combination needs `0 ≤ a₀, a₂` (see the stage report). -/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Specification.PR07Support

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ContDiff
open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Specification
open NlsGge.Specification.SP05R1 NlsGge.Specification.SonnetBR3 NlsGge.Specification.SP05G4
open NlsGge.Specification.SP05Cond NlsGge.Specification.SP05M1c NlsGge.Specification.SP09R1
open NlsGge.Signed.Periodic.CP7FP10Probe NlsGge.Hierarchy.Positive

section Ident

variable {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {β : ℕ → ℝ} {a₀ a₂ : ℝ}
  (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂)) (s : ℝ)

include hb in
/-- `H_j(c,v) = Q_{j,T}(u_{Y(c,v)})` on the good set (copy of FA `localScalarPotential_eq_Fcirc`, good case) -/
theorem chargeIncrement_eq_chargeCirc (hs₁ : 1 / 2 < s) (hs₂ : s < 1 - 1 / p)
    (A : CollaredRegion) {σ : ℝ} (χ : A.CutoffData σ) (cell : A.AuxiliaryCellData χ) (j : ℕ)
    (z : SmoothField A.collarPatch × SmoothField A.interiorPatch) (hz : z ∈ A.collarCompatibility)
    (hlt : localizedNormSq A χ cell (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s) z < ⊤) :
    PR08Support.localChargeIncrement A χ cell (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s) j z =
      chargeCirc hp hsc s cell.period j
        (localizedHilbert A χ cell (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s) z) := by
  set w := convexSobolevWeight (lt_trans (by norm_num) hp) hsc s with hw
  have hdom : (⟨z, hz⟩ : A.collarCompatibility) ∈ A.compatibleWeightedDomain χ cell.origin cell.period w := by
    have : localizedNormSq A χ cell w z =
        periodicWeightedNormSq w cell.period (A.compatibleCutoffField χ cell.origin ⟨z, hz⟩).toFun := by
      unfold localizedNormSq; rw [dif_pos hz]
    show periodicWeightedNormSq w cell.period _ < ⊤
    rw [← this]; exact hlt
  rw [show z = (⟨z, hz⟩ : A.collarCompatibility).1 from rfl,
    PR08Support.localChargeIncrement_of_mem A χ cell w j ⟨z, hz⟩ hdom]
  have hp0 : 0 < p := lt_trans (by norm_num) hp
  have hT : 0 < cell.period := lt_of_lt_of_le (by norm_num) cell.period_ge_one
  have hsc' := hsc
  obtain ⟨B_S, η, hS'⟩ := hsc'
  have hcS : 0 < η := hS'.2.1
  have hcoef : ∀ i : ℕ, |physicalCorrection β a₀ a₂ i| ≤ B_S * factorialWeight p b i := hS'.2.2.1
  have hlow : ∀ r : ℝ, η * factorialSymbol p b r ≤ evenSeries (physicalCorrection β a₀ a₂) r :=
    fun r => IsConvexReferenceWith.le_evenSeries hp0 hS' r
  have hup : ∀ r : ℝ, evenSeries (physicalCorrection β a₀ a₂) r ≤ B_S * factorialSymbol p b r :=
    fun r => CovarianceAux.evenSeries_le_mul_factorialSymbol hp0 hcoef r
  obtain ⟨c, hc, hsmooth, -, hcell, -⟩ :=
    NlsGge.Specification.compatibleCutoffField_cellToCircleAdapter A χ cell ⟨z, hz⟩ hp hb
      (evenSeries (physicalCorrection β a₀ a₂)) η B_S hcS hlow hup 0 (fun _ => 0) (fun _ => by simp)
      0 0 le_rfl le_rfl s hs₁ hs₂ hdom
  set f : ℝ → ℂ := (A.compatibleCutoffField χ cell.origin ⟨z, hz⟩).toFun with hf
  have hf_smooth : ContDiff ℝ ∞ f := contDiffOn_univ.mp (by simpa [f] using
      (A.compatibleCutoffField χ cell.origin ⟨z, hz⟩).contDiffOn)
  have hts : tsupport f ⊆ Set.Ioo (0 : ℝ) cell.period := by
    simpa [f] using A.tsupport_compatibleCutoffField_subset χ cell ⟨z, hz⟩
  have hzero : ∀ x, x ∉ Set.Ioo (0 : ℝ) cell.period → f x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun h => hx (hts h))
  have hcc : c = localizedHilbert A χ cell w z := by
    have hdef : localizedHilbert A χ cell w z =
        ⟨localizedCoeff A χ cell z, (NlsGge.Pilot.weightedCoordinates_mem_l2_iff _ (fun n => w.nonneg _) _).2
          (localizedCoeff_summable A χ cell w z hz hlt)⟩ := dif_pos ⟨hz, hlt⟩
    rw [hdef]
    apply Subtype.ext
    funext n
    rw [hc n]
    show _ = localizedCoeff A χ cell z n
    unfold localizedCoeff
    rw [dif_pos hz]
    exact (congrFun (periodicFourierCoeff_eq_cellFourierCoeff hT f hzero) n).symm
  rw [← hcc]
  unfold chargeCirc
  exact NlsGge.Specification.smoothPeriodic_periodCharge_eq_of_eqOn_openCell hT f _ hf_smooth hsmooth
    (fun x hx => (hcell x hx).symm) j

end Ident

/-- copy of FA `potential_weights_agree` for the localized charges -/
theorem chargeIncrement_weights_agree (A : CollaredRegion) {σ : ℝ} (χ : A.CutoffData σ)
    (cell : A.AuxiliaryCellData χ) (w₁ w₂ : PositiveWeight) (j : ℕ)
    (z : SmoothField A.collarPatch × SmoothField A.interiorPatch) (hz : z ∈ A.collarCompatibility)
    (h₁ : localizedNormSq A χ cell w₁ z < ⊤) (h₂ : localizedNormSq A χ cell w₂ z < ⊤) :
    PR08Support.localChargeIncrement A χ cell w₁ j z = PR08Support.localChargeIncrement A χ cell w₂ j z := by
  have hdom : ∀ w : PositiveWeight, localizedNormSq A χ cell w z < ⊤ →
      (⟨z, hz⟩ : A.collarCompatibility) ∈ A.compatibleWeightedDomain χ cell.origin cell.period w := by
    intro w hw
    unfold localizedNormSq at hw
    rw [dite_eq_left hz] at hw
    exact hw
  rw [PR08Support.localChargeIncrement_of_mem A χ cell w₁ j ⟨z, hz⟩ (hdom w₁ h₁),
    PR08Support.localChargeIncrement_of_mem A χ cell w₂ j ⟨z, hz⟩ (hdom w₂ h₂)]

section AeEq

variable {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {β : ℕ → ℝ} {a₀ a₂ : ℝ}
  (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂)) (s' : ℝ)
  (r : CollaredRegion) {E : TopologicalSpace.Opens ℝ} (hcol : r.collarPatch ≤ E)
  (P : Measure SmoothLocal) [IsProbabilityMeasure P]
  (hPAC : NlsGge.Specification.SP05CanonP9.CompPadAC hp hb hsc r P)
  (χc : ∀ j : {d // d ∈ r.components}, (componentRegion j.1).CutoffData (sigmaStar p))
  (cellc : ∀ j : {d // d ∈ r.components}, (componentRegion j.1).AuxiliaryCellData (χc j))

include hb hPAC in
/-- **`Fθ(Y) = F(Y) + Σ_i Σ_ℓ θ_ℓ H_{j_ℓ}(c_i, v_i)`, `π⊗Γ`-a.e.** (tilted analogue of FA `FN_eq_Fsum_ae'`; the
charges at the physical weight, as in the kernels). -/
theorem FNθ_eq_FN_add_charges_ae (hs₁ : 1 / 2 < s') (hs₂ : s' < 1 - 1 / p) {q : ℕ} (idx : Fin q → ℕ)
    (θ : Fin q → ℝ) :
    ∀ᵐ z ∂((extMarginal E P).compProd (gaussPi hp hb hsc r hcol)),
      FNθ hp hsc s' r χc cellc idx θ
          (YN r hcol χc cellc (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s') z) =
        FN r χc cellc hp hsc s' (YN r hcol χc cellc (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s') z) +
          ∑ i : {d // d ∈ r.components}, ∑ ℓ, θ ℓ *
            PR08Support.localChargeIncrement (componentRegion i.1) (χc i) (cellc i) (physicalWeight hp hsc) (idx ℓ)
              (collI r hcol i z.1, z.2 i) := by
  classical
  have hρ : Measurable (SmoothField.restrict (le_top : E ≤ ⊤) : SmoothLocal → SmoothField E) :=
    smooth_structure_maps_measurable.1 _
  haveI : IsProbabilityMeasure (extMarginal E P) :=
    (Measure.isProbabilityMeasure_map_iff hρ.aemeasurable).2 inferInstance
  have hY := measurable_YN r hcol χc cellc (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s')
  have hL : Measurable (fun z => FNθ hp hsc s' r χc cellc idx θ
      (YN r hcol χc cellc (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s') z)) :=
    (contDiff_FNθ hp hb hsc s' hs₁ hs₂ r χc cellc idx θ).continuous.measurable.comp hY
  have hFN : Measurable (fun z => FN r χc cellc hp hsc s'
      (YN r hcol χc cellc (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s') z)) :=
    (contDiff_FN r χc cellc hp hb hsc s' hs₁ hs₂).continuous.measurable.comp hY
  have hH : ∀ (i : {d // d ∈ r.components}) (ℓ : Fin q), Measurable (fun z :
      SmoothField E × (∀ j : {d // d ∈ r.components}, SmoothField (componentRegion j.1).interiorPatch) =>
      PR08Support.localChargeIncrement (componentRegion i.1) (χc i) (cellc i) (physicalWeight hp hsc) (idx ℓ)
        (collI r hcol i z.1, z.2 i)) := fun i ℓ =>
    (PR08Support.measurable_localChargeIncrement _ _ _ _ _).comp
      (((measurable_collI r hcol i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hR : Measurable (fun z :
      SmoothField E × (∀ j : {d // d ∈ r.components}, SmoothField (componentRegion j.1).interiorPatch) =>
      FN r χc cellc hp hsc s' (YN r hcol χc cellc (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s') z) +
        ∑ i : {d // d ∈ r.components}, ∑ ℓ, θ ℓ *
          PR08Support.localChargeIncrement (componentRegion i.1) (χc i) (cellc i) (physicalWeight hp hsc) (idx ℓ)
            (collI r hcol i z.1, z.2 i)) :=
    hFN.add (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun ℓ _ =>
      measurable_const.mul (hH i ℓ))
  rw [Measure.ae_compProd_iff (measurableSet_eq_fun hL hR)]
  filter_upwards [NlsGge.Specification.SP05CanonP9.AeEq.component_ae_both' hp hb hsc s' r hcol P hPAC χc cellc hs₁]
    with e he
  haveI : ∀ j : {d // d ∈ r.components},
      IsProbabilityMeasure (gaussianCollarKernel hp hb hsc (componentRegion j.1) (collI r hcol j e)) :=
    fun j => inferInstance
  have hv : ∀ᵐ v ∂(gaussPi hp hb hsc r hcol e), ∀ j : {d // d ∈ r.components},
      (((collI r hcol j e, v j) ∈ (componentRegion j.1).collarCompatibility ∧
          localizedNormSq (componentRegion j.1) (χc j) (cellc j)
            (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s') (collI r hcol j e, v j) < ⊤) ∧
        ((collI r hcol j e, v j) ∈ (componentRegion j.1).collarCompatibility ∧
          localizedNormSq (componentRegion j.1) (χc j) (cellc j)
            (convexSobolevWeight (lt_trans (by norm_num) hp) hsc (sStar p)) (collI r hcol j e, v j) < ⊤)) := by
    rw [ae_all_iff]
    intro j
    exact (measurePreserving_eval (fun j : {d // d ∈ r.components} =>
      gaussianCollarKernel hp hb hsc (componentRegion j.1) (collI r hcol j e)) j).quasiMeasurePreserving.ae (he j)
  filter_upwards [hv] with v hvj
  show FNθ hp hsc s' r χc cellc idx θ _ = FN r χc cellc hp hsc s' _ + _
  unfold FNθ FcircT FN
  rw [Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ℓ _ => ?_
  obtain ⟨⟨hc1, hl1⟩, ⟨-, hl2⟩⟩ := hvj j
  congr 1
  have hId := chargeIncrement_eq_chargeCirc hp hb hsc s' hs₁ hs₂ (componentRegion j.1) (χc j) (cellc j) (idx ℓ)
    (collI r hcol j e, v j) hc1 hl1
  have hag := chargeIncrement_weights_agree (componentRegion j.1) (χc j) (cellc j)
    (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s')
    (convexSobolevWeight (lt_trans (by norm_num) hp) hsc (sStar p)) (idx ℓ) (collI r hcol j e, v j) hc1 hl1 hl2
  show chargeCirc hp hsc s' (cellc j).period (idx ℓ) (localizedHilbert (componentRegion j.1) (χc j) (cellc j)
      (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s') (collI r hcol j e, v j)) =
    PR08Support.localChargeIncrement (componentRegion j.1) (χc j) (cellc j) (physicalWeight hp hsc) (idx ℓ)
      (collI r hcol j e, v j)
  rw [← hId]
  exact hag

end AeEq

end NlsGge.Specification.PR07Support


-- ===== INLINE p4-pr07/d29s3/PR07SupportSignFree.lean.txt bd726f93a7545c62bb64eaeab97504edd268700f78dcb8870e98c296c529d1c7 =====
/-! D-29 stage 3a (p4-pr07-d29): MECHANICAL sign-free copies, generated by gen_sf.py from
CellToCircleAdapter.lean (cbc81bb2) and SP01FullAssembly.lean (4ee94911); diffs in diffs/.  Only binder drops and the
majorant-source swap (convex-reference majorant `hS'.2.2.1` / `hsc` instead of `hβ, ha₀, ha₂`). -/
section PR07SFAdapter
set_option autoImplicit false
noncomputable section
namespace NlsGge.Specification.PR07SF
open NlsGge.InfiniteVolume
open NlsGge.Signed
open NlsGge.Hierarchy.Positive
open scoped ContDiff

lemma periodicFourierCoeff_eq_cellFourierCoeff_of_support_PR07 {T : ℝ}
    (hT : 0 < T) {f : ℝ → ℂ}
    (hs : Function.support f ⊆ Set.Ioo (0 : ℝ) T) (n : ℤ) :
    periodicFourierCoeff T f n = cellFourierCoeff T f n := by
  have hshift : periodicFourierCoeff T f n =
      periodicFourierCoeff T (cellPeriodicLift T 0 hT f) n := by
    unfold periodicFourierCoeff
    congr 1
    apply intervalIntegral.integral_congr_Ioo_of_le hT.le
    intro x hx
    change f x * _ = cellPeriodicLift T 0 hT f x * _
    rw [cellPeriodicLift_eq_of_mem_Ioo T 0 hT f (by simpa using hx)]
  rw [hshift, periodicFourierCoeff_cellPeriodicLift T 0 hT f
    (by simpa using hs) n]

theorem compatibleCutoffField_cellToCircleAdapter_signFree :
    ∀ (r : CollaredRegion) {σ : ℝ} (χ : r.CutoffData σ)
      (cell : r.AuxiliaryCellData χ) (cv : r.collarCompatibility)
      {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
      (S : ℝ → ℝ) (cS CS : ℝ) (hcS : 0 < cS)
      (hlow : ∀ ρ, cS * factorialSymbol p b ρ ≤ S ρ)
      (hup : ∀ ρ, S ρ ≤ CS * factorialSymbol p b ρ)
      (B : ℝ) (β : ℕ → ℝ)
      (a₀ a₂ : ℝ) (hcorr : ∀ j, |physicalCorrection β a₀ a₂ j| ≤ B * factorialWeight p b j)
      (s : ℝ) (hs₁ : 1 / 2 < s) (hs₂ : s < 1 - 1 / p),
      cv ∈ r.compatibleWeightedDomain χ cell.origin cell.period
        (sobolevWeight S (NlsGge.Signed.Periodic.CP7FP10Probe.symbol_pos hp hcS hlow) s) →
    ∃ c : WeightedCircle
        (sobolevWeight S (NlsGge.Signed.Periodic.CP7FP10Probe.symbol_pos hp hcS hlow) s) cell.period,
      (∀ n : ℤ, (c : ℤ → ℂ) n =
        cellFourierCoeff cell.period (r.compatibleCutoffField χ cell.origin cv).toFun n) ∧
      ContDiff ℝ ∞ (fourierSeriesTsum cell.period (c : ℤ → ℂ)) ∧
      Function.Periodic (fourierSeriesTsum cell.period (c : ℤ → ℂ)) cell.period ∧
      (∀ x ∈ Set.Ioo 0 cell.period,
        fourierSeriesTsum cell.period (c : ℤ → ℂ) x =
          (r.compatibleCutoffField χ cell.origin cv).toFun x) ∧
      Summable (fun j : ℕ => physicalCorrection β a₀ a₂ j *
        NlsGge.Signed.Periodic.CP7FP10Probe.remainderOn
          (sobolevWeight S (NlsGge.Signed.Periodic.CP7FP10Probe.symbol_pos hp hcS hlow) s)
          cell.period j c) ∧
      (∀ j : ℕ,
        relativeNonlinearTerm (physicalCorrection β a₀ a₂) cell.period
          (r.compatibleCutoffField χ cell.origin cv).toFun j =
        physicalCorrection β a₀ a₂ j *
          NlsGge.Signed.Periodic.CP7FP10Probe.remainderOn
            (sobolevWeight S (NlsGge.Signed.Periodic.CP7FP10Probe.symbol_pos hp hcS hlow) s)
            cell.period j c) ∧
      HasRelativeScalar (physicalCorrection β a₀ a₂) cell.period
        (r.compatibleCutoffField χ cell.origin cv).toFun := by
  intro r σ χ cell cv p b hp hb S cS CS hcS hlow hup B β a₀ a₂ hcorr s hs₁ hs₂ hdom
  let f : ℝ → ℂ := (r.compatibleCutoffField χ cell.origin cv).toFun
  let w : PositiveWeight :=
    sobolevWeight S (NlsGge.Signed.Periodic.CP7FP10Probe.symbol_pos hp hcS hlow) s
  have hT : 0 < cell.period := lt_of_lt_of_le (by norm_num) cell.period_ge_one
  have hts : tsupport f ⊆ Set.Ioo (0 : ℝ) cell.period := by
    simpa [f] using r.tsupport_compatibleCutoffField_subset χ cell cv
  have hsupport : Function.support f ⊆ Set.Ioo (0 : ℝ) cell.period := by
    intro x hx
    exact hts (subset_closure hx)
  have hf_smooth : ContDiff ℝ ∞ f := by
    exact contDiffOn_univ.mp (by simpa [f] using
      (r.compatibleCutoffField χ cell.origin cv).contDiffOn)
  have hf_cont : Continuous f := hf_smooth.continuous
  have hcoeff : periodicFourierCoeff cell.period f =
      cellFourierCoeff cell.period f := by
    funext n
    exact periodicFourierCoeff_eq_cellFourierCoeff_of_support_PR07 hT hsupport n
  have hfinite : coeffNormSq w cell.period (cellFourierCoeff cell.period f) < ⊤ := by
    change periodicWeightedNormSq w cell.period f < ⊤ at hdom
    rw [periodicWeightedNormSq, hcoeff] at hdom
    exact hdom
  have hsum := summable_of_coeffNormSq_lt_top w cell.period
    (cellFourierCoeff cell.period f) hfinite
  have hmem : cellFourierCoeff cell.period f ∈
      NlsGge.Pilot.weightedSubmodule (fun n : ℤ => w.toFun (freq cell.period n)) :=
    (NlsGge.Pilot.weightedCoordinates_mem_l2_iff _
      (fun n => w.nonneg _) _).2 hsum
  let c : WeightedCircle w cell.period :=
    (⟨cellFourierCoeff cell.period f, hmem⟩ :
      NlsGge.Pilot.weightedSubmodule _)
  have hc : (c : ℤ → ℂ) = cellFourierCoeff cell.period f := rfl
  have hSpos : ∀ ρ, 0 < S ρ :=
    fun ρ => NlsGge.Signed.Periodic.CP7FP10Probe.symbol_pos hp hcS hlow ρ
  have hsmooth : ContDiff ℝ ∞ (fourierSeriesTsum cell.period (c : ℤ → ℂ)) :=
    NlsGge.Signed.Periodic.ScalarTails.fieldOf_contDiff
      (by linarith) hb hcS hlow hSpos s hT c
  have hperiodic : Function.Periodic
      (fourierSeriesTsum cell.period (c : ℤ → ℂ)) cell.period :=
    NlsGge.Signed.Periodic.ScalarTails.fieldOf_periodic
      (by linarith) hb hcS hlow hSpos s hT c
  have hrealizes : fourierSeriesTsum cell.period (c : ℤ → ℂ) =
      cellPeriodicLift cell.period 0 hT f := by
    rw [NlsGge.Signed.Periodic.ScalarTails.fieldOf_eq_convexField
      (by linarith) hb hcS hlow hSpos s hT c]
    apply NlsGge.InfiniteVolume.convexFieldOfCoeffs_eq_cellPeriodicLift
      (by linarith) hb
      (NlsGge.Signed.Periodic.ScalarTails.isConvexReference_factorialWeight p b)
      s cell.period 0 hT f hf_cont (by simpa only [zero_add] using hsupport)
      (NlsGge.Signed.Periodic.ScalarTails.inclF
        (by linarith) hcS hlow hSpos s cell.period c)
    have hmap :
        ((NlsGge.Signed.Periodic.ScalarTails.inclF
          (by linarith) hcS hlow hSpos s cell.period c :
            WeightedCircle
              (convexSobolevWeight (by linarith)
                (NlsGge.Signed.Periodic.ScalarTails.isConvexReference_factorialWeight p b) s)
              cell.period) : ℤ → ℂ) = (c : ℤ → ℂ) := by
      funext n
      exact NlsGge.Pilot.weightedComparison_apply _ _ cS⁻¹
        (inv_nonneg.mpr hcS.le)
        (NlsGge.Signed.Periodic.ScalarTails.weight_comparison
          (by linarith) hcS hlow hSpos s cell.period) c n
    exact hmap.trans hc
  have hEq : Set.EqOn (fourierSeriesTsum cell.period (c : ℤ → ℂ)) f
      (Set.Ioo (0 : ℝ) cell.period) := by
    intro x hx
    rw [hrealizes]
    exact cellPeriodicLift_eq_of_mem_Ioo cell.period 0 hT f (by simpa using hx)
  have hβcorr : ∀ j, |physicalCorrection β a₀ a₂ j| ≤
      B * factorialWeight p b j :=
    hcorr
  have hseries : Summable (fun j : ℕ => physicalCorrection β a₀ a₂ j *
      NlsGge.Signed.Periodic.CP7FP10Probe.remainderOn w cell.period j c) :=
    fp10_summableRemainder_of_majorant
      (p := p) (b := b) hp hb (S := S) (cS := cS) (CS := CS) hcS hlow hup
      (B := B)
      (a := fun j => |physicalCorrection β a₀ a₂ j|)
      (fun j => abs_nonneg _) hβcorr s hs₁ hs₂
      (physicalCorrection β a₀ a₂) (fun _ => le_rfl) hT c
  have hderivs := smoothPeriodic_iteratedDeriv_eqOn_openCell hT
      (fourierSeriesTsum cell.period (c : ℤ → ℂ)) f hsmooth hf_smooth hEq
  have hcharge (j : ℕ) :
      periodCharge j cell.period (fourierSeriesTsum cell.period (c : ℤ → ℂ)) =
        periodCharge j cell.period f :=
    smoothPeriodic_periodCharge_eq_of_eqOn_openCell hT
      (fourierSeriesTsum cell.period (c : ℤ → ℂ)) f hsmooth hf_smooth hEq j
  have hquad (j : ℕ) :
      (∫ x in (0 : ℝ)..cell.period,
        ‖iteratedDeriv j (fourierSeriesTsum cell.period (c : ℤ → ℂ)) x‖ ^ 2) =
      ∫ x in (0 : ℝ)..cell.period, ‖iteratedDeriv j f x‖ ^ 2 := by
    apply intervalIntegral.integral_congr_Ioo_of_le hT.le
    intro x hx
    change ‖iteratedDeriv j (fourierSeriesTsum cell.period (c : ℤ → ℂ)) x‖ ^ 2 =
      ‖iteratedDeriv j f x‖ ^ 2
    exact congrArg (fun z : ℂ => ‖z‖ ^ 2) (hderivs j hx)
  have hterm (j : ℕ) :
      relativeNonlinearTerm (physicalCorrection β a₀ a₂) cell.period f j =
        physicalCorrection β a₀ a₂ j *
          NlsGge.Signed.Periodic.CP7FP10Probe.remainderOn w cell.period j c := by
    unfold relativeNonlinearTerm
    rw [NlsGge.Signed.Periodic.CP7FP10Probe.remainderOn,
      NlsGge.Signed.Periodic.CP7FP10Probe.scalarRemainder]
    rw [hcharge j, hquad j]
  have hscalar : HasRelativeScalar (physicalCorrection β a₀ a₂) cell.period f := by
    change Summable (fun j : ℕ => relativeNonlinearTerm
      (physicalCorrection β a₀ a₂) cell.period f j)
    exact hseries.congr (fun j => (hterm j).symm)
  exact ⟨c, (fun n => congrFun hc n), hsmooth, hperiodic,
    (fun x hx => hEq hx), hseries, hterm, hscalar⟩

end NlsGge.Specification.PR07SF
end
end PR07SFAdapter

section PR07SFG3
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Signed.Periodic.CP7FP10Probe NlsGge.Hierarchy.Positive
open scoped ContDiff
namespace NlsGge.Specification.SP05Cond.G3.PR07SF
open NlsGge.InfiniteVolume.PositiveEnergy
open NlsGge.Specification

theorem scalar_eq_Fcirc_signFree (r : CollaredRegion) {σ : ℝ} (χ : r.CutoffData σ) (cell : r.AuxiliaryCellData χ)
    (cv : r.collarCompatibility) {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {β : ℕ → ℝ} {a₀ a₂ : ℝ}
    (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂)) (s : ℝ)
    (hs₁ : 1 / 2 < s) (hs₂ : s < 1 - 1 / p)
    (hdom : cv ∈ r.compatibleWeightedDomain χ cell.origin cell.period
      (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s)) :
    ∃ c : WeightedCircle (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s) cell.period,
      (∀ n : ℤ, (c : ℤ → ℂ) n =
        periodicFourierCoeff cell.period (r.compatibleCutoffField χ cell.origin cv).toFun n) ∧
      (∑' j : ℕ, relativeNonlinearTerm (physicalCorrection β a₀ a₂) cell.period
          (r.compatibleCutoffField χ cell.origin cv).toFun j)
        - a₀ * periodCharge 0 cell.period (r.compatibleCutoffField χ cell.origin cv).toFun
        - a₂ * periodCharge 1 cell.period (r.compatibleCutoffField χ cell.origin cv).toFun
        = Fcirc hp hsc s cell.period c := by
  have hp0 : 0 < p := lt_trans (by norm_num) hp
  have hT : 0 < cell.period := lt_of_lt_of_le (by norm_num) cell.period_ge_one
  rcases hsc with ⟨B_S, η, hS'⟩
  have hcS : 0 < η := hS'.2.1
  have hcoef : ∀ j : ℕ, |physicalCorrection β a₀ a₂ j| ≤ B_S * factorialWeight p b j := hS'.2.2.1
  have hlow : ∀ r : ℝ, η * factorialSymbol p b r ≤ evenSeries (physicalCorrection β a₀ a₂) r :=
    fun r => IsConvexReferenceWith.le_evenSeries hp0 hS' r
  have hup : ∀ r : ℝ, evenSeries (physicalCorrection β a₀ a₂) r ≤ B_S * factorialSymbol p b r :=
    fun r => CovarianceAux.evenSeries_le_mul_factorialSymbol hp0 hcoef r
  obtain ⟨c, hc, hsmooth, hper, hcell, hseries, hterm, hsum⟩ :=
    NlsGge.Specification.PR07SF.compatibleCutoffField_cellToCircleAdapter_signFree r χ cell cv hp hb (evenSeries (physicalCorrection β a₀ a₂)) η B_S hcS
      hlow hup B_S β a₀ a₂ hcoef s hs₁ hs₂ hdom
  set f : ℝ → ℂ := (r.compatibleCutoffField χ cell.origin cv).toFun with hf
  have hf_smooth : ContDiff ℝ ∞ f := contDiffOn_univ.mp (by simpa [f] using
      (r.compatibleCutoffField χ cell.origin cv).contDiffOn)
  have hts : tsupport f ⊆ Set.Ioo (0 : ℝ) cell.period := by
    simpa [f] using r.tsupport_compatibleCutoffField_subset χ cell cv
  have hzero : ∀ x, x ∉ Set.Ioo (0 : ℝ) cell.period → f x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun h => hx (hts h))
  refine ⟨c, fun n => ?_, ?_⟩
  · rw [hc n]; exact (congrFun (periodicFourierCoeff_eq_cellFourierCoeff hT f hzero) n).symm
  · set u := fourierSeriesTsum cell.period (c : ℤ → ℂ) with hu
    have hQ : ∀ j, periodCharge j cell.period f = periodCharge j cell.period u := fun j =>
      (smoothPeriodic_periodCharge_eq_of_eqOn_openCell hT f u hf_smooth hsmooth
        (fun x hx => (hcell x hx).symm) j)
    have hR1 : remainderOn (convexSobolevWeight hp0 ⟨B_S, η, hS'⟩ s) cell.period 1 c =
        periodCharge 1 cell.period u - qForm hp0 ⟨B_S, η, hS'⟩ s 1 c := by
      simp [remainderOn, scalarRemainder, qForm, u]
    have hQ0 : periodCharge 0 cell.period u = qForm hp0 ⟨B_S, η, hS'⟩ s 0 c := by
      simp [periodCharge_zero, qForm, u]
    have hsumeq : (∑' j : ℕ, relativeNonlinearTerm (physicalCorrection β a₀ a₂) cell.period f j) =
        summedRemainder (convexSobolevWeight hp0 ⟨B_S, η, hS'⟩ s) cell.period (physicalCorrection β a₀ a₂) c := by
      unfold summedRemainder
      exact tsum_congr hterm
    set w := convexSobolevWeight hp0 ⟨B_S, η, hS'⟩ s with hw
    set R1 := remainderOn w cell.period 1 c with hR1def
    have hseries' : Summable (fun j : ℕ => physicalCorrection β a₀ a₂ j * remainderOn w cell.period j c) := hseries
    have hfin : Summable (fun j : ℕ => if j = 1 then a₂ * R1 else 0) :=
      (hasSum_ite_eq 1 (a₂ * R1)).summable
    have hsumtail : Summable (fun j : ℕ => tailCoeff β a₀ a₂ j * remainderOn w cell.period j c) :=
      (hseries'.sub hfin).congr (fun j => by
        by_cases hj : j = 1
        · subst hj; simp only [tailCoeff, if_true, sub_mul]; rfl
        · simp [tailCoeff, hj])
    have hsplit : summedRemainder w cell.period (physicalCorrection β a₀ a₂) c =
        summedRemainder w cell.period (tailCoeff β a₀ a₂) c + a₂ * R1 := by
      unfold summedRemainder
      have hj : ∀ j : ℕ, physicalCorrection β a₀ a₂ j * remainderOn w cell.period j c =
          tailCoeff β a₀ a₂ j * remainderOn w cell.period j c + (if j = 1 then a₂ * R1 else 0) := by
        intro j
        by_cases h1 : j = 1
        · subst h1; simp only [tailCoeff, if_true]; ring
        · simp [tailCoeff, h1]
      rw [tsum_congr hj, hsumtail.tsum_add hfin, tsum_ite_eq]
    rw [hsumeq, hsplit, hQ 0, hQ 1, hQ0]
    unfold Fcirc
    have h1 : periodCharge 1 cell.period u = R1 + qForm hp0 ⟨B_S, η, hS'⟩ s 1 c := by
      rw [hR1]; ring
    rw [h1]
    ring

end NlsGge.Specification.SP05Cond.G3.PR07SF
end
end PR07SFG3

section PR07SFLoc
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
/-! ## G3 identification: the actual localized scalar potential is `Fcirc ∘ localizedHilbert` everywhere -/
namespace NlsGge.Specification.SP05Cond.PR07SF

open MeasureTheory
open scoped ENNReal NNReal ContDiff
open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Specification NlsGge.Specification.SP05R1 NlsGge.Specification.SonnetBR3 NlsGge.Hierarchy.Positive
open scoped Classical

theorem localScalarPotential_eq_Fcirc_signFree (A : CollaredRegion) {σ : ℝ} (χ : A.CutoffData σ)
    (cell : A.AuxiliaryCellData χ) {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {β : ℕ → ℝ} {a₀ a₂ : ℝ}
    (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂)) (s : ℝ)
    (hs₁ : 1 / 2 < s) (hs₂ : s < 1 - 1 / p)
    (z : SmoothField A.collarPatch × SmoothField A.interiorPatch) :
    localScalarPotential A χ cell (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s) β a₀ a₂ z =
      G3.Fcirc hp hsc s cell.period
        (localizedHilbert A χ cell (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s) z) := by
  set w := convexSobolevWeight (lt_trans (by norm_num) hp) hsc s with hw
  by_cases hgood : z ∈ A.collarCompatibility ∧ localizedNormSq A χ cell w z < ⊤
  · obtain ⟨hz, hlt⟩ := hgood
    have hdom : (⟨z, hz⟩ : A.collarCompatibility) ∈ A.compatibleWeightedDomain χ cell.origin cell.period w := by
      have : localizedNormSq A χ cell w z =
          periodicWeightedNormSq w cell.period (A.compatibleCutoffField χ cell.origin ⟨z, hz⟩).toFun := by
        unfold localizedNormSq; rw [dif_pos hz]
      show periodicWeightedNormSq w cell.period _ < ⊤
      rw [← this]; exact hlt
    rw [show z = (⟨z, hz⟩ : A.collarCompatibility).1 from rfl,
      localScalarPotential_of_mem A χ cell w β a₀ a₂ ⟨z, hz⟩ hdom]
    obtain ⟨c, hc, hEq⟩ := G3.PR07SF.scalar_eq_Fcirc_signFree A χ cell ⟨z, hz⟩ hp hb hsc s hs₁ hs₂ hdom
    have hmem := (NlsGge.Pilot.weightedCoordinates_mem_l2_iff _ (fun n => w.nonneg (freq cell.period n)) _).2
      (localizedCoeff_summable A χ cell w z hz hlt)
    have hdef : localizedHilbert A χ cell w z = ⟨localizedCoeff A χ cell z, hmem⟩ := dif_pos ⟨hz, hlt⟩
    have hcc : c = localizedHilbert A χ cell w z := by
      apply Subtype.ext
      funext n
      rw [hc n, hdef]
      show _ = localizedCoeff A χ cell z n
      unfold localizedCoeff; rw [dif_pos hz]
    rw [← hcc, ← hEq]
    rfl
  · have h0 : localizedHilbert A χ cell w z = 0 := dif_neg hgood
    have hna : z ∉ A.admissibleCollarPairs χ cell w := by
      rintro ⟨s', hs', rfl⟩
      apply hgood
      refine ⟨s'.2, ?_⟩
      have : localizedNormSq A χ cell w s'.1 =
          periodicWeightedNormSq w cell.period (A.compatibleCutoffField χ cell.origin s').toFun := by
        unfold localizedNormSq; rw [dif_pos s'.2]
      rw [this]; exact hs'
    rw [localScalarPotential_of_not_mem A χ cell w β a₀ a₂ hna, h0, G3.Fcirc_zero]

end NlsGge.Specification.SP05Cond.PR07SF
end
end PR07SFLoc

section PR07SFAe
noncomputable section
namespace NlsGge.Specification.SP05CanonP9.AeEq2.PR07SF

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ContDiff
open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Specification
open NlsGge.Specification.SP05R1 NlsGge.Specification.SonnetBR3 NlsGge.Specification.SP05G4
open NlsGge.Specification.SP05Cond NlsGge.Specification.SP09R1
open NlsGge.Specification.SP05M1c


section AeEq2SF

variable {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {β : ℕ → ℝ} {a₀ a₂ : ℝ}
  (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂)) (s' : ℝ)
  (r : CollaredRegion) {E : TopologicalSpace.Opens ℝ} (hcol : r.collarPatch ≤ E)
  (P : Measure SmoothLocal) [IsProbabilityMeasure P]
  (hPAC : NlsGge.Specification.SP05CanonP9.CompPadAC hp hb hsc r P)
  (χc : ∀ j : {d // d ∈ r.components}, (componentRegion j.1).CutoffData (sigmaStar p))
  (cellc : ∀ j : {d // d ∈ r.components}, (componentRegion j.1).AuxiliaryCellData (χc j))

include hb hPAC in
theorem FN_eq_Fsum_ae_signFree
    (hs₁ : 1 / 2 < s') (hs₂ : s' < 1 - 1 / p) :
    ∀ᵐ z ∂((extMarginal E P).compProd (gaussPi hp hb hsc r hcol)),
      FN r χc cellc hp hsc s' (YN r hcol χc cellc (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s') z) =
        Fsum hp hsc r χc cellc (Ysplit r hcol z) := by
  classical
  have hρ : Measurable (SmoothField.restrict (le_top : E ≤ ⊤) : SmoothLocal → SmoothField E) :=
    smooth_structure_maps_measurable.1 _
  haveI : IsProbabilityMeasure (extMarginal E P) :=
    (Measure.isProbabilityMeasure_map_iff hρ.aemeasurable).2 inferInstance
  have hFN : Measurable (fun z => FN r χc cellc hp hsc s'
      (YN r hcol χc cellc (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s') z)) :=
    (contDiff_FN r χc cellc hp hb hsc s' hs₁ hs₂).continuous.measurable.comp
      (measurable_YN r hcol χc cellc _)
  have hset : MeasurableSet {z | FN r χc cellc hp hsc s'
      (YN r hcol χc cellc (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s') z) =
        Fsum hp hsc r χc cellc (Ysplit r hcol z)} :=
    measurableSet_eq_fun hFN (measurable_FsumY hp hsc r hcol χc cellc)
  rw [Measure.ae_compProd_iff hset]
  filter_upwards  [NlsGge.Specification.SP05CanonP9.AeEq.component_ae_both' hp hb hsc s' r hcol P hPAC χc cellc hs₁] with e he
  haveI : ∀ j : {d // d ∈ r.components},
      IsProbabilityMeasure (gaussianCollarKernel hp hb hsc (componentRegion j.1) (collI r hcol j e)) :=
    fun j => inferInstance
  have hv : ∀ᵐ v ∂(gaussPi hp hb hsc r hcol e), ∀ j : {d // d ∈ r.components},
      (((collI r hcol j e, v j) ∈ (componentRegion j.1).collarCompatibility ∧
          localizedNormSq (componentRegion j.1) (χc j) (cellc j)
            (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s') (collI r hcol j e, v j) < ⊤) ∧
        ((collI r hcol j e, v j) ∈ (componentRegion j.1).collarCompatibility ∧
          localizedNormSq (componentRegion j.1) (χc j) (cellc j)
            (convexSobolevWeight (lt_trans (by norm_num) hp) hsc (sStar p)) (collI r hcol j e, v j) < ⊤)) := by
    rw [ae_all_iff]
    intro j
    exact (measurePreserving_eval (fun j : {d // d ∈ r.components} =>
      gaussianCollarKernel hp hb hsc (componentRegion j.1) (collI r hcol j e)) j).quasiMeasurePreserving.ae (he j)
  filter_upwards [hv] with v hvj
  show FN r χc cellc hp hsc s' _ = Fsum hp hsc r χc cellc _
  unfold FN Fsum
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨⟨hc1, hl1⟩, ⟨-, hl2⟩⟩ := hvj j
  have hG3 := NlsGge.Specification.SP05Cond.PR07SF.localScalarPotential_eq_Fcirc_signFree (componentRegion j.1) (χc j) (cellc j) hp hb hsc
    s' hs₁ hs₂ (collI r hcol j e, v j)
  have hag := potential_weights_agree (componentRegion j.1) (χc j) (cellc j)
    (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s')
    (convexSobolevWeight (lt_trans (by norm_num) hp) hsc (sStar p)) β a₀ a₂ (collI r hcol j e, v j) hc1 hl1 hl2
  show G3.Fcirc hp hsc s' (cellc j).period (localizedHilbert (componentRegion j.1) (χc j) (cellc j)
      (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s') (collI r hcol j e, v j)) =
    localScalarPotential (componentRegion j.1) (χc j) (cellc j) (physicalWeight hp hsc) β a₀ a₂ (collI r hcol j e, v j)
  rw [← hG3]
  exact hag

end AeEq2SF

end NlsGge.Specification.SP05CanonP9.AeEq2.PR07SF
end
end PR07SFAe

-- ===== INLINE p4-pr07/d29s3/PR07SupportTiltSum.lean 4f3667d6d91957e2b40a482d9252ab0cef4c5a57a9bd0b08cd5cfa022d2077b5 =====

/-!
`Fθ(Y) = Σ_i (Φ_{W,A_i} + Σ_ℓ θ_ℓ H_{j_ℓ})(c_i, v_i)` (P2 M1 `tiltedLocalPotential`, physical weight), `π⊗Γ`-a.e.:
the sign-free copy `FN_eq_Fsum_ae_signFree` (gen_sf.py) plus stage 2 `FNθ_eq_FN_add_charges_ae`. -/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Specification.PR07Support

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ContDiff
open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Specification
open NlsGge.Specification.SP05R1 NlsGge.Specification.SonnetBR3 NlsGge.Specification.SP05G4
open NlsGge.Specification.SP05Cond NlsGge.Specification.SP05M1c NlsGge.Specification.SP09R1

section TiltSum

variable {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {β : ℕ → ℝ} {a₀ a₂ : ℝ}
  (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂)) (s' : ℝ)
  (r : CollaredRegion) {E : TopologicalSpace.Opens ℝ} (hcol : r.collarPatch ≤ E)
  (P : Measure SmoothLocal) [IsProbabilityMeasure P]
  (hPAC : NlsGge.Specification.SP05CanonP9.CompPadAC hp hb hsc r P)
  (χc : ∀ j : {d // d ∈ r.components}, (componentRegion j.1).CutoffData (sigmaStar p))
  (cellc : ∀ j : {d // d ∈ r.components}, (componentRegion j.1).AuxiliaryCellData (χc j))

include hb hPAC in
/-- **tilted likelihood identification** (sign-free): `Fθ ∘ Y = Σ_i Φθ_{A_i} ∘ Ysplit_i`, `π⊗Γ`-a.e. -/
theorem FNθ_eq_tiltedSum_ae (hs₁ : 1 / 2 < s') (hs₂ : s' < 1 - 1 / p) {q : ℕ} (idx : Fin q → ℕ)
    (θ : Fin q → ℝ) :
    ∀ᵐ z ∂((extMarginal E P).compProd (gaussPi hp hb hsc r hcol)),
      FNθ hp hsc s' r χc cellc idx θ
          (YN r hcol χc cellc (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s') z) =
        ∑ i : {d // d ∈ r.components},
          PR08Support.tiltedLocalPotential (componentRegion i.1) (χc i) (cellc i) (physicalWeight hp hsc) β a₀ a₂
            idx θ (collI r hcol i z.1, z.2 i) := by
  filter_upwards [NlsGge.Specification.SP05CanonP9.AeEq2.PR07SF.FN_eq_Fsum_ae_signFree hp hb hsc s' r hcol P hPAC
      χc cellc hs₁ hs₂,
    FNθ_eq_FN_add_charges_ae hp hb hsc s' r hcol P hPAC χc cellc hs₁ hs₂ idx θ] with z h1 h2
  rw [h2, h1]
  simp only [Fsum, compPhi, Ysplit, PR08Support.tiltedLocalPotential, Finset.sum_add_distrib]

end TiltSum

end NlsGge.Specification.PR07Support


-- ===== INLINE p4-pr07/d29s3/PR07SupportTiltC3.lean.txt 0d0d9573a961059a0490fa7bc35920e5ae17d5fffcaef54ff06cb26dc7358a58 =====
/-! D-29 stage 3b (p4-pr07-d29): MECHANICAL tilted copies generated by gen_c3.py (diffs in diffs/). -/
section PR07TiltC3
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal
namespace NlsGge.Specification.SP01C3.PR07SF

open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.PositiveEnergy NlsGge.Signed NlsGge.Signed.Periodic
open NlsGge.Specification NlsGge.Specification.SonnetBR3 NlsGge.Specification.SP01R4

local notation "CS[" R "," L "," o "]" => NlsGge.Specification.SP05C2CircCopy.circSig R L o

theorem collar_ac_of_gaussianAC {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    (β : ℕ → ℝ) {a₀ a₂ : ℝ}
    (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
    (R : CollaredRegion) (L : ℝ) (hL : 0 < L) (hcell : PatchInCell R.paddedPatch L)
    (μ : Measure (SmoothPeriodic L)) [IsProbabilityMeasure μ]
    (hγμ : physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc L hL ≪ μ)
    (P : Measure SmoothLocal) (hP : CommonLocalGaussianClass hp hb hsc P) :
    P.map (SmoothField.restrict (le_top : R.collarPatch ≤ ⊤)) ≪
      μ.map (fun u : SmoothPeriodic L => SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u.1) := by
  have hbdd := NlsGge.Specification.SP05M2.isBounded_padded R
  have hcp : R.collarPatch ≤ R.paddedPatch := R.collars_subset_padded
  have hres : Measurable (SmoothField.restrict hcp) := (SmoothField.continuous_restrict hcp).measurable
  have hPpad : P.map (SmoothField.restrict (le_top : R.paddedPatch ≤ ⊤)) ≪
      (physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc L hL).map
        (fun u : SmoothPeriodic L => SmoothField.restrict (le_top : R.paddedPatch ≤ ⊤) u.1) :=
    (hP.2 R.paddedPatch hbdd).trans
      (NlsGge.SP03.K4Positive.hreg p b hp hb _ hsc R _ L (canonicalPatchPeriod_pos _) hL
        (patchInCell_canonicalPatchPeriod _ hbdd) hcell).1
  have h2 := hPpad.map hres
  have e1 : (P.map (SmoothField.restrict (le_top : R.paddedPatch ≤ ⊤))).map (SmoothField.restrict hcp) =
      P.map (SmoothField.restrict (le_top : R.collarPatch ≤ ⊤)) := by
    rw [Measure.map_map hres (SmoothField.continuous_restrict _).measurable]
    congr 1
    funext u
    exact NlsGge.Specification.SP05Cond.restrict_restrict' _ _ u
  have e2 : ((physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc L hL).map
        (fun u : SmoothPeriodic L => SmoothField.restrict (le_top : R.paddedPatch ≤ ⊤) u.1)).map
          (SmoothField.restrict hcp) =
      (physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc L hL).map
        (fun u : SmoothPeriodic L => SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u.1) := by
    rw [Measure.map_map hres (measurable_periodicPatchRestriction _ L)]
    congr 1
    funext u
    exact NlsGge.Specification.SP05Cond.restrict_restrict' _ _ u.1
  rw [e1, e2] at h2
  exact h2.trans (hγμ.map (measurable_periodicPatchRestriction _ L))

theorem tilted_clause3_region {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    (β : ℕ → ℝ) {a₀ a₂ : ℝ}
    (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
    (R : CollaredRegion) (χ : R.CutoffData (sigmaStar p)) (cell : R.AuxiliaryCellData χ)
    (χc : ∀ i : {c // c ∈ R.components}, (componentRegion i.1).CutoffData (sigmaStar p))
    (cellc : ∀ i : {c // c ∈ R.components}, (componentRegion i.1).AuxiliaryCellData (χc i))
    {q : ℕ} (idx : Fin q → ℕ) (θ : Fin q → ℝ)
    (hFfin : ∀ (L : ℝ) (hL : 0 < L), ∫⁻ u, PR08Support.tiltedDensity β a₀ a₂ idx θ L u
      ∂(physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc L hL) < ⊤)
    (P : Measure SmoothLocal) (hP : CommonLocalGaussianClass hp hb hsc P) :
    ∀ᵐ u ∂P,
      Measure.map (componentInteriorTuple R)
          (PR08Support.tiltedCollarKernel hp hb hsc R χ cell idx θ (SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u)) =
        Measure.pi (fun i : {c // c ∈ R.components} =>
          PR08Support.tiltedCollarKernel hp hb hsc (componentRegion i.1) (χc i) (cellc i) idx θ
            (SmoothField.restrict (componentRegion_collar_le R i.2)
              (SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u))) := by
  obtain ⟨L₀, hL₀⟩ := PR08Support.tilted_circle_identity hp hb β a₀ a₂ hsc R χ cell idx
  choose Lc hLc using fun i : {c // c ∈ R.components} =>
    PR08Support.tilted_circle_identity hp hb β a₀ a₂ hsc (componentRegion i.1) (χc i) (cellc i) idx
  obtain ⟨T₀, -, hTk⟩ := NlsGge.Specification.SP05B5.gk_exterior_large (β := β) (a₀ := a₀) (a₂ := a₂) hp hb hsc R
  set L : ℝ := |L₀| + |T₀| + 1 + ∑ i, |Lc i| with hLdef
  have hsum : 0 ≤ ∑ i, |Lc i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hL : 0 < L := by linarith [abs_nonneg L₀, abs_nonneg T₀]
  have hTL : T₀ < L := by linarith [le_abs_self T₀, abs_nonneg L₀]
  have hL₀L : L₀ ≤ L := by linarith [le_abs_self L₀, abs_nonneg T₀]
  have hLcL : ∀ i, Lc i ≤ L := fun i => by
    have := Finset.single_le_sum (f := fun j => |Lc j|) (fun j _ => abs_nonneg (Lc j)) (Finset.mem_univ i)
    linarith [le_abs_self (Lc i), abs_nonneg L₀, abs_nonneg T₀]
  obtain ⟨hcellL, -⟩ := hTk L hL hTL
  have hpc : (R.paddedPatch : Set ℝ) ⊆ Set.Ioo (-(L / 2)) (L / 2) := subset_closure.trans hcellL
  have hpad : (R.paddedPatch : Set ℝ) ⊆ Set.Ioo (-(L / 2)) (-(L / 2) + L) := fun x hx =>
    ⟨(hpc hx).1, by linarith [(hpc hx).2]⟩
  set γL := physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc L hL with hγL
  haveI : IsProbabilityMeasure γL := (physicalGaussianLaw_characterization p b hp hb _ hsc L hL).1
  set Z : ℝ≥0∞ := ∫⁻ u, PR08Support.tiltedDensity β a₀ a₂ idx θ L u ∂γL with hZ
  have hZfin : Z < ⊤ := hFfin L hL
  have hdpos : ∀ u, PR08Support.tiltedDensity β a₀ a₂ idx θ L u ≠ 0 := fun u =>
    (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have hZpos : Z ≠ 0 := by
    intro h0
    rw [hZ, lintegral_eq_zero_iff (PR08Support.measurable_tiltedDensity β a₀ a₂ idx θ L)] at h0
    obtain ⟨u, hu⟩ := h0.exists
    exact hdpos u hu
  set μ : Measure (SmoothPeriodic L) := Z⁻¹ • γL.withDensity (PR08Support.tiltedDensity β a₀ a₂ idx θ L) with hμdef
  haveI hμ : IsProbabilityMeasure μ := ⟨by
    rw [hμdef, Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hZpos hZfin.ne⟩
  have hγμ : γL ≪ μ := by
    have h1 : γL ≪ γL.withDensity (PR08Support.tiltedDensity β a₀ a₂ idx θ L) :=
      withDensity_absolutelyContinuous' (PR08Support.measurable_tiltedDensity β a₀ a₂ idx θ L).aemeasurable
        (Eventually.of_forall hdpos)
    refine h1.trans ?_
    intro s hs
    rw [hμdef, Measure.smul_apply, smul_eq_mul, mul_eq_zero] at hs
    rcases hs with h | h
    · exact absurd h (ENNReal.inv_ne_zero.2 hZfin.ne)
    · exact h
  have hpadi : ∀ i : {c // c ∈ R.components},
      ((componentRegion i.1).paddedPatch : Set ℝ) ⊆ Set.Ioo (-(L / 2)) (-(L / 2) + L) :=
    fun i x hx => hpad (componentRegion_padded_le R i.2 hx)
  have hm : ∀ i : {c // c ∈ R.components}, CS[R, L, -(L / 2)] ≤ CS[componentRegion i.1, L, -(L / 2)] :=
    fun i => NlsGge.Specification.SP05C2CircCopy.circSig_mono
      (fun x hx => componentRegion_interior_le R i.2 hx) L (-(L / 2))
  have hmle : CS[R, L, -(L / 2)] ≤ (inferInstance : MeasurableSpace (SmoothPeriodic L)) :=
    (NlsGge.Specification.SP05C2.circSig_le_circExt R L (-(L / 2)) hL hpad hpc).trans
      (NlsGge.Specification.SP05B5.circExt_le R L)
  have hcol : Measurable[CS[R, L, -(L / 2)]]
      (fun u : SmoothPeriodic L => SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u.1) :=
    NlsGge.Specification.SP05C2CircCopy.measurable_restrict_circSig R L (-(L / 2)) R.collarPatch fun x hx =>
      ⟨Set.Ioo_subset_Ico_self (hpad (SetLike.coe_subset_coe.mpr R.collars_subset_padded hx)),
        fun hi => (NlsGge.Specification.SP05G4.collarPatch_le_exteriorPatch R hx) (subset_closure hi)⟩
  have hXm : ∀ i j : {c // c ∈ R.components}, j ≠ i → Measurable[CS[componentRegion i.1, L, -(L / 2)]]
      (fun u : SmoothPeriodic L => SmoothField.restrict (le_top : (componentRegion j.1).interiorPatch ≤ ⊤) u.1) := by
    intro i j hij
    refine NlsGge.Specification.SP05C2CircCopy.measurable_restrict_circSig (componentRegion i.1) L (-(L / 2)) _
      fun x hx => ?_
    have hxj : x ∈ j.1.interior := by
      have h : x ∈ (componentRegion j.1).interior := hx
      rwa [componentRegion_interior_eq] at h
    refine ⟨Set.Ioo_subset_Ico_self (hpadi j ((componentRegion j.1).interior_subset_padded hx)), ?_⟩
    rw [componentRegion_interior_eq]
    exact component_interiors_disjoint R i j hij hxj
  have HR := fun f hf hfb g hg hgb => hL₀ θ L hL hL₀L (-(L / 2)) hpad hZfin μ Z⁻¹ rfl f hf hfb g hg hgb
  have Hi := fun (i : {c // c ∈ R.components}) f hf hfb g hg hgb =>
    hLc i θ L hL (hLcL i) (-(L / 2)) (hpadi i) hZfin μ Z⁻¹ rfl f hf hfb g hg hgb
  have hae := kernel_product_of_cond μ R (-(L / 2)) hm hmle (PR08Support.tiltedCollarKernel hp hb hsc R χ cell idx θ)
    (fun i => PR08Support.tiltedCollarKernel hp hb hsc (componentRegion i.1) (χc i) (cellc i) idx θ) hcol hXm HR Hi
  have hac := collar_ac_of_gaussianAC hp hb β hsc R L hL hcellL μ hγμ P hP
  exact ae_of_ae_map (SmoothField.continuous_restrict _).measurable.aemeasurable (hac.ae_le hae)

end NlsGge.Specification.SP01C3.PR07SF
end
end PR07TiltC3


-- ===== INLINE p4-pr07/d29s3/PR07SupportTiltG4.lean.txt aef89510348bc4c844a8f38b066cd2239dfa6deac8d30bcc99abd89b5fb6390d =====
/-! D-29 stage 3c (p4-pr07-d29): MECHANICAL tilted copy of FA SP05G4 G4/G5 block, generated by gen_g4.py. -/
section PR07TiltG4
set_option autoImplicit false
noncomputable section
namespace NlsGge.Specification.SP05G4.PR07T

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.PositiveEnergy NlsGge.Signed NlsGge.Signed.Periodic
open NlsGge.Specification NlsGge.Specification.SonnetBR3 NlsGge.Specification.SP05R1
open NlsGge.Specification.SP09R1

section T

variable {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {β : ℕ → ℝ} {a₀ a₂ : ℝ}
  (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂)) {nq : ℕ} (idx : Fin nq → ℕ) (θ : Fin nq → ℝ)

noncomputable def physComp (r : CollaredRegion) {E : TopologicalSpace.Opens ℝ} (hcol : r.collarPatch ≤ E)
    (χc : ∀ i : {d // d ∈ r.components}, (componentRegion i.1).CutoffData (sigmaStar p))
    (cellc : ∀ i : {d // d ∈ r.components}, (componentRegion i.1).AuxiliaryCellData (χc i))
    (i : {d // d ∈ r.components}) :
    Kernel (SmoothField E) (SmoothField (componentRegion i.1).interiorPatch) :=
  (PR08Support.tiltedCollarKernel hp hb hsc (componentRegion i.1) (χc i) (cellc i) idx θ).comap (collI r hcol i)
    (measurable_collI r hcol i)

instance physComp_isMarkov (r : CollaredRegion) {E : TopologicalSpace.Opens ℝ} (hcol : r.collarPatch ≤ E)
    (χc : ∀ i : {d // d ∈ r.components}, (componentRegion i.1).CutoffData (sigmaStar p))
    (cellc : ∀ i : {d // d ∈ r.components}, (componentRegion i.1).AuxiliaryCellData (χc i))
    (i : {d // d ∈ r.components}) : IsMarkovKernel (physComp hp hb hsc idx θ r hcol χc cellc i) :=
  Kernel.IsMarkovKernel.comap _ _

/-- `Γ^e = ⊗_i q_{A_i}(r_{C_{A_i}} e, ·)`. -/

noncomputable def physPi (r : CollaredRegion) {E : TopologicalSpace.Opens ℝ} (hcol : r.collarPatch ≤ E)
    (χc : ∀ i : {d // d ∈ r.components}, (componentRegion i.1).CutoffData (sigmaStar p))
    (cellc : ∀ i : {d // d ∈ r.components}, (componentRegion i.1).AuxiliaryCellData (χc i)) :
    Kernel (SmoothField E) (∀ i : {d // d ∈ r.components}, SmoothField (componentRegion i.1).interiorPatch) :=
  piKernel (fun i => physComp hp hb hsc idx θ r hcol χc cellc i)

instance physPi_isMarkov (r : CollaredRegion) {E : TopologicalSpace.Opens ℝ} (hcol : r.collarPatch ≤ E)
    (χc : ∀ i : {d // d ∈ r.components}, (componentRegion i.1).CutoffData (sigmaStar p))
    (cellc : ∀ i : {d // d ∈ r.components}, (componentRegion i.1).AuxiliaryCellData (χc i)) :
    IsMarkovKernel (physPi hp hb hsc idx θ r hcol χc cellc) := piKernel_isMarkov _

/-- The component potential `Φ_{A_i}` (the one inside `physicalCollarKernel`). -/

noncomputable def compPhi (r : CollaredRegion)
    (χc : ∀ i : {d // d ∈ r.components}, (componentRegion i.1).CutoffData (sigmaStar p))
    (cellc : ∀ i : {d // d ∈ r.components}, (componentRegion i.1).AuxiliaryCellData (χc i))
    (i : {d // d ∈ r.components}) :
    SmoothField (componentRegion i.1).collarPatch → SmoothField (componentRegion i.1).interiorPatch → ℝ :=
  fun c v => PR08Support.tiltedLocalPotential (componentRegion i.1) (χc i) (cellc i) (physicalWeight hp hsc) β a₀ a₂ idx θ (c, v)

/-- `Y(e,v) = (r_{C_{A_i}} e, v_i)_i`, the localized data `(c_i, v_i)` of every component. -/

noncomputable def Fsum (r : CollaredRegion)
    (χc : ∀ i : {d // d ∈ r.components}, (componentRegion i.1).CutoffData (sigmaStar p))
    (cellc : ∀ i : {d // d ∈ r.components}, (componentRegion i.1).AuxiliaryCellData (χc i)) :
    (∀ i : {d // d ∈ r.components},
        SmoothField (componentRegion i.1).collarPatch × SmoothField (componentRegion i.1).interiorPatch) → ℝ :=
  fun h => ∑ i, compPhi hp hsc idx θ r χc cellc i (h i).1 (h i).2

theorem measurable_compPhi (r : CollaredRegion)
    (χc : ∀ i : {d // d ∈ r.components}, (componentRegion i.1).CutoffData (sigmaStar p))
    (cellc : ∀ i : {d // d ∈ r.components}, (componentRegion i.1).AuxiliaryCellData (χc i))
    (i : {d // d ∈ r.components}) :
    Measurable (Function.uncurry (compPhi hp hsc idx θ r χc cellc i)) :=
  PR08Support.measurable_tiltedLocalPotential (componentRegion i.1) (χc i) (cellc i) (physicalWeight hp hsc) β a₀ a₂ idx θ

theorem measurable_FsumY (r : CollaredRegion) {E : TopologicalSpace.Opens ℝ} (hcol : r.collarPatch ≤ E)
    (χc : ∀ i : {d // d ∈ r.components}, (componentRegion i.1).CutoffData (sigmaStar p))
    (cellc : ∀ i : {d // d ∈ r.components}, (componentRegion i.1).AuxiliaryCellData (χc i)) :
    Measurable (fun z => Fsum hp hsc idx θ r χc cellc (Ysplit r hcol z)) := by
  unfold Fsum Ysplit
  refine Finset.measurable_sum _ fun i _ => ?_
  have hm := measurable_compPhi hp hsc idx θ r χc cellc i
  exact hm.comp (((measurable_collI r hcol i).comp measurable_fst).prodMk
    ((measurable_pi_apply i).comp measurable_snd))

theorem inner_eq (r : CollaredRegion) {E : TopologicalSpace.Opens ℝ} (hcol : r.collarPatch ≤ E)
    (χc : ∀ i : {d // d ∈ r.components}, (componentRegion i.1).CutoffData (sigmaStar p))
    (cellc : ∀ i : {d // d ∈ r.components}, (componentRegion i.1).AuxiliaryCellData (χc i))
    (e : SmoothField E)
    (he : ∀ i, collI r hcol i e ∈
      PR08Support.tiltedGoodCollarSet hp hb hsc (componentRegion i.1) (χc i) (cellc i) idx θ)
    (T : Set (∀ i : {d // d ∈ r.components}, SmoothField (componentRegion i.1).interiorPatch))
    (hT : MeasurableSet T) :
    ∫⁻ v in T, ENNReal.ofReal (Real.exp (-Fsum hp hsc idx θ r χc cellc (Ysplit r hcol (e, v)))) /
        normalizer (gaussPi hp hb hsc r hcol) (Ysplit r hcol) (Fsum hp hsc idx θ r χc cellc) e
      ∂(gaussPi hp hb hsc r hcol e) = physPi hp hb hsc idx θ r hcol χc cellc e T := by
  classical
  -- the data at `e`
  set q : ∀ i : {d // d ∈ r.components}, Measure (SmoothField (componentRegion i.1).interiorPatch) :=
    fun i => gaussianCollarKernel hp hb hsc (componentRegion i.1) (collI r hcol i e) with hq
  haveI : ∀ i, IsProbabilityMeasure (q i) := fun i => by rw [hq]; infer_instance
  set w : ∀ i : {d // d ∈ r.components}, SmoothField (componentRegion i.1).interiorPatch → ℝ≥0∞ :=
    fun i v => collarWeight (compPhi hp hsc idx θ r χc cellc i) (collI r hcol i e) v with hw
  have hwm : ∀ i, Measurable (w i) := fun i => by
    have := measurable_collarWeight' (measurable_compPhi hp hsc idx θ r χc cellc i)
    exact this.comp measurable_prodMk_left
  set Z : {d // d ∈ r.components} → ℝ≥0∞ := fun i =>
    collarNormalizer (gaussianCollarKernel hp hb hsc (componentRegion i.1))
      (compPhi hp hsc idx θ r χc cellc i) (collI r hcol i e) with hZ
  have hZpos : ∀ i, 0 < Z i ∧ Z i < ⊤ := fun i =>
    normalizer_pos_finite_of_good _ _ _ _ (he i)
  have hZint : ∀ i, ∫⁻ x, w i x ∂(q i) = Z i := fun i => rfl
  have hΓ : gaussPi hp hb hsc r hcol e = Measure.pi q := rfl
  have hdens : ∀ v : (∀ i : {d // d ∈ r.components}, SmoothField (componentRegion i.1).interiorPatch),
      ENNReal.ofReal (Real.exp (-Fsum hp hsc idx θ r χc cellc (Ysplit r hcol (e, v)))) = ∏ i, w i (v i) := by
    intro v
    unfold Fsum Ysplit
    exact exp_neg_sum_ofReal Finset.univ _
  have hnorm : normalizer (gaussPi hp hb hsc r hcol) (Ysplit r hcol) (Fsum hp hsc idx θ r χc cellc) e =
      ∏ i, Z i := by
    unfold normalizer
    simp_rw [hdens]
    rw [hΓ, lintegral_pi_prod q w hwm]
    exact Finset.prod_congr rfl fun i _ => hZint i
  simp_rw [hdens, hnorm]
  rw [← withDensity_apply _ hT, hΓ, pi_normalized_withDensity q w hwm Z hZint
    (fun i => (hZpos i).1.ne') (fun i => (hZpos i).2.ne)]
  show _ = (Measure.pi (fun i => physComp hp hb hsc idx θ r hcol χc cellc i e)) T
  congr 1
  refine congrArg Measure.pi (funext fun i => ?_)
  show (Z i)⁻¹ • (q i).withDensity (w i) = PR08Support.tiltedCollarKernel hp hb hsc (componentRegion i.1) (χc i) (cellc i) idx θ
    (collI r hcol i e)
  exact (normalizedCollarMeasure_of_good _ _ _ _ _ (he i)).symm

theorem measurable_normalizer (r : CollaredRegion) {E : TopologicalSpace.Opens ℝ}
    (hcol : r.collarPatch ≤ E)
    (χc : ∀ i : {d // d ∈ r.components}, (componentRegion i.1).CutoffData (sigmaStar p))
    (cellc : ∀ i : {d // d ∈ r.components}, (componentRegion i.1).AuxiliaryCellData (χc i)) :
    Measurable (normalizer (gaussPi hp hb hsc r hcol) (Ysplit r hcol) (Fsum hp hsc idx θ r χc cellc)) := by
  unfold normalizer
  exact Measurable.lintegral_kernel_prod_right' (κ := gaussPi hp hb hsc r hcol)
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_FsumY hp hsc idx θ r hcol χc cellc).neg))

theorem measurable_density (r : CollaredRegion) {E : TopologicalSpace.Opens ℝ}
    (hcol : r.collarPatch ≤ E)
    (χc : ∀ i : {d // d ∈ r.components}, (componentRegion i.1).CutoffData (sigmaStar p))
    (cellc : ∀ i : {d // d ∈ r.components}, (componentRegion i.1).AuxiliaryCellData (χc i)) :
    Measurable (fun z : SmoothField E × (∀ i : {d // d ∈ r.components}, SmoothField (componentRegion i.1).interiorPatch) =>
      ENNReal.ofReal (Real.exp (-Fsum hp hsc idx θ r χc cellc (Ysplit r hcol z))) /
        normalizer (gaussPi hp hb hsc r hcol) (Ysplit r hcol) (Fsum hp hsc idx θ r χc cellc) z.1) := by
  simp_rw [div_eq_mul_inv]
  exact (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    (measurable_FsumY hp hsc idx θ r hcol χc cellc).neg)).mul
    ((measurable_normalizer hp hb hsc idx θ r hcol χc cellc).comp measurable_fst).inv

/-- `normalizedJoint` is the composition product with the product kernel `⊗ K_{W,A_i}` as soon as the
component collars are good `π`-almost surely. -/

theorem normalizedJoint_eq_compProd_physPi (r : CollaredRegion) {E : TopologicalSpace.Opens ℝ}
    (hcol : r.collarPatch ≤ E)
    (χc : ∀ i : {d // d ∈ r.components}, (componentRegion i.1).CutoffData (sigmaStar p))
    (cellc : ∀ i : {d // d ∈ r.components}, (componentRegion i.1).AuxiliaryCellData (χc i))
    (π : Measure (SmoothField E)) [IsProbabilityMeasure π]
    (hgood : ∀ᵐ e ∂π, ∀ i, collI r hcol i e ∈
      PR08Support.tiltedGoodCollarSet hp hb hsc (componentRegion i.1) (χc i) (cellc i) idx θ) :
    normalizedJoint π (gaussPi hp hb hsc r hcol) (Ysplit r hcol) (Fsum hp hsc idx θ r χc cellc) =
      π.compProd (physPi hp hb hsc idx θ r hcol χc cellc) := by
  have hd := measurable_density hp hb hsc idx θ r hcol χc cellc
  have hrect : ∀ S T, MeasurableSet S → MeasurableSet T →
      π.compProd (physPi hp hb hsc idx θ r hcol χc cellc) (S ×ˢ T) =
        normalizedJoint π (gaussPi hp hb hsc r hcol) (Ysplit r hcol) (Fsum hp hsc idx θ r χc cellc) (S ×ˢ T) := by
    intro S T hS hT
    unfold normalizedJoint
    rw [withDensity_apply _ (hS.prod hT), Measure.setLIntegral_compProd hd hS hT,
      Measure.compProd_apply_prod hS hT]
    refine lintegral_congr_ae ?_
    have : ∀ᵐ e ∂π.restrict S, ∀ i, collI r hcol i e ∈
        PR08Support.tiltedGoodCollarSet hp hb hsc (componentRegion i.1) (χc i) (cellc i) idx θ :=
      ae_restrict_of_ae hgood
    filter_upwards [this] with e he
    exact (inner_eq hp hb hsc idx θ r hcol χc cellc e he T hT).symm
  refine (ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_).symm
  · rintro _ ⟨S, hS, T, hT, rfl⟩
    exact hrect S T hS hT
  · simpa using hrect Set.univ Set.univ MeasurableSet.univ MeasurableSet.univ

def GoodCollarFullMeasure (r : CollaredRegion) (χ : r.CutoffData (sigmaStar p))
    (cell : r.AuxiliaryCellData χ) : Prop :=
  ∀ P : Measure SmoothLocal, SP01R4.CommonLocalGaussianClass hp hb hsc P →
    P ((SmoothField.restrict (le_top : r.collarPatch ≤ ⊤))⁻¹'
      (PR08Support.tiltedGoodCollarSet hp hb hsc r χ cell idx θ)ᶜ) = 0

/-- SP-01 (amended) clause (3), for ONE family entry `k` (here `c = F.choice k`, `χ = A.cutoff k`,
`cell = A.cell k`), verbatim: for all component cutoff data the kernel of the union, pushed to the component
tuple, is the product of the component kernels, almost surely for every law of the common local class. -/

def SP01Clause3At (c : ExteriorChoice) (χ : c.region.CutoffData (sigmaStar p))
    (cell : c.region.AuxiliaryCellData χ) : Prop :=
  ∀ (χc : ∀ i : {d // d ∈ c.region.components}, (componentRegion i.1).CutoffData (sigmaStar p))
    (cellc : ∀ i : {d // d ∈ c.region.components}, (componentRegion i.1).AuxiliaryCellData (χc i)),
  ∀ P : Measure SmoothLocal, SP01R4.CommonLocalGaussianClass hp hb hsc P →
    ∀ᵐ u ∂P,
      Measure.map (componentInteriorTuple c.region)
          (PR08Support.tiltedCollarKernel hp hb hsc c.region χ cell idx θ (restrictCollar c u)) =
        Measure.pi (fun i : {d // d ∈ c.region.components} =>
          PR08Support.tiltedCollarKernel hp hb hsc (componentRegion i.1) (χc i) (cellc i) idx θ
            (SmoothField.restrict (componentRegion_collar_le c.region i.2) (restrictCollar c u)))

/-- The whole of clause (3) of `sp01_r4` over a family `F` with admissibility data `A`, and its entrywise form. -/

theorem componentGood_ae_extMarginal (c : ExteriorChoice) {E : TopologicalSpace.Opens ℝ}
    (hcol : c.region.collarPatch ≤ E)
    (χc : ∀ i : {d // d ∈ c.region.components}, (componentRegion i.1).CutoffData (sigmaStar p))
    (cellc : ∀ i : {d // d ∈ c.region.components}, (componentRegion i.1).AuxiliaryCellData (χc i))
    (P : Measure SmoothLocal) (hP : SP01R4.CommonLocalGaussianClass hp hb hsc P)
    (hgood : ∀ i, GoodCollarFullMeasure hp hb hsc idx θ (componentRegion i.1) (χc i) (cellc i)) :
    ∀ᵐ e ∂(extMarginal E P), ∀ i, collI c.region hcol i e ∈
      PR08Support.tiltedGoodCollarSet hp hb hsc (componentRegion i.1) (χc i) (cellc i) idx θ := by
  have hρ : Measurable (SmoothField.restrict (le_top : E ≤ ⊤) : SmoothLocal → SmoothField E) :=
    smooth_structure_maps_measurable.1 _
  rw [ae_all_iff]
  intro i
  have hgm : MeasurableSet (PR08Support.tiltedGoodCollarSet hp hb hsc (componentRegion i.1) (χc i) (cellc i) idx θ) :=
    measurableSet_goodCollarSet' _ (fun c v => PR08Support.tiltedLocalPotential (componentRegion i.1) (χc i) (cellc i)
      (physicalWeight hp hsc) β a₀ a₂ idx θ (c, v)) (PR08Support.measurable_tiltedLocalPotential (componentRegion i.1) (χc i) (cellc i)
      (physicalWeight hp hsc) β a₀ a₂ idx θ) _
      ((componentRegion i.1).measurableSet_admissibleCollarPairs (χc i) (cellc i) (physicalWeight hp hsc))
      _ (fun _ => MeasurableSet.univ)
  have hset : MeasurableSet {e : SmoothField E | collI c.region hcol i e ∈
      PR08Support.tiltedGoodCollarSet hp hb hsc (componentRegion i.1) (χc i) (cellc i) idx θ} :=
    (measurable_collI c.region hcol i) hgm
  unfold extMarginal
  rw [ae_map_iff hρ.aemeasurable hset]
  have h0 := hgood i P hP
  rw [measure_eq_zero_iff_ae_notMem] at h0
  filter_upwards [h0] with u hu
  show collI c.region hcol i (SmoothField.restrict (le_top : E ≤ ⊤) u) ∈ _
  unfold collI
  rw [restrict_restrict]
  by_contra hcon
  exact hu hcon

/-- **G4.** `origJoint = normalizedJoint`.
For the entry `c` of the family with its concrete kernel `K_{W,A} = physicalCollarKernel c.region χ cell`:
* `hI`: the exterior identity (conjunct 2 of the class `𝒞_W`, in particular `ExteriorIdentity`);
* `hP`: `P` is in the common local `S`-Gaussian class;
* `h3`: SP-01 clause (3) at this entry (product factorization of the kernel);
* `hgood`: the good collar sets of the components have full measure (SP-01 clause (1)-type fact, for the
  component regions; see REPORT_g4.md: this is the one fact not delivered by the amended SP-01 as stated);
* `hE`, `hcol`: the exterior patch `E` lies in the exterior of `A` and contains the collars.
The conclusion is `origJoint E c.region P = normalizedJoint π Γ Y F` with `π = P ∘ r_E⁻¹`,
`Γ^e = ⊗_i q_{A_i}(r_{C_{A_i}} e, ·)`, `Y(e,v) = (r_{C_{A_i}} e, v_i)_i`, `F(h) = ∑_i Φ_{A_i}(h_i)`. -/

theorem g4_origJoint_eq_normalizedJoint (c : ExteriorChoice)
    (χ : c.region.CutoffData (sigmaStar p)) (cell : c.region.AuxiliaryCellData χ)
    (χc : ∀ i : {d // d ∈ c.region.components}, (componentRegion i.1).CutoffData (sigmaStar p))
    (cellc : ∀ i : {d // d ∈ c.region.components}, (componentRegion i.1).AuxiliaryCellData (χc i))
    {E : TopologicalSpace.Opens ℝ} (hE : E ≤ c.region.exteriorPatch) (hcol : c.region.collarPatch ≤ E)
    (P : Measure SmoothLocal) (hP : SP01R4.CommonLocalGaussianClass hp hb hsc P)
    (hI : ExteriorIdentity P c (PR08Support.tiltedCollarKernel hp hb hsc c.region χ cell idx θ))
    (h3 : SP01Clause3At hp hb hsc idx θ c χ cell)
    (hgood : ∀ i, GoodCollarFullMeasure hp hb hsc idx θ (componentRegion i.1) (χc i) (cellc i)) :
    origJoint E c.region P =
      normalizedJoint (extMarginal E P) (gaussPi hp hb hsc c.region hcol) (Ysplit c.region hcol)
        (Fsum hp hsc idx θ c.region χc cellc) := by
  haveI : IsProbabilityMeasure P := hP.1
  have hρ : Measurable (SmoothField.restrict (le_top : E ≤ ⊤) : SmoothLocal → SmoothField E) :=
    smooth_structure_maps_measurable.1 _
  haveI : IsProbabilityMeasure (extMarginal E P) := (Measure.isProbabilityMeasure_map_iff hρ.aemeasurable).2 inferInstance
  rw [normalizedJoint_eq_compProd_physPi hp hb hsc idx θ c.region hcol χc cellc (extMarginal E P)
    (componentGood_ae_extMarginal hp hb hsc idx θ c hcol χc cellc P hP hgood),
    origJoint_eq_compProd P c _ hI hE hcol]
  unfold extMarginal
  refine compProd_congr_of_ae_map P hρ _ _ ?_
  filter_upwards [h3 χc cellc P hP] with u hu
  rw [tupleKernel_apply, restrict_restrict hcol le_top u]
  show Measure.map (componentInteriorTuple c.region) (PR08Support.tiltedCollarKernel hp hb hsc c.region χ cell idx θ (restrictCollar c u)) = _
  rw [hu]
  show _ = Measure.pi (fun i => PR08Support.tiltedCollarKernel hp hb hsc (componentRegion i.1) (χc i) (cellc i) idx θ
    (collI c.region hcol i (SmoothField.restrict (le_top : E ≤ ⊤) u)))
  refine congrArg Measure.pi (funext fun i => ?_)
  unfold collI restrictCollar
  rw [restrict_restrict, restrict_restrict]

/-- The component normalizer `Z_i(e) = ∫ e^{-Φ_{A_i}(r_{C_{A_i}} e, v)} q_{A_i}(r_{C_{A_i}} e, dv)`. -/

noncomputable def compZ (r : CollaredRegion) {E : TopologicalSpace.Opens ℝ} (hcol : r.collarPatch ≤ E)
    (χc : ∀ i : {d // d ∈ r.components}, (componentRegion i.1).CutoffData (sigmaStar p))
    (cellc : ∀ i : {d // d ∈ r.components}, (componentRegion i.1).AuxiliaryCellData (χc i))
    (e : SmoothField E) (i : {d // d ∈ r.components}) : ℝ≥0∞ :=
  collarNormalizer (gaussianCollarKernel hp hb hsc (componentRegion i.1))
    (compPhi hp hsc idx θ r χc cellc i) (collI r hcol i e)

/-- The normalizer is the product of the component normalizers (no goodness needed). -/

theorem normalizer_eq_prod (r : CollaredRegion) {E : TopologicalSpace.Opens ℝ} (hcol : r.collarPatch ≤ E)
    (χc : ∀ i : {d // d ∈ r.components}, (componentRegion i.1).CutoffData (sigmaStar p))
    (cellc : ∀ i : {d // d ∈ r.components}, (componentRegion i.1).AuxiliaryCellData (χc i))
    (e : SmoothField E) :
    normalizer (gaussPi hp hb hsc r hcol) (Ysplit r hcol) (Fsum hp hsc idx θ r χc cellc) e =
      ∏ i, compZ hp hb hsc idx θ r hcol χc cellc e i := by
  classical
  set q : ∀ i : {d // d ∈ r.components}, Measure (SmoothField (componentRegion i.1).interiorPatch) :=
    fun i => gaussianCollarKernel hp hb hsc (componentRegion i.1) (collI r hcol i e) with hq
  haveI : ∀ i, IsProbabilityMeasure (q i) := fun i => by rw [hq]; infer_instance
  set w : ∀ i : {d // d ∈ r.components}, SmoothField (componentRegion i.1).interiorPatch → ℝ≥0∞ :=
    fun i v => collarWeight (compPhi hp hsc idx θ r χc cellc i) (collI r hcol i e) v with hw
  have hwm : ∀ i, Measurable (w i) := fun i => by
    have := measurable_collarWeight' (measurable_compPhi hp hsc idx θ r χc cellc i)
    exact this.comp measurable_prodMk_left
  have hdens : ∀ v : (∀ i : {d // d ∈ r.components}, SmoothField (componentRegion i.1).interiorPatch),
      ENNReal.ofReal (Real.exp (-Fsum hp hsc idx θ r χc cellc (Ysplit r hcol (e, v)))) = ∏ i, w i (v i) := by
    intro v
    unfold Fsum Ysplit
    exact exp_neg_sum_ofReal Finset.univ _
  have hZint : ∀ i, ∫⁻ x, w i x ∂(q i) = compZ hp hb hsc idx θ r hcol χc cellc e i := fun i => rfl
  have hΓ : gaussPi hp hb hsc r hcol e = Measure.pi q := rfl
  unfold normalizer
  simp_rw [hdens]
  rw [hΓ, lintegral_pi_prod q w hwm]
  exact Finset.prod_congr rfl fun i _ => hZint i

/-- **G5.** `0 < Z < ⊤` `π`-almost surely, for `Z(e) = ∫ e^{-F(Y(e,v))} Γ^e(dv)` of the G4 data. -/

theorem g5_normalizer_pos_finite_ae (c : ExteriorChoice) {E : TopologicalSpace.Opens ℝ}
    (hcol : c.region.collarPatch ≤ E)
    (χc : ∀ i : {d // d ∈ c.region.components}, (componentRegion i.1).CutoffData (sigmaStar p))
    (cellc : ∀ i : {d // d ∈ c.region.components}, (componentRegion i.1).AuxiliaryCellData (χc i))
    (P : Measure SmoothLocal) (hP : SP01R4.CommonLocalGaussianClass hp hb hsc P)
    (hgood : ∀ i, GoodCollarFullMeasure hp hb hsc idx θ (componentRegion i.1) (χc i) (cellc i)) :
    ∀ᵐ e ∂(extMarginal E P),
      0 < normalizer (gaussPi hp hb hsc c.region hcol) (Ysplit c.region hcol)
          (Fsum hp hsc idx θ c.region χc cellc) e ∧
      normalizer (gaussPi hp hb hsc c.region hcol) (Ysplit c.region hcol)
          (Fsum hp hsc idx θ c.region χc cellc) e < ⊤ := by
  filter_upwards [componentGood_ae_extMarginal hp hb hsc idx θ c hcol χc cellc P hP hgood] with e he
  rw [normalizer_eq_prod hp hb hsc idx θ c.region hcol χc cellc e]
  refine ⟨pos_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ =>
    (normalizer_pos_finite_of_good _ _ _ _ (he i)).1.ne'), ?_⟩
  exact ENNReal.prod_lt_top fun i _ => (normalizer_pos_finite_of_good _ _ _ _ (he i)).2

end T

end NlsGge.Specification.SP05G4.PR07T
end
end PR07TiltG4


-- ===== INLINE p4-pr07/d29s3/PR07SupportTiltJoint.lean f1770de948c7c8ea9ae9ccc7f13c54d8538c98db70bf9990bb29e308e47879c2 =====

/-!
(analogues of FA `SP05M1c.origJoint_eq_normalizedJoint_N` and `SP05M1c.hZ_N`), sign-free and without SP-01:
the region factorization is the tilted clause (3) `SP01C3.PR07SF.tilted_clause3_region` (stage 3b), the good collars are
P2 M2 `tilted_good_full`, the G4/G5 identities are the tilted copies `SP05G4.PR07T.*` (stage 3c), and the potential
identification is `FNθ_eq_tiltedSum_ae` (stage 3a). -/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Specification.PR07Support

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ContDiff
open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Specification
open NlsGge.Specification.SP05R1 NlsGge.Specification.SonnetBR3 NlsGge.Specification.SP05G4
open NlsGge.Specification.SP05Cond NlsGge.Specification.SP05M1c NlsGge.Specification.SP09R1

section TiltJoint

variable {p b : ℝ} (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) {a₀ a₂ : ℝ}
  (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂)) (s' : ℝ)

/-- `CommonLocalGaussianClass ⇒ CompPadAC` (the padded patches are bounded). -/
theorem compPadAC_of_class (r : CollaredRegion) (P : Measure SmoothLocal)
    (hP : SP01R4.CommonLocalGaussianClass hp hb hsc P) :
    NlsGge.Specification.SP05CanonP9.CompPadAC hp hb hsc r P := fun j =>
  hP.2 _ (NlsGge.Specification.SP05M2.isBounded_padded (componentRegion j.1))

include hb in
/-- tilted `hjoint`: `origJoint = normalizedJoint π Γ Y_N Fθ` for a law with the tilted exterior identity. -/
theorem tilted_origJoint_eq_normalizedJoint_N (hs₁ : 1 / 2 < s') (hs₂ : s' < 1 - 1 / p)
    (c : ExteriorChoice) (χ : c.region.CutoffData (sigmaStar p)) (cell : c.region.AuxiliaryCellData χ)
    (χc : ∀ i : {d // d ∈ c.region.components}, (componentRegion i.1).CutoffData (sigmaStar p))
    (cellc : ∀ i : {d // d ∈ c.region.components}, (componentRegion i.1).AuxiliaryCellData (χc i))
    {E : TopologicalSpace.Opens ℝ} (hE : E ≤ c.region.exteriorPatch) (hcol : c.region.collarPatch ≤ E)
    {nq : ℕ} (idx : Fin nq → ℕ) (θ : Fin nq → ℝ)
    (hFfin : ∀ (L : ℝ) (hL : 0 < L), ∫⁻ u, PR08Support.tiltedDensity β a₀ a₂ idx θ L u
      ∂(physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc L hL) < ⊤)
    (P : Measure SmoothLocal) (hP : SP01R4.CommonLocalGaussianClass hp hb hsc P)
    (hI : ExteriorIdentity P c (PR08Support.tiltedCollarKernel hp hb hsc c.region χ cell idx θ)) :
    origJoint E c.region P =
      normalizedJoint (extMarginal E P) (gaussPi hp hb hsc c.region hcol)
        (YN c.region hcol χc cellc (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s'))
        (FNθ hp hsc s' c.region χc cellc idx θ) := by
  haveI : IsProbabilityMeasure P := hP.1
  have hρ : Measurable (SmoothField.restrict (le_top : E ≤ ⊤) : SmoothLocal → SmoothField E) :=
    smooth_structure_maps_measurable.1 _
  haveI : IsProbabilityMeasure (extMarginal E P) :=
    (Measure.isProbabilityMeasure_map_iff hρ.aemeasurable).2 inferInstance
  have hgood : ∀ i, SP05G4.PR07T.GoodCollarFullMeasure hp hb hsc idx θ (componentRegion i.1) (χc i) (cellc i) :=
    fun i P' hP' => PR08Support.tilted_good_full hp hb β a₀ a₂ hsc (componentRegion i.1) (χc i) (cellc i) idx θ
      hFfin P' hP'
  have h3 : SP05G4.PR07T.SP01Clause3At hp hb hsc idx θ c χ cell := fun χc' cellc' P' hP' =>
    SP01C3.PR07SF.tilted_clause3_region hp hb β hsc c.region χ cell χc' cellc' idx θ hFfin P' hP'
  rw [SP05G4.PR07T.g4_origJoint_eq_normalizedJoint hp hb hsc idx θ c χ cell χc cellc hE hcol P hP hI h3 hgood]
  refine normalizedJoint_congr_ae (extMarginal E P) (gaussPi hp hb hsc c.region hcol) _ _ _ _ ?_
  filter_upwards [FNθ_eq_tiltedSum_ae hp hb hsc s' c.region hcol P (compPadAC_of_class hp hb β hsc c.region P hP)
    χc cellc hs₁ hs₂ idx θ] with z hz
  exact hz.symm

include hb in
/-- tilted `hZ`: `0 < Z(e) < ⊤` for the normalizer of `(Γ, Y_N, Fθ)`, `π`-a.s. -/
theorem tilted_hZ_N (hs₁ : 1 / 2 < s') (hs₂ : s' < 1 - 1 / p)
    (c : ExteriorChoice)
    (χc : ∀ i : {d // d ∈ c.region.components}, (componentRegion i.1).CutoffData (sigmaStar p))
    (cellc : ∀ i : {d // d ∈ c.region.components}, (componentRegion i.1).AuxiliaryCellData (χc i))
    {E : TopologicalSpace.Opens ℝ} (hcol : c.region.collarPatch ≤ E)
    {nq : ℕ} (idx : Fin nq → ℕ) (θ : Fin nq → ℝ)
    (hFfin : ∀ (L : ℝ) (hL : 0 < L), ∫⁻ u, PR08Support.tiltedDensity β a₀ a₂ idx θ L u
      ∂(physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc L hL) < ⊤)
    (P : Measure SmoothLocal) (hP : SP01R4.CommonLocalGaussianClass hp hb hsc P) :
    ∀ᵐ e ∂(extMarginal E P),
      0 < normalizer (gaussPi hp hb hsc c.region hcol)
        (YN c.region hcol χc cellc (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s'))
        (FNθ hp hsc s' c.region χc cellc idx θ) e ∧
      normalizer (gaussPi hp hb hsc c.region hcol)
        (YN c.region hcol χc cellc (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s'))
        (FNθ hp hsc s' c.region χc cellc idx θ) e < ⊤ := by
  haveI : IsProbabilityMeasure P := hP.1
  have hρ : Measurable (SmoothField.restrict (le_top : E ≤ ⊤) : SmoothLocal → SmoothField E) :=
    smooth_structure_maps_measurable.1 _
  haveI : IsProbabilityMeasure (extMarginal E P) :=
    (Measure.isProbabilityMeasure_map_iff hρ.aemeasurable).2 inferInstance
  have hgood : ∀ i, SP05G4.PR07T.GoodCollarFullMeasure hp hb hsc idx θ (componentRegion i.1) (χc i) (cellc i) :=
    fun i P' hP' => PR08Support.tilted_good_full hp hb β a₀ a₂ hsc (componentRegion i.1) (χc i) (cellc i) idx θ
      hFfin P' hP'
  have h5 := SP05G4.PR07T.g5_normalizer_pos_finite_ae hp hb hsc idx θ c hcol χc cellc P hP hgood
  have hc := normalizer_congr_ae (extMarginal E P) (gaussPi hp hb hsc c.region hcol)
    (Ysplit c.region hcol) (SP05G4.PR07T.Fsum hp hsc idx θ c.region χc cellc) _ _
    (by filter_upwards [FNθ_eq_tiltedSum_ae hp hb hsc s' c.region hcol P
          (compPadAC_of_class hp hb β hsc c.region P hP) χc cellc hs₁ hs₂ idx θ] with z hz using hz.symm)
  filter_upwards [h5, hc] with e he1 he2
  rw [← he2]
  exact he1

end TiltJoint

end NlsGge.Specification.PR07Support


-- ===== INLINE p4-pr07/d29s4/PR07SupportWire.lean.txt dd7f25b3f18876147f92c7c3355b8caf93cd4657e4b1fc1c063a761b57c7e069 =====
/-! D-29 stage 4 (p4-pr07-d29b): MECHANICAL θ-indexed tilted copies generated by gen_w.py (diffs in diffs/). -/
section PR07W1
set_option autoImplicit false
noncomputable section
namespace NlsGge.Specification.SP05M1c.PR07W

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ContDiff
open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Specification
open NlsGge.Specification.SP05R1 NlsGge.Specification.SonnetBR3 NlsGge.Specification.SP05G4
open NlsGge.Specification.SP05Cond NlsGge.Specification.SP09R1

noncomputable local instance realInnerCircle4W (w : PositiveWeight) (T : ℝ) :
    InnerProductSpace ℝ (WeightedCircle w T) :=
  InnerProductSpace.rclikeToReal ℂ (WeightedCircle w T)

section WireT

variable (hSP09 : NlsGge.Specification.SP05Cond.SP09Statement.{0, 0, 0, 0}) {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
  (β : ℕ → ℝ) {a₀ a₂ : ℝ}
  (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
  {additional : ℕ → ExteriorChoice} (F : ExteriorFamily additional)
  (A : AdmissibleExteriorFamily (sigmaStar p) F) (s' : ℝ) (hs₁ : 1 / 2 < s') (hs₂ : s' < 1 - 1 / p)
  {ι : Type} (k : ι → ℕ) {nq : ℕ} (idx : Fin nq → ℕ) (θs : ι → Fin nq → ℝ)
  (hFfin : ∀ i, ∀ (L : ℝ) (hL : 0 < L), ∫⁻ u, PR08Support.tiltedDensity β a₀ a₂ idx (θs i) L u
      ∂(physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc L hL) < ⊤)
  (χc : ∀ i, ∀ j : {d // d ∈ (F.choice (k i)).region.components}, (componentRegion j.1).CutoffData (sigmaStar p))
  (cellc : ∀ i, ∀ j : {d // d ∈ (F.choice (k i)).region.components},
    (componentRegion j.1).AuxiliaryCellData (χc i j))
  (E : ι → TopologicalSpace.Opens ℝ)
  (hE : ∀ i, E i ≤ (F.choice (k i)).region.exteriorPatch)
  (hcol : ∀ i, (F.choice (k i)).region.collarPatch ≤ E i)
  (P : ι → Measure SmoothLocal) (hP : ∀ i, SP01R4.CommonLocalGaussianClass hp hb hsc (P i))
  (hI : ∀ i, ExteriorIdentity (P i) (F.choice (k i))
    (PR08Support.tiltedCollarKernel hp hb hsc (F.choice (k i)).region (A.cutoff (k i)) (A.cell (k i)) idx (θs i)))

include hSP09 hs₁ hs₂ hE hP hI hFfin hb in
/-- **SP-09 applied once to the n-component family** (index `ι` = region entry, law, placement, cutoff data), with the
uniform constants `T₀, K, Bd` supplied before the family and the tightness `hPt` of `‖Y‖` under the normalized joint.
Output: the replacement-norm tightness, the replacement-MEAN tightness (strict form, for `htight_of_tight`), and the uniform
mutual absolute-continuity modulus between the ORIGINAL and the REPLACEMENT joint laws. -/
theorem sp09_wiredθ (T₀ Kc : ℝ) (Bd : ℝ → ℝ)
    (hGauss : ∀ i, ∀ᵐ e ∂(extMarginal (E i) (P i)),
      IsGaussian (conditionalImage (gaussPi hp hb hsc (F.choice (k i)).region (hcol i))
        (YN (F.choice (k i)).region (hcol i) (χc i) (cellc i) (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s')) e) ∧
      (∃ (κ : Type) (bs : HilbertBasis κ ℝ (HN (F.choice (k i)).region (χc i) (cellc i)
          (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s'))),
        ∑' q, ENNReal.ofReal (covarianceBilin (centeredImage (gaussPi hp hb hsc (F.choice (k i)).region (hcol i))
          (YN (F.choice (k i)).region (hcol i) (χc i) (cellc i) (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s')) e)
          (bs q) (bs q)) ≤ ENNReal.ofReal T₀) ∧
      (∀ h : HN (F.choice (k i)).region (χc i) (cellc i) (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s'),
        ‖h‖ ≤ 1 → covarianceBilin (centeredImage (gaussPi hp hb hsc (F.choice (k i)).region (hcol i))
          (YN (F.choice (k i)).region (hcol i) (χc i) (cellc i) (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s')) e)
          h h ≤ Kc ^ 2))
    (hBd : ∀ (R : ℝ) (i : ι) (y : HN (F.choice (k i)).region (χc i) (cellc i)
        (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s')),
      ‖y‖ ≤ R → |PR07Support.FNθ hp hsc s' (F.choice (k i)).region (χc i) (cellc i) idx (θs i) y| ≤ Bd R ∧
        ‖fderiv ℝ (PR07Support.FNθ hp hsc s' (F.choice (k i)).region (χc i) (cellc i) idx (θs i)) y‖ ≤ Bd R)
    (hPt : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ i,
      normalizedJoint (extMarginal (E i) (P i)) (gaussPi hp hb hsc (F.choice (k i)).region (hcol i))
        (YN (F.choice (k i)).region (hcol i) (χc i) (cellc i) (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s'))
        (PR07Support.FNθ hp hsc s' (F.choice (k i)).region (χc i) (cellc i) idx (θs i))
        {z | R < ‖YN (F.choice (k i)).region (hcol i) (χc i) (cellc i)
          (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s') z‖} < ENNReal.ofReal ε) :
    (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ i,
      replJoint hp hb hsc (E i) (F.choice (k i)).region (P i)
        {z | R < ‖YN (F.choice (k i)).region (hcol i) (χc i) (cellc i)
          (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s') z‖} < ENNReal.ofReal ε) ∧
    (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ i,
      extMarginal (E i) (P i) {e | R < ‖conditionalMean (gaussPi hp hb hsc (F.choice (k i)).region (hcol i))
        (YN (F.choice (k i)).region (hcol i) (χc i) (cellc i)
          (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s')) e‖} < ENNReal.ofReal ε) ∧
    ∃ (hO : ∀ i, IsProbabilityMeasure (origJoint (E i) (F.choice (k i)).region (P i)))
      (hR : ∀ i, IsProbabilityMeasure (replJoint hp hb hsc (E i) (F.choice (k i)).region (P i)))
      (modl : ℝ → ℝ),
      NlsGge.Specification.SP09R1.uniformMutualACWithProbabilityProofs
        (fun i => origJoint (E i) (F.choice (k i)).region (P i))
        (fun i => replJoint hp hb hsc (E i) (F.choice (k i)).region (P i)) hO hR modl := by
  classical
  have hπ : ∀ i, IsProbabilityMeasure (extMarginal (E i) (P i)) := fun i => by
    haveI : IsProbabilityMeasure (P i) := (hP i).1
    exact (Measure.isProbabilityMeasure_map_iff
      (smooth_structure_maps_measurable.1 (le_top : E i ≤ ⊤)).aemeasurable).2 inferInstance
  haveI := hπ
  have hY := fun i => measurable_YN (F.choice (k i)).region (hcol i) (χc i) (cellc i)
    (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s')
  have hF := fun i => PR07Support.contDiff_FNθ hp hb hsc s' hs₁ hs₂ (F.choice (k i)).region (χc i) (cellc i) idx (θs i)
  have hZ := fun i => PR07Support.tilted_hZ_N hp hb β hsc s' hs₁ hs₂ (F.choice (k i)) (χc i) (cellc i) (hcol i) idx (θs i) (hFfin i) (P i) (hP i)
  obtain ⟨hA, hM, C⟩ := hSP09 T₀ Kc Bd (ι := ι) (E := fun i => SmoothField (E i))
    (V := fun i => ∀ j : {d // d ∈ (F.choice (k i)).region.components}, SmoothField (componentRegion j.1).interiorPatch)
    (H := fun i => HN (F.choice (k i)).region (χc i) (cellc i) (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s'))
    (fun i => extMarginal (E i) (P i)) (fun i => gaussPi hp hb hsc (F.choice (k i)).region (hcol i))
    (fun i => YN (F.choice (k i)).region (hcol i) (χc i) (cellc i) (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s'))
    hY (fun i => PR07Support.FNθ hp hsc s' (F.choice (k i)).region (χc i) (cellc i) idx (θs i)) hF hGauss hBd hZ hPt
  have e1 : ∀ i, origJoint (E i) (F.choice (k i)).region (P i) =
      normalizedJoint (extMarginal (E i) (P i)) (gaussPi hp hb hsc (F.choice (k i)).region (hcol i))
        (YN (F.choice (k i)).region (hcol i) (χc i) (cellc i) (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s'))
        (PR07Support.FNθ hp hsc s' (F.choice (k i)).region (χc i) (cellc i) idx (θs i)) := fun i =>
    PR07Support.tilted_origJoint_eq_normalizedJoint_N hp hb β hsc s' hs₁ hs₂ (F.choice (k i)) (A.cutoff (k i)) (A.cell (k i))
      (χc i) (cellc i) (hE i) (hcol i) idx (θs i) (hFfin i) (P i) (hP i) (hI i)
  have e2 : ∀ i, replJoint hp hb hsc (E i) (F.choice (k i)).region (P i) =
      replacementJoint (extMarginal (E i) (P i)) (gaussPi hp hb hsc (F.choice (k i)).region (hcol i)) := fun i => by
    haveI : IsProbabilityMeasure (P i) := (hP i).1
    exact NlsGge.Specification.SP05G1as.replJoint_eq_compProd hp hb hsc _ (hcol i) (P i)
  refine ⟨fun ε hε => ?_, hM, ?_⟩
  · obtain ⟨R, hR⟩ := hA ε hε
    exact ⟨R, fun i => by rw [e2 i]; exact hR i⟩
  · obtain ⟨hPp, hΛp, modl, hmodl⟩ := C
    refine ⟨fun i => by rw [e1 i]; exact hPp i, fun i => by rw [e2 i]; exact hΛp i, modl, ?_⟩
    exact umac_congr' _ _ _ _ (fun i => (e1 i).symm) (fun i => (e2 i).symm) hPp hΛp _ _ modl hmodl

end WireT
end NlsGge.Specification.SP05M1c.PR07W
end
end PR07W1

section PR07W2
set_option autoImplicit false
noncomputable section
namespace NlsGge.Specification.SP05M1o.PR07W

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ContDiff
open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Specification
open NlsGge.Specification.SP05R1 NlsGge.Specification.SonnetBR3 NlsGge.Specification.SP05G4
open NlsGge.Specification.SP05Cond NlsGge.Specification.SP05M1c NlsGge.Specification.SP05M1d
open NlsGge.Specification.SP05M1e NlsGge.Specification.SP05M1f NlsGge.Specification.SP05M1l
open NlsGge.Specification.SP05M1n NlsGge.Specification.SP09R1

noncomputable local instance realInnerCircle9W (w : PositiveWeight) (T : ℝ) :
    InnerProductSpace ℝ (WeightedCircle w T) :=
  InnerProductSpace.rclikeToReal ℂ (WeightedCircle w T)

section PtUniformT

variable {p : ℝ} {b : ℝ} (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ)
  {a₀ a₂ : ℝ} (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
  {additional : ℕ → ExteriorChoice} (F : ExteriorFamily additional)
  (A : AdmissibleExteriorFamily (sigmaStar p) F) (s' : ℝ) (hs₁ : 1 / 2 < s') (hs₂ : s' < 1 - 1 / p)
  {n : ℕ} (len : Fin n → ℚ) (δ : ℚ)
  (χ₀ : ∀ j, (componentRegion (shapeInterval 0 (len j) δ)).CutoffData (sigmaStar p))
  (cell₀ : ∀ j, (componentRegion (shapeInterval 0 (len j) δ)).AuxiliaryCellData (χ₀ j))
  (k : ℕ)
  (χc : ∀ i : {d // d ∈ (F.choice k).region.components}, (componentRegion i.1).CutoffData (sigmaStar p))
  (cellc : ∀ i : {d // d ∈ (F.choice k).region.components}, (componentRegion i.1).AuxiliaryCellData (χc i))
  {E : TopologicalSpace.Opens ℝ} (hE : E ≤ (F.choice k).region.exteriorPatch)
  (hcol : (F.choice k).region.collarPatch ≤ E)
  {nq : ℕ} (idx : Fin nq → ℕ) (θ : Fin nq → ℝ) (hFfin : ∀ (L : ℝ) (hL : 0 < L), ∫⁻ u, PR08Support.tiltedDensity β a₀ a₂ idx θ L u
      ∂(physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc L hL) < ⊤)
  (P : Measure SmoothLocal) (hP : SP01R4.CommonLocalGaussianClass hp hb hsc P)
  (hI : ExteriorIdentity P (F.choice k)
    (PR08Support.tiltedCollarKernel hp hb hsc (F.choice k).region (A.cutoff k) (A.cell k) idx θ))
  (Kf : ℝ → ℝ≥0)

include hb hs₁ hs₂ hE hP hI hFfin in
/-- **`hPt` with the uniform radius** `√(n·Kf(ε/(n+1)))` (independent of the region). -/
theorem hPt_N_uniformθ (hcard : Fintype.card {d // d ∈ (F.choice k).region.components} ≤ n)
    (hmatch : ∀ d : {d // d ∈ (F.choice k).region.components}, ∃ (j : Fin n) (ξ : ℚ),
      d.1 = shapeInterval ξ (len j) δ ∧ (χc d).toFun = (fun x => (χ₀ j).toFun (x - (ξ : ℝ))) ∧
      (cellc d).period = (cell₀ j).period ∧ (cellc d).origin = (cell₀ j).origin + (ξ : ℝ))
    (hG6 : ∀ (j : Fin n) (ξ : ℚ)
      (χ : (componentRegion (shapeInterval ξ (len j) δ)).CutoffData (sigmaStar p))
      (cell : (componentRegion (shapeInterval ξ (len j) δ)).AuxiliaryCellData χ),
      χ.toFun = (fun x => (χ₀ j).toFun (x - (ξ : ℝ))) → cell.period = (cell₀ j).period →
      cell.origin = (cell₀ j).origin + (ξ : ℝ) → ∀ ε : ℝ, 0 < ε →
        (P.map (fun u => (SmoothField.restrict
            (le_top : (componentRegion (shapeInterval ξ (len j) δ)).collarPatch ≤ ⊤) u,
          SmoothField.restrict
            (le_top : (componentRegion (shapeInterval ξ (len j) δ)).interiorPatch ≤ ⊤) u)))
          {z | (Kf ε : ℝ≥0∞) < localizedNormSq (componentRegion (shapeInterval ξ (len j) δ)) χ cell
            (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s') z} < ENNReal.ofReal ε) :
    ∀ ε : ℝ, 0 < ε →
      normalizedJoint (extMarginal E P) (gaussPi hp hb hsc (F.choice k).region hcol)
        (YN (F.choice k).region hcol χc cellc (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s'))
        (PR07Support.FNθ hp hsc s' (F.choice k).region χc cellc idx θ)
        {z | Real.sqrt (n * (Kf (ε / (n + 1)) : ℝ)) < ‖YN (F.choice k).region hcol χc cellc
          (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s') z‖} < ENNReal.ofReal ε := by
  rw [← PR07Support.tilted_origJoint_eq_normalizedJoint_N hp hb β hsc s' hs₁ hs₂ (F.choice k) (A.cutoff k) (A.cell k) χc cellc hE hcol idx θ hFfin P hP hI]
  haveI : IsProbabilityMeasure P := hP.1
  exact tight_YN_uniform (F.choice k).region hcol χc cellc _ n hcard Kf (origJoint E (F.choice k).region P)
    (hgood_N hp hb hsc s' (F.choice k).region hcol P χc cellc hP.2 (by linarith))
    (fun j ε hε => hK_of_G6 len δ χ₀ cell₀ (F.choice k).region hcol P χc cellc _ Kf hmatch hG6 j ε hε)

end PtUniformT
end NlsGge.Specification.SP05M1o.PR07W
end
end PR07W2

section PR07W3
set_option autoImplicit false
noncomputable section
namespace NlsGge.Specification.SP05M1p.PR07W

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ContDiff
open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Specification
open NlsGge.Specification.SP05R1 NlsGge.Specification.SonnetBR3 NlsGge.Specification.SP05G4
open NlsGge.Specification.SP05Cond NlsGge.Specification.SP05M1c NlsGge.Specification.SP05M1d
open NlsGge.Specification.SP05M1e NlsGge.Specification.SP05M1f NlsGge.Specification.SP05M1i
open NlsGge.Specification.SP05M1k NlsGge.Specification.SP05M1o NlsGge.Specification.SP09R1

noncomputable local instance realInnerCircle10W (w : PositiveWeight) (T : ℝ) :
    InnerProductSpace ℝ (WeightedCircle w T) :=
  InnerProductSpace.rclikeToReal ℂ (WeightedCircle w T)

/-- The index set of the maximal family: a family entry of the fixed shape (admissible) together with a law of `Fam₀`. -/
abbrev IdxNθ {additional : ℕ → ExteriorChoice} (F : ExteriorFamily additional) {n : ℕ} (len : Fin n → ℚ) (δ : ℚ)
    (adm : Set ℝ → Prop) {nq : ℕ} (Fam₀ : Set ((Fin nq → ℝ) × Measure SmoothLocal)) : Type :=
  {z : ℕ × ((Fin nq → ℝ) × Measure SmoothLocal) // HasShape (F.choice z.1).region n len δ ∧ adm (F.choice z.1).region.padded ∧ z.2 ∈ Fam₀}


section MaximalT

variable (hSP09 : NlsGge.Specification.SP05Cond.SP09Statement.{0, 0, 0, 0}) {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
  (β : ℕ → ℝ) {a₀ a₂ : ℝ}
  (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
  {additional : ℕ → ExteriorChoice} (F : ExteriorFamily additional)
  (A : AdmissibleExteriorFamily (sigmaStar p) F) (s' : ℝ) (hs₁ : 1 / 2 < s') (hs₂ : s' < 1 - 1 / p)
  {n : ℕ} (len : Fin n → ℚ) (δ : ℚ) (hlen : ∀ j, 0 < len j) (hδ : 0 < δ)
  (χ₀ : ∀ j, (componentRegion (shapeInterval 0 (len j) δ)).CutoffData (sigmaStar p))
  (cell₀ : ∀ j, (componentRegion (shapeInterval 0 (len j) δ)).AuxiliaryCellData (χ₀ j))
  (Efun : CollaredRegion → TopologicalSpace.Opens ℝ) (adm : Set ℝ → Prop)
  (hE : ∀ k, adm (F.choice k).region.padded → Efun (F.choice k).region ≤ (F.choice k).region.exteriorPatch)
  (hcol : ∀ k, adm (F.choice k).region.padded → (F.choice k).region.collarPatch ≤ Efun (F.choice k).region)
  {nq : ℕ} (idx : Fin nq → ℕ) (Θ : ℝ) (Fam₀ : Set ((Fin nq → ℝ) × Measure SmoothLocal))
  (hFam₀ : ∀ x ∈ Fam₀, (SP01R4.CommonLocalGaussianClass hp hb hsc x.2 ∧ ∀ k : ℕ, ExteriorIdentity x.2 (F.choice k)
    (PR08Support.tiltedCollarKernel hp hb hsc (F.choice k).region (A.cutoff k) (A.cell k) idx x.1)) ∧
    (∀ ℓ, |x.1 ℓ| ≤ Θ) ∧ (∀ (L : ℝ) (hL : 0 < L), ∫⁻ u, PR08Support.tiltedDensity β a₀ a₂ idx x.1 L u
      ∂(physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc L hL) < ⊤))
  (Kf : ℝ → ℝ≥0)
  (hG6 : ∀ P ∈ Prod.snd '' Fam₀, ∀ (j : Fin n) (ξ : ℚ)
      (χ : (componentRegion (shapeInterval ξ (len j) δ)).CutoffData (sigmaStar p))
      (cell : (componentRegion (shapeInterval ξ (len j) δ)).AuxiliaryCellData χ),
      χ.toFun = (fun x => (χ₀ j).toFun (x - (ξ : ℝ))) → cell.period = (cell₀ j).period →
      cell.origin = (cell₀ j).origin + (ξ : ℝ) → ∀ ε : ℝ, 0 < ε →
        (P.map (fun u => (SmoothField.restrict
            (le_top : (componentRegion (shapeInterval ξ (len j) δ)).collarPatch ≤ ⊤) u,
          SmoothField.restrict
            (le_top : (componentRegion (shapeInterval ξ (len j) δ)).interiorPatch ≤ ⊤) u)))
          {z | (Kf ε : ℝ≥0∞) < localizedNormSq (componentRegion (shapeInterval ξ (len j) δ)) χ cell
            (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s') z} < ENNReal.ofReal ε)

include hSP09 hs₁ hs₂ hlen hδ hE hcol hFam₀ hG6 hb in
/-- **SP-09 on the maximal family.**  One SP-09 application gives, for the maximal family `Fam₀` of laws, region data
(translated reference data), the strict-form replacement-mean tightness, and a uniform mutual absolute-continuity modulus
between the original and replacement joint laws. -/
theorem sp09_maximalθ :
    ∃ (χc : ∀ i : IdxNθ F len δ adm Fam₀, ∀ d : {d // d ∈ (F.choice i.1.1).region.components},
        (componentRegion d.1).CutoffData (sigmaStar p))
      (cellc : ∀ (i : IdxNθ F len δ adm Fam₀) (d : {d // d ∈ (F.choice i.1.1).region.components}),
        (componentRegion d.1).AuxiliaryCellData (χc i d)),
      (∀ (i : IdxNθ F len δ adm Fam₀) (d : {d // d ∈ (F.choice i.1.1).region.components}),
        ∃ (j : Fin n) (ξ : ℚ), d.1 = shapeInterval ξ (len j) δ ∧
          (χc i d).toFun = (fun x => (χ₀ j).toFun (x - (ξ : ℝ))) ∧
          (cellc i d).period = (cell₀ j).period ∧ (cellc i d).origin = (cell₀ j).origin + (ξ : ℝ)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ i : IdxNθ F len δ adm Fam₀,
        extMarginal (Efun (F.choice i.1.1).region) i.1.2.2
          {e | R < ‖conditionalMean (gaussPi hp hb hsc (F.choice i.1.1).region (hcol _ i.2.2.1))
            (YN (F.choice i.1.1).region (hcol _ i.2.2.1) (χc i) (cellc i)
              (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s')) e‖} < ENNReal.ofReal ε) ∧
      ∃ (hO : ∀ i : IdxNθ F len δ adm Fam₀,
          IsProbabilityMeasure (origJoint (Efun (F.choice i.1.1).region) (F.choice i.1.1).region i.1.2.2))
        (hR : ∀ i : IdxNθ F len δ adm Fam₀,
          IsProbabilityMeasure (replJoint hp hb hsc (Efun (F.choice i.1.1).region) (F.choice i.1.1).region i.1.2.2))
        (modl : ℝ → ℝ),
        NlsGge.Specification.SP09R1.uniformMutualACWithProbabilityProofs
          (fun i : IdxNθ F len δ adm Fam₀ => origJoint (Efun (F.choice i.1.1).region) (F.choice i.1.1).region i.1.2.2)
          (fun i : IdxNθ F len δ adm Fam₀ => replJoint hp hb hsc (Efun (F.choice i.1.1).region) (F.choice i.1.1).region i.1.2.2)
          hO hR modl := by
  classical
  obtain ⟨hσ₁, hσp⟩ := sigmaStar_bounds hp
  have hσ : 0 ≤ sigmaStar p := by linarith
  have hdata : ∀ i : IdxNθ F len δ adm Fam₀, ∃ (χc : ∀ d : {d // d ∈ (F.choice i.1.1).region.components},
      (componentRegion d.1).CutoffData (sigmaStar p))
      (cellc : ∀ d : {d // d ∈ (F.choice i.1.1).region.components}, (componentRegion d.1).AuxiliaryCellData (χc d)),
      Fintype.card {d // d ∈ (F.choice i.1.1).region.components} ≤ n ∧
      ∀ d : {d // d ∈ (F.choice i.1.1).region.components}, ∃ (j : Fin n) (ξ : ℚ), d.1 = shapeInterval ξ (len j) δ ∧
        (χc d).toFun = (fun x => (χ₀ j).toFun (x - (ξ : ℝ))) ∧
        (cellc d).period = (cell₀ j).period ∧ (cellc d).origin = (cell₀ j).origin + (ξ : ℝ) :=
    fun i => exists_region_data len δ hlen hδ hσ χ₀ cell₀ (F.choice i.1.1).region i.2.1
  obtain ⟨χc, h1⟩ := Classical.axiomOfChoice hdata
  obtain ⟨cellc, h2⟩ := Classical.axiomOfChoice h1
  refine ⟨χc, cellc, fun i d => (h2 i).2 d, ?_⟩
  obtain ⟨T₀, Kc, hGauss⟩ := hGauss_N hp hb hsc s' hs₁ len δ χ₀ cell₀
  obtain ⟨Bd, hBd⟩ := PR07Support.hBd_uniformθ hp hb hsc s' len δ χ₀ cell₀ hs₁ hs₂ idx Θ
  have hres := NlsGge.Specification.SP05M1c.PR07W.sp09_wiredθ hSP09 hp hb β hsc F A s' hs₁ hs₂ (ι := IdxNθ F len δ adm Fam₀)
    (fun i => i.1.1) idx (fun i => i.1.2.1) (fun i => (hFam₀ _ i.2.2.2).2.2) χc cellc (fun i => Efun (F.choice i.1.1).region) (fun i => hE _ i.2.2.1)
    (fun i => hcol _ i.2.2.1) (fun i => i.1.2.2) (fun i => (hFam₀ _ i.2.2.2).1.1)
    (fun i => (hFam₀ _ i.2.2.2).1.2 i.1.1) T₀ Kc Bd
    (fun i => by
      haveI : IsProbabilityMeasure i.1.2.2 := (hFam₀ _ i.2.2.2).1.1.1
      exact hGauss (F.choice i.1.1).region (hcol _ i.2.2.1) i.1.2.2 (hFam₀ _ i.2.2.2).1.1.2 (χc i) (cellc i)
        (h2 i).1 (h2 i).2)
    (fun R i y hy => hBd i.1.2.1 (hFam₀ _ i.2.2.2).2.1 (F.choice i.1.1).region (χc i) (cellc i) (h2 i).1
      (fun d => by obtain ⟨j, ξ, -, -, hper, -⟩ := (h2 i).2 d; exact ⟨j, hper⟩) R y hy)
    (fun ε hε => ⟨Real.sqrt (n * (Kf (ε / (n + 1)) : ℝ)), fun i =>
      NlsGge.Specification.SP05M1o.PR07W.hPt_N_uniformθ hp hb β hsc F A s' hs₁ hs₂ len δ χ₀ cell₀ i.1.1 (χc i) (cellc i)
        (hE _ i.2.2.1) (hcol _ i.2.2.1) idx i.1.2.1 (hFam₀ _ i.2.2.2).2.2 i.1.2.2 (hFam₀ _ i.2.2.2).1.1 ((hFam₀ _ i.2.2.2).1.2 i.1.1) Kf
        (h2 i).1 (h2 i).2 (hG6 i.1.2.2 ⟨i.1.2, i.2.2.2, rfl⟩) ε hε⟩)
  obtain ⟨-, hMean, hC⟩ := hres
  exact ⟨hMean, hC⟩

end MaximalT
end NlsGge.Specification.SP05M1p.PR07W
end
end PR07W3


-- ===== INLINE p4-pr07/d29s5/PR07SupportTiltLaw.lean 4199cf0c1416428e5cde7dc85ef8f3007b4e1d86a196168307a9d319adcda573 =====

/-!
entry points of FA's SP-05 canonical branch (`SP05CanonP3.canonical_ac`, `SP05CanonP4a.canonical_shift_invariant`,
`SP05CanonP6.clause2_any'`).  `TiltLaw … μ`: `μ` is a probability on the `L`-circle of the exact tilted density form
`c • γ_{S,L}.withDensity (tiltedDensity …)` (P2 M2), its Gaussian integral is finite, and it is the FP-01 law of some
admissible symbol (for PR-07: `finiteTiltLaw' t θ L` with `β' = finiteTiltCoefficients t θ`, TiltB). -/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Specification.PR07Support

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ContDiff
open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Specification
open NlsGge.Specification.SonnetBR3 NlsGge.Specification.SP05R1

/-- the tilted circle law at `(θ, L)`, in the S-relative density form -/
def TiltLaw {p b : ℝ} (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) {a₀ a₂ : ℝ}
    (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂)) {nq : ℕ} (idx : Fin nq → ℕ) (θ : Fin nq → ℝ)
    (L : ℝ) (hL : 0 < L) (μ : Measure (SmoothPeriodic L)) : Prop :=
  IsProbabilityMeasure μ ∧
  (∫⁻ u, PR08Support.tiltedDensity β a₀ a₂ idx θ L u
    ∂(physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc L hL) < ⊤) ∧
  (∃ c : ℝ≥0∞, μ = c • (physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc L hL).withDensity
    (PR08Support.tiltedDensity β a₀ a₂ idx θ L)) ∧
  (∃ β' : ℕ → ℝ, IsAdmissible p b β' ∧ CP7FP01Probe.IsFourierCanonicalLimit β' L hL μ)

section Prim

variable {p b : ℝ} (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) {a₀ a₂ : ℝ}
  (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂)) {nq : ℕ} (idx : Fin nq → ℕ) (θ : Fin nq → ℝ)
  (L : ℝ) (hL : 0 < L) (μ : Measure (SmoothPeriodic L))

/-- replaces `canonical_ac`: a tilted law is AC w.r.t. the reference circle Gaussian -/
theorem tiltLaw_ac (h : TiltLaw hp hb β hsc idx θ L hL μ) :
    μ ≪ physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc L hL := by
  obtain ⟨-, -, ⟨c, hμeq⟩, -⟩ := h
  rw [hμeq]
  exact Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)

/-- the reverse AC (strictly positive density, nonzero constant) -/
theorem tiltLaw_gauss_ac (h : TiltLaw hp hb β hsc idx θ L hL μ) :
    physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc L hL ≪ μ := by
  obtain ⟨hprob, -, ⟨c, hμeq⟩, -⟩ := h
  set γL := physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc L hL
  have hdpos : ∀ u, PR08Support.tiltedDensity β a₀ a₂ idx θ L u ≠ 0 := fun u =>
    (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have hc : c ≠ 0 := by
    rintro rfl
    have h1 : μ Set.univ = 1 := measure_univ
    rw [hμeq, zero_smul] at h1
    simp at h1
  have h1 : γL ≪ γL.withDensity (PR08Support.tiltedDensity β a₀ a₂ idx θ L) :=
    withDensity_absolutelyContinuous' (PR08Support.measurable_tiltedDensity β a₀ a₂ idx θ L).aemeasurable
      (Filter.Eventually.of_forall hdpos)
  refine h1.trans ?_
  intro s hs
  rw [hμeq, Measure.smul_apply, smul_eq_mul, mul_eq_zero] at hs
  rcases hs with h | h
  · exact absurd h hc
  · exact h

/-- replaces `canonical_shift_invariant` (FP-08 at the symbol `β'` of the tilted law) -/
theorem tiltLaw_shift_invariant (h : TiltLaw hp hb β hsc idx θ L hL μ) (t : ℝ) :
    μ.map (NlsGge.Specification.SP05M3C.shiftP L t) = μ := by
  obtain ⟨hprob, -, -, β', -, hcan'⟩ := h
  exact NlsGge.Specification.SP05CanonP4a.canonical_shift_invariant β' L hL μ hcan' t

end Prim

/-- replaces `SP05CanonP6.clause2_any'`: the circle identity of the tilted kernel under every tilted law, for all large
periods and all offsets with the padded patch inside the cell (from P2 M2 `tilted_circle_identity`). -/
theorem tilted_clause2_any {p b : ℝ} (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) {a₀ a₂ : ℝ}
    (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
    (R : CollaredRegion) (χ : R.CutoffData (sigmaStar p)) (cell : R.AuxiliaryCellData χ)
    {nq : ℕ} (idx : Fin nq → ℕ) :
    ∃ L₀ : ℝ, ∀ θ : Fin nq → ℝ, ∀ (L : ℝ) (hL : 0 < L), L₀ ≤ L → ∀ o : ℝ,
      (R.paddedPatch : Set ℝ) ⊆ Set.Ioo o (o + L) →
      ∀ μ : Measure (SmoothPeriodic L), TiltLaw hp hb β hsc idx θ L hL μ →
      ∀ f : SmoothField R.interiorPatch → ℝ, Measurable f → (∃ C : ℝ, ∀ v, ‖f v‖ ≤ C) →
      ∀ g : SmoothPeriodic L → ℝ,
        Measurable[NlsGge.Specification.SP05C2CircCopy.circSig R L o] g → (∃ C : ℝ, ∀ u, ‖g u‖ ≤ C) →
        ∫ u, g u * f (SmoothField.restrict (le_top : R.interiorPatch ≤ ⊤) u.val) ∂μ =
          ∫ u, g u * (∫ v, f v ∂(PR08Support.tiltedCollarKernel hp hb hsc R χ cell idx θ
            (SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u.val))) ∂μ := by
  obtain ⟨L₀, hL₀⟩ := PR08Support.tilted_circle_identity hp hb β a₀ a₂ hsc R χ cell idx
  refine ⟨L₀, fun θ L hL hLL o hpad μ hμ f hf hfb g hg hgb => ?_⟩
  obtain ⟨hprob, hfin, ⟨c, hμeq⟩, -⟩ := hμ
  haveI := hprob
  exact hL₀ θ L hL hLL o hpad hfin μ c hμeq f hf hfb g hg hgb

end NlsGge.Specification.PR07Support


-- ===== INLINE p4-pr07/d29s5/PR07SupportCanonP3.lean.txt bb4828107bc42d433f4461362f6a9c52d1e58ea77c9a565214a3f33ac695de78 =====
/-! D-29 stage 5a: MECHANICAL tilted copies of SP05CanonP3 (gen_p3.py; diffs in diffs/). -/
section PR07C3
set_option autoImplicit false
noncomputable section
namespace NlsGge.Specification.SP05CanonP3.PR07C

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Specification
open NlsGge.Specification.SonnetBR3 NlsGge.Specification.SP05R1

theorem canonical_patch_ac {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    (β : ℕ → ℝ) {a₀ a₂ : ℝ}
    (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂)) {nq : ℕ} (idx : Fin nq → ℕ) (θ : Fin nq → ℝ)
    (L : ℝ) (hL : 0 < L)
    (μ : Measure (SmoothPeriodic L)) (hμ : IsProbabilityMeasure μ)
    (hcan : PR07Support.TiltLaw hp hb β hsc idx θ L hL μ)
    (U : TopologicalSpace.Opens ℝ) (a : ℝ) (hU : closure (U : Set ℝ) ⊆ Set.Ioo a (a + L))
    (L' : ℝ) (hL' : 0 < L') (hU' : PatchInCell U L') :
    μ.map (fun u : SmoothPeriodic L => SmoothField.restrict (le_top : U ≤ ⊤) u.val) ≪
      LocalGaussianReference p b hp hb (physicalCorrection β a₀ a₂) hsc U L' hL' := by
  set s := a + L / 2 with hs
  set V := shiftedOpen U (-s) with hV
  have hUb : Bornology.IsBounded (U : Set ℝ) :=
    (Metric.isBounded_Ioo a (a + L)).subset (subset_closure.trans hU)
  have hVc : PatchInCell V L := patchInCell_shift L U a hU
  have hVb : Bornology.IsBounded (V : Set ℝ) :=
    (Metric.isBounded_Ioo (-(L / 2)) (L / 2)).subset (subset_closure.trans hVc)
  set L'' := max (canonicalPatchPeriod V) (canonicalPatchPeriod U) with hL''
  have hL''0 : 0 < L'' := lt_of_lt_of_le (canonicalPatchPeriod_pos V) (le_max_left _ _)
  have hV'' : PatchInCell V L'' :=
    NlsGge.Specification.SP05B5.patchInCell_mono (patchInCell_canonicalPatchPeriod V hVb) (le_max_left _ _)
  have hU'' : PatchInCell U L'' :=
    NlsGge.Specification.SP05B5.patchInCell_mono (patchInCell_canonicalPatchPeriod U hUb) (le_max_right _ _)
  have hmutV := NlsGge.SP03.T27.localAC_all_V_of_regions p b hp hb _ hsc
    (NlsGge.SP03.K4Positive.hreg p b hp hb _ hsc) V hVb L L'' hL hL''0 hVc hV''
  have hmutU := NlsGge.SP03.T27.localAC_all_V_of_regions p b hp hb _ hsc
    (NlsGge.SP03.K4Positive.hreg p b hp hb _ hsc) U hUb L'' L' hL''0 hL' hU'' hU'
  have h1 : μ.map (fun u : SmoothPeriodic L => SmoothField.restrict (le_top : U ≤ ⊤) u.val) ≪
      LocalGaussianReference p b hp hb (physicalCorrection β a₀ a₂) hsc U L hL := by
    unfold LocalGaussianReference
    exact (PR07Support.tiltLaw_ac hp hb β hsc idx θ L hL μ hcan).map
      (measurable_periodicPatchRestriction U L)
  have h2 : LocalGaussianReference p b hp hb (physicalCorrection β a₀ a₂) hsc U L hL ≪
      LocalGaussianReference p b hp hb (physicalCorrection β a₀ a₂) hsc U L'' hL''0 := by
    rw [lgr_recenter hp hb hsc L hL U s, lgr_recenter hp hb hsc L'' hL''0 U s]
    exact hmutV.1.map (measurable_recenter U s)
  exact h1.trans (h2.trans hmutU.1)

section ComponentT
variable {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
  (β : ℕ → ℝ) {a₀ a₂ : ℝ}
  (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂)) {nq : ℕ} (idx : Fin nq → ℕ) (θ : Fin nq → ℝ)
  (L : ℝ) (hL : 0 < L)
  (μ : Measure (SmoothPeriodic L)) (hμ : IsProbabilityMeasure μ)
  (hcan : PR07Support.TiltLaw hp hb β hsc idx θ L hL μ)

include hμ hcan in
/-- **P3c (collar AC).** For a single rational component whose padded interval is shorter than the period, the collar law of the
periodic extension of a canonical law is absolutely continuous w.r.t. the reference Gaussian collar law (`gaussCollarLaw`, the
canonical circle of its padded patch), wherever the component sits relative to the cell. -/
theorem canonical_component_collar_ac (d : RationalCollaredInterval)
    (hlen : ((d.right + d.rightWidth : ℚ) : ℝ) - ((d.left - d.leftWidth : ℚ) : ℝ) < L) :
    μ.map (fun u : SmoothPeriodic L => SmoothField.restrict (le_top : (componentRegion d).collarPatch ≤ ⊤) u.val) ≪
      SP05GoodCollar.gaussCollarLaw hp hb hsc (componentRegion d) := by
  set x := ((d.left - d.leftWidth : ℚ) : ℝ) with hx
  set y := ((d.right + d.rightWidth : ℚ) : ℝ) with hy
  have hpadEq : (((componentRegion d).paddedPatch : TopologicalSpace.Opens ℝ) : Set ℝ) = Set.Ioo x y := by
    ext z
    simp [componentRegion, CollaredRegion.paddedPatch, CollaredRegion.padded, RationalCollaredInterval.padded, hx, hy]
  have hclP : closure (((componentRegion d).paddedPatch : TopologicalSpace.Opens ℝ) : Set ℝ) ⊆ Set.Icc x y := by
    rw [hpadEq]
    exact closure_minimal Set.Ioo_subset_Icc_self isClosed_Icc
  have hclC : closure (((componentRegion d).collarPatch : TopologicalSpace.Opens ℝ) : Set ℝ) ⊆
      closure (((componentRegion d).paddedPatch : TopologicalSpace.Opens ℝ) : Set ℝ) :=
    closure_mono (SetLike.coe_subset_coe.mpr (componentRegion d).collars_subset_padded)
  have hU : closure (((componentRegion d).collarPatch : TopologicalSpace.Opens ℝ) : Set ℝ) ⊆
      Set.Ioo ((x + y) / 2 - L / 2) ((x + y) / 2 - L / 2 + L) := by
    intro z hz
    have h := hclP (hclC hz)
    constructor <;> linarith [h.1, h.2]
  have hU' : PatchInCell (componentRegion d).collarPatch (canonicalPatchPeriod (componentRegion d).paddedPatch) :=
    fun z hz => patchInCell_canonicalPatchPeriod _ (NlsGge.Specification.SP05M2.isBounded_padded _) (hclC hz)
  exact canonical_patch_ac hp hb β hsc idx θ L hL μ hμ hcan _ _ hU _ _ hU'

include hμ hcan in
/-- **P3c (hgood).** The canonical analogue of `G10.idx_hgood`: for a component as above, with any admissible cutoff/cell
and any exponent `s' > 1/2`, the Gaussian collar kernel at the actual canonical collar gives full mass to compatible pairs of
finite localized weighted norm, almost surely. -/
theorem canonical_component_hgood (d : RationalCollaredInterval)
    (hlen : ((d.right + d.rightWidth : ℚ) : ℝ) - ((d.left - d.leftWidth : ℚ) : ℝ) < L)
    (χ : (componentRegion d).CutoffData (sigmaStar p)) (cell : (componentRegion d).AuxiliaryCellData χ)
    (s' : ℝ) (hs : (1 : ℝ) / 2 < s') :
    ∀ᵐ e ∂(μ.map (fun u : SmoothPeriodic L =>
        SmoothField.restrict (le_top : (componentRegion d).collarPatch ≤ ⊤) u.val)),
      gaussianCollarKernel hp hb hsc (componentRegion d) e
        {v | ¬ ((e, v) ∈ (componentRegion d).collarCompatibility ∧
          localizedNormSq (componentRegion d) χ cell
            (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s') (e, v) < ⊤)} = 0 := by
  obtain ⟨hσ₁, hσp⟩ := sigmaStar_bounds hp
  have h := (canonical_component_collar_ac hp hb β hsc idx θ L hL μ hμ hcan d hlen).ae_le
    (NlsGge.Specification.SP05G1as.gaussian_kernel_localized_ae hp hb hsc (componentRegion d) χ cell hσ₁ hσp s' hs)
  filter_upwards [h] with e he
  exact ae_iff.1 he

end ComponentT

end NlsGge.Specification.SP05CanonP3.PR07C
end
end PR07C3


-- ===== INLINE p4-pr07/d29s5/PR07SupportCanonP4.lean.txt fcf19bcb4b3f30b3d9ab102298157f765ecf90bfe864ea753d8f7470ce63b3a4 =====
/-! D-29 stage 5b: MECHANICAL tilted copies of the canonical translation layer (gen_p4.py; diffs in diffs/),
plus the (manual, 10-line) combination `tiltedPotential_translate`. -/
section PR07C4b
set_option autoImplicit false
noncomputable section
namespace NlsGge.Specification.SP05CanonP4b.PR07C
open MeasureTheory ProbabilityTheory
open scoped ENNReal
open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Specification
open NlsGge.Specification.SonnetBR3 NlsGge.Specification.SP05R1

theorem chargeIncrement_translate {R R' : CollaredRegion} {t σ : ℝ} (hs : ShiftLE R R' t) (hs' : ShiftLE R' R (-t))
    (χ : R.CutoffData σ) (χ' : R'.CutoffData σ) (hχ : ∀ x, χ'.toFun x = χ.toFun (x - t))
    (cell : R.AuxiliaryCellData χ) (cell' : R'.AuxiliaryCellData χ')
    (hper : cell'.period = cell.period) (horig : cell'.origin = cell.origin + t)
    (w : PositiveWeight) (j : ℕ) (c : SmoothField R'.collarPatch) (v : SmoothField R'.interiorPatch) :
    PR08Support.localChargeIncrement R' χ' cell' w j (c, v) =
        PR08Support.localChargeIncrement R χ cell w j
          (translateSmoothField (V := R.collarPatch) (U := R'.collarPatch) t hs.hC c,
            translateSmoothField (V := R.interiorPatch) (U := R'.interiorPatch) t hs.hA v) ∧
      ((c, v) ∈ R'.admissibleCollarPairs χ' cell' w ↔
        (translateSmoothField (V := R.collarPatch) (U := R'.collarPatch) t hs.hC c,
          translateSmoothField (V := R.interiorPatch) (U := R'.interiorPatch) t hs.hA v) ∈
            R.admissibleCollarPairs χ cell w) := by
  by_cases h : (c, v) ∈ R'.collarCompatibility
  · have hcf := cellField_translate hs χ χ' hχ cell.origin h
    have hdom : (⟨(c, v), h⟩ : R'.collarCompatibility) ∈ R'.compatibleWeightedDomain χ' cell'.origin cell'.period w ↔
        (⟨_, compat_translate hs h⟩ : R.collarCompatibility) ∈
          R.compatibleWeightedDomain χ cell.origin cell.period w := by
      show periodicWeightedNormSq w cell'.period (R'.compatibleCutoffField χ' cell'.origin _).toFun < ⊤ ↔
        periodicWeightedNormSq w cell.period (R.compatibleCutoffField χ cell.origin _).toFun < ⊤
      rw [hper, horig, hcf]
    have hadm : (c, v) ∈ R'.admissibleCollarPairs χ' cell' w ↔
        (translateSmoothField (V := R.collarPatch) (U := R'.collarPatch) t hs.hC c,
          translateSmoothField (V := R.interiorPatch) (U := R'.interiorPatch) t hs.hA v) ∈
            R.admissibleCollarPairs χ cell w :=
      (mem_val_image h).trans (hdom.trans (mem_val_image (compat_translate hs h)).symm)
    refine ⟨?_, hadm⟩
    by_cases hd : (⟨(c, v), h⟩ : R'.collarCompatibility) ∈ R'.compatibleWeightedDomain χ' cell'.origin cell'.period w
    · have e1 := PR08Support.localChargeIncrement_of_mem R' χ' cell' w j ⟨(c, v), h⟩ hd
      have e2 := PR08Support.localChargeIncrement_of_mem R χ cell w j ⟨_, compat_translate hs h⟩ (hdom.1 hd)
      refine e1.trans ?_
      rw [hper, horig, ← hcf]
      exact e2.symm
    · have n1 : (c, v) ∉ R'.admissibleCollarPairs χ' cell' w := fun hh => hd ((mem_val_image h).1 hh)
      rw [PR08Support.localChargeIncrement_of_not_mem R' χ' cell' w j n1,
        PR08Support.localChargeIncrement_of_not_mem R χ cell w j (fun hh => n1 (hadm.2 hh))]
  · have n2 : (translateSmoothField (V := R.collarPatch) (U := R'.collarPatch) t hs.hC c,
        translateSmoothField (V := R.interiorPatch) (U := R'.interiorPatch) t hs.hA v) ∉ R.collarCompatibility := by
      intro hh
      have := compat_translate hs' hh
      rw [translate_inv t (-t) (by ring) hs.hC hs'.hC c, translate_inv t (-t) (by ring) hs.hA hs'.hA v] at this
      exact h this
    have n1 : (c, v) ∉ R'.admissibleCollarPairs χ' cell' w := fun hh => h (adm_sub_compat R' χ' cell' w hh)
    have n3 := fun hh => n2 (adm_sub_compat R χ cell w hh)
    rw [PR08Support.localChargeIncrement_of_not_mem R' χ' cell' w j n1, PR08Support.localChargeIncrement_of_not_mem R χ cell w j n3]
    exact ⟨rfl, iff_of_false n1 n3⟩

/-- tilted potential covariance: the base potential (FA `potential_translate`) plus each localized charge. -/
theorem tiltedPotential_translate {R R' : CollaredRegion} {t σ : ℝ} (hs : ShiftLE R R' t) (hs' : ShiftLE R' R (-t))
    (χ : R.CutoffData σ) (χ' : R'.CutoffData σ) (hχ : ∀ x, χ'.toFun x = χ.toFun (x - t))
    (cell : R.AuxiliaryCellData χ) (cell' : R'.AuxiliaryCellData χ')
    (hper : cell'.period = cell.period) (horig : cell'.origin = cell.origin + t)
    (w : PositiveWeight) (β : ℕ → ℝ) (a₀ a₂ : ℝ) {nq : ℕ} (idx : Fin nq → ℕ) (θ : Fin nq → ℝ)
    (c : SmoothField R'.collarPatch) (v : SmoothField R'.interiorPatch) :
    PR08Support.tiltedLocalPotential R' χ' cell' w β a₀ a₂ idx θ (c, v) =
        PR08Support.tiltedLocalPotential R χ cell w β a₀ a₂ idx θ
          (translateSmoothField (V := R.collarPatch) (U := R'.collarPatch) t hs.hC c,
            translateSmoothField (V := R.interiorPatch) (U := R'.interiorPatch) t hs.hA v) ∧
      ((c, v) ∈ R'.admissibleCollarPairs χ' cell' w ↔
        (translateSmoothField (V := R.collarPatch) (U := R'.collarPatch) t hs.hC c,
          translateSmoothField (V := R.interiorPatch) (U := R'.interiorPatch) t hs.hA v) ∈
            R.admissibleCollarPairs χ cell w) := by
  obtain ⟨h1, h2⟩ := SP05CanonP4b.potential_translate hs hs' χ χ' hχ cell cell' hper horig w β a₀ a₂ c v
  refine ⟨?_, h2⟩
  unfold PR08Support.tiltedLocalPotential
  rw [h1]
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [(chargeIncrement_translate hs hs' χ χ' hχ cell cell' hper horig w (idx ℓ) c v).1]

section PhysT
variable {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {β : ℕ → ℝ} {a₀ a₂ : ℝ}
  (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂)) {nq : ℕ} (idx : Fin nq → ℕ) (θ : Fin nq → ℝ)

/-- **Physical collar kernel covariance.** -/
theorem tiltedCollarKernel_translate_ae {R R' : CollaredRegion} {t : ℝ} (hs : ShiftLE R R' t)
    (hs' : ShiftLE R' R (-t)) (χ : R.CutoffData (sigmaStar p)) (χ' : R'.CutoffData (sigmaStar p))
    (hχ : ∀ x, χ'.toFun x = χ.toFun (x - t))
    (cell : R.AuxiliaryCellData χ) (cell' : R'.AuxiliaryCellData χ')
    (hper : cell'.period = cell.period) (horig : cell'.origin = cell.origin + t) :
    ∀ᵐ c ∂(SP05GoodCollar.gaussCollarLaw hp hb hsc R'),
      PR08Support.tiltedCollarKernel hp hb hsc R' χ' cell' idx θ c =
        (PR08Support.tiltedCollarKernel hp hb hsc R χ cell idx θ
          (translateSmoothField (V := R.collarPatch) (U := R'.collarPatch) t hs.hC c)).map
          (translateSmoothField (V := R'.interiorPatch) (U := R.interiorPatch) (-t) hs'.hA) := by
  filter_upwards [gk_translate_ae hp hb hsc R R' t hs.hC hs'.hC hs.hA hs'.hA] with c hc
  have key := normalized_map (gaussianCollarKernel hp hb hsc R) (gaussianCollarKernel hp hb hsc R')
    (fun c v => PR08Support.tiltedLocalPotential R χ cell (physicalWeight hp hsc) β a₀ a₂ idx θ (c, v))
    (fun c v => PR08Support.tiltedLocalPotential R' χ' cell' (physicalWeight hp hsc) β a₀ a₂ idx θ (c, v))
    (R.admissibleCollarPairs χ cell (physicalWeight hp hsc)) (R'.admissibleCollarPairs χ' cell' (physicalWeight hp hsc))
    (zeroSmoothField R.interiorPatch) (zeroSmoothField R'.interiorPatch) (interiorShiftEquiv hs hs')
    (translateSmoothField (V := R.collarPatch) (U := R'.collarPatch) t hs.hC) c hc
    (fun v => by
      have := (tiltedPotential_translate hs hs' χ χ' hχ cell cell' hper horig (physicalWeight hp hsc) β a₀ a₂ idx θ c
        (interiorShiftEquiv hs hs' v)).1
      show PR08Support.tiltedLocalPotential R' χ' cell' (physicalWeight hp hsc) β a₀ a₂ idx θ (c, interiorShiftEquiv hs hs' v) = _
      rw [this]
      rw [show translateSmoothField (V := R.interiorPatch) (U := R'.interiorPatch) t hs.hA
        (interiorShiftEquiv hs hs' v) = v from (interiorShiftEquiv hs hs').symm_apply_apply v])
    (fun v => by
      have := (tiltedPotential_translate hs hs' χ χ' hχ cell cell' hper horig (physicalWeight hp hsc) β a₀ a₂ idx θ c
        (interiorShiftEquiv hs hs' v)).2
      rw [this]
      rw [show translateSmoothField (V := R.interiorPatch) (U := R'.interiorPatch) t hs.hA
        (interiorShiftEquiv hs hs' v) = v from (interiorShiftEquiv hs hs').symm_apply_apply v])
    (translate_zero (-t) hs'.hA)
  exact key

end PhysT

end NlsGge.Specification.SP05CanonP4b.PR07C

namespace NlsGge.Specification.SP05CanonP4.PR07C
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Specification
open NlsGge.Specification.SonnetBR3 NlsGge.Specification.SP05R1 NlsGge.Specification.SP05Cond.G10

def TCircleIdentityAt {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {β : ℕ → ℝ} {a₀ a₂ : ℝ}
    (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂)) {nq : ℕ} (idx : Fin nq → ℕ) (θ : Fin nq → ℝ)
    (R : CollaredRegion)
    (χ : R.CutoffData (sigmaStar p)) (cell : R.AuxiliaryCellData χ) (L o : ℝ)
    (μ : Measure (SmoothPeriodic L)) : Prop :=
  ∀ f : SmoothField R.interiorPatch → ℝ, Measurable f → (∃ C : ℝ, ∀ v, ‖f v‖ ≤ C) →
    ∀ g : SmoothPeriodic L → ℝ, Measurable[SP05CanonP1.circSig R L o] g → (∃ C : ℝ, ∀ u, ‖g u‖ ≤ C) →
      ∫ u, g u * f (SmoothField.restrict (le_top : R.interiorPatch ≤ ⊤) u.val) ∂μ =
        ∫ u, g u * (∫ v, f v ∂(PR08Support.tiltedCollarKernel hp hb hsc R χ cell idx θ
          (SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u.val))) ∂μ

end NlsGge.Specification.SP05CanonP4.PR07C

namespace NlsGge.Specification.SP05CanonP4c.PR07C
open MeasureTheory ProbabilityTheory
open scoped ENNReal
open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Specification
open NlsGge.Specification.SonnetBR3 NlsGge.Specification.SP05R1 NlsGge.Specification.SP05CanonP4b

section CircleT
variable {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {β : ℕ → ℝ} {a₀ a₂ : ℝ}
  (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂)) {nq : ℕ} (idx : Fin nq → ℕ) (θ : Fin nq → ℝ)

/-- **Circle identity transport.** -/
theorem tcircle_translate {R R' : CollaredRegion} {t : ℝ} (hs : ShiftLE R R' t) (hs' : ShiftLE R' R (-t))
    (χ : R.CutoffData (sigmaStar p)) (χ' : R'.CutoffData (sigmaStar p))
    (cell : R.AuxiliaryCellData χ) (cell' : R'.AuxiliaryCellData χ') (L o : ℝ)
    (μ : Measure (SmoothPeriodic L)) (hinv : μ.map (SP05M3C.shiftP L (-t)) = μ)
    (hK : ∀ᵐ u ∂μ, PR08Support.tiltedCollarKernel hp hb hsc R' χ' cell' idx θ
        (SmoothField.restrict (le_top : R'.collarPatch ≤ ⊤) u.val) =
      (PR08Support.tiltedCollarKernel hp hb hsc R χ cell idx θ
        (translateSmoothField (V := R.collarPatch) (U := R'.collarPatch) t hs.hC
          (SmoothField.restrict (le_top : R'.collarPatch ≤ ⊤) u.val))).map
        (translateSmoothField (V := R'.interiorPatch) (U := R.interiorPatch) (-t) hs'.hA))
    (hid : NlsGge.Specification.SP05CanonP4.PR07C.TCircleIdentityAt hp hb hsc idx θ R χ cell L o μ) :
    NlsGge.Specification.SP05CanonP4.PR07C.TCircleIdentityAt hp hb hsc idx θ R' χ' cell' L (o + t) μ := by
  intro f hf hfb g hg hgb
  set e := shiftEquiv L (-t) with he
  have hinv' : μ.map e = μ := hinv
  set σA := translateSmoothField (V := R'.interiorPatch) (U := R.interiorPatch) (-t) hs'.hA with hσA
  have mσA : Measurable σA := measurable_translateSmoothField (-t) hs'.hA
  have hint : ∀ u : SmoothPeriodic L, SmoothField.restrict (le_top : R'.interiorPatch ≤ ⊤) (e u).val =
      σA (SmoothField.restrict (le_top : R.interiorPatch ≤ ⊤) u.val) :=
    fun u => translate_restrict L (-t) hs'.hA u
  have hcol : ∀ u : SmoothPeriodic L,
      translateSmoothField (V := R.collarPatch) (U := R'.collarPatch) t hs.hC
        (SmoothField.restrict (le_top : R'.collarPatch ≤ ⊤) (e u).val) =
      SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u.val := by
    intro u
    rw [show (e u) = SP05M3C.shiftP L (-t) u from rfl, translate_restrict L (-t) hs'.hC u]
    exact translate_inv (-t) t (by ring) hs'.hC hs.hC _
  have hg' : Measurable[SP05CanonP1.circSig R L o] (fun u => g (e u)) :=
    @Measurable.comp _ _ _ (SP05CanonP1.circSig R L o) (SP05CanonP1.circSig R' L (o + t)) _ _ _ hg
      (measurable_shift_circSig hs L o)
  obtain ⟨Cg, hCg⟩ := hgb
  obtain ⟨Cf, hCf⟩ := hfb
  have h1 := hid (fun v => f (σA v)) (hf.comp mσA) ⟨Cf, fun v => hCf _⟩ (fun u => g (e u)) hg' ⟨Cg, fun u => hCg _⟩
  have hK' : ∀ᵐ u ∂μ, PR08Support.tiltedCollarKernel hp hb hsc R' χ' cell' idx θ
        (SmoothField.restrict (le_top : R'.collarPatch ≤ ⊤) (e u).val) =
      (PR08Support.tiltedCollarKernel hp hb hsc R χ cell idx θ (SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u.val)).map σA := by
    have := (e.measurableEmbedding.ae_map_iff (p := fun u => PR08Support.tiltedCollarKernel hp hb hsc R' χ' cell' idx θ
        (SmoothField.restrict (le_top : R'.collarPatch ≤ ⊤) u.val) =
      (PR08Support.tiltedCollarKernel hp hb hsc R χ cell idx θ
        (translateSmoothField (V := R.collarPatch) (U := R'.collarPatch) t hs.hC
          (SmoothField.restrict (le_top : R'.collarPatch ≤ ⊤) u.val))).map σA)).1 (by rw [hinv']; exact hK)
    filter_upwards [this] with u hu
    rw [hu, hcol u]
  calc ∫ u, g u * f (SmoothField.restrict (le_top : R'.interiorPatch ≤ ⊤) u.val) ∂μ
      = ∫ u, g (e u) * f (SmoothField.restrict (le_top : R'.interiorPatch ≤ ⊤) (e u).val) ∂μ := by
        conv_lhs => rw [← hinv']
        exact e.measurableEmbedding.integral_map _
    _ = ∫ u, g (e u) * f (σA (SmoothField.restrict (le_top : R.interiorPatch ≤ ⊤) u.val)) ∂μ := by
        simp only [hint]
    _ = ∫ u, g (e u) * (∫ v, f (σA v) ∂(PR08Support.tiltedCollarKernel hp hb hsc R χ cell idx θ
          (SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u.val))) ∂μ := h1
    _ = ∫ u, g (e u) * (∫ v, f v ∂(PR08Support.tiltedCollarKernel hp hb hsc R' χ' cell' idx θ
          (SmoothField.restrict (le_top : R'.collarPatch ≤ ⊤) (e u).val))) ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hK'] with u hu
        rw [hu, integral_map mσA.aemeasurable hf.aestronglyMeasurable]
    _ = ∫ u, g u * (∫ v, f v ∂(PR08Support.tiltedCollarKernel hp hb hsc R' χ' cell' idx θ
          (SmoothField.restrict (le_top : R'.collarPatch ≤ ⊤) u.val))) ∂μ := by
        conv_rhs => rw [← hinv']
        exact (e.measurableEmbedding.integral_map (fun u => g u * (∫ v, f v ∂(PR08Support.tiltedCollarKernel hp hb hsc R' χ' cell' idx θ
          (SmoothField.restrict (le_top : R'.collarPatch ≤ ⊤) u.val))))).symm

end CircleT

end NlsGge.Specification.SP05CanonP4c.PR07C
end
end PR07C4b


-- ===== INLINE p4-pr07/d29s5/PR07SupportCanonRegion.lean.txt 251354eac321808cd8749c9d877ff49e6b902f3351fc524235f16847684357f1 =====
/-! D-29 stage 5c: MECHANICAL tilted copies of the canonical region layer (gen_p5c.py; diffs/, counts_p5c.txt). -/
section PR07C5c
set_option autoImplicit false
noncomputable section

namespace NlsGge.Specification.SP05CanonP3c.PR07C
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Specification
open NlsGge.Specification.SonnetBR3 NlsGge.Specification.SP05R1

theorem canonical_good_collar {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    (β : ℕ → ℝ) {a₀ a₂ : ℝ}
    (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂)) {nq : ℕ} (idx : Fin nq → ℕ) (θ : Fin nq → ℝ)
    (L : ℝ) (hL : 0 < L)
    (μ : Measure (SmoothPeriodic L)) (hμ : IsProbabilityMeasure μ)
    (hcan : PR07Support.TiltLaw hp hb β hsc idx θ L hL μ)
    (R : CollaredRegion) (χ : R.CutoffData (sigmaStar p)) (cell : R.AuxiliaryCellData χ)
    {x₀ : ℝ} (hx₀ : x₀ ∈ R.interior) (o : ℝ) (hcell : (R.paddedPatch : Set ℝ) ⊆ Set.Ioo o (o + L))
    (hident : ∀ f : SmoothField R.interiorPatch → ℝ, Measurable f → (∃ C : ℝ, ∀ v, ‖f v‖ ≤ C) →
      ∀ g : SmoothPeriodic L → ℝ, Measurable[SP05CanonP1.circSig R L o] g → (∃ C : ℝ, ∀ u, ‖g u‖ ≤ C) →
        ∫ u, g u * f (SmoothField.restrict (le_top : R.interiorPatch ≤ ⊤) u.val) ∂μ =
          ∫ u, g u * (∫ v, f v ∂(PR08Support.tiltedCollarKernel hp hb hsc R χ cell idx θ
            (SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u.val))) ∂μ) :
    ∀ᵐ u ∂μ, SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u.val ∈ PR08Support.tiltedGoodCollarSet hp hb hsc R χ cell idx θ := by
  classical
  have hGm : MeasurableSet (PR08Support.tiltedGoodCollarSet hp hb hsc R χ cell idx θ) :=
    measurableSet_goodCollarSet' (gaussianCollarKernel hp hb hsc R)
      (fun c v => PR08Support.tiltedLocalPotential R χ cell (physicalWeight hp hsc) β a₀ a₂ idx θ (c, v))
      (PR08Support.measurable_tiltedLocalPotential R χ cell (physicalWeight hp hsc) β a₀ a₂ idx θ) _
      (R.measurableSet_admissibleCollarPairs χ cell (physicalWeight hp hsc)) _ (fun _ => MeasurableSet.univ)
  have hcolM : Measurable[SP05CanonP1.circSig R L o]
      (fun u : SmoothPeriodic L => SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u.val) :=
    SP05CanonP1.measurable_restrict_circSig R L o R.collarPatch (fun x hx =>
      ⟨Set.Ioo_subset_Ico_self (hcell (SetLike.coe_subset_coe.mpr R.collars_subset_padded hx)),
       fun hi => (SP05G4.collarPatch_le_exteriorPatch R hx) (subset_closure hi)⟩)
  have hcolB : Measurable (fun u : SmoothPeriodic L => SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u.val) :=
    hcolM.mono (SP05B5.circExt_le R L |> fun _ => (by
      refine iSup_le fun x => ?_
      have hc0 : Continuous (fun u : SmoothLocal => u.toFun x.1) := by
        have h := (continuous_eval_const (⟨x.1, Set.mem_univ _⟩ : ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ))).comp
          (SmoothField.continuous_jet 0)
        simpa only [Function.comp_def, SmoothField.jet, ContinuousMap.coe_mk, iteratedDeriv_zero] using h
      exact (hc0.measurable.comp measurable_subtype_coe).comap_le)) le_rfl
  let g : SmoothPeriodic L → ℝ := fun u =>
    (PR08Support.tiltedGoodCollarSet hp hb hsc R χ cell idx θ)ᶜ.indicator 1 (SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u.val)
  have hg : Measurable[SP05CanonP1.circSig R L o] g := (measurable_one.indicator hGm.compl).comp hcolM
  have hgb : ∃ C : ℝ, ∀ u, ‖g u‖ ≤ C := ⟨1, fun u => by
    by_cases h : SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u.val ∈ (PR08Support.tiltedGoodCollarSet hp hb hsc R χ cell idx θ)ᶜ
    · simp [g, Set.indicator_of_mem h]
    · simp [g, Set.indicator_of_notMem h]⟩
  let Z : Set (SmoothField R.interiorPatch) := {zeroSmoothField R.interiorPatch}
  have hZm : MeasurableSet Z := measurableSet_singleton _
  let f : SmoothField R.interiorPatch → ℝ := Z.indicator 1
  have hf : Measurable f := measurable_one.indicator hZm
  have hfb : ∃ C : ℝ, ∀ v, ‖f v‖ ≤ C := ⟨1, fun v => by
    by_cases h : v ∈ Z
    · simp [f, Set.indicator_of_mem h]
    · simp [f, Set.indicator_of_notMem h]⟩
  have hid := hident f hf hfb g hg hgb
  -- right side: `g`
  have hR : ∀ u, g u * (∫ v, f v ∂(PR08Support.tiltedCollarKernel hp hb hsc R χ cell idx θ
      (SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u.val))) = g u := by
    intro u
    by_cases h : SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u.val ∈ PR08Support.tiltedGoodCollarSet hp hb hsc R χ cell idx θ
    · have : g u = 0 := by simp [g, h]
      rw [this, zero_mul]
    · have hK : PR08Support.tiltedCollarKernel hp hb hsc R χ cell idx θ (SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u.val) =
          Measure.dirac (zeroSmoothField R.interiorPatch) :=
        normalizedCollarMeasure_of_not_good _ _ _ _ _ h
      rw [hK, integral_dirac]
      simp [f, Z]
  -- left side: zero a.e.
  have hnull : μ {u | SmoothField.restrict (le_top : R.interiorPatch ≤ ⊤) u.val = zeroSmoothField R.interiorPatch} = 0 :=
    PR07Support.tiltLaw_ac hp hb β hsc idx θ L hL μ hcan
      (SP05CanonP3c.restrict_zero_null hp hb hsc L hL R.interiorPatch hx₀)
  have hLae : ∀ᵐ u ∂μ, g u * f (SmoothField.restrict (le_top : R.interiorPatch ≤ ⊤) u.val) = 0 := by
    rw [ae_iff]
    refine measure_mono_null (fun u hu => ?_) hnull
    by_contra hne
    apply hu
    have : f (SmoothField.restrict (le_top : R.interiorPatch ≤ ⊤) u.val) = 0 := by
      simp only [f]
      rw [Set.indicator_of_notMem (show SmoothField.restrict (le_top : R.interiorPatch ≤ ⊤) u.val ∉ Z from hne)]
    rw [this, mul_zero]
  have hg0 : ∫ u, g u ∂μ = 0 := by
    have h1 : ∫ u, g u * f (SmoothField.restrict (le_top : R.interiorPatch ≤ ⊤) u.val) ∂μ = 0 :=
      integral_eq_zero_of_ae hLae
    rw [hid] at h1
    rw [← h1]
    exact integral_congr_ae (Filter.Eventually.of_forall fun u => (hR u).symm)
  -- conclude
  have hpre : MeasurableSet ((fun u : SmoothPeriodic L => SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u.val) ⁻¹'
      (PR08Support.tiltedGoodCollarSet hp hb hsc R χ cell idx θ)ᶜ) := hcolB hGm.compl
  have hgind : g = ((fun u : SmoothPeriodic L => SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u.val) ⁻¹'
      (PR08Support.tiltedGoodCollarSet hp hb hsc R χ cell idx θ)ᶜ).indicator 1 := by
    funext u
    by_cases h : SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u.val ∈ (PR08Support.tiltedGoodCollarSet hp hb hsc R χ cell idx θ)ᶜ
    · simp only [g]
      rw [Set.indicator_of_mem h, Set.indicator_of_mem (show u ∈ (fun u : SmoothPeriodic L =>
        SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u.val) ⁻¹' (PR08Support.tiltedGoodCollarSet hp hb hsc R χ cell idx θ)ᶜ from h)]
      rfl
    · simp only [g]
      rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show u ∉ (fun u : SmoothPeriodic L =>
        SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u.val) ⁻¹' (PR08Support.tiltedGoodCollarSet hp hb hsc R χ cell idx θ)ᶜ from h)]
  rw [hgind, integral_indicator_one hpre] at hg0
  have hzero : μ ((fun u : SmoothPeriodic L => SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u.val) ⁻¹'
      (PR08Support.tiltedGoodCollarSet hp hb hsc R χ cell idx θ)ᶜ) = 0 := by
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hg0
    exact hg0.resolve_right (measure_ne_top _ _)
  rw [ae_iff]
  exact hzero


end NlsGge.Specification.SP05CanonP3c.PR07C

namespace NlsGge.Specification.SP05CanonP1.PR07C
open MeasureTheory ProbabilityTheory
open scoped ENNReal
open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Specification
open NlsGge.Specification.SonnetBR3 NlsGge.Specification.SP05R1 NlsGge.Specification.SP05G4
open NlsGge.Specification.SP05CanonP1

section ChainT
variable {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {β : ℕ → ℝ} {a₀ a₂ : ℝ}
  (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂)) {nq : ℕ} (idx : Fin nq → ℕ) (θ : Fin nq → ℝ)
  (r : CollaredRegion)
  (χc : ∀ i : {d // d ∈ r.components}, (componentRegion i.1).CutoffData (sigmaStar p))
  (cellc : ∀ i : {d // d ∈ r.components}, (componentRegion i.1).AuxiliaryCellData (χc i))
  (L : ℝ)

/-- the interior factor `1_{T_i}(r_{A_i} u)` -/
noncomputable def aF (T : ∀ i : {d // d ∈ r.components}, Set (SmoothField (componentRegion i.1).interiorPatch))
    (i : {d // d ∈ r.components}) (u : SmoothPeriodic L) : ℝ :=
  (T i).indicator 1 (SmoothField.restrict (le_top : (componentRegion i.1).interiorPatch ≤ ⊤) u.val)

/-- the kernel factor `K_{A_i}(r_{C_i} u, T_i)` -/
noncomputable def bF (T : ∀ i : {d // d ∈ r.components}, Set (SmoothField (componentRegion i.1).interiorPatch))
    (i : {d // d ∈ r.components}) (u : SmoothPeriodic L) : ℝ :=
  (PR08Support.tiltedCollarKernel hp hb hsc (componentRegion i.1) (χc i) (cellc i) idx θ
    (SmoothField.restrict (le_top : (componentRegion i.1).collarPatch ≤ ⊤) u.val)).real (T i)

theorem aF_mem (T : ∀ i : {d // d ∈ r.components}, Set (SmoothField (componentRegion i.1).interiorPatch))
    (i : {d // d ∈ r.components}) (u : SmoothPeriodic L) : 0 ≤ aF r L T i u ∧ aF r L T i u ≤ 1 := by
  unfold aF
  by_cases h : SmoothField.restrict (le_top : (componentRegion i.1).interiorPatch ≤ ⊤) u.val ∈ T i
  · rw [Set.indicator_of_mem h]; simp
  · rw [Set.indicator_of_notMem h]; simp

theorem bF_mem (T : ∀ i : {d // d ∈ r.components}, Set (SmoothField (componentRegion i.1).interiorPatch))
    (i : {d // d ∈ r.components}) (u : SmoothPeriodic L) :
    0 ≤ bF hp hb hsc idx θ r χc cellc L T i u ∧ bF hp hb hsc idx θ r χc cellc L T i u ≤ 1 :=
  ⟨measureReal_nonneg, measureReal_le_one⟩

open Classical in
/-- **The chain rule** over the component circle identities: replacing the interior indicators by the kernel
probabilities, one component at a time. -/
theorem chain (o : ℝ) (μ : Measure (SmoothPeriodic L))
    (hcell : (r.paddedPatch : Set ℝ) ⊆ Set.Ioo o (o + L))
    (hident : ∀ i : {d // d ∈ r.components},
      ∀ f : SmoothField (componentRegion i.1).interiorPatch → ℝ, Measurable f → (∃ C : ℝ, ∀ v, ‖f v‖ ≤ C) →
      ∀ g : SmoothPeriodic L → ℝ, Measurable[circSig (componentRegion i.1) L o] g → (∃ C : ℝ, ∀ u, ‖g u‖ ≤ C) →
        ∫ u, g u * f (SmoothField.restrict (le_top : (componentRegion i.1).interiorPatch ≤ ⊤) u.val) ∂μ =
          ∫ u, g u * (∫ v, f v ∂(PR08Support.tiltedCollarKernel hp hb hsc (componentRegion i.1) (χc i) (cellc i) idx θ
            (SmoothField.restrict (le_top : (componentRegion i.1).collarPatch ≤ ⊤) u.val))) ∂μ)
    (T : ∀ i : {d // d ∈ r.components}, Set (SmoothField (componentRegion i.1).interiorPatch))
    (hT : ∀ i, MeasurableSet (T i))
    (g : SmoothPeriodic L → ℝ) (hg : Measurable[circSig r L o] g) (hg01 : ∀ u, 0 ≤ g u ∧ g u ≤ 1)
    (s : Finset {d // d ∈ r.components}) :
    ∫ u, g u * ∏ i, (if i ∈ s then bF hp hb hsc idx θ r χc cellc L T i u else aF r L T i u) ∂μ =
      ∫ u, g u * ∏ i, aF r L T i u ∂μ := by
  classical
  -- measurability of the factors for the exterior σ-algebra of any OTHER component
  have hpt : ∀ (i a : {d // d ∈ r.components}), i ≠ a → ∀ x ∈ ((componentRegion i.1).paddedPatch : Set ℝ),
      x ∈ Set.Ico o (o + L) ∧ x ∉ (componentRegion a.1).interior := fun i a hia x hx =>
    ⟨Set.Ioo_subset_Ico_self (hcell (comp_padded_sub r i hx)), notMem_int_of_ne r (Ne.symm hia) hx⟩
  have haM : ∀ (i a : {d // d ∈ r.components}), i ≠ a →
      Measurable[circSig (componentRegion a.1) L o] (aF r L T i) := by
    intro i a hia
    have hres := measurable_restrict_circSig (componentRegion a.1) L o (componentRegion i.1).interiorPatch
      (fun x hx => hpt i a hia x (SetLike.coe_subset_coe.mpr (componentRegion i.1).interior_subset_padded hx))
    exact (measurable_one.indicator (hT i)).comp hres
  have hbM : ∀ (i a : {d // d ∈ r.components}), i ≠ a →
      Measurable[circSig (componentRegion a.1) L o] (bF hp hb hsc idx θ r χc cellc L T i) := by
    intro i a hia
    have hres := measurable_restrict_circSig (componentRegion a.1) L o (componentRegion i.1).collarPatch
      (fun x hx => hpt i a hia x (SetLike.coe_subset_coe.mpr (componentRegion i.1).collars_subset_padded hx))
    exact (Measurable.ennreal_toReal (Kernel.measurable_coe _ (hT i))).comp hres
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a s ha ih
    rw [← ih]
    have e1 : ∀ u, g u * ∏ i, (if i ∈ insert a s then bF hp hb hsc idx θ r χc cellc L T i u else aF r L T i u) =
        (g u * ∏ i ∈ Finset.univ.erase a, (if i ∈ s then bF hp hb hsc idx θ r χc cellc L T i u else aF r L T i u)) *
          bF hp hb hsc idx θ r χc cellc L T a u := by
      intro u
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a), if_pos (Finset.mem_insert_self a s)]
      have : ∏ i ∈ Finset.univ.erase a,
          (if i ∈ insert a s then bF hp hb hsc idx θ r χc cellc L T i u else aF r L T i u) =
          ∏ i ∈ Finset.univ.erase a, (if i ∈ s then bF hp hb hsc idx θ r χc cellc L T i u else aF r L T i u) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        have hia : i ≠ a := Finset.ne_of_mem_erase hi
        simp only [Finset.mem_insert, hia, false_or]
      rw [this]
      ring
    have e2 : ∀ u, g u * ∏ i, (if i ∈ s then bF hp hb hsc idx θ r χc cellc L T i u else aF r L T i u) =
        (g u * ∏ i ∈ Finset.univ.erase a, (if i ∈ s then bF hp hb hsc idx θ r χc cellc L T i u else aF r L T i u)) *
          aF r L T a u := by
      intro u
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a), if_neg ha]
      ring
    have hg'm : Measurable[circSig (componentRegion a.1) L o] (fun u => g u *
        ∏ i ∈ Finset.univ.erase a, (if i ∈ s then bF hp hb hsc idx θ r χc cellc L T i u else aF r L T i u)) := by
      letI : MeasurableSpace (SmoothPeriodic L) := circSig (componentRegion a.1) L o
      refine Measurable.mul (hg.mono (circSig_mono (componentRegion_interior_le r a.2) L o) le_rfl)
        (Finset.measurable_prod _ fun i hi => ?_)
      have hia : i ≠ a := Finset.ne_of_mem_erase hi
      by_cases his : i ∈ s
      · simp only [his, ↓reduceIte]
        exact hbM i a hia
      · simp only [his, ↓reduceIte]
        exact haM i a hia
    have hg'b : ∃ C : ℝ, ∀ u, ‖g u * ∏ i ∈ Finset.univ.erase a,
        (if i ∈ s then bF hp hb hsc idx θ r χc cellc L T i u else aF r L T i u)‖ ≤ C := by
      refine ⟨1, fun u => ?_⟩
      have h0 : ∀ i ∈ Finset.univ.erase a,
          0 ≤ (if i ∈ s then bF hp hb hsc idx θ r χc cellc L T i u else aF r L T i u) := fun i _ => by
        split_ifs
        · exact (bF_mem hp hb hsc idx θ r χc cellc L T i u).1
        · exact (aF_mem r L T i u).1
      have h1 : ∀ i ∈ Finset.univ.erase a,
          (if i ∈ s then bF hp hb hsc idx θ r χc cellc L T i u else aF r L T i u) ≤ 1 := fun i _ => by
        split_ifs
        · exact (bF_mem hp hb hsc idx θ r χc cellc L T i u).2
        · exact (aF_mem r L T i u).2
      have hP0 := Finset.prod_nonneg h0
      have hP1 : ∏ i ∈ Finset.univ.erase a,
          (if i ∈ s then bF hp hb hsc idx θ r χc cellc L T i u else aF r L T i u) ≤ 1 := by
        exact Finset.prod_le_one₀ h0 h1
      obtain ⟨hg0, hg1⟩ := hg01 u
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hg0 hP0)]
      nlinarith
    have hfm : Measurable ((T a).indicator (1 : SmoothField (componentRegion a.1).interiorPatch → ℝ)) :=
      measurable_one.indicator (hT a)
    have hfb : ∃ C : ℝ, ∀ v, ‖(T a).indicator (1 : SmoothField (componentRegion a.1).interiorPatch → ℝ) v‖ ≤ C := by
      refine ⟨1, fun v => ?_⟩
      by_cases hv : v ∈ T a
      · rw [Set.indicator_of_mem hv]; simp
      · rw [Set.indicator_of_notMem hv]; simp
    have hid := hident a _ hfm hfb _ hg'm hg'b
    have hK : ∀ u, ∫ v, (T a).indicator (1 : SmoothField (componentRegion a.1).interiorPatch → ℝ) v
        ∂(PR08Support.tiltedCollarKernel hp hb hsc (componentRegion a.1) (χc a) (cellc a) idx θ
          (SmoothField.restrict (le_top : (componentRegion a.1).collarPatch ≤ ⊤) u.val)) =
        bF hp hb hsc idx θ r χc cellc L T a u := fun u => integral_indicator_one (hT a)
    calc ∫ u, g u * ∏ i, (if i ∈ insert a s then bF hp hb hsc idx θ r χc cellc L T i u else aF r L T i u) ∂μ
        = ∫ u, (g u * ∏ i ∈ Finset.univ.erase a,
            (if i ∈ s then bF hp hb hsc idx θ r χc cellc L T i u else aF r L T i u)) *
            bF hp hb hsc idx θ r χc cellc L T a u ∂μ := integral_congr_ae (Filter.Eventually.of_forall e1)
      _ = ∫ u, (g u * ∏ i ∈ Finset.univ.erase a,
            (if i ∈ s then bF hp hb hsc idx θ r χc cellc L T i u else aF r L T i u)) *
            aF r L T a u ∂μ := by
          refine Eq.trans ?_ hid.symm
          refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
          dsimp only
          rw [hK u]
      _ = ∫ u, g u * ∏ i, (if i ∈ s then bF hp hb hsc idx θ r χc cellc L T i u else aF r L T i u) ∂μ :=
          integral_congr_ae (Filter.Eventually.of_forall fun u => (e2 u).symm)

end ChainT

section CoreT
variable {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {β : ℕ → ℝ} {a₀ a₂ : ℝ}
  (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂)) {nq : ℕ} (idx : Fin nq → ℕ) (θ : Fin nq → ℝ)

/-- **P1 (core).**  Given the circle identity of every component at `(L, o)`, the joint law of (circle exterior, component
interiors) of the periodic extension of `μ` is the exterior marginal composed with the product of the actual component
kernels. -/
theorem circle_joint_core (r : CollaredRegion)
    (χc : ∀ i : {d // d ∈ r.components}, (componentRegion i.1).CutoffData (sigmaStar p))
    (cellc : ∀ i : {d // d ∈ r.components}, (componentRegion i.1).AuxiliaryCellData (χc i))
    (L o : ℝ) (hpad : (r.paddedPatch : Set ℝ) ⊆ Set.Ioo o (o + L))
    (μ : Measure (SmoothPeriodic L)) [IsProbabilityMeasure μ]
    (hident : ∀ i : {d // d ∈ r.components},
      ∀ f : SmoothField (componentRegion i.1).interiorPatch → ℝ, Measurable f → (∃ C : ℝ, ∀ v, ‖f v‖ ≤ C) →
      ∀ g : SmoothPeriodic L → ℝ, Measurable[circSig (componentRegion i.1) L o] g → (∃ C : ℝ, ∀ u, ‖g u‖ ≤ C) →
        ∫ u, g u * f (SmoothField.restrict (le_top : (componentRegion i.1).interiorPatch ≤ ⊤) u.val) ∂μ =
          ∫ u, g u * (∫ v, f v ∂(PR08Support.tiltedCollarKernel hp hb hsc (componentRegion i.1) (χc i) (cellc i) idx θ
            (SmoothField.restrict (le_top : (componentRegion i.1).collarPatch ≤ ⊤) u.val))) ∂μ) :
    origJoint (circleExteriorPatch r L o) r (μ.map Subtype.val) =
      (extMarginal (circleExteriorPatch r L o) (μ.map Subtype.val)).compProd
        (SP05G4.PR07T.physPi hp hb hsc idx θ r (collar_le_circ r L o hpad) χc cellc) := by
  classical
  have hcol := collar_le_circ r L o hpad
  have hval : Measurable (Subtype.val : SmoothPeriodic L → SmoothLocal) := measurable_subtype_coe
  have hρ : Measurable (SmoothField.restrict (le_top : circleExteriorPatch r L o ≤ ⊤) :
      SmoothLocal → SmoothField (circleExteriorPatch r L o)) := (SmoothField.continuous_restrict _).measurable
  have hI : Measurable (SmoothField.restrict (le_top : r.interiorPatch ≤ ⊤) :
      SmoothLocal → SmoothField r.interiorPatch) := (SmoothField.continuous_restrict _).measurable
  have hΨ : Measurable (fun u : SmoothLocal => (SmoothField.restrict (le_top : circleExteriorPatch r L o ≤ ⊤) u,
      componentInteriorTuple r (SmoothField.restrict (le_top : r.interiorPatch ≤ ⊤) u))) :=
    hρ.prodMk ((measurable_componentInteriorTuple r).comp hI)
  haveI : IsProbabilityMeasure (μ.map Subtype.val) := (Measure.isProbabilityMeasure_map_iff hval.aemeasurable).2 inferInstance
  haveI : IsFiniteMeasure (origJoint (circleExteriorPatch r L o) r (μ.map Subtype.val)) := by
    unfold origJoint; infer_instance
  haveI : IsProbabilityMeasure (extMarginal (circleExteriorPatch r L o) (μ.map Subtype.val)) := by
    unfold extMarginal; exact (Measure.isProbabilityMeasure_map_iff hρ.aemeasurable).2 inferInstance
  refine ext_prod_pi_box _ _ fun S T hS hT => ?_
  have hEcell : ∀ x ∈ ((circleExteriorPatch r L o : TopologicalSpace.Opens ℝ) : Set ℝ),
      x ∈ Set.Ico o (o + L) ∧ x ∉ r.interior := fun x hx =>
    ⟨Set.Ioo_subset_Ico_self hx.1, fun hi => hx.2 (subset_closure hi)⟩
  let g : SmoothPeriodic L → ℝ := fun u =>
    S.indicator 1 (SmoothField.restrict (le_top : circleExteriorPatch r L o ≤ ⊤) u.val)
  have hg : Measurable[circSig r L o] g :=
    (measurable_one.indicator hS).comp (measurable_restrict_circSig r L o _ hEcell)
  have hg01 : ∀ u, 0 ≤ g u ∧ g u ≤ 1 := fun u => by
    by_cases h : SmoothField.restrict (le_top : circleExteriorPatch r L o ≤ ⊤) u.val ∈ S
    · simp [g, Set.indicator_of_mem h]
    · simp [g, Set.indicator_of_notMem h]
  have hch := chain hp hb hsc idx θ r χc cellc L o μ hpad hident T hT g hg hg01 Finset.univ
  simp only [Finset.mem_univ, ↓reduceIte] at hch
  -- left side
  have hLft : (origJoint (circleExteriorPatch r L o) r (μ.map Subtype.val) (S ×ˢ Set.pi Set.univ T)).toReal =
      ∫ u, g u * ∏ i, aF r L T i u ∂μ := by
    unfold origJoint
    rw [Measure.map_map hΨ hval, Measure.map_apply (hΨ.comp hval) (hS.prod (MeasurableSet.univ_pi hT))]
    have hset : ((fun u : SmoothLocal => (SmoothField.restrict (le_top : circleExteriorPatch r L o ≤ ⊤) u,
        componentInteriorTuple r (SmoothField.restrict (le_top : r.interiorPatch ≤ ⊤) u))) ∘ Subtype.val) ⁻¹'
        (S ×ˢ Set.pi Set.univ T) =
        {u : SmoothPeriodic L | SmoothField.restrict (le_top : circleExteriorPatch r L o ≤ ⊤) u.val ∈ S ∧
          ∀ i, SmoothField.restrict (le_top : (componentRegion i.1).interiorPatch ≤ ⊤) u.val ∈ T i} := by
      ext u
      simp only [Set.mem_preimage, Function.comp_apply, Set.mem_prod, Set.mem_pi, Set.mem_univ, true_implies,
        Set.mem_setOf_eq, componentInteriorTuple, restrict_restrict_top]
    have hmset : MeasurableSet {u : SmoothPeriodic L |
        SmoothField.restrict (le_top : circleExteriorPatch r L o ≤ ⊤) u.val ∈ S ∧
          ∀ i, SmoothField.restrict (le_top : (componentRegion i.1).interiorPatch ≤ ⊤) u.val ∈ T i} := by
      rw [← hset]
      exact (hΨ.comp hval) (hS.prod (MeasurableSet.univ_pi hT))
    rw [hset, ← measureReal_def, ← integral_indicator_one hmset]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp only
    by_cases h1 : SmoothField.restrict (le_top : circleExteriorPatch r L o ≤ ⊤) u.val ∈ S
    · by_cases h2 : ∀ i, SmoothField.restrict (le_top : (componentRegion i.1).interiorPatch ≤ ⊤) u.val ∈ T i
      · have hm : u ∈ {u : SmoothPeriodic L |
            SmoothField.restrict (le_top : circleExteriorPatch r L o ≤ ⊤) u.val ∈ S ∧
              ∀ i, SmoothField.restrict (le_top : (componentRegion i.1).interiorPatch ≤ ⊤) u.val ∈ T i} := ⟨h1, h2⟩
        rw [Set.indicator_of_mem hm, Finset.prod_eq_one (fun i _ => by
          simp only [aF]
          rw [Set.indicator_of_mem (h2 i)]; rfl)]
        simp [g, Set.indicator_of_mem h1]
      · push_neg at h2
        obtain ⟨i, hi⟩ := h2
        have hm : u ∉ {u : SmoothPeriodic L |
            SmoothField.restrict (le_top : circleExteriorPatch r L o ≤ ⊤) u.val ∈ S ∧
              ∀ i, SmoothField.restrict (le_top : (componentRegion i.1).interiorPatch ≤ ⊤) u.val ∈ T i} :=
          fun h => hi (h.2 i)
        rw [Set.indicator_of_notMem hm, Finset.prod_eq_zero (Finset.mem_univ i) (by
          simp only [aF]
          rw [Set.indicator_of_notMem hi])]
        simp
    · have hm : u ∉ {u : SmoothPeriodic L |
          SmoothField.restrict (le_top : circleExteriorPatch r L o ≤ ⊤) u.val ∈ S ∧
            ∀ i, SmoothField.restrict (le_top : (componentRegion i.1).interiorPatch ≤ ⊤) u.val ∈ T i} :=
        fun h => h1 h.1
      rw [Set.indicator_of_notMem hm]
      simp [g, Set.indicator_of_notMem h1]
  -- right side
  have hRgt : ((extMarginal (circleExteriorPatch r L o) (μ.map Subtype.val)).compProd
      (SP05G4.PR07T.physPi hp hb hsc idx θ r hcol χc cellc) (S ×ˢ Set.pi Set.univ T)).toReal =
      ∫ u, g u * ∏ i, bF hp hb hsc idx θ r χc cellc L T i u ∂μ := by
    have hk : Measurable (fun e => SP05G4.PR07T.physPi hp hb hsc idx θ r hcol χc cellc e (Set.pi Set.univ T)) :=
      Kernel.measurable_coe _ (MeasurableSet.univ_pi hT)
    rw [Measure.compProd_apply_prod hS (MeasurableSet.univ_pi hT), ← lintegral_indicator hS]
    unfold extMarginal
    rw [Measure.map_map hρ hval, lintegral_map (hk.indicator hS) (hρ.comp hval)]
    have hfin : ∀ᵐ u ∂μ, S.indicator (fun e => SP05G4.PR07T.physPi hp hb hsc idx θ r hcol χc cellc e (Set.pi Set.univ T))
        ((SmoothField.restrict (le_top : circleExteriorPatch r L o ≤ ⊤) ∘ Subtype.val) u) < ⊤ := by
      refine Filter.Eventually.of_forall fun u => ?_
      by_cases h : (SmoothField.restrict (le_top : circleExteriorPatch r L o ≤ ⊤) ∘ Subtype.val) u ∈ S
      · rw [Set.indicator_of_mem h]; exact measure_lt_top _ _
      · rw [Set.indicator_of_notMem h]; exact ENNReal.zero_lt_top
    have hFm : Measurable (fun u : SmoothPeriodic L => S.indicator
        (fun e => SP05G4.PR07T.physPi hp hb hsc idx θ r hcol χc cellc e (Set.pi Set.univ T))
        (SmoothField.restrict (le_top : circleExteriorPatch r L o ≤ ⊤) u.val)) :=
      (hk.indicator hS).comp (hρ.comp hval)
    have hfin' : ∀ᵐ u ∂μ, S.indicator (fun e => SP05G4.PR07T.physPi hp hb hsc idx θ r hcol χc cellc e (Set.pi Set.univ T))
        (SmoothField.restrict (le_top : circleExteriorPatch r L o ≤ ⊤) u.val) < ⊤ := hfin
    refine Eq.trans (integral_toReal hFm.aemeasurable hfin').symm ?_
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    show (S.indicator (fun e => SP05G4.PR07T.physPi hp hb hsc idx θ r hcol χc cellc e (Set.pi Set.univ T))
      (SmoothField.restrict (le_top : circleExteriorPatch r L o ≤ ⊤) u.val)).toReal = _
    by_cases h1 : SmoothField.restrict (le_top : circleExteriorPatch r L o ≤ ⊤) u.val ∈ S
    · rw [Set.indicator_of_mem h1]
      have hpi : SP05G4.PR07T.physPi hp hb hsc idx θ r hcol χc cellc
          (SmoothField.restrict (le_top : circleExteriorPatch r L o ≤ ⊤) u.val) =
          Measure.pi (fun i => SP05G4.PR07T.physComp hp hb hsc idx θ r hcol χc cellc i
            (SmoothField.restrict (le_top : circleExteriorPatch r L o ≤ ⊤) u.val)) := rfl
      rw [hpi, Measure.pi_pi, ENNReal.toReal_prod]
      simp only [g, Set.indicator_of_mem h1, Pi.one_apply, one_mul]
      refine Finset.prod_congr rfl fun i _ => ?_
      show ((PR08Support.tiltedCollarKernel hp hb hsc (componentRegion i.1) (χc i) (cellc i) idx θ
        (collI r hcol i (SmoothField.restrict (le_top : circleExteriorPatch r L o ≤ ⊤) u.val))) (T i)).toReal = _
      unfold collI
      rw [restrict_restrict_top]
      rfl
    · rw [Set.indicator_of_notMem h1]
      simp [g, Set.indicator_of_notMem h1]
  have hfin1 : origJoint (circleExteriorPatch r L o) r (μ.map Subtype.val) (S ×ˢ Set.pi Set.univ T) ≠ ⊤ :=
    measure_ne_top _ _
  have hfin2 : ((extMarginal (circleExteriorPatch r L o) (μ.map Subtype.val)).compProd
      (SP05G4.PR07T.physPi hp hb hsc idx θ r hcol χc cellc)) (S ×ˢ Set.pi Set.univ T) ≠ ⊤ := measure_ne_top _ _
  exact (ENNReal.toReal_eq_toReal_iff' hfin1 hfin2).mp (hLft.trans (hch.symm.trans hRgt.symm))

end CoreT

end NlsGge.Specification.SP05CanonP1.PR07C

namespace NlsGge.Specification.SP05CanonP7.PR07C
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Specification
open NlsGge.Specification.SonnetBR3 NlsGge.Specification.SP05R1 NlsGge.Specification.SP05Cond
open NlsGge.Specification.SP05Cond.G10 NlsGge.Specification.SP05CanonP1 NlsGge.Specification.SP05G4

section PhysT
variable {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {β : ℕ → ℝ} {a₀ a₂ : ℝ}
  (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂)) {nq : ℕ} (idx : Fin nq → ℕ) (θ : Fin nq → ℝ)

/-- The circle identity at one offset gives it at every offset whose window contains the interior. -/
theorem circleIdentity_offset (R : CollaredRegion) (χ : R.CutoffData (sigmaStar p)) (cell : R.AuxiliaryCellData χ)
    {L : ℝ} (hL : 0 < L) (o₁ o₂ : ℝ) (μ : Measure (SmoothPeriodic L))
    (h : SP05CanonP4.PR07C.TCircleIdentityAt hp hb hsc idx θ R χ cell L o₁ μ)
    (hint : R.interior ⊆ Set.Ico o₂ (o₂ + L)) :
    SP05CanonP4.PR07C.TCircleIdentityAt hp hb hsc idx θ R χ cell L o₂ μ :=
  fun f hf hfb g hg hgb => h f hf hfb g (hg.mono (SP05CanonP7.circSig_le_of_offset R hL o₁ o₂ hint) le_rfl) hgb

end PhysT

end NlsGge.Specification.SP05CanonP7.PR07C

namespace NlsGge.Specification.SP05CanonP6.PR07C
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Specification
open NlsGge.Specification.SonnetBR3 NlsGge.Specification.SP05R1 NlsGge.Specification.SP05Cond
open NlsGge.Specification.SP05Cond.G10 NlsGge.Specification.SP05CanonP4b NlsGge.Specification.SP05CanonP4c
open NlsGge.Specification.SP05CanonP1 NlsGge.Specification.SP05CanonP5

theorem canon_hcirc' {p b : ℝ} (hp : 2 < p)
    (hb : 0 < b) (β : ℕ → ℝ) {a₀ a₂ : ℝ}
    (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂)) {nq : ℕ} (idx : Fin nq → ℕ)
    {n : ℕ} {len : Fin n → ℚ} {δ : ℚ} (hlen : ∀ j, 0 < len j) (hδ : 0 < δ)
    (χ₀ : ∀ j, (componentRegion (shapeInterval 0 (len j) δ)).CutoffData (sigmaStar p))
    (cell₀ : ∀ j, (componentRegion (shapeInterval 0 (len j) δ)).AuxiliaryCellData (χ₀ j)) :
    ∃ L₀ : ℝ, ∀ θ : Fin nq → ℝ, ∀ (L : ℝ) (hL : 0 < L), L₀ ≤ L → (∀ j, (len j : ℝ) + 2 * δ < L) →
      ∀ i : Idx p len δ χ₀ cell₀ {ν | ∃ μ : Measure (SmoothPeriodic L), PR07Support.TiltLaw hp hb β hsc idx θ L hL μ ∧
          ν = μ.map (fun u : SmoothPeriodic L => u.val)},
        ∀ μ : Measure (SmoothPeriodic L), PR07Support.TiltLaw hp hb β hsc idx θ L hL μ → i.P = μ.map (fun u : SmoothPeriodic L => u.val) →
          ∃ o : ℝ, (i.reg.paddedPatch : Set ℝ) ⊆ Set.Ioo o (o + L) ∧
            SP05CanonP4.PR07C.TCircleIdentityAt hp hb hsc idx θ i.reg i.χ i.cell L o μ := by
  have hT := fun j => PR07Support.tilted_clause2_any hp hb β hsc
    (componentRegion (shapeInterval 0 (len j) δ)) (χ₀ j) (cell₀ j) idx
  choose T hT using hT
  refine ⟨∑ j, |T j|, fun θ L hL hL₀ hLlen i μ hcan _ => ?_⟩
  have hμ := hcan.1
  set j := i.j with hj
  have hTj : T j ≤ L := le_trans (le_abs_self _)
    (le_trans (Finset.single_le_sum (f := fun j => |T j|) (fun k _ => abs_nonneg _) (Finset.mem_univ j)) hL₀)
  set o₀ : ℝ := -(δ : ℝ) - (L - ((len j : ℝ) + 2 * δ)) / 2 with ho₀
  have hLj := hLlen j
  have hcell0 : ((componentRegion (shapeInterval 0 (len j) δ)).paddedPatch : Set ℝ) ⊆ Set.Ioo o₀ (o₀ + L) := by
    rw [shape_padded 0 (len j) δ (hlen j) hδ]
    intro x hx
    simp only [Set.mem_Ioo, Rat.cast_zero] at hx ⊢
    constructor <;> linarith [hx.1, hx.2]
  have hid : SP05CanonP4.PR07C.TCircleIdentityAt hp hb hsc idx θ (componentRegion (shapeInterval 0 (len j) δ)) (χ₀ j) (cell₀ j)
      L o₀ μ :=
    fun f hf hfb g hg hgb => hT j θ L hL hTj o₀ hcell0 μ hcan f hf hfb g hg hgb
  have hs : ShiftLE (componentRegion (shapeInterval 0 (len j) δ)) i.reg (i.ξ : ℝ) :=
    shape_shiftLE (len j) δ 0 i.ξ (hlen j) hδ _ (by simp)
  have hs' : ShiftLE i.reg (componentRegion (shapeInterval 0 (len j) δ)) (-(i.ξ : ℝ)) :=
    shape_shiftLE (len j) δ i.ξ 0 (hlen j) hδ _ (by simp)
  have hχ : ∀ x, i.χ.toFun x = (χ₀ j).toFun (x - i.ξ) := fun x => congrFun i.hχ x
  have hinv : μ.map (SP05M3C.shiftP L (-(i.ξ : ℝ))) = μ :=
    PR07Support.tiltLaw_shift_invariant hp hb β hsc idx θ L hL μ hcan _
  have hac := SP05CanonP3.PR07C.canonical_component_collar_ac hp hb β hsc idx θ L hL μ hμ hcan
    (shapeInterval i.ξ (len j) δ) (by
      rw [shapeInterval_eq _ _ _ (hlen j) hδ]
      push_cast
      linarith)
  have hK0 := SP05CanonP4b.PR07C.tiltedCollarKernel_translate_ae hp hb hsc idx θ hs hs' (χ₀ j) i.χ hχ (cell₀ j) i.cell i.hper i.horig
  have hK : ∀ᵐ u ∂μ, PR08Support.tiltedCollarKernel hp hb hsc i.reg i.χ i.cell idx θ
        (SmoothField.restrict (le_top : i.reg.collarPatch ≤ ⊤) u.val) =
      (PR08Support.tiltedCollarKernel hp hb hsc (componentRegion (shapeInterval 0 (len j) δ)) (χ₀ j) (cell₀ j) idx θ
        (translateSmoothField (V := (componentRegion (shapeInterval 0 (len j) δ)).collarPatch)
          (U := i.reg.collarPatch) (i.ξ : ℝ) hs.hC
          (SmoothField.restrict (le_top : i.reg.collarPatch ≤ ⊤) u.val))).map
        (translateSmoothField (V := i.reg.interiorPatch) (U := (componentRegion (shapeInterval 0 (len j) δ)).interiorPatch)
          (-(i.ξ : ℝ)) hs'.hA) :=
    ae_of_ae_map ((SmoothField.continuous_restrict _).measurable.comp measurable_subtype_coe).aemeasurable
      (hac.ae_le hK0)
  refine ⟨o₀ + i.ξ, fun x hx => ?_, SP05CanonP4c.PR07C.tcircle_translate hp hb hsc idx θ hs hs' (χ₀ j) i.χ (cell₀ j) i.cell L o₀ μ hinv hK hid⟩
  have hy : x - i.ξ ∈ ((componentRegion (shapeInterval 0 (len j) δ)).paddedPatch : Set ℝ) :=
    hs'.hP (show x - (i.ξ : ℝ) - -(i.ξ : ℝ) ∈ (i.reg.paddedPatch : Set ℝ) by simpa using hx)
  have := hcell0 hy
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

end NlsGge.Specification.SP05CanonP6.PR07C

namespace NlsGge.Specification.SP05CanonP10.PR07C
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Specification
open NlsGge.Specification.SP05R1 NlsGge.Specification.SonnetBR3 NlsGge.Specification.SP05G4
open NlsGge.Specification.SP05Cond NlsGge.Specification.SP09R1 NlsGge.Specification.SP05M1c

theorem canon_compPadAC {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    (β : ℕ → ℝ) {a₀ a₂ : ℝ}
    (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂)) {nq : ℕ} (idx : Fin nq → ℕ) (θ : Fin nq → ℝ)
    (L : ℝ) (hL : 0 < L)
    (μ : Measure (SmoothPeriodic L)) (hμ : IsProbabilityMeasure μ)
    (hcan : PR07Support.TiltLaw hp hb β hsc idx θ L hL μ) (r : CollaredRegion)
    (hlenr : ∀ j : {d // d ∈ r.components},
      ((j.1.right + j.1.rightWidth : ℚ) : ℝ) - ((j.1.left - j.1.leftWidth : ℚ) : ℝ) < L) :
    NlsGge.Specification.SP05CanonP9.CompPadAC hp hb hsc r (μ.map Subtype.val) := by
  intro j
  have hl := hlenr j
  set d := j.1 with hd
  set x := ((d.left - d.leftWidth : ℚ) : ℝ) with hx
  set y := ((d.right + d.rightWidth : ℚ) : ℝ) with hy
  have hpadEq : (((componentRegion d).paddedPatch : TopologicalSpace.Opens ℝ) : Set ℝ) = Set.Ioo x y := by
    ext z
    simp [componentRegion, CollaredRegion.paddedPatch, CollaredRegion.padded, RationalCollaredInterval.padded, hx, hy]
  have hU : closure (((componentRegion d).paddedPatch : TopologicalSpace.Opens ℝ) : Set ℝ) ⊆
      Set.Ioo ((x + y) / 2 - L / 2) ((x + y) / 2 - L / 2 + L) := by
    rw [hpadEq]
    intro z hz
    have h := closure_minimal Set.Ioo_subset_Icc_self isClosed_Icc hz
    constructor <;> linarith [h.1, h.2]
  have hU' : PatchInCell (componentRegion d).paddedPatch (canonicalPatchPeriod (componentRegion d).paddedPatch) :=
    patchInCell_canonicalPatchPeriod _ (NlsGge.Specification.SP05M2.isBounded_padded _)
  have h := NlsGge.Specification.SP05CanonP3.PR07C.canonical_patch_ac hp hb β hsc idx θ L hL μ hμ hcan _ _ hU _ (canonicalPatchPeriod_pos _) hU'
  have he : patchRestriction (μ.map Subtype.val) (componentRegion d).paddedPatch =
      μ.map (fun u : SmoothPeriodic L => SmoothField.restrict (le_top : (componentRegion d).paddedPatch ≤ ⊤) u.val) := by
    unfold patchRestriction
    rw [Measure.map_map (SmoothField.continuous_restrict _).measurable measurable_subtype_coe]
    rfl
  rw [he]
  exact h

section MainT
variable {p b : ℝ} (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) {a₀ a₂ : ℝ}
  (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂)) {nq : ℕ} (idx : Fin nq → ℕ)
  {additional : ℕ → ExteriorChoice} (F : ExteriorFamily additional) (A : AdmissibleExteriorFamily (sigmaStar p) F)
  {n : ℕ} {len : Fin n → ℚ} {δ : ℚ} (hlen : ∀ j, 0 < len j) (hδ : 0 < δ)
  (χ₀ : ∀ j, (componentRegion (shapeInterval 0 (len j) δ)).CutoffData (sigmaStar p))
  (cell₀ : ∀ j, (componentRegion (shapeInterval 0 (len j) δ)).AuxiliaryCellData (χ₀ j))

include hlen hδ in
/-- **Canonical region facts (replacing `hZ_N`, `origJoint_eq_normalizedJoint_N`).** -/
theorem canon_region (s' : ℝ) (hs₁ : 1 / 2 < s') (hs₂ : s' < 1 - 1 / p) :
    ∃ L₀ : ℝ, ∀ θ : Fin nq → ℝ, ∀ (L : ℝ) (hL : 0 < L), L₀ ≤ L → ∀ (o : ℝ) (r : CollaredRegion)
      (hpad : (r.paddedPatch : Set ℝ) ⊆ Set.Ioo o (o + L))
      (χc : ∀ d : {d // d ∈ r.components}, (componentRegion d.1).CutoffData (sigmaStar p))
      (cellc : ∀ d : {d // d ∈ r.components}, (componentRegion d.1).AuxiliaryCellData (χc d)),
      (∀ d : {d // d ∈ r.components}, ∃ (j : Fin n) (ξ : ℚ), d.1 = shapeInterval ξ (len j) δ ∧
        (χc d).toFun = (fun x => (χ₀ j).toFun (x - (ξ : ℝ))) ∧
        (cellc d).period = (cell₀ j).period ∧ (cellc d).origin = (cell₀ j).origin + (ξ : ℝ)) →
      ∀ μ : Measure (SmoothPeriodic L), PR07Support.TiltLaw hp hb β hsc idx θ L hL μ →
        NlsGge.Specification.SP05CanonP9.CompPadAC hp hb hsc r (μ.map Subtype.val) ∧
        (∀ᵐ e ∂(extMarginal (circleExteriorPatch r L o) (μ.map Subtype.val)), ∀ i : {d // d ∈ r.components},
          collI r (SP05CanonP1.collar_le_circ r L o hpad) i e ∈
            PR08Support.tiltedGoodCollarSet hp hb hsc (componentRegion i.1) (χc i) (cellc i) idx θ) ∧
        origJoint (circleExteriorPatch r L o) r (μ.map Subtype.val) =
          normalizedJoint (extMarginal (circleExteriorPatch r L o) (μ.map Subtype.val))
            (gaussPi hp hb hsc r (SP05CanonP1.collar_le_circ r L o hpad))
            (YN r (SP05CanonP1.collar_le_circ r L o hpad) χc cellc
              (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s'))
            (PR07Support.FNθ hp hsc s' r χc cellc idx θ) ∧
        (∀ᵐ e ∂(extMarginal (circleExteriorPatch r L o) (μ.map Subtype.val)),
          0 < normalizer (gaussPi hp hb hsc r (SP05CanonP1.collar_le_circ r L o hpad))
            (YN r (SP05CanonP1.collar_le_circ r L o hpad) χc cellc
              (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s'))
            (PR07Support.FNθ hp hsc s' r χc cellc idx θ) e ∧
          normalizer (gaussPi hp hb hsc r (SP05CanonP1.collar_le_circ r L o hpad))
            (YN r (SP05CanonP1.collar_le_circ r L o hpad) χc cellc
              (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s'))
            (PR07Support.FNθ hp hsc s' r χc cellc idx θ) e < ⊤) := by
  obtain ⟨Lc, hcirc⟩ := SP05CanonP6.PR07C.canon_hcirc' hp hb β hsc idx hlen hδ χ₀ cell₀
  refine ⟨max Lc (∑ j, |(len j : ℝ) + 2 * δ| + 1), fun θ L hL hL₀ o r hpad χc cellc hdat μ hcan => ?_⟩
  have hμ := hcan.1
  haveI := hμ
  have hLc : Lc ≤ L := (le_max_left _ _).trans hL₀
  have hLlen : ∀ j, (len j : ℝ) + 2 * δ < L := by
    intro j
    have := Finset.single_le_sum (f := fun j => |(len j : ℝ) + 2 * δ|) (fun k _ => abs_nonneg _) (Finset.mem_univ j)
    have h2 := (le_max_right Lc (∑ j, |(len j : ℝ) + 2 * δ| + 1)).trans hL₀
    linarith [le_abs_self ((len j : ℝ) + 2 * δ)]
  -- component identities at the common offset (as in `canon_union_joint`)
  have hcomp : ∀ (c : RationalCollaredInterval) (χ : (componentRegion c).CutoffData (sigmaStar p))
      (cell : (componentRegion c).AuxiliaryCellData χ) (j : Fin n) (ξ : ℚ), c = shapeInterval ξ (len j) δ →
      χ.toFun = (fun x => (χ₀ j).toFun (x - (ξ : ℝ))) → cell.period = (cell₀ j).period →
      cell.origin = (cell₀ j).origin + (ξ : ℝ) →
      ((componentRegion c).paddedPatch : Set ℝ) ⊆ Set.Ioo o (o + L) →
      SP05CanonP4.PR07C.TCircleIdentityAt hp hb hsc idx θ (componentRegion c) χ cell L o μ := by
    intro c χ cell j ξ hc hχ hper horig hcp
    subst hc
    let i : SP05Cond.G10.Idx p len δ χ₀ cell₀ {ν | ∃ μ : Measure (SmoothPeriodic L), PR07Support.TiltLaw hp hb β hsc idx θ L hL μ ∧
          ν = μ.map (fun u : SmoothPeriodic L => u.val)} :=
      ⟨j, ξ, χ, cell, hχ, hper, horig, μ.map (fun u : SmoothPeriodic L => u.val), ⟨μ, hcan, rfl⟩⟩
    obtain ⟨o', -, hid⟩ := hcirc θ L hL hLc hLlen i μ hcan rfl
    refine SP05CanonP7.PR07C.circleIdentity_offset hp hb hsc idx θ _ χ cell hL o' o μ hid ?_
    intro x hx
    have := hcp ((componentRegion (shapeInterval ξ (len j) δ)).interior_subset_padded hx)
    exact ⟨this.1.le, this.2⟩
  have hid : ∀ d : {d // d ∈ r.components}, SP05CanonP4.PR07C.TCircleIdentityAt hp hb hsc idx θ (componentRegion d.1) (χc d)
      (cellc d) L o μ := fun d => by
    obtain ⟨j, ξ, hd, hχ, hper, horig⟩ := hdat d
    exact hcomp d.1 (χc d) (cellc d) j ξ hd hχ hper horig ((SP05CanonP1.comp_padded_sub r d).trans hpad)
  have hlenr : ∀ d : {d // d ∈ r.components},
      ((d.1.right + d.1.rightWidth : ℚ) : ℝ) - ((d.1.left - d.1.leftWidth : ℚ) : ℝ) < L := by
    intro d
    obtain ⟨j, ξ, hd, -⟩ := hdat d
    rw [hd, SP05CanonP4c.shapeInterval_eq _ _ _ (hlen j) hδ]
    push_cast
    linarith [hLlen j]
  have hAC := canon_compPadAC hp hb β hsc idx θ L hL μ hμ hcan r hlenr
  set hcol := SP05CanonP1.collar_le_circ r L o hpad with hhcol
  set E := circleExteriorPatch r L o with hE
  have hval : Measurable (Subtype.val : SmoothPeriodic L → SmoothLocal) := measurable_subtype_coe
  haveI hν : IsProbabilityMeasure (μ.map Subtype.val) :=
    (Measure.isProbabilityMeasure_map_iff hval.aemeasurable).2 inferInstance
  have hρ : Measurable (SmoothField.restrict (le_top : E ≤ ⊤) : SmoothLocal → SmoothField E) :=
    smooth_structure_maps_measurable.1 _
  haveI : IsProbabilityMeasure (extMarginal E (μ.map Subtype.val)) :=
    (Measure.isProbabilityMeasure_map_iff hρ.aemeasurable).2 inferInstance
  -- goodness of the component collars
  have hgood : ∀ᵐ e ∂(extMarginal E (μ.map Subtype.val)), ∀ i : {d // d ∈ r.components},
      collI r hcol i e ∈ PR08Support.tiltedGoodCollarSet hp hb hsc (componentRegion i.1) (χc i) (cellc i) idx θ := by
    rw [ae_all_iff]
    intro i
    have hlr : (i.1.left : ℝ) < i.1.right := by exact_mod_cast i.1.left_lt_right
    have hx₀ : ((i.1.left : ℝ) + i.1.right) / 2 ∈ (componentRegion i.1).interior := by
      refine Set.mem_iUnion₂.mpr ⟨i.1, Finset.mem_singleton_self _, ?_⟩
      constructor <;> linarith
    have hgμ := SP05CanonP3c.PR07C.canonical_good_collar hp hb β hsc idx θ L hL μ hμ hcan (componentRegion i.1)
      (χc i) (cellc i) hx₀ o ((SP05CanonP1.comp_padded_sub r i).trans hpad) (hid i)
    have hgm : MeasurableSet (PR08Support.tiltedGoodCollarSet hp hb hsc (componentRegion i.1) (χc i) (cellc i) idx θ) :=
      measurableSet_goodCollarSet' _ (fun c v => PR08Support.tiltedLocalPotential (componentRegion i.1) (χc i) (cellc i)
        (physicalWeight hp hsc) β a₀ a₂ idx θ (c, v)) (PR08Support.measurable_tiltedLocalPotential (componentRegion i.1) (χc i) (cellc i)
        (physicalWeight hp hsc) β a₀ a₂ idx θ) _
        ((componentRegion i.1).measurableSet_admissibleCollarPairs (χc i) (cellc i) (physicalWeight hp hsc))
        _ (fun _ => MeasurableSet.univ)
    have hset : MeasurableSet {e : SmoothField E | collI r hcol i e ∈
        PR08Support.tiltedGoodCollarSet hp hb hsc (componentRegion i.1) (χc i) (cellc i) idx θ} :=
      (measurable_collI r hcol i) hgm
    unfold extMarginal
    rw [ae_map_iff hρ.aemeasurable hset]
    refine (ae_map_iff (p := fun y : SmoothLocal => collI r hcol i (SmoothField.restrict (le_top : E ≤ ⊤) y) ∈
      PR08Support.tiltedGoodCollarSet hp hb hsc (componentRegion i.1) (χc i) (cellc i) idx θ) hval.aemeasurable (hρ hset)).2 ?_
    filter_upwards [hgμ] with u hu
    show collI r hcol i (SmoothField.restrict (le_top : E ≤ ⊤) u.val) ∈ _
    unfold collI
    rw [NlsGge.Specification.SP05G4.restrict_restrict]
    exact hu
  have hFN := PR07Support.FNθ_eq_tiltedSum_ae hp hb hsc s' r hcol (μ.map Subtype.val) hAC
    χc cellc hs₁ hs₂ idx θ
  refine ⟨hAC, hgood, ?_, ?_⟩
  · rw [SP05CanonP1.PR07C.circle_joint_core hp hb hsc idx θ r χc cellc L o hpad μ (fun d => hid d),
      ← SP05G4.PR07T.normalizedJoint_eq_compProd_physPi hp hb hsc idx θ r hcol χc cellc _ hgood]
    exact normalizedJoint_congr_ae _ _ _ _ _ _ (by filter_upwards [hFN] with z hz using hz.symm)
  · have h5 : ∀ᵐ e ∂(extMarginal E (μ.map Subtype.val)),
        0 < normalizer (gaussPi hp hb hsc r hcol) (Ysplit r hcol) (SP05G4.PR07T.Fsum hp hsc idx θ r χc cellc) e ∧
        normalizer (gaussPi hp hb hsc r hcol) (Ysplit r hcol) (SP05G4.PR07T.Fsum hp hsc idx θ r χc cellc) e < ⊤ := by
      filter_upwards [hgood] with e he
      rw [SP05G4.PR07T.normalizer_eq_prod hp hb hsc idx θ r hcol χc cellc e]
      refine ⟨pos_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ =>
        (normalizer_pos_finite_of_good _ _ _ _ (he i)).1.ne'), ?_⟩
      exact ENNReal.prod_lt_top fun i _ => (normalizer_pos_finite_of_good _ _ _ _ (he i)).2
    have hc := normalizer_congr_ae (extMarginal E (μ.map Subtype.val)) (gaussPi hp hb hsc r hcol)
      (Ysplit r hcol) (SP05G4.PR07T.Fsum hp hsc idx θ r χc cellc) _ _ (by filter_upwards [hFN] with z hz using hz.symm)
    filter_upwards [h5, hc] with e he1 he2
    rw [← he2]
    exact he1

end MainT

end NlsGge.Specification.SP05CanonP10.PR07C

end
end PR07C5c


-- ===== INLINE p4-pr07/d29s5d/PR07SupportEnergyBridge.lean 948d07a2e9203647549f47515a885269b4a60d7690c641a3d1f220d78c29429e =====

/-!

* **Energy bridge (proved, not assumed).** For the reference symbol `ω = factorialWeight p b` (admissible with
  `B = κ = 1`, `R = 0`) the specification cell energy with `J = 0` is literally the completed positive cell energy:
  `absoluteEnergy ω a 0 u x = PositiveEnergy.energy p a b u x`, hence
  `specificationCellEnergy ω a 0 q u = ∫⁻ x in [q, q+1], PositiveEnergy.energy p a b u x`.
  This lets FA `SP05Cond.sp05_ii_first_line` (generic in its family; its admissible symbol enters only through the
  energy antecedent, its conclusion only through the reference weight `convexSobolevWeight hsc (a/p)`) be fed by the
  uniform PositiveEnergy cell bound of PR-07 conjunct (3) (stage-2 `PR07U.cell_bound_of_charge`/`pr07_cell_energy`).
* **`tiltLaw_unique`.** A tilted circle law at `(θ, L)` is unique (the constant is forced by total mass one and the
  finite positive Gaussian integral). Used at PR-07 assembly to identify any `TiltLaw` law with `finiteTiltLaw'`. -/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Specification.PR07Support

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Specification
open NlsGge.Specification.SonnetBR3 NlsGge.Specification.SP05R1

/-- the reference symbol `ω_j = b^{2j}/(j!)^p` is admissible (`B = κ = 1`, `R = 0`) -/
theorem factorialWeight_admissible (p : ℝ) {b : ℝ} (hb : 0 < b) : IsAdmissible p b (factorialWeight p b) :=
  ⟨1, 1, 0, one_pos, one_pos, le_rfl,
    fun j => by rw [one_mul, abs_of_nonneg (factorialWeight_pos hb j).le],
    fun r _ => by rw [one_mul]; exact le_rfl⟩

/-- **energy bridge, pointwise**: the `J = 0` absolute energy of `ω` is the completed positive energy -/
theorem absoluteEnergy_factorialWeight (p a b : ℝ) (u : SmoothLocal) (x : ℝ) :
    PositiveEnergy.absoluteEnergy (factorialWeight p b) a 0 u x = PositiveEnergy.energy p a b u x := by
  unfold PositiveEnergy.absoluteEnergy PositiveEnergy.energy PositiveEnergy.weight
  refine tsum_congr fun j => ?_
  simp only [Nat.add_zero]
  rw [abs_of_nonneg (factorialWeight_nonneg p b j), factorialWeight, div_div]

/-- **energy bridge, cell form** -/
theorem specificationCellEnergy_factorialWeight (p a b : ℝ) (q : ℤ) (u : SmoothLocal) :
    specificationCellEnergy (factorialWeight p b) a 0 q u =
      ∫⁻ x in Set.Icc (q : ℝ) ((q : ℝ) + 1), PositiveEnergy.energy p a b u x := by
  unfold specificationCellEnergy
  exact lintegral_congr fun x => absoluteEnergy_factorialWeight p a b u x

/-- a tilted circle law at `(θ, L)` is unique -/
theorem tiltLaw_unique {p b : ℝ} (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) {a₀ a₂ : ℝ}
    (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂)) {nq : ℕ} (idx : Fin nq → ℕ) (θ : Fin nq → ℝ)
    (L : ℝ) (hL : 0 < L) (μ μ' : Measure (SmoothPeriodic L))
    (h : TiltLaw hp hb β hsc idx θ L hL μ) (h' : TiltLaw hp hb β hsc idx θ L hL μ') : μ = μ' := by
  obtain ⟨hprob, hfin, ⟨c, hμ⟩, -⟩ := h
  obtain ⟨hprob', -, ⟨c', hμ'⟩, -⟩ := h'
  set ν := (physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc L hL).withDensity
    (PR08Support.tiltedDensity β a₀ a₂ idx θ L) with hν
  have hνu : ν Set.univ = ∫⁻ u, PR08Support.tiltedDensity β a₀ a₂ idx θ L u
      ∂(physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc L hL) := by
    rw [hν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have h1 : c * ν Set.univ = 1 := by
    have := hprob.measure_univ
    rw [hμ, Measure.smul_apply, smul_eq_mul] at this
    exact this
  have h2 : c' * ν Set.univ = 1 := by
    have := hprob'.measure_univ
    rw [hμ', Measure.smul_apply, smul_eq_mul] at this
    exact this
  have hne0 : ν Set.univ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h1
    exact zero_ne_one h1
  have hnetop : ν Set.univ ≠ ⊤ := by rw [hνu]; exact hfin.ne
  have hcc : c = c' := by
    have h3 := congrArg (· * (ν Set.univ)⁻¹) (h1.trans h2.symm)
    simpa only [mul_assoc, ENNReal.mul_inv_cancel hne0 hnetop, mul_one] using h3
  rw [hμ, hμ', hcc]

end NlsGge.Specification.PR07Support


-- ===== INLINE p4-pr07/d29s5d/PR07SupportCanonI.lean.txt e5189e8b1cf1cfb72aa6fb966f2b1ac13a66d4a863b9a26b6f71b51ecc38b0a9 =====
/-! D-29 stage 5d: MECHANICAL θ-indexed tilted copy of FA SP05CanonP11.canon_i (gen_p11.py; diffs/canon_i.diff,
counts_p11.txt). Hypothesis `hcell` = uniform PositiveEnergy cell bound; discharged at PR-07 assembly from stage-2
`PR07U.cell_bound_of_charge` (pr07_cell_energy) with `tiltLaw_unique`. -/
section PR07C5d
set_option autoImplicit false
noncomputable section

namespace NlsGge.Specification.SP05CanonP11.PR07C
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Specification
open NlsGge.Specification.SP05R1 NlsGge.Specification.SonnetBR3 NlsGge.Specification.SP05G4
open NlsGge.Specification.SP05Cond NlsGge.Specification.SP09R1 NlsGge.Specification.SP05M1c

noncomputable local instance realInnerCircleP11T (w : PositiveWeight) (T : ℝ) :
    InnerProductSpace ℝ (WeightedCircle w T) :=
  InnerProductSpace.rclikeToReal ℂ (WeightedCircle w T)

section Main
variable (hSP09 : NlsGge.Specification.SP05Cond.SP09Statement.{0, 0, 0, 0})
  {p b : ℝ} (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) {a₀ a₂ : ℝ}
  (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
  {nq : ℕ} (idx : Fin nq → ℕ) (Θ : ℝ) (Kθ : Set (Fin nq → ℝ)) (hKθ : ∀ θ ∈ Kθ, ∀ ℓ, |θ ℓ| ≤ Θ)
  {additional : ℕ → ExteriorChoice} (F : ExteriorFamily additional) (A : AdmissibleExteriorFamily (sigmaStar p) F)
  {n : ℕ} {len : Fin n → ℚ} {δ : ℚ} (hlen : ∀ j, 0 < len j) (hδ : 0 < δ)
  (χ₀ : ∀ j, (componentRegion (shapeInterval 0 (len j) δ)).CutoffData (sigmaStar p))
  (cell₀ : ∀ j, (componentRegion (shapeInterval 0 (len j) δ)).AuxiliaryCellData (χ₀ j))

include hSP09 hKθ hlen hδ A χ₀ cell₀ in
/-- **Canonical (i), θ-indexed tilted copy.** -/
theorem canon_i (s : ℝ) (hs₁ : 1 / 2 < s) (hs₂ : s < 1 - 1 / p)
    (hcell : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ θ ∈ Kθ, ∀ (L : ℝ) (hL : 0 < L), 1 ≤ L → ∀ μ : Measure (SmoothPeriodic L),
      PR07Support.TiltLaw hp hb β hsc idx θ L hL μ → ∀ q : ℤ,
        (∫⁻ u, (∫⁻ x in Set.Icc (q : ℝ) ((q : ℝ) + 1), PositiveEnergy.energy p (s * p) b u x)
          ∂(μ.map (fun u : SmoothPeriodic L => u.val))) ≤ C) :
    ∃ (L₀ : ℝ) (md : ℝ → ℝ), ∀ (L : ℝ) (hL : 0 < L), L₀ ≤ L → ∀ o : ℝ,
      ∃ (hO : ∀ i : {z : ℕ × ((Fin nq → ℝ) × Measure SmoothLocal) //
            HasShape (F.choice z.1).region n len δ ∧ (F.choice z.1).region.padded ⊆ Set.Ioo o (o + L) ∧
            z.2.1 ∈ Kθ ∧ z.2.2 ∈ {ν | ∃ μ : Measure (SmoothPeriodic L), PR07Support.TiltLaw hp hb β hsc idx z.2.1 L hL μ ∧
              ν = μ.map (fun u : SmoothPeriodic L => u.val)}},
          IsProbabilityMeasure (origJoint (circleExteriorPatch (F.choice i.1.1).region L o)
            (F.choice i.1.1).region i.1.2.2))
        (hR : ∀ i : {z : ℕ × ((Fin nq → ℝ) × Measure SmoothLocal) //
            HasShape (F.choice z.1).region n len δ ∧ (F.choice z.1).region.padded ⊆ Set.Ioo o (o + L) ∧
            z.2.1 ∈ Kθ ∧ z.2.2 ∈ {ν | ∃ μ : Measure (SmoothPeriodic L), PR07Support.TiltLaw hp hb β hsc idx z.2.1 L hL μ ∧
              ν = μ.map (fun u : SmoothPeriodic L => u.val)}},
          IsProbabilityMeasure (replJoint hp hb hsc (circleExteriorPatch (F.choice i.1.1).region L o)
            (F.choice i.1.1).region i.1.2.2)),
        uniformMutualACWithProbabilityProofs
          (fun i : {z : ℕ × ((Fin nq → ℝ) × Measure SmoothLocal) //
            HasShape (F.choice z.1).region n len δ ∧ (F.choice z.1).region.padded ⊆ Set.Ioo o (o + L) ∧
            z.2.1 ∈ Kθ ∧ z.2.2 ∈ {ν | ∃ μ : Measure (SmoothPeriodic L), PR07Support.TiltLaw hp hb β hsc idx z.2.1 L hL μ ∧
              ν = μ.map (fun u : SmoothPeriodic L => u.val)}} =>
            origJoint (circleExteriorPatch (F.choice i.1.1).region L o) (F.choice i.1.1).region i.1.2.2)
          (fun i => replJoint hp hb hsc (circleExteriorPatch (F.choice i.1.1).region L o)
            (F.choice i.1.1).region i.1.2.2)
          hO hR md := by
  classical
  obtain ⟨hσ₁, -⟩ := sigmaStar_bounds hp
  have hσ : 0 ≤ sigmaStar p := by linarith
  obtain ⟨Lr, hreg⟩ := NlsGge.Specification.SP05CanonP10.PR07C.canon_region hp hb β hsc idx hlen hδ
    χ₀ cell₀ s hs₁ hs₂
  set L₀ : ℝ := max Lr 1 with hL₀
  -- the big index
  let ι := {x : ℝ × ℝ × ℕ × ((Fin nq → ℝ) × Measure SmoothLocal) // ∃ hL : 0 < x.1, L₀ ≤ x.1 ∧
    HasShape (F.choice x.2.2.1).region n len δ ∧
    (F.choice x.2.2.1).region.padded ⊆ Set.Ioo x.2.1 (x.2.1 + x.1) ∧ x.2.2.2.1 ∈ Kθ ∧
    ∃ μ : Measure (SmoothPeriodic x.1), PR07Support.TiltLaw hp hb β hsc idx x.2.2.2.1 x.1 hL μ ∧
      x.2.2.2.2 = μ.map (fun u : SmoothPeriodic x.1 => u.val)}
  have hex : ∀ i : ι, ∃ (hL : 0 < i.1.1) (μ : Measure (SmoothPeriodic i.1.1)),
      PR07Support.TiltLaw hp hb β hsc idx i.1.2.2.2.1 i.1.1 hL μ ∧ i.1.2.2.2.2 = μ.map Subtype.val := by
    intro i
    obtain ⟨hL, -, -, -, -, μ, hcan, hν⟩ := i.2
    exact ⟨hL, μ, hcan, hν⟩
  choose hLi μi hcani hνi using hex
  have hμi : ∀ i : ι, IsProbabilityMeasure (μi i) := fun i => (hcani i).1
  have hθi : ∀ i : ι, i.1.2.2.2.1 ∈ Kθ := fun i => i.2.2.2.2.2.1
  have hL₀i : ∀ i : ι, L₀ ≤ i.1.1 := fun i => i.2.2.1
  have hshape : ∀ i : ι, HasShape (F.choice i.1.2.2.1).region n len δ := fun i => i.2.2.2.1
  have hpad : ∀ i : ι, ((F.choice i.1.2.2.1).region.paddedPatch : Set ℝ) ⊆ Set.Ioo i.1.2.1 (i.1.2.1 + i.1.1) :=
    fun i => i.2.2.2.2.1
  let R : ι → CollaredRegion := fun i => (F.choice i.1.2.2.1).region
  let E : ι → TopologicalSpace.Opens ℝ := fun i => circleExteriorPatch (R i) i.1.1 i.1.2.1
  have hcol : ∀ i : ι, (R i).collarPatch ≤ E i := fun i => SP05CanonP1.collar_le_circ (R i) i.1.1 i.1.2.1 (hpad i)
  let Pm : ι → Measure SmoothLocal := fun i => (μi i).map Subtype.val
  have hdata : ∀ i : ι, ∃ (χc : ∀ d : {d // d ∈ (R i).components}, (componentRegion d.1).CutoffData (sigmaStar p))
      (cellc : ∀ d : {d // d ∈ (R i).components}, (componentRegion d.1).AuxiliaryCellData (χc d)),
      Fintype.card {d // d ∈ (R i).components} ≤ n ∧
      ∀ d : {d // d ∈ (R i).components}, ∃ (j : Fin n) (ξ : ℚ), d.1 = shapeInterval ξ (len j) δ ∧
        (χc d).toFun = (fun x => (χ₀ j).toFun (x - (ξ : ℝ))) ∧
        (cellc d).period = (cell₀ j).period ∧ (cellc d).origin = (cell₀ j).origin + (ξ : ℝ) :=
    fun i => NlsGge.Specification.SP05M1o.exists_region_data len δ hlen hδ hσ χ₀ cell₀ (R i) (hshape i)
  choose χc cellc h2 using hdata
  have hfacts := fun i : ι => hreg i.1.2.2.2.1 i.1.1 (hLi i) ((le_max_left _ _).trans (hL₀i i)) i.1.2.1 (R i) (hpad i)
    (χc i) (cellc i) (h2 i).2 (μi i) (hcani i)
  have hPprob : ∀ i : ι, IsProbabilityMeasure (Pm i) := fun i =>
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).2 (hμi i)
  have hπ : ∀ i : ι, IsProbabilityMeasure (extMarginal (E i) (Pm i)) := fun i => by
    haveI := hPprob i
    exact (Measure.isProbabilityMeasure_map_iff
      (smooth_structure_maps_measurable.1 (le_top : E i ≤ ⊤)).aemeasurable).2 inferInstance
  haveI := hπ
  -- SP-09 inputs
  obtain ⟨T₀, Kc, hGaussN⟩ := NlsGge.Specification.SP05CanonP9.GaussN.hGauss_N' hp hb hsc s hs₁ len δ χ₀ cell₀
  obtain ⟨Bd, hBd⟩ := PR07Support.hBd_uniformθ hp hb hsc s len δ χ₀ cell₀ hs₁ hs₂ idx Θ
  -- G6 from the uniform positive cell-energy bound, via the proved bridge at the reference symbol ω = factorialWeight
  obtain ⟨C, hCtop, hC⟩ := hcell
  have hpa : p / 2 < s * p := by nlinarith
  have hsp : s * p / p = s := by field_simp
  obtain ⟨Kf, hKf⟩ := sp05_ii_first_line hp hb (PR07Support.factorialWeight_admissible p hb) hsc (s * p) hpa 0
    C.toNNReal n len δ χ₀ cell₀
  rw [hsp] at hKf
  let Fam1 : Set (Measure SmoothLocal) := {ν | ∃ θ ∈ Kθ, ∃ (L : ℝ) (hL : 1 ≤ L) (μ : Measure (SmoothPeriodic L)),
    PR07Support.TiltLaw hp hb β hsc idx θ L (lt_of_lt_of_le one_pos hL) μ ∧
    ν = μ.map (fun u : SmoothPeriodic L => u.val)}
  have hKf1 := hKf Fam1 (fun ν hν => by
    obtain ⟨θ, hθ, L, hL1, μ, hcan, rfl⟩ := hν
    haveI := hcan.1
    refine ⟨(Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).2 inferInstance, fun q => ?_⟩
    simp_rw [PR07Support.specificationCellEnergy_factorialWeight]
    rw [ENNReal.coe_toNNReal hCtop.ne]
    exact hC θ hθ L _ hL1 μ hcan q)
  have hmem : ∀ i : ι, Pm i ∈ Fam1 := fun i =>
    ⟨i.1.2.2.2.1, hθi i, i.1.1, (le_max_right _ _).trans (hL₀i i), μi i, hcani i, rfl⟩
  have hY := fun i : ι => measurable_YN (R i) (hcol i) (χc i) (cellc i)
    (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s)
  have hF := fun i : ι => PR07Support.contDiff_FNθ hp hb hsc s hs₁ hs₂ (R i) (χc i) (cellc i) idx i.1.2.2.2.1
  have e1 : ∀ i : ι, origJoint (E i) (R i) (Pm i) =
      normalizedJoint (extMarginal (E i) (Pm i)) (gaussPi hp hb hsc (R i) (hcol i))
        (YN (R i) (hcol i) (χc i) (cellc i) (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s))
        (PR07Support.FNθ hp hsc s (R i) (χc i) (cellc i) idx i.1.2.2.2.1) := fun i => (hfacts i).2.2.1
  have e2 : ∀ i : ι, replJoint hp hb hsc (E i) (R i) (Pm i) =
      replacementJoint (extMarginal (E i) (Pm i)) (gaussPi hp hb hsc (R i) (hcol i)) := fun i => by
    haveI := hPprob i
    exact NlsGge.Specification.SP05G1as.replJoint_eq_compProd hp hb hsc _ (hcol i) (Pm i)
  have hPt : ∀ ε : ℝ, 0 < ε → ∃ Rr : ℝ, ∀ i : ι,
      normalizedJoint (extMarginal (E i) (Pm i)) (gaussPi hp hb hsc (R i) (hcol i))
        (YN (R i) (hcol i) (χc i) (cellc i) (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s))
        (PR07Support.FNθ hp hsc s (R i) (χc i) (cellc i) idx i.1.2.2.2.1)
        {z | Rr < ‖YN (R i) (hcol i) (χc i) (cellc i)
          (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s) z‖} < ENNReal.ofReal ε := by
    intro ε hε
    refine ⟨Real.sqrt (n * (Kf (ε / (n + 1)) : ℝ)), fun i => ?_⟩
    rw [← e1 i]
    haveI := hPprob i
    exact NlsGge.Specification.SP05M1l.tight_YN_uniform (R i) (hcol i) (χc i) (cellc i) _ n (h2 i).1 Kf
      (origJoint (E i) (R i) (Pm i))
      (NlsGge.Specification.SP05CanonP9.HK.hgood_N' hp hb hsc s (R i) (hcol i) (Pm i) (χc i) (cellc i)
        (hfacts i).1 hs₁)
      (fun j ε hε => NlsGge.Specification.SP05M1f.hK_of_G6 len δ χ₀ cell₀ (R i) (hcol i) (Pm i) (χc i) (cellc i) _
        Kf (h2 i).2 (fun j ξ χ cell h1 h2 h3 ε hε => hKf1 j ξ χ cell h1 h2 h3 (Pm i) (hmem i) ε hε) j ε hε) ε hε
  obtain ⟨-, -, hPp, hΛp, modl, hmodl⟩ := hSP09 T₀ Kc Bd (ι := ι) (E := fun i => SmoothField (E i))
    (V := fun i => ∀ j : {d // d ∈ (R i).components}, SmoothField (componentRegion j.1).interiorPatch)
    (H := fun i => HN (R i) (χc i) (cellc i) (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s))
    (fun i => extMarginal (E i) (Pm i)) (fun i => gaussPi hp hb hsc (R i) (hcol i))
    (fun i => YN (R i) (hcol i) (χc i) (cellc i) (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s))
    hY (fun i => PR07Support.FNθ hp hsc s (R i) (χc i) (cellc i) idx i.1.2.2.2.1) hF
    (fun i => by
      haveI := hPprob i
      exact hGaussN (R i) (hcol i) (Pm i) (hfacts i).1 (χc i) (cellc i) (h2 i).1 (h2 i).2)
    (fun Rr i y hy => hBd i.1.2.2.2.1 (hKθ _ (hθi i)) (R i) (χc i) (cellc i) (h2 i).1
      (fun d => by obtain ⟨j, ξ, -, -, hper, -⟩ := (h2 i).2 d; exact ⟨j, hper⟩) Rr y hy)
    (fun i => (hfacts i).2.2.2) hPt
  have hO : ∀ i : ι, IsProbabilityMeasure (origJoint (E i) (R i) (Pm i)) := fun i => by rw [e1 i]; exact hPp i
  have hRp : ∀ i : ι, IsProbabilityMeasure (replJoint hp hb hsc (E i) (R i) (Pm i)) := fun i => by
    rw [e2 i]; exact hΛp i
  have hU := umac_congr' _ _ _ _ (fun i => (e1 i).symm) (fun i => (e2 i).symm) hPp hΛp hO hRp modl hmodl
  refine ⟨L₀, modl, fun L hL hLL o => ?_⟩
  let J := {z : ℕ × ((Fin nq → ℝ) × Measure SmoothLocal) //
    HasShape (F.choice z.1).region n len δ ∧ (F.choice z.1).region.padded ⊆ Set.Ioo o (o + L) ∧
    z.2.1 ∈ Kθ ∧ z.2.2 ∈ {ν | ∃ μ : Measure (SmoothPeriodic L), PR07Support.TiltLaw hp hb β hsc idx z.2.1 L hL μ ∧
      ν = μ.map (fun u : SmoothPeriodic L => u.val)}}
  let φ : J → ι := fun z => ⟨(L, o, z.1.1, z.1.2), hL, hLL, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2⟩
  have hre := uac_reindex φ _ _ hO hRp modl hU
  have eo : ∀ z : J, origJoint (E (φ z)) (R (φ z)) (Pm (φ z)) =
      origJoint (circleExteriorPatch (F.choice z.1.1).region L o) (F.choice z.1.1).region z.1.2.2 :=
    fun z => congrArg (origJoint _ _) (hνi (φ z)).symm
  have er : ∀ z : J, replJoint hp hb hsc (E (φ z)) (R (φ z)) (Pm (φ z)) =
      replJoint hp hb hsc (circleExteriorPatch (F.choice z.1.1).region L o) (F.choice z.1.1).region z.1.2.2 :=
    fun z => congrArg (replJoint hp hb hsc _ _) (hνi (φ z)).symm
  have hO' : ∀ z : J, IsProbabilityMeasure
      (origJoint (circleExteriorPatch (F.choice z.1.1).region L o) (F.choice z.1.1).region z.1.2.2) :=
    fun z => by rw [← eo z]; exact hO (φ z)
  have hR' : ∀ z : J, IsProbabilityMeasure
      (replJoint hp hb hsc (circleExteriorPatch (F.choice z.1.1).region L o) (F.choice z.1.1).region z.1.2.2) :=
    fun z => by rw [← er z]; exact hRp (φ z)
  exact ⟨hO', hR', umac_congr' _ _ _ _ eo er _ _ hO' hR' modl hre⟩

end Main

end NlsGge.Specification.SP05CanonP11.PR07C

end
end PR07C5d


-- ===== INLINE p4-pr07/d29s6/PR07SupportCanonIII.lean.txt 30196231f0ddc12841af5128e484eb6648b191221cc72e10c6fae06c95bf87f4 =====
/-! D-29 stage 6: MECHANICAL θ-uniform tilted copies of the canonical SP-05 (iii) chain (gen_p6.py; diffs/,
counts_p6.txt) + one hand-written wrapper `canon_iii_tilted`. Hypothesis `hcell` as in d29s5d canon_i. -/
section PR07C6
set_option autoImplicit false
noncomputable section

namespace NlsGge.Specification.SP05CanonP13.PR07C
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Specification
open NlsGge.Specification.SP05R1 NlsGge.Specification.SonnetBR3 NlsGge.Specification.SP05G4
open NlsGge.Specification.SP05Cond NlsGge.Specification.SP09R1 NlsGge.Specification.SP05M1c

noncomputable local instance realInnerCircleP13T (w : PositiveWeight) (T : ℝ) :
    InnerProductSpace ℝ (WeightedCircle w T) :=
  InnerProductSpace.rclikeToReal ℂ (WeightedCircle w T)

section Main
variable (hSP09 : NlsGge.Specification.SP05Cond.SP09Statement.{0, 0, 0, 0})
  {p b : ℝ} (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) {a₀ a₂ : ℝ}
  (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
  {nq : ℕ} (idx : Fin nq → ℕ) (Θ : ℝ) (Kθ : Set (Fin nq → ℝ)) (hKθ : ∀ θ ∈ Kθ, ∀ ℓ, |θ ℓ| ≤ Θ)
  {additional : ℕ → ExteriorChoice} (F : ExteriorFamily additional) (A : AdmissibleExteriorFamily (sigmaStar p) F)
  {n : ℕ} {len : Fin n → ℚ} {δ : ℚ} (hlen : ∀ j, 0 < len j) (hδ : 0 < δ)
  (χ₀ : ∀ j, (componentRegion (shapeInterval 0 (len j) δ)).CutoffData (sigmaStar p))
  (cell₀ : ∀ j, (componentRegion (shapeInterval 0 (len j) δ)).AuxiliaryCellData (χ₀ j))

/-- the maximal canonical region index. -/
abbrev CIdx {p b : ℝ} (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) {a₀ a₂ : ℝ}
    (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂)) {nq : ℕ} (idx : Fin nq → ℕ) (Kθ : Set (Fin nq → ℝ)) (n : ℕ) (len : Fin n → ℚ) (δ : ℚ) (L₀ : ℝ) : Type :=
  Σ x : {x : ℝ × ℝ × CollaredRegion // 0 < x.1 ∧ L₀ ≤ x.1 ∧ HasShape x.2.2 n len δ ∧
      (x.2.2.paddedPatch : Set ℝ) ⊆ Set.Ioo x.2.1 (x.2.1 + x.1)},
    {μ : Measure (SmoothPeriodic x.1.1) // IsProbabilityMeasure μ ∧
      ∃ θ ∈ Kθ, PR07Support.TiltLaw hp hb β hsc idx θ x.1.1 x.2.1 μ}

include hSP09 hKθ hlen hδ A χ₀ cell₀ in
/-- **Canonical enclosure engine.** -/
theorem canon_enclosures (s : ℝ) (hs₁ : 1 / 2 < s) (hs₂ : s < 1 - 1 / p)
    (hcell : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ θ ∈ Kθ, ∀ (L : ℝ) (hL : 0 < L), 1 ≤ L → ∀ μ : Measure (SmoothPeriodic L),
      PR07Support.TiltLaw hp hb β hsc idx θ L hL μ → ∀ q : ℤ,
        (∫⁻ u, (∫⁻ x in Set.Icc (q : ℝ) ((q : ℝ) + 1), PositiveEnergy.energy p (s * p) b u x)
          ∂(μ.map (fun u : SmoothPeriodic L => u.val))) ≤ C) :
    ∃ (L₀ : ℝ) (modl : ℝ → ℝ) (Rt : ℝ → ℝ), ∀ (ι : Type) (φ : ι → CIdx hp hb β hsc idx Kθ n len δ L₀),
      ∃ (χc : ∀ i, ∀ c : {c // c ∈ (φ i).1.1.2.2.components}, (componentRegion c.1).CutoffData (sigmaStar p))
        (cellc : ∀ (i : ι) (c : {c // c ∈ (φ i).1.1.2.2.components}), (componentRegion c.1).AuxiliaryCellData (χc i c)),
        (∀ (i : ι) (c : {c // c ∈ (φ i).1.1.2.2.components}),
          ∃ (j : Fin n) (ξ : ℚ), c.1 = shapeInterval ξ (len j) δ ∧
            (χc i c).toFun = (fun x => (χ₀ j).toFun (x - (ξ : ℝ))) ∧
            (cellc i c).period = (cell₀ j).period ∧ (cellc i c).origin = (cell₀ j).origin + (ξ : ℝ)) ∧
        (∀ ε : ℝ, 0 < ε → ∀ i : ι,
          extMarginal (circleExteriorPatch (φ i).1.1.2.2 (φ i).1.1.1 (φ i).1.1.2.1) ((φ i).2.1.map Subtype.val)
            {e | Rt ε < ‖conditionalMean (gaussPi hp hb hsc (φ i).1.1.2.2
                (SP05CanonP1.collar_le_circ _ _ _ (φ i).1.2.2.2.2))
              (YN (φ i).1.1.2.2 (SP05CanonP1.collar_le_circ _ _ _ (φ i).1.2.2.2.2) (χc i) (cellc i)
                (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s)) e‖} < ENNReal.ofReal ε) ∧
        ∃ (hO : ∀ i : ι, IsProbabilityMeasure (origJoint (circleExteriorPatch (φ i).1.1.2.2 (φ i).1.1.1 (φ i).1.1.2.1)
            (φ i).1.1.2.2 ((φ i).2.1.map Subtype.val)))
          (hR : ∀ i : ι, IsProbabilityMeasure (replJoint hp hb hsc
            (circleExteriorPatch (φ i).1.1.2.2 (φ i).1.1.1 (φ i).1.1.2.1) (φ i).1.1.2.2 ((φ i).2.1.map Subtype.val))),
          uniformMutualACWithProbabilityProofs
            (fun i : ι => origJoint (circleExteriorPatch (φ i).1.1.2.2 (φ i).1.1.1 (φ i).1.1.2.1)
              (φ i).1.1.2.2 ((φ i).2.1.map Subtype.val))
            (fun i : ι => replJoint hp hb hsc (circleExteriorPatch (φ i).1.1.2.2 (φ i).1.1.1 (φ i).1.1.2.1)
              (φ i).1.1.2.2 ((φ i).2.1.map Subtype.val)) hO hR modl := by
  classical
  obtain ⟨hσ₁, -⟩ := sigmaStar_bounds hp
  have hσ : 0 ≤ sigmaStar p := by linarith
  obtain ⟨Lr, hreg⟩ := NlsGge.Specification.SP05CanonP10.PR07C.canon_region hp hb β hsc idx hlen hδ
    χ₀ cell₀ s hs₁ hs₂
  set L₀ : ℝ := max Lr 1 with hL₀
  let ι := CIdx hp hb β hsc idx Kθ n len δ L₀
  let Li : ι → ℝ := fun i => i.1.1.1
  let R : ι → CollaredRegion := fun i => i.1.1.2.2
  let E : ι → TopologicalSpace.Opens ℝ := fun i => circleExteriorPatch (R i) i.1.1.1 i.1.1.2.1
  have hcol : ∀ i : ι, (R i).collarPatch ≤ E i := fun i => SP05CanonP1.collar_le_circ _ _ _ i.1.2.2.2.2
  let Pm : ι → Measure SmoothLocal := fun i => i.2.1.map Subtype.val
  have hdata : ∀ i : ι, ∃ (χc : ∀ d : {d // d ∈ (R i).components}, (componentRegion d.1).CutoffData (sigmaStar p))
      (cellc : ∀ d : {d // d ∈ (R i).components}, (componentRegion d.1).AuxiliaryCellData (χc d)),
      Fintype.card {d // d ∈ (R i).components} ≤ n ∧
      ∀ d : {d // d ∈ (R i).components}, ∃ (j : Fin n) (ξ : ℚ), d.1 = shapeInterval ξ (len j) δ ∧
        (χc d).toFun = (fun x => (χ₀ j).toFun (x - (ξ : ℝ))) ∧
        (cellc d).period = (cell₀ j).period ∧ (cellc d).origin = (cell₀ j).origin + (ξ : ℝ) :=
    fun i => NlsGge.Specification.SP05M1o.exists_region_data len δ hlen hδ hσ χ₀ cell₀ (R i) i.1.2.2.2.1
  choose χc cellc h2 using hdata
  have hθex : ∀ i : ι, ∃ θ ∈ Kθ, PR07Support.TiltLaw hp hb β hsc idx θ i.1.1.1 i.1.2.1 i.2.1 := fun i => i.2.2.2
  choose θi hθi hcani using hθex
  have hfacts := fun i : ι => hreg (θi i) i.1.1.1 i.1.2.1 ((le_max_left _ _).trans i.1.2.2.1) i.1.1.2.1 (R i)
    i.1.2.2.2.2 (χc i) (cellc i) (h2 i).2 i.2.1 (hcani i)
  have hPprob : ∀ i : ι, IsProbabilityMeasure (Pm i) := fun i =>
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).2 i.2.2.1
  have hπ : ∀ i : ι, IsProbabilityMeasure (extMarginal (E i) (Pm i)) := fun i => by
    haveI := hPprob i
    exact (Measure.isProbabilityMeasure_map_iff
      (smooth_structure_maps_measurable.1 (le_top : E i ≤ ⊤)).aemeasurable).2 inferInstance
  haveI := hπ
  obtain ⟨T₀, Kc, hGaussN⟩ := NlsGge.Specification.SP05CanonP9.GaussN.hGauss_N' hp hb hsc s hs₁ len δ χ₀ cell₀
  obtain ⟨Bd, hBd⟩ := PR07Support.hBd_uniformθ hp hb hsc s len δ χ₀ cell₀ hs₁ hs₂ idx Θ
  -- G6 from the uniform positive cell-energy bound, via the proved bridge at the reference symbol factorialWeight p b
  obtain ⟨C, hCtop, hC⟩ := hcell
  have hpa : p / 2 < s * p := by nlinarith
  have hsp : s * p / p = s := by field_simp
  obtain ⟨Kf, hKf⟩ := sp05_ii_first_line hp hb (PR07Support.factorialWeight_admissible p hb) hsc (s * p) hpa 0
    C.toNNReal n len δ χ₀ cell₀
  rw [hsp] at hKf
  let Fam1 : Set (Measure SmoothLocal) := {ν | ∃ θ ∈ Kθ, ∃ (L : ℝ) (hL : 1 ≤ L) (μ : Measure (SmoothPeriodic L)),
    PR07Support.TiltLaw hp hb β hsc idx θ L (lt_of_lt_of_le one_pos hL) μ ∧
    ν = μ.map (fun u : SmoothPeriodic L => u.val)}
  have hKf1 := hKf Fam1 (fun ν hν => by
    obtain ⟨θ, hθ, L, hL1, μ, hcan, rfl⟩ := hν
    haveI := hcan.1
    refine ⟨(Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).2 inferInstance, fun q => ?_⟩
    simp_rw [PR07Support.specificationCellEnergy_factorialWeight]
    rw [ENNReal.coe_toNNReal hCtop.ne]
    exact hC θ hθ L _ hL1 μ hcan q)
  have hmem : ∀ i : ι, Pm i ∈ Fam1 := fun i =>
    ⟨θi i, hθi i, i.1.1.1, (le_max_right _ _).trans i.1.2.2.1, i.2.1, hcani i, rfl⟩
  have hY := fun i : ι => measurable_YN (R i) (hcol i) (χc i) (cellc i)
    (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s)
  have hF := fun i : ι => PR07Support.contDiff_FNθ hp hb hsc s hs₁ hs₂ (R i) (χc i) (cellc i) idx (θi i)
  have e1 : ∀ i : ι, origJoint (E i) (R i) (Pm i) =
      normalizedJoint (extMarginal (E i) (Pm i)) (gaussPi hp hb hsc (R i) (hcol i))
        (YN (R i) (hcol i) (χc i) (cellc i) (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s))
        (PR07Support.FNθ hp hsc s (R i) (χc i) (cellc i) idx (θi i)) := fun i => (hfacts i).2.2.1
  have e2 : ∀ i : ι, replJoint hp hb hsc (E i) (R i) (Pm i) =
      replacementJoint (extMarginal (E i) (Pm i)) (gaussPi hp hb hsc (R i) (hcol i)) := fun i => by
    haveI := hPprob i
    exact NlsGge.Specification.SP05G1as.replJoint_eq_compProd hp hb hsc _ (hcol i) (Pm i)
  have hPt : ∀ ε : ℝ, 0 < ε → ∃ Rr : ℝ, ∀ i : ι,
      normalizedJoint (extMarginal (E i) (Pm i)) (gaussPi hp hb hsc (R i) (hcol i))
        (YN (R i) (hcol i) (χc i) (cellc i) (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s))
        (PR07Support.FNθ hp hsc s (R i) (χc i) (cellc i) idx (θi i))
        {z | Rr < ‖YN (R i) (hcol i) (χc i) (cellc i)
          (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s) z‖} < ENNReal.ofReal ε := by
    intro ε hε
    refine ⟨Real.sqrt (n * (Kf (ε / (n + 1)) : ℝ)), fun i => ?_⟩
    rw [← e1 i]
    haveI := hPprob i
    exact NlsGge.Specification.SP05M1l.tight_YN_uniform (R i) (hcol i) (χc i) (cellc i) _ n (h2 i).1 Kf
      (origJoint (E i) (R i) (Pm i))
      (NlsGge.Specification.SP05CanonP9.HK.hgood_N' hp hb hsc s (R i) (hcol i) (Pm i) (χc i) (cellc i)
        (hfacts i).1 hs₁)
      (fun j ε hε => NlsGge.Specification.SP05M1f.hK_of_G6 len δ χ₀ cell₀ (R i) (hcol i) (Pm i) (χc i) (cellc i) _
        Kf (h2 i).2 (fun j ξ χ cell h1 h2 h3 ε hε => hKf1 j ξ χ cell h1 h2 h3 (Pm i) (hmem i) ε hε) j ε hε) ε hε
  obtain ⟨-, hMean, hPp, hΛp, modl, hmodl⟩ := hSP09 T₀ Kc Bd (ι := ι) (E := fun i => SmoothField (E i))
    (V := fun i => ∀ j : {d // d ∈ (R i).components}, SmoothField (componentRegion j.1).interiorPatch)
    (H := fun i => HN (R i) (χc i) (cellc i) (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s))
    (fun i => extMarginal (E i) (Pm i)) (fun i => gaussPi hp hb hsc (R i) (hcol i))
    (fun i => YN (R i) (hcol i) (χc i) (cellc i) (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s))
    hY (fun i => PR07Support.FNθ hp hsc s (R i) (χc i) (cellc i) idx (θi i)) hF
    (fun i => by
      haveI := hPprob i
      exact hGaussN (R i) (hcol i) (Pm i) (hfacts i).1 (χc i) (cellc i) (h2 i).1 (h2 i).2)
    (fun Rr i y hy => hBd (θi i) (hKθ _ (hθi i)) (R i) (χc i) (cellc i) (h2 i).1
      (fun d => by obtain ⟨j, ξ, -, -, hper, -⟩ := (h2 i).2 d; exact ⟨j, hper⟩) Rr y hy)
    (fun i => (hfacts i).2.2.2) hPt
  have hO : ∀ i : ι, IsProbabilityMeasure (origJoint (E i) (R i) (Pm i)) := fun i => by rw [e1 i]; exact hPp i
  have hRp : ∀ i : ι, IsProbabilityMeasure (replJoint hp hb hsc (E i) (R i) (Pm i)) := fun i => by
    rw [e2 i]; exact hΛp i
  have hU := umac_congr' _ _ _ _ (fun i => (e1 i).symm) (fun i => (e2 i).symm) hPp hΛp hO hRp modl hmodl
  have hRt : ∀ ε : ℝ, ∃ Rr : ℝ, 0 < ε → ∀ i : ι,
      extMarginal (E i) (Pm i)
        {e | Rr < ‖conditionalMean (gaussPi hp hb hsc (R i) (hcol i))
          (YN (R i) (hcol i) (χc i) (cellc i) (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s)) e‖} <
        ENNReal.ofReal ε := fun ε =>
    if h : 0 < ε then (hMean ε h).imp (fun R hR _ => hR) else ⟨0, fun h' => absurd h' h⟩
  choose Rt hRt' using hRt
  refine ⟨L₀, modl, Rt, fun ι' φ => ⟨fun i c => χc (φ i) c, fun i c => cellc (φ i) c,
    fun i c => (h2 (φ i)).2 c, fun ε hε i => hRt' ε hε (φ i), fun i => hO (φ i), fun i => hRp (φ i), ?_⟩⟩
  exact uac_reindex φ _ _ hO hRp modl hU

end Main


end NlsGge.Specification.SP05CanonP13.PR07C

namespace NlsGge.Specification.SP05CanonP14.PR07C
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Specification
open NlsGge.Specification.SP05R1 NlsGge.Specification.SonnetBR3 NlsGge.Specification.SP05G4
open NlsGge.Specification.SP05Cond NlsGge.Specification.SP09R1 NlsGge.Specification.SP05M1c
open NlsGge.Specification.SP05M1t NlsGge.Specification.SP05G9 NlsGge.Probability
open NlsGge.Specification.SP05CanonP13

noncomputable local instance realInnerCircleP14T (w : PositiveWeight) (T : ℝ) :
    InnerProductSpace ℝ (WeightedCircle w T) :=
  InnerProductSpace.rclikeToReal ℂ (WeightedCircle w T)

abbrev CIdx3 {p b : ℝ} (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) {a₀ a₂ : ℝ}
    (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂)) {nq : ℕ} (idx : Fin nq → ℕ) (Kθ : Set (Fin nq → ℝ)) (m : ℕ) (ℓ' : Fin m → ℝ) (δ' : ℝ) (L₀ : ℝ) : Type :=
  Σ x : {x : ℝ × ℝ × (Fin m → ℝ) // 0 < x.1 ∧ L₀ ≤ x.1 ∧
      (∀ j k, j ≠ k → Disjoint (Metric.thickening δ' (Set.Ioo (x.2.2 j) (x.2.2 j + ℓ' j)))
        (Metric.thickening δ' (Set.Ioo (x.2.2 k) (x.2.2 k + ℓ' k)))) ∧
      (⋃ j, Metric.thickening δ' (Set.Ioo (x.2.2 j) (x.2.2 j + ℓ' j))) ⊆ Set.Ioo x.2.1 (x.2.1 + x.1)},
    {μ : Measure (SmoothPeriodic x.1.1) // IsProbabilityMeasure μ ∧
      ∃ θ ∈ Kθ, PR07Support.TiltLaw hp hb β hsc idx θ x.1.1 x.2.1 μ}


section Main
variable (hSP09 : NlsGge.Specification.SP05Cond.SP09Statement.{0, 0, 0, 0})
  {p b : ℝ} (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) {a₀ a₂ : ℝ}
  (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
  {nq : ℕ} (idx : Fin nq → ℕ) (Θ : ℝ) (Kθ : Set (Fin nq → ℝ)) (hKθ : ∀ θ ∈ Kθ, ∀ ℓ, |θ ℓ| ≤ Θ)
  {additional : ℕ → ExteriorChoice} (F : ExteriorFamily additional) (A : AdmissibleExteriorFamily (sigmaStar p) F)
  (m : ℕ) (ℓ' : Fin m → ℝ) (hℓ' : ∀ j, 0 < ℓ' j) (δ' : ℝ) (hδ' : 0 < δ')

include hSP09 hKθ A hℓ' hδ' in
/-- **Canonical (iii) regions** (canonical analogue of `SP05M1s.sp05_iii_regions_line`). `d, w, L₀, modl, Rt` are fixed
before the index; enclosures `r i` with padded set inside `(o, o + L)`; translated data, strict mean tightness and the
joint modulus of original vs replacement joint laws with exterior `circleExteriorPatch (r i) L o`. -/
theorem canon_iii_regions (s : ℝ) (hs₁ : 1 / 2 < s) (hs₂ : s < 1 - 1 / p)
    (hcell : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ θ ∈ Kθ, ∀ (L : ℝ) (hL : 0 < L), 1 ≤ L → ∀ μ : Measure (SmoothPeriodic L),
      PR07Support.TiltLaw hp hb β hsc idx θ L hL μ → ∀ q : ℤ,
        (∫⁻ u, (∫⁻ x in Set.Icc (q : ℝ) ((q : ℝ) + 1), PositiveEnergy.energy p (s * p) b u x)
          ∂(μ.map (fun u : SmoothPeriodic L => u.val))) ≤ C) :
    ∃ (d : Fin m → ℚ) (w : ℚ) (L₀ : ℝ) (modl : ℝ → ℝ) (Rt : ℝ → ℝ),
      (∀ j, ℓ' j + 2 * (δ' / 3) < d j ∧ (d j : ℝ) < ℓ' j + 3 * (δ' / 3)) ∧ 0 < w ∧ (w : ℝ) < δ' / 3 / 4 ∧
      ∃ (r : CIdx3 hp hb β hsc idx Kθ m ℓ' δ' L₀ → CollaredRegion)
        (e : ∀ i, Fin m ≃ {c : RationalCollaredInterval // c ∈ (r i).components})
        (hsh : ∀ i, HasShape (r i) m d w)
        (hpadr : ∀ i, ((r i).paddedPatch : Set ℝ) ⊆ Set.Ioo i.1.1.2.1 (i.1.1.2.1 + i.1.1.1)),
        (∀ i j, shiftedOpen (fixedPatch (ℓ' j)) (i.1.1.2.2 j) ≤ (r i).interiorPatch ∧
          paddedTranslate (fixedPatch (ℓ' j)) (δ' / 3 / 2) (i.1.1.2.2 j) ⊆ ((e i j).val).interior) ∧
        ∃ (χ₀ : ∀ j, (componentRegion (shapeInterval 0 (d j) w)).CutoffData (sigmaStar p))
          (cell₀ : ∀ j, (componentRegion (shapeInterval 0 (d j) w)).AuxiliaryCellData (χ₀ j))
          (χc : ∀ i, ∀ c : {c // c ∈ (r i).components}, (componentRegion c.1).CutoffData (sigmaStar p))
          (cellc : ∀ (i : CIdx3 hp hb β hsc idx Kθ m ℓ' δ' L₀) (c : {c // c ∈ (r i).components}),
            (componentRegion c.1).AuxiliaryCellData (χc i c)),
          (∀ (i : CIdx3 hp hb β hsc idx Kθ m ℓ' δ' L₀) (c : {c // c ∈ (r i).components}),
            ∃ (j : Fin m) (ξ : ℚ), c.1 = shapeInterval ξ (d j) w ∧
              (χc i c).toFun = (fun x => (χ₀ j).toFun (x - (ξ : ℝ))) ∧
              (cellc i c).period = (cell₀ j).period ∧ (cellc i c).origin = (cell₀ j).origin + (ξ : ℝ)) ∧
          (∀ ε : ℝ, 0 < ε → ∀ i : CIdx3 hp hb β hsc idx Kθ m ℓ' δ' L₀,
            extMarginal (circleExteriorPatch (r i) i.1.1.1 i.1.1.2.1) (i.2.1.map Subtype.val)
              {e | Rt ε < ‖conditionalMean (gaussPi hp hb hsc (r i) (SP05CanonP1.collar_le_circ _ _ _ (hpadr i)))
                (YN (r i) (SP05CanonP1.collar_le_circ _ _ _ (hpadr i)) (χc i) (cellc i)
                  (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s)) e‖} < ENNReal.ofReal ε) ∧
          ∃ (hO : ∀ i : CIdx3 hp hb β hsc idx Kθ m ℓ' δ' L₀, IsProbabilityMeasure
              (origJoint (circleExteriorPatch (r i) i.1.1.1 i.1.1.2.1) (r i) (i.2.1.map Subtype.val)))
            (hR : ∀ i : CIdx3 hp hb β hsc idx Kθ m ℓ' δ' L₀, IsProbabilityMeasure
              (replJoint hp hb hsc (circleExteriorPatch (r i) i.1.1.1 i.1.1.2.1) (r i) (i.2.1.map Subtype.val))),
            NlsGge.Specification.SP09R1.uniformMutualACWithProbabilityProofs
              (fun i : CIdx3 hp hb β hsc idx Kθ m ℓ' δ' L₀ =>
                origJoint (circleExteriorPatch (r i) i.1.1.1 i.1.1.2.1) (r i) (i.2.1.map Subtype.val))
              (fun i : CIdx3 hp hb β hsc idx Kθ m ℓ' δ' L₀ =>
                replJoint hp hb hsc (circleExteriorPatch (r i) i.1.1.1 i.1.1.2.1) (r i) (i.2.1.map Subtype.val))
              hO hR modl := by
  classical
  obtain ⟨hσ₁, -⟩ := sigmaStar_bounds hp
  have hδ : 0 < δ' / 3 := by linarith
  obtain ⟨d, hd, w, hw0, hw1⟩ := NlsGge.Specification.SP05R2Geom.exists_rational_data ℓ' (δ' / 3) hδ
  have hd0 : ∀ j, (0 : ℚ) < d j := fun j => by
    have := (hd j).1
    have := hℓ' j
    exact_mod_cast (show (0 : ℝ) < d j by linarith)
  -- reference data of the shape `(m, d, w)`
  have hex₀ : ∀ j, ∃ (χ : (componentRegion (shapeInterval 0 (d j) w)).CutoffData (sigmaStar p))
      (cell : (componentRegion (shapeInterval 0 (d j) w)).AuxiliaryCellData χ), True := fun j =>
    ⟨(CollaredRegion.nonempty_cutoffData _ hσ₁).some,
      (CollaredRegion.nonempty_auxiliaryCellData _ (CollaredRegion.nonempty_cutoffData _ hσ₁).some).some, trivial⟩
  obtain ⟨χ₀, h₀⟩ := Classical.axiomOfChoice hex₀
  obtain ⟨cell₀, -⟩ := Classical.axiomOfChoice h₀
  obtain ⟨L₀, modl, Rt, hmain⟩ := SP05CanonP13.PR07C.canon_enclosures hSP09 hp hb β hsc idx Θ Kθ hKθ F A hd0 hw0
    χ₀ cell₀ s hs₁ hs₂ hcell
  -- the enclosure of every index
  have hδ3 : 3 * (δ' / 3) ≤ δ' := by linarith
  have hw' : 0 < w ∧ (w : ℝ) < δ' / 3 / 4 := ⟨hw0, hw1⟩
  have hex : ∀ i : CIdx3 hp hb β hsc idx Kθ m ℓ' δ' L₀, ∃ (q : Fin m → ℚ) (r : CollaredRegion),
      (∀ j, (shapeInterval (q j) (d j) w).padded ⊆
        Metric.thickening δ' (Set.Ioo (i.1.1.2.2 j) (i.1.1.2.2 j + ℓ' j))) ∧
      r.components = Finset.univ.image (fun j => shapeInterval (q j) (d j) w) ∧
      ∃ e : Fin m ≃ {c : RationalCollaredInterval // c ∈ r.components},
        ∀ j, shiftedOpen (fixedPatch (ℓ' j)) (i.1.1.2.2 j) ≤ r.interiorPatch ∧
          paddedTranslate (fixedPatch (ℓ' j)) (δ' / 3 / 2) (i.1.1.2.2 j) ⊆ (e j).val.interior := by
    intro i
    obtain ⟨q, -, hsub, -, r, hr, e, -, hgeo⟩ :=
      NlsGge.Specification.SP05R2Geom.rational_enclosure_family ℓ' hℓ' δ' hδ' i.1.1.2.2 i.1.2.2.2.1 (δ' / 3) hδ
        hδ3 d hd w hw'
    exact ⟨q, r, hsub, hr, e, hgeo⟩
  choose q r hsub hcomp e hgeo using hex
  have hsh : ∀ i, HasShape (r i) m d w := fun i => ⟨q i, hcomp i⟩
  -- the padded set of the enclosure lies in the period cell `(o, o + L)`
  have hpadr : ∀ i : CIdx3 hp hb β hsc idx Kθ m ℓ' δ' L₀,
      ((r i).paddedPatch : Set ℝ) ⊆ Set.Ioo i.1.1.2.1 (i.1.1.2.1 + i.1.1.1) := by
    intro i y hy
    have hy' : y ∈ ⋃ c ∈ (r i).components, RationalCollaredInterval.padded c := hy
    obtain ⟨c, hc, hyc⟩ := Set.mem_iUnion₂.mp hy'
    rw [hcomp i] at hc
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hc
    exact i.1.2.2.2.2 (Set.mem_iUnion.2 ⟨j, hsub i j hyc⟩)
  let φ : CIdx3 hp hb β hsc idx Kθ m ℓ' δ' L₀ → SP05CanonP13.PR07C.CIdx hp hb β hsc idx Kθ m d w L₀ := fun i =>
    ⟨⟨(i.1.1.1, i.1.1.2.1, r i), i.1.2.1, i.1.2.2.1, hsh i, hpadr i⟩, ⟨i.2.1, i.2.2⟩⟩
  obtain ⟨χc, cellc, hmatch, htight, hO, hR, hU⟩ := hmain (CIdx3 hp hb β hsc idx Kθ m ℓ' δ' L₀) φ
  exact ⟨d, w, L₀, modl, Rt, hd, hw0, hw1, r, e, hsh, hpadr, hgeo, χ₀, cell₀, χc, cellc, hmatch, htight,
    hO, hR, hU⟩

end Main


end NlsGge.Specification.SP05CanonP14.PR07C

namespace NlsGge.Specification.SP05CanonP18.PR07C
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Specification
open NlsGge.Specification.SP05R1 NlsGge.Specification.SonnetBR3 NlsGge.Specification.SP05G4
open NlsGge.Specification.SP05Cond NlsGge.Specification.SP09R1 NlsGge.Specification.SP05M1c
open NlsGge.Specification.SP05M1t NlsGge.Specification.SP05G9 NlsGge.Probability
open NlsGge.Specification.SP05CanonP13 NlsGge.Specification.SP05CanonP14

def CanonComb' {p b : ℝ} (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) {a₀ a₂ : ℝ}
    (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂)) {nq : ℕ} (idx : Fin nq → ℕ) (Kθ : Set (Fin nq → ℝ)) (m : ℕ) (ℓ' : Fin m → ℝ) (δ' : ℝ)
    (hδ' : 0 < δ') (s : ℝ) : Prop :=
  ∀ (d : Fin m → ℚ) (w : ℚ) (hd : ∀ j, ℓ' j + 2 * (δ' / 3) < d j) (hw : 0 < w) (L₀ : ℝ) (Rt : ℝ → ℝ)
    (r : SP05CanonP14.PR07C.CIdx3 hp hb β hsc idx Kθ m ℓ' δ' L₀ → CollaredRegion)
    (e : ∀ i, Fin m ≃ {c : RationalCollaredInterval // c ∈ (r i).components})
    (hpad : ∀ i j, paddedTranslate (fixedPatch (ℓ' j)) (δ' / 3 / 2) (i.1.1.2.2 j) ⊆ ((e i j).val).interior)
    (hsh : ∀ i, HasShape (r i) m d w)
    (hpadr : ∀ i, ((r i).paddedPatch : Set ℝ) ⊆ Set.Ioo i.1.1.2.1 (i.1.1.2.1 + i.1.1.1))
    (hAC : ∀ i, NlsGge.Specification.SP05CanonP9.CompPadAC hp hb hsc (r i) (i.2.1.map Subtype.val))
    (χ₀ : ∀ j, (componentRegion (shapeInterval 0 (d j) w)).CutoffData (sigmaStar p))
    (cell₀ : ∀ j, (componentRegion (shapeInterval 0 (d j) w)).AuxiliaryCellData (χ₀ j))
    (χc : ∀ i, ∀ c : {c // c ∈ (r i).components}, (componentRegion c.1).CutoffData (sigmaStar p))
    (cellc : ∀ (i : SP05CanonP14.PR07C.CIdx3 hp hb β hsc idx Kθ m ℓ' δ' L₀) (c : {c // c ∈ (r i).components}),
      (componentRegion c.1).AuxiliaryCellData (χc i c)),
    (∀ (i : SP05CanonP14.PR07C.CIdx3 hp hb β hsc idx Kθ m ℓ' δ' L₀) (c : {c // c ∈ (r i).components}),
      ∃ (j : Fin m) (ξ : ℚ), c.1 = shapeInterval ξ (d j) w ∧
        (χc i c).toFun = (fun x => (χ₀ j).toFun (x - (ξ : ℝ))) ∧
        (cellc i c).period = (cell₀ j).period ∧ (cellc i c).origin = (cell₀ j).origin + (ξ : ℝ)) →
    (∀ ε : ℝ, 0 < ε → ∀ i : SP05CanonP14.PR07C.CIdx3 hp hb β hsc idx Kθ m ℓ' δ' L₀,
      extMarginal (circleExteriorPatch (r i) i.1.1.1 i.1.1.2.1) (i.2.1.map Subtype.val)
        {e | Rt ε < ‖conditionalMean (gaussPi hp hb hsc (r i) (SP05CanonP1.collar_le_circ _ _ _ (hpadr i)))
          (YN (r i) (SP05CanonP1.collar_le_circ _ _ _ (hpadr i)) (χc i) (cellc i)
            (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s)) e‖} < ENNReal.ofReal ε) →
    letI : IsProbabilityMeasure (targetReference hp hb hsc ℓ') := targetRef_isProb hp hb hsc ℓ'
    ∃ om : ℝ → ℝ, ∃ (hRP : ∀ i : SP05CanonP14.PR07C.CIdx3 hp hb β hsc idx Kθ m ℓ' δ' L₀,
        IsProbabilityMeasure ((replJoint hp hb hsc (circleExteriorPatch (r i) i.1.1.1 i.1.1.2.1) (r i)
            (i.2.1.map Subtype.val)).map
          (TtarR ℓ' (r i) (circleExteriorPatch (r i) i.1.1.1 i.1.1.2.1) (e i) i.1.1.2.2
            (fun j => shifted_le_component (div_pos (div_pos hδ' zero_lt_three) zero_lt_two) (hpad i j))))),
      UniformMutualAC (fun i : SP05CanonP14.PR07C.CIdx3 hp hb β hsc idx Kθ m ℓ' δ' L₀ =>
          (replJoint hp hb hsc (circleExteriorPatch (r i) i.1.1.1 i.1.1.2.1) (r i) (i.2.1.map Subtype.val)).map
            (TtarR ℓ' (r i) (circleExteriorPatch (r i) i.1.1.1 i.1.1.2.1) (e i) i.1.1.2.2
              (fun j => shifted_le_component (div_pos (div_pos hδ' zero_lt_three) zero_lt_two) (hpad i j))))
        (fun _ => targetReference hp hb hsc ℓ') om



theorem canon_iii_compPadAC {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    (β : ℕ → ℝ) {a₀ a₂ : ℝ}
    (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂)) {nq : ℕ} (idx : Fin nq → ℕ) (Kθ : Set (Fin nq → ℝ))
    (m : ℕ) (ℓ' : Fin m → ℝ) (hℓ' : ∀ j, 0 < ℓ' j) (δ' : ℝ) (hδ' : 0 < δ') (d : Fin m → ℚ) (w : ℚ)
    (hd : ∀ j, ℓ' j + 2 * (δ' / 3) < d j ∧ (d j : ℝ) < ℓ' j + 3 * (δ' / 3)) (hw0 : 0 < w) (hw1 : (w : ℝ) < δ' / 3 / 4)
    (L₀ : ℝ) (r : SP05CanonP14.PR07C.CIdx3 hp hb β hsc idx Kθ m ℓ' δ' L₀ → CollaredRegion) (hsh : ∀ i, HasShape (r i) m d w) :
    ∀ i, NlsGge.Specification.SP05CanonP9.CompPadAC hp hb hsc (r i) (i.2.1.map Subtype.val) := by
  classical
  intro i
  obtain ⟨θ, -, hcan⟩ := i.2.2.2
  refine NlsGge.Specification.SP05CanonP10.PR07C.canon_compPadAC hp hb β hsc idx θ i.1.1.1 i.1.2.1 i.2.1
    i.2.2.1 hcan (r i) ?_
  rintro ⟨cv, hcv⟩
  obtain ⟨ξ, hξ⟩ := hsh i
  rw [hξ] at hcv
  obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hcv
  subst hj
  try dsimp only
  have hd0 : (0 : ℚ) < d j := by
    have := (hd j).1
    have := hℓ' j
    exact_mod_cast (show (0 : ℝ) < d j by linarith)
  have hsub : Set.Ioo (i.1.1.2.2 j - δ') (i.1.1.2.2 j + ℓ' j + δ') ⊆ Set.Ioo i.1.1.2.1 (i.1.1.2.1 + i.1.1.1) :=
    (NlsGge.Specification.SP05R2Geom.Ioo_subset_thickening _ _ δ' (by linarith [hℓ' j]) hδ').trans
      (fun y hy => i.1.2.2.2.2 (Set.mem_iUnion.2 ⟨j, hy⟩))
  obtain ⟨h1, h2⟩ := (Set.Ioo_subset_Ioo_iff (by linarith [hℓ' j])).1 hsub
  rw [NlsGge.Specification.SP05CanonP4c.shapeInterval_eq _ _ _ hd0 hw0]
  push_cast
  have := (hd j).2
  linarith


end NlsGge.Specification.SP05CanonP18.PR07C

namespace NlsGge.Specification.SP05CanonP18.PR07C
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Specification
open NlsGge.Specification.SP05R1 NlsGge.Specification.SonnetBR3 NlsGge.Specification.SP05G4
open NlsGge.Specification.SP05Cond NlsGge.Specification.SP09R1 NlsGge.Specification.SP05M1c
open NlsGge.Specification.SP05M1t NlsGge.Specification.SP05G9 NlsGge.Probability
open NlsGge.Specification.SP05CanonP14
open NlsGge.Specification.SP05CanonP18

noncomputable local instance realInnerCircleP18T (w : PositiveWeight) (T : ℝ) :
    InnerProductSpace ℝ (WeightedCircle w T) :=
  InnerProductSpace.rclikeToReal ℂ (WeightedCircle w T)

section Main
variable (hSP09 : NlsGge.Specification.SP05Cond.SP09Statement.{0, 0, 0, 0})
  {p b : ℝ} (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) {a₀ a₂ : ℝ}
  (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
  {nq : ℕ} (idx : Fin nq → ℕ) (Θ : ℝ) (Kθ : Set (Fin nq → ℝ)) (hKθ : ∀ θ ∈ Kθ, ∀ ℓ, |θ ℓ| ≤ Θ)
  {additional : ℕ → ExteriorChoice} (F : ExteriorFamily additional) (A : AdmissibleExteriorFamily (sigmaStar p) F)
  (m : ℕ) (ℓ' : Fin m → ℝ) (hℓ' : ∀ j, 0 < ℓ' j) (δ' : ℝ) (hδ' : 0 < δ')

include hSP09 hKθ A hℓ' in
/-- **Canonical (iii).** One `L₀` and one `ω₂` such that for every `L ≥ L₀` and every offset `o`, the actual target
marginals (fixed coordinates) of the canonical laws at `L`, over all placements with disjoint `δ'`-thickenings inside
`(o, o + L)`, have the uniform mutual AC modulus `ω₂` against `targetReference`; from the explicit combinator. -/
theorem canon_iii' (s : ℝ) (hs₁ : 1 / 2 < s) (hs₂ : s < 1 - 1 / p)
    (hComb : CanonComb' hp hb β hsc idx Kθ m ℓ' δ' hδ' s)
    (hcell : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ θ ∈ Kθ, ∀ (L : ℝ) (hL : 0 < L), 1 ≤ L → ∀ μ : Measure (SmoothPeriodic L),
      PR07Support.TiltLaw hp hb β hsc idx θ L hL μ → ∀ q : ℤ,
        (∫⁻ u, (∫⁻ x in Set.Icc (q : ℝ) ((q : ℝ) + 1), PositiveEnergy.energy p (s * p) b u x)
          ∂(μ.map (fun u : SmoothPeriodic L => u.val))) ≤ C) :
    ∃ (L₀ : ℝ) (ω₂ : ℝ → ℝ), ∀ (L : ℝ) (hL : 0 < L), L₀ ≤ L → ∀ o : ℝ,
      ∃ (hO : ∀ i : {z : (Fin m → ℝ) × Measure SmoothLocal //
            (∀ j k, j ≠ k → Disjoint
              (Metric.thickening δ' (Set.Ioo (z.1 j) (z.1 j + ℓ' j)))
              (Metric.thickening δ' (Set.Ioo (z.1 k) (z.1 k + ℓ' k)))) ∧
            (⋃ j, Metric.thickening δ' (Set.Ioo (z.1 j) (z.1 j + ℓ' j))) ⊆ Set.Ioo o (o + L) ∧
            z.2 ∈ {ν | ∃ μ : Measure (SmoothPeriodic L), IsProbabilityMeasure μ ∧
              (∃ θ ∈ Kθ, PR07Support.TiltLaw hp hb β hsc idx θ L hL μ) ∧ ν = μ.map (fun u : SmoothPeriodic L => u.val)}},
          IsProbabilityMeasure (i.1.2.map (targetTuple ℓ' i.1.1)))
        (hR : ∀ _i : {z : (Fin m → ℝ) × Measure SmoothLocal //
            (∀ j k, j ≠ k → Disjoint
              (Metric.thickening δ' (Set.Ioo (z.1 j) (z.1 j + ℓ' j)))
              (Metric.thickening δ' (Set.Ioo (z.1 k) (z.1 k + ℓ' k)))) ∧
            (⋃ j, Metric.thickening δ' (Set.Ioo (z.1 j) (z.1 j + ℓ' j))) ⊆ Set.Ioo o (o + L) ∧
            z.2 ∈ {ν | ∃ μ : Measure (SmoothPeriodic L), IsProbabilityMeasure μ ∧
              (∃ θ ∈ Kθ, PR07Support.TiltLaw hp hb β hsc idx θ L hL μ) ∧ ν = μ.map (fun u : SmoothPeriodic L => u.val)}},
          IsProbabilityMeasure (targetReference hp hb hsc ℓ')),
        NlsGge.Specification.SP05R1.uniformMutualACWithProbabilityProofs
          (fun i : {z : (Fin m → ℝ) × Measure SmoothLocal //
            (∀ j k, j ≠ k → Disjoint
              (Metric.thickening δ' (Set.Ioo (z.1 j) (z.1 j + ℓ' j)))
              (Metric.thickening δ' (Set.Ioo (z.1 k) (z.1 k + ℓ' k)))) ∧
            (⋃ j, Metric.thickening δ' (Set.Ioo (z.1 j) (z.1 j + ℓ' j))) ⊆ Set.Ioo o (o + L) ∧
            z.2 ∈ {ν | ∃ μ : Measure (SmoothPeriodic L), IsProbabilityMeasure μ ∧
              (∃ θ ∈ Kθ, PR07Support.TiltLaw hp hb β hsc idx θ L hL μ) ∧ ν = μ.map (fun u : SmoothPeriodic L => u.val)}} =>
            i.1.2.map (targetTuple ℓ' i.1.1))
          (fun _ => targetReference hp hb hsc ℓ') hO hR ω₂ := by
  classical
  obtain ⟨d, w, L₀, modl, Rt, hd, hw0, hw1, r, e, hsh, hpadr, geo, χ₀, cell₀, χc, cellc, hmatch, htight, hO, hR, hU⟩ :=
    SP05CanonP14.PR07C.canon_iii_regions hSP09 hp hb β hsc idx Θ Kθ hKθ F A m ℓ' hℓ' δ' hδ' s hs₁ hs₂ hcell
  have hδ6 : (0 : ℝ) < δ' / 3 / 2 := by linarith
  have hpad : ∀ (i : SP05CanonP14.PR07C.CIdx3 hp hb β hsc idx Kθ m ℓ' δ' L₀) j,
      paddedTranslate (fixedPatch (ℓ' j)) (δ' / 3 / 2) (i.1.1.2.2 j) ⊆ ((e i j).val).interior :=
    fun i j => (geo i j).2
  have hAC := canon_iii_compPadAC hp hb β hsc idx Kθ m ℓ' hℓ' δ' hδ' d w hd hw0 hw1 L₀ r hsh
  obtain ⟨om, hRP, hom⟩ := hComb d w (fun j => (hd j).1) hw0 L₀ Rt r e hpad hsh hpadr hAC χ₀ cell₀ χc cellc hmatch
    htight
  let ht : ∀ (i : SP05CanonP14.PR07C.CIdx3 hp hb β hsc idx Kθ m ℓ' δ' L₀) j,
      shiftedOpen (fixedPatch (ℓ' j)) (i.1.1.2.2 j) ≤ (componentRegion (e i j).1).interiorPatch :=
    fun i j => shifted_le_component hδ6 (hpad i j)
  letI : IsProbabilityMeasure (targetReference hp hb hsc ℓ') := targetRef_isProb hp hb hsc ℓ'
  have hPI : ∀ i : SP05CanonP14.PR07C.CIdx3 hp hb β hsc idx Kθ m ℓ' δ' L₀, IsProbabilityMeasure (i.2.1.map Subtype.val) := fun i =>
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).2 i.2.2.1
  have hOi := hO
  have hRi := hR
  -- joint modulus pushed to the targets
  have hU' : UniformMutualAC
      (fun i : SP05CanonP14.PR07C.CIdx3 hp hb β hsc idx Kθ m ℓ' δ' L₀ =>
        (origJoint (circleExteriorPatch (r i) i.1.1.1 i.1.1.2.1) (r i) (i.2.1.map Subtype.val)).map (TtarR ℓ' (r i) (circleExteriorPatch (r i) i.1.1.1 i.1.1.2.1) (e i) i.1.1.2.2 (ht i)))
      (fun i => (replJoint hp hb hsc (circleExteriorPatch (r i) i.1.1.1 i.1.1.2.1) (r i) (i.2.1.map Subtype.val)).map (TtarR ℓ' (r i) (circleExteriorPatch (r i) i.1.1.1 i.1.1.2.1) (e i) i.1.1.2.2 (ht i)))
      modl :=
    umac_map _ _ hU _ (fun i => measurable_TtarR ℓ' (r i) (circleExteriorPatch (r i) i.1.1.1 i.1.1.2.1) (e i) i.1.1.2.2 (ht i))
  have hPp : ∀ i : SP05CanonP14.PR07C.CIdx3 hp hb β hsc idx Kθ m ℓ' δ' L₀,
      IsProbabilityMeasure ((origJoint (circleExteriorPatch (r i) i.1.1.1 i.1.1.2.1) (r i) (i.2.1.map Subtype.val)).map (TtarR ℓ' (r i) (circleExteriorPatch (r i) i.1.1.1 i.1.1.2.1) (e i) i.1.1.2.2 (ht i))) :=
    fun i => (Measure.isProbabilityMeasure_map_iff
      (measurable_TtarR ℓ' (r i) (circleExteriorPatch (r i) i.1.1.1 i.1.1.2.1) (e i) i.1.1.2.2 (ht i)).aemeasurable).2 (hO i)
  haveI := hPp
  haveI := hRP
  have hfull := umac_trans _ _ _ hU' hom
  have hO' : ∀ i : SP05CanonP14.PR07C.CIdx3 hp hb β hsc idx Kθ m ℓ' δ' L₀, IsProbabilityMeasure ((i.2.1.map Subtype.val).map (targetTuple ℓ' i.1.1.2.2)) := fun i => by
    haveI := hPI i
    exact (Measure.isProbabilityMeasure_map_iff (measurable_targetTuple' ℓ' i.1.1.2.2).aemeasurable).2 inferInstance
  have hfull' : NlsGge.Specification.SP09R1.uniformMutualACWithProbabilityProofs
      (fun i : SP05CanonP14.PR07C.CIdx3 hp hb β hsc idx Kθ m ℓ' δ' L₀ => (i.2.1.map Subtype.val).map (targetTuple ℓ' i.1.1.2.2))
      (fun _ => targetReference hp hb hsc ℓ') hO' (fun _ => targetRef_isProb hp hb hsc ℓ')
      (compMod modl om) := by
    refine umac_congr' (fun i => (origJoint (circleExteriorPatch (r i) i.1.1.1 i.1.1.2.1) (r i) (i.2.1.map Subtype.val)).map
        (TtarR ℓ' (r i) (circleExteriorPatch (r i) i.1.1.1 i.1.1.2.1) (e i) i.1.1.2.2 (ht i))) _ (fun _ => targetReference hp hb hsc ℓ') _
      (fun i => origJoint_map_TtarR ℓ' (r i) (circleExteriorPatch (r i) i.1.1.1 i.1.1.2.1) (e i) i.1.1.2.2 (ht i) (i.2.1.map Subtype.val)) (fun _ => rfl)
      hPp (fun _ => targetRef_isProb hp hb hsc ℓ') hO' (fun _ => targetRef_isProb hp hb hsc ℓ') _ ?_
    exact hfull
  refine ⟨L₀, compMod modl om, fun L hL hLL o => ?_⟩
  let J := {z : (Fin m → ℝ) × Measure SmoothLocal //
    (∀ j k, j ≠ k → Disjoint
      (Metric.thickening δ' (Set.Ioo (z.1 j) (z.1 j + ℓ' j)))
      (Metric.thickening δ' (Set.Ioo (z.1 k) (z.1 k + ℓ' k)))) ∧
    (⋃ j, Metric.thickening δ' (Set.Ioo (z.1 j) (z.1 j + ℓ' j))) ⊆ Set.Ioo o (o + L) ∧
    z.2 ∈ {ν | ∃ μ : Measure (SmoothPeriodic L), IsProbabilityMeasure μ ∧
      (∃ θ ∈ Kθ, PR07Support.TiltLaw hp hb β hsc idx θ L hL μ) ∧ ν = μ.map (fun u : SmoothPeriodic L => u.val)}}
  have hexμ : ∀ z : J, ∃ μ : Measure (SmoothPeriodic L), IsProbabilityMeasure μ ∧
      (∃ θ ∈ Kθ, PR07Support.TiltLaw hp hb β hsc idx θ L hL μ) ∧ z.1.2 = μ.map (fun u : SmoothPeriodic L => u.val) :=
    fun z => z.2.2.2
  choose μz hμz hcz hνz using hexμ
  let φ : J → SP05CanonP14.PR07C.CIdx3 hp hb β hsc idx Kθ m ℓ' δ' L₀ := fun z =>
    ⟨⟨(L, o, z.1.1), hL, hLL, z.2.1, z.2.2.1⟩, ⟨μz z, hμz z, hcz z⟩⟩
  have hre := uac_reindex φ _ _ hO' (fun _ => targetRef_isProb hp hb hsc ℓ') _ hfull'
  have heq : ∀ z : J, ((φ z).2.1.map Subtype.val).map (targetTuple ℓ' (φ z).1.1.2.2) = z.1.2.map (targetTuple ℓ' z.1.1) :=
    fun z => (congrArg (fun ν : Measure SmoothLocal => ν.map (targetTuple ℓ' z.1.1)) (hνz z)).symm
  have hOz : ∀ z : J, IsProbabilityMeasure (z.1.2.map (targetTuple ℓ' z.1.1)) := fun z => by
    rw [← heq z]; exact hO' (φ z)
  exact ⟨hOz, fun _ => targetRef_isProb hp hb hsc ℓ',
    umac_congr' _ _ _ _ heq (fun _ => rfl) _ _ hOz (fun _ => targetRef_isProb hp hb hsc ℓ') _ hre⟩

end Main

end NlsGge.Specification.SP05CanonP18.PR07C

namespace NlsGge.Specification.SP05CanonP19.PR07C
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ContDiff
open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Specification
open NlsGge.Specification.SP05R1 NlsGge.Specification.SonnetBR3 NlsGge.Specification.SP05G4
open NlsGge.Specification.SP05Cond NlsGge.Specification.SP05M1c NlsGge.Specification.SP05M1p
open NlsGge.Specification.SP05M1r NlsGge.Specification.SP09R1 NlsGge.Specification.SP05M1s
open NlsGge.Specification.SP05M1t NlsGge.Specification.SP05G9 NlsGge.Probability
open NlsGge.Specification.SP05M1u

noncomputable local instance realInnerCircleP19T (w : PositiveWeight) (T : ℝ) :
    InnerProductSpace ℝ (WeightedCircle w T) :=
  InnerProductSpace.rclikeToReal ℂ (WeightedCircle w T)

theorem canonComb'_holds {p b : ℝ} (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) {a₀ a₂ : ℝ}
    (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂)) {nq : ℕ} (idx : Fin nq → ℕ) (Kθ : Set (Fin nq → ℝ)) (m : ℕ) (ℓ' : Fin m → ℝ) (hℓ' : ∀ j, 0 < ℓ' j)
    (δ' : ℝ) (hδ' : 0 < δ') (s : ℝ) (hs : (1 : ℝ) / 2 < s) :
    NlsGge.Specification.SP05CanonP18.PR07C.CanonComb' hp hb β hsc idx Kθ m ℓ' δ' hδ' s := by
  unfold NlsGge.Specification.SP05CanonP18.PR07C.CanonComb'
  intro d w hd hw L₀ Rt r e hpad _hsh hpadr hAC χ₀ cell₀ χc cellc hmatch htight
  exact comb_generic hp hb β hsc m ℓ' hℓ' δ' hδ' s hs (fun i => i.1.1.2.2) (fun i => i.2.1.map Subtype.val)
    (fun i => (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).2 i.2.2.1)
    (fun i => circleExteriorPatch (r i) i.1.1.1 i.1.1.2.1) d w hd hw Rt r
    (fun i => SP05CanonP1.collar_le_circ (r i) i.1.1.1 i.1.1.2.1 (hpadr i)) hAC e hpad χ₀ cell₀ χc cellc hmatch htight


end NlsGge.Specification.SP05CanonP19.PR07C

/-! Hand-written wrapper (not a copy): canonical tilted (iii) with the combinator discharged by `canonComb'_holds`
(FA `comb_generic` by name), as FA `canon_branch_final` does for the untilted branch. -/
namespace NlsGge.Specification.SP05CanonP19.PR07C
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Specification
open NlsGge.Specification.SP05R1 NlsGge.Specification.SonnetBR3 NlsGge.Specification.SP05M1t NlsGge.Probability

theorem canon_iii_tilted (hSP09 : NlsGge.Specification.SP05Cond.SP09Statement.{0, 0, 0, 0})
    {p b : ℝ} (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) {a₀ a₂ : ℝ}
    (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
    {nq : ℕ} (idx : Fin nq → ℕ) (Θ : ℝ) (Kθ : Set (Fin nq → ℝ)) (hKθ : ∀ θ ∈ Kθ, ∀ ℓ, |θ ℓ| ≤ Θ)
    {additional : ℕ → ExteriorChoice} (F : ExteriorFamily additional) (A : AdmissibleExteriorFamily (sigmaStar p) F)
    (m : ℕ) (ℓ' : Fin m → ℝ) (hℓ' : ∀ j, 0 < ℓ' j) (δ' : ℝ) (hδ' : 0 < δ')
    (s : ℝ) (hs₁ : 1 / 2 < s) (hs₂ : s < 1 - 1 / p)
    (hcell : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ θ ∈ Kθ, ∀ (L : ℝ) (hL : 0 < L), 1 ≤ L → ∀ μ : Measure (SmoothPeriodic L),
      PR07Support.TiltLaw hp hb β hsc idx θ L hL μ → ∀ q : ℤ,
        (∫⁻ u, (∫⁻ x in Set.Icc (q : ℝ) ((q : ℝ) + 1), PositiveEnergy.energy p (s * p) b u x)
          ∂(μ.map (fun u : SmoothPeriodic L => u.val))) ≤ C) :
    ∃ (L₀ : ℝ) (ω₂ : ℝ → ℝ), ∀ (L : ℝ) (hL : 0 < L), L₀ ≤ L → ∀ o : ℝ,
      ∃ (hO : ∀ i : {z : (Fin m → ℝ) × Measure SmoothLocal //
            (∀ j k, j ≠ k → Disjoint
              (Metric.thickening δ' (Set.Ioo (z.1 j) (z.1 j + ℓ' j)))
              (Metric.thickening δ' (Set.Ioo (z.1 k) (z.1 k + ℓ' k)))) ∧
            (⋃ j, Metric.thickening δ' (Set.Ioo (z.1 j) (z.1 j + ℓ' j))) ⊆ Set.Ioo o (o + L) ∧
            z.2 ∈ {ν | ∃ μ : Measure (SmoothPeriodic L), IsProbabilityMeasure μ ∧
              (∃ θ ∈ Kθ, PR07Support.TiltLaw hp hb β hsc idx θ L hL μ) ∧ ν = μ.map (fun u : SmoothPeriodic L => u.val)}},
          IsProbabilityMeasure (i.1.2.map (targetTuple ℓ' i.1.1)))
        (hR : ∀ _i : {z : (Fin m → ℝ) × Measure SmoothLocal //
            (∀ j k, j ≠ k → Disjoint
              (Metric.thickening δ' (Set.Ioo (z.1 j) (z.1 j + ℓ' j)))
              (Metric.thickening δ' (Set.Ioo (z.1 k) (z.1 k + ℓ' k)))) ∧
            (⋃ j, Metric.thickening δ' (Set.Ioo (z.1 j) (z.1 j + ℓ' j))) ⊆ Set.Ioo o (o + L) ∧
            z.2 ∈ {ν | ∃ μ : Measure (SmoothPeriodic L), IsProbabilityMeasure μ ∧
              (∃ θ ∈ Kθ, PR07Support.TiltLaw hp hb β hsc idx θ L hL μ) ∧ ν = μ.map (fun u : SmoothPeriodic L => u.val)}},
          IsProbabilityMeasure (targetReference hp hb hsc ℓ')),
        NlsGge.Specification.SP05R1.uniformMutualACWithProbabilityProofs
          (fun i : {z : (Fin m → ℝ) × Measure SmoothLocal //
            (∀ j k, j ≠ k → Disjoint
              (Metric.thickening δ' (Set.Ioo (z.1 j) (z.1 j + ℓ' j)))
              (Metric.thickening δ' (Set.Ioo (z.1 k) (z.1 k + ℓ' k)))) ∧
            (⋃ j, Metric.thickening δ' (Set.Ioo (z.1 j) (z.1 j + ℓ' j))) ⊆ Set.Ioo o (o + L) ∧
            z.2 ∈ {ν | ∃ μ : Measure (SmoothPeriodic L), IsProbabilityMeasure μ ∧
              (∃ θ ∈ Kθ, PR07Support.TiltLaw hp hb β hsc idx θ L hL μ) ∧ ν = μ.map (fun u : SmoothPeriodic L => u.val)}} =>
            i.1.2.map (targetTuple ℓ' i.1.1))
          (fun _ => targetReference hp hb hsc ℓ') hO hR ω₂ :=
  NlsGge.Specification.SP05CanonP18.PR07C.canon_iii' hSP09 hp hb β hsc idx Θ Kθ hKθ F A m ℓ' hℓ' δ' hδ' s hs₁ hs₂
    (canonComb'_holds hp hb β hsc idx Kθ m ℓ' hℓ' δ' hδ' s hs₁) hcell

end NlsGge.Specification.SP05CanonP19.PR07C

end
end PR07C6
noncomputable section
open MeasureTheory


-- ===== INLINE p4-pr07/d29s7/PR07SupportWeakLimit.lean 0ca1b3108fe661d02953456924f117346e6585e4c9c761b38ba13cb6e7084257 =====

/-!
confirmed by the stage-7 reviewer): the line-law half of PR-07 (5) is obtained by WEAK-LIMIT PASSAGE from the
θ-uniform periodic modulus, not by a copy of the SP-05 line branch. Quantitative version of P1's
`P1SP06b.ac_of_eventual_modulus` (portmanteau on open/closed sets + outer/inner regularity of the fixed reference):
if `ν_k ⇒ P` and eventually `(ν_k)∘g⁻¹` has the two-sided modulus `md` against `Γ`, then `P∘g⁻¹` has the modulus
`md₂ t = md (min (2t) 1)` against `Γ`; `md ≤ md₂` on `[0,1]`, so `md₂` serves the periodic laws as well. -/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Specification.PR07Support

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open NlsGge.Probability

/-- the doubled modulus `t ↦ md (min (2t) 1)` -/
def dblMod (md : ℝ → ℝ) : ℝ → ℝ := fun t => md (min (2 * t) 1)

theorem isMutualACModulus_dblMod {md : ℝ → ℝ} (h : IsMutualACModulus md) : IsMutualACModulus (dblMod md) := by
  have hI : ∀ t ∈ Icc (0 : ℝ) 1, min (2 * t) 1 ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨le_min (by linarith [ht.1]) zero_le_one, min_le_right _ _⟩
  refine ⟨by intro a ha b hb hab; exact h.mono (hI a ha) (hI b hb) (min_le_min_right _ (by linarith)),
    fun t ht => h.mem _ (hI t ht), by simp [dblMod, h.zero], ?_⟩
  have hc : Tendsto (fun t : ℝ => min (2 * t) 1) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Continuous (fun t : ℝ => min (2 * t) 1) := (continuous_const.mul continuous_id).min continuous_const
      exact (this.tendsto' 0 0 (by norm_num)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact Set.mem_Ioi.2 (lt_min (by linarith [Set.mem_Ioi.1 ht]) one_pos)
  exact h.tendsto_zero.comp hc

theorem le_dblMod {md : ℝ → ℝ} (h : IsMutualACModulus md) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    md t ≤ dblMod md t :=
  h.mono ht ⟨le_min (by linarith [ht.1]) zero_le_one, min_le_right _ _⟩ (le_min (by linarith [ht.1]) ht.2)

/-- from `∀ η > 0, x ≤ md (min (t + η) 1)` to `x ≤ dblMod md t` (`t ∈ [0,1]`) -/
theorem le_dblMod_of_forall {md : ℝ → ℝ} (h : IsMutualACModulus md) {t x : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hx : ∀ η : ℝ, 0 < η → x ≤ md (min (t + η) 1)) : x ≤ dblMod md t := by
  rcases ht.1.eq_or_lt with h0 | hpos
  · subst h0
    have hlim : Tendsto (fun η : ℝ => md (min (0 + η) 1)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Tendsto (fun η : ℝ => min (0 + η) 1) (𝓝[>] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have : Continuous (fun η : ℝ => min (0 + η) 1) := (continuous_const.add continuous_id).min continuous_const
          exact (this.tendsto' 0 0 (by norm_num)).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with η hη
          exact Set.mem_Ioi.2 (lt_min (by linarith [Set.mem_Ioi.1 hη]) one_pos)
      exact h.tendsto_zero.comp hc
    have hx0 : x ≤ 0 := ge_of_tendsto hlim (by
      filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
      exact hx η hη)
    simpa [dblMod, h.zero] using hx0
  · show x ≤ md (min (2 * t) 1)
    rw [two_mul]
    exact hx t hpos

/-- **quantitative portmanteau transfer** of an eventual two-sided modulus to the weak limit. -/
theorem modulus_of_eventual_modulus {X W : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace.PseudoMetrizableSpace X]
    [TopologicalSpace W] [MeasurableSpace W] [BorelSpace W] [TopologicalSpace.PseudoMetrizableSpace W]
    {νs : ℕ → ProbabilityMeasure X} {P : ProbabilityMeasure X} (hlim : Tendsto νs atTop (𝓝 P))
    {g : X → W} (hg : Continuous g) (Γ : Measure W) [IsProbabilityMeasure Γ]
    {md : ℝ → ℝ} (hmd : IsMutualACModulus md)
    (h : ∀ᶠ k in atTop, ∀ D : Set W, MeasurableSet D →
      ((νs k : Measure X).map g).real D ≤ md (Γ.real D) ∧
        Γ.real D ≤ md (((νs k : Measure X).map g).real D)) :
    ∀ D : Set W, MeasurableSet D →
      ((P : Measure X).map g).real D ≤ dblMod md (Γ.real D) ∧
        Γ.real D ≤ dblMod md (((P : Measure X).map g).real D) := by
  have hgm : Measurable g := hg.measurable
  haveI : IsProbabilityMeasure ((P : Measure X).map g) :=
    (Measure.isProbabilityMeasure_map_iff hgm.aemeasurable).2 inferInstance
  intro D hD
  have hmap : ∀ (Q : Measure X) (S : Set W), MeasurableSet S → (Q.map g).real S = Q.real (g ⁻¹' S) :=
    fun Q S hS => map_measureReal_apply hgm hS
  refine ⟨le_dblMod_of_forall hmd ⟨measureReal_nonneg, measureReal_le_one⟩ fun η hη => ?_,
    le_dblMod_of_forall hmd ⟨measureReal_nonneg, measureReal_le_one⟩ fun η hη => ?_⟩
  · -- outer regularity of `Γ` and the open-set portmanteau inequality
    obtain ⟨O, hDO, hOo, hOlt⟩ := Set.exists_isOpen_lt_of_lt D (Γ D + ENNReal.ofReal η)
      (ENNReal.lt_add_right (measure_ne_top Γ D) (ENNReal.ofReal_pos.2 hη).ne')
    have hOr : Γ.real O ≤ min (Γ.real D + η) 1 := by
      refine le_min ?_ measureReal_le_one
      have := ENNReal.toReal_mono (by finiteness) hOlt.le
      rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hη.le,
        ← measureReal_def, ← measureReal_def] at this
      exact this
    have hmono : md (Γ.real O) ≤ md (min (Γ.real D + η) 1) :=
      hmd.mono ⟨measureReal_nonneg, measureReal_le_one⟩
        ⟨le_min (by linarith [measureReal_nonneg (μ := Γ) (s := D)]) zero_le_one, min_le_right _ _⟩ hOr
    have hmd0 : 0 ≤ md (Γ.real O) := (hmd.mem _ ⟨measureReal_nonneg, measureReal_le_one⟩).1
    have h1 := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim (hOo.preimage hg)
    have h2 : ∀ᶠ k in atTop, (νs k : Measure X) (g ⁻¹' O) ≤ ENNReal.ofReal (md (Γ.real O)) := by
      filter_upwards [h] with k hk
      have h3 := (hk O hOo.measurableSet).1
      rw [hmap _ _ hOo.measurableSet] at h3
      rw [← ofReal_measureReal (measure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal h3
    have hP : (P : Measure X) (g ⁻¹' D) ≤ ENNReal.ofReal (md (Γ.real O)) :=
      calc (P : Measure X) (g ⁻¹' D) ≤ (P : Measure X) (g ⁻¹' O) := measure_mono (Set.preimage_mono hDO)
        _ ≤ atTop.liminf fun k => (νs k : Measure X) (g ⁻¹' O) := h1
        _ ≤ ENNReal.ofReal (md (Γ.real O)) := liminf_le_of_frequently_le' h2.frequently
    rw [hmap _ _ hD]
    refine le_trans ?_ hmono
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hP
    rw [ENNReal.toReal_ofReal hmd0, ← measureReal_def] at this
    exact this
  · -- inner regularity of `Γ` by closed sets and the closed-set portmanteau inequality
    set s := ((P : Measure X).map g).real D with hs
    have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
    have hF : ∀ F, F ⊆ D → IsClosed F → Γ.real F ≤ md (min (s + η) 1) := by
      intro F hFD hFc
      have hls := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim (hFc.preimage hg)
      have hPF : (P : Measure X) (g ⁻¹' F) ≤ ENNReal.ofReal s := by
        rw [hs, hmap _ _ hD, ofReal_measureReal (measure_ne_top _ _)]
        exact measure_mono (Set.preimage_mono hFD)
      have hlt : atTop.limsup (fun k => (νs k : Measure X) (g ⁻¹' F)) < ENNReal.ofReal (s + η) :=
        (hls.trans hPF).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith [hs1.1])).2 (by linarith))
      have hev := eventually_lt_of_limsup_lt hlt
      obtain ⟨k, hk1, hk2⟩ := (hev.and h).exists
      have hkF : ((νs k : Measure X).map g).real F ≤ min (s + η) 1 := by
        refine le_min ?_ measureReal_le_one
        rw [hmap _ _ hFc.measurableSet]
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hk1.le
        rw [ENNReal.toReal_ofReal (by linarith [hs1.1]), ← measureReal_def] at this
        exact this
      exact (hk2 F hFc.measurableSet).2.trans (hmd.mono ⟨measureReal_nonneg, measureReal_le_one⟩
        ⟨le_min (by linarith [hs1.1]) zero_le_one, min_le_right _ _⟩ hkF)
    have hmd0 : 0 ≤ md (min (s + η) 1) :=
      (hmd.mem _ ⟨le_min (by linarith [hs1.1]) zero_le_one, min_le_right _ _⟩).1
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨F, hFD, hFc, hlt⟩ := hD.exists_isClosed_lt_add (measure_ne_top Γ D)
      (ε := ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε).ne'
    have := ENNReal.toReal_mono (by finiteness) hlt.le
    rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε.le,
      ← measureReal_def, ← measureReal_def] at this
    exact this.trans (by linarith [hF F hFD hFc])

end NlsGge.Specification.PR07Support


-- ===== INLINE p4-pr07/d29s7/PR07SupportPatchModulus.lean 87095d6c3dfe6d45a8859c7ebc26884732afb192d8266bcc26ca520284b1d321 =====

/-!
(d29s6 `canon_iii_tilted`, one target window) to the patch marginal against the FIXED S-Gaussian
`LocalGaussianReference(U, canonicalPatchPeriod U)`, for every bounded patch `U`, all `θ ∈ Kθ`, all `L ≥ L₀`, every
tilted circle law at `(θ, L)`; `md` and `L₀` are chosen from `U` BEFORE `θ` and `L`.
* `exists_pair_modulus`: two mutually absolutely continuous probability measures have a mutual-AC modulus
  (`ω(t) = max(sup{P D : Q D ≤ t}, sup{Q D : P D ≤ t})`; small at `0⁺` by the ε-δ form of AC via Radon–Nikodym).
* Transport by P1's `Clause1Proof` bridges (`P1SP06a.sp06a_patch_factor`, `sp06a_target_one`,
  `sp06a_reference_bridge`; inlined verbatim in the probe), `umac_map`, `umac_trans`.
Hypothesis `hcell` exactly as in d29s5d/d29s6 (discharged at PR-07 assembly from stage-2 `PR07U.cell_bound_of_charge`).
The line-law half of PR-07 (5) is stage 7b (weak-limit passage, route NOTE). -/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Specification.PR07Support

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open NlsGge.Probability

section PairModulus

variable {α : Type*} [MeasurableSpace α]

/-- ε-δ form of absolute continuity for probability measures -/
theorem real_lt_of_ac (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (h : P ≪ Q)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ D : Set α, Q.real D < δ → P.real D < ε := by
  obtain ⟨δ, hδ, hD⟩ := exists_pos_setLIntegral_lt_of_measure_lt (μ := Q) (Measure.lintegral_rnDeriv_lt_top P Q).ne
    (ε := ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε).ne'
  have hm : min δ 1 ≠ ⊤ := (min_le_right δ 1).trans_lt ENNReal.one_lt_top |>.ne
  have hm0 : 0 < min δ 1 := lt_min hδ one_pos
  refine ⟨(min δ 1).toReal, ENNReal.toReal_pos hm0.ne' hm, fun D hQ => ?_⟩
  have h1 : Q D < δ := by
    have : Q D < min δ 1 := by
      rw [← ofReal_measureReal (measure_ne_top Q D), ← ENNReal.ofReal_toReal hm]
      exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hm0.ne' hm)).2 hQ
    exact this.trans_le (min_le_left _ _)
  have h2 := hD D h1
  rw [Measure.setLIntegral_rnDeriv h D] at h2
  rwa [← ofReal_measureReal (measure_ne_top P D), ENNReal.ofReal_lt_ofReal_iff hε] at h2

/-- `sup {P D : D measurable, Q D ≤ t}` -/
def pairSup (P Q : Measure α) (t : ℝ) : ℝ :=
  sSup ((fun D => P.real D) '' {D : Set α | MeasurableSet D ∧ Q.real D ≤ t})

section
variable (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem pairSup_bdd (t : ℝ) :
    BddAbove ((fun D => P.real D) '' {D : Set α | MeasurableSet D ∧ Q.real D ≤ t}) :=
  ⟨1, by rintro _ ⟨D, -, rfl⟩; exact measureReal_le_one⟩

theorem pairSup_nonempty {t : ℝ} (ht : 0 ≤ t) :
    ((fun D => P.real D) '' {D : Set α | MeasurableSet D ∧ Q.real D ≤ t}).Nonempty :=
  ⟨_, ∅, ⟨MeasurableSet.empty, by simpa using ht⟩, rfl⟩

theorem pairSup_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ pairSup P Q t :=
  le_csSup_of_le (pairSup_bdd P Q t) ⟨∅, ⟨MeasurableSet.empty, by simpa using ht⟩, rfl⟩ (by simp)

theorem pairSup_le_one {t : ℝ} (ht : 0 ≤ t) : pairSup P Q t ≤ 1 :=
  csSup_le (pairSup_nonempty P Q ht) (by rintro _ ⟨D, -, rfl⟩; exact measureReal_le_one)

theorem le_pairSup {D : Set α} (hD : MeasurableSet D) : P.real D ≤ pairSup P Q (Q.real D) :=
  le_csSup (pairSup_bdd P Q _) ⟨D, ⟨hD, le_rfl⟩, rfl⟩

theorem pairSup_mono {t t' : ℝ} (ht : 0 ≤ t) (htt : t ≤ t') : pairSup P Q t ≤ pairSup P Q t' :=
  csSup_le_csSup (pairSup_bdd P Q t') (pairSup_nonempty P Q ht)
    (by rintro _ ⟨D, ⟨hD, hle⟩, rfl⟩; exact ⟨D, ⟨hD, hle.trans htt⟩, rfl⟩)

theorem pairSup_small (h : P ≪ Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t, 0 ≤ t → t < δ → pairSup P Q t ≤ ε := by
  obtain ⟨δ, hδ, hD⟩ := real_lt_of_ac P Q h hε
  refine ⟨δ, hδ, fun t ht htδ => csSup_le (pairSup_nonempty P Q ht) ?_⟩
  rintro _ ⟨D, ⟨-, hle⟩, rfl⟩
  exact (hD D (hle.trans_lt htδ)).le

theorem pairSup_zero (h : P ≪ Q) : pairSup P Q 0 = 0 := by
  refine le_antisymm (csSup_le (pairSup_nonempty P Q le_rfl) ?_) (pairSup_nonneg P Q le_rfl)
  rintro _ ⟨D, ⟨-, hle⟩, rfl⟩
  have hQ : Q D = 0 := by
    have h0 : Q.real D = 0 := le_antisymm hle measureReal_nonneg
    rwa [measureReal_eq_zero_iff (measure_ne_top Q D)] at h0
  simp [Measure.real, h hQ]

end

/-- two mutually absolutely continuous probability measures have a mutual-AC modulus -/
theorem exists_pair_modulus (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h₁ : P ≪ Q) (h₂ : Q ≪ P) : ∃ om : ℝ → ℝ, MutualACModulus P Q om := by
  refine ⟨fun t => max (pairSup P Q t) (pairSup Q P t), ⟨⟨?_, ?_, ?_, ?_⟩, fun _ D hD => ⟨?_, ?_⟩⟩⟩
  · intro a ha b _ hab
    exact max_le_max (pairSup_mono P Q ha.1 hab) (pairSup_mono Q P ha.1 hab)
  · intro t ht
    exact ⟨le_max_of_le_left (pairSup_nonneg P Q ht.1), max_le (pairSup_le_one P Q ht.1) (pairSup_le_one Q P ht.1)⟩
  · simp only [pairSup_zero P Q h₁, pairSup_zero Q P h₂, max_self]
  · rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ₁, hδ₁, h1⟩ := pairSup_small P Q h₁ (half_pos hε)
    obtain ⟨δ₂, hδ₂, h2⟩ := pairSup_small Q P h₂ (half_pos hε)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx hxd => ?_⟩
    have hx0 : (0 : ℝ) ≤ x := le_of_lt hx
    rw [Real.dist_eq, sub_zero] at hxd ⊢
    rw [abs_of_nonneg hx0] at hxd
    rw [abs_of_nonneg (le_max_of_le_left (pairSup_nonneg P Q hx0))]
    exact lt_of_le_of_lt (max_le (h1 x hx0 (hxd.trans_le (min_le_left _ _)))
      (h2 x hx0 (hxd.trans_le (min_le_right _ _)))) (half_lt_self hε)
  · exact (le_pairSup P Q hD).trans (le_max_left _ _)
  · exact (le_pairSup Q P hD).trans (le_max_right _ _)

end PairModulus

open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Specification
open NlsGge.Specification.SonnetBR3 NlsGge.Specification.SP05R1 NlsGge.Specification.SP05G9

/-- a bounded patch sits in one fixed window `(x, x + ℓ)` -/
theorem exists_window (U : TopologicalSpace.Opens ℝ) (hU : Bornology.IsBounded (U : Set ℝ)) :
    ∃ x ℓ : ℝ, 0 < ℓ ∧ shiftedOpen U (-x) ≤ fixedPatch ℓ := by
  obtain ⟨R, hR⟩ := hU.subset_closedBall 0
  refine ⟨-(|R| + 1), 2 * (|R| + 1), by positivity, fun z hz => ?_⟩
  have hz' : z - -(-(|R| + 1)) ∈ (U : Set ℝ) := hz
  have h := hR hz'
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at h
  have h1 := (abs_le.1 (h.trans (le_abs_self R)))
  change z ∈ Set.Ioo (0 : ℝ) (2 * (|R| + 1))
  constructor <;> linarith [h1.1, h1.2]

/-- **periodic half of PR-07 (5), D-29 form.** -/
theorem tilted_patch_modulus (hSP09 : NlsGge.Specification.SP05Cond.SP09Statement.{0, 0, 0, 0})
    {p b : ℝ} (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) {a₀ a₂ : ℝ}
    (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
    {nq : ℕ} (idx : Fin nq → ℕ) (Θ : ℝ) (Kθ : Set (Fin nq → ℝ)) (hKθ : ∀ θ ∈ Kθ, ∀ ℓ, |θ ℓ| ≤ Θ)
    {additional : ℕ → ExteriorChoice} (F : ExteriorFamily additional) (A : AdmissibleExteriorFamily (sigmaStar p) F)
    (s : ℝ) (hs₁ : 1 / 2 < s) (hs₂ : s < 1 - 1 / p)
    (hcell : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ θ ∈ Kθ, ∀ (L : ℝ) (hL : 0 < L), 1 ≤ L → ∀ μ : Measure (SmoothPeriodic L),
      PR07Support.TiltLaw hp hb β hsc idx θ L hL μ → ∀ q : ℤ,
        (∫⁻ u, (∫⁻ x in Set.Icc (q : ℝ) ((q : ℝ) + 1), PositiveEnergy.energy p (s * p) b u x)
          ∂(μ.map (fun u : SmoothPeriodic L => u.val))) ≤ C)
    (U : TopologicalSpace.Opens ℝ) (hU : Bornology.IsBounded (U : Set ℝ)) :
    ∃ (md : ℝ → ℝ) (L₀ : ℝ), IsMutualACModulus md ∧ ∀ θ ∈ Kθ, ∀ (L : ℝ) (hL : 0 < L), L₀ ≤ L →
      ∀ μ : Measure (SmoothPeriodic L), PR07Support.TiltLaw hp hb β hsc idx θ L hL μ →
        ∀ D : Set (SmoothField U), MeasurableSet D →
          (patchRestriction (μ.map Subtype.val) U).real D ≤
            md ((LocalGaussianReference p b hp hb (physicalCorrection β a₀ a₂) hsc U (canonicalPatchPeriod U)
              (canonicalPatchPeriod_pos U)).real D) ∧
          (LocalGaussianReference p b hp hb (physicalCorrection β a₀ a₂) hsc U (canonicalPatchPeriod U)
              (canonicalPatchPeriod_pos U)).real D ≤ md ((patchRestriction (μ.map Subtype.val) U).real D) := by
  classical
  obtain ⟨x, ℓ, hℓ, hsub⟩ := exists_window U hU
  set G := LocalGaussianReference p b hp hb (physicalCorrection β a₀ a₂) hsc U (canonicalPatchPeriod U)
    (canonicalPatchPeriod_pos U) with hG
  set Gℓ := (LocalGaussianReference p b hp hb (physicalCorrection β a₀ a₂) hsc (fixedPatch ℓ)
    (canonicalPatchPeriod (fixedPatch ℓ)) (canonicalPatchPeriod_pos (fixedPatch ℓ))).map
      (translateSmoothField (-x) hsub) with hGℓ
  have hT := SP05CanonP4b.measurable_translateSmoothField (-x) hsub
  haveI : IsProbabilityMeasure Gℓ := (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance
  obtain ⟨hac1, hac2⟩ := P1SP06a.sp06a_reference_bridge hp hb (physicalCorrection β a₀ a₂) hsc U x ℓ hℓ hsub
  obtain ⟨ω₃, hω₃⟩ := exists_pair_modulus Gℓ G hac1 hac2
  obtain ⟨L₃, ω₂, h3⟩ := NlsGge.Specification.SP05CanonP19.PR07C.canon_iii_tilted hSP09 hp hb β hsc idx Θ Kθ hKθ F A
    1 (fun _ => ℓ) (fun _ => hℓ) 1 one_pos s hs₁ hs₂ hcell
  have hω₃' := hω₃
  unfold MutualACModulus UniformMutualAC at hω₃'
  have hω₂ : IsMutualACModulus ω₂ := by
    obtain ⟨hO0, hR0, hU0⟩ := h3 (max L₃ 1) (lt_of_lt_of_le one_pos (le_max_right _ _)) (le_max_left _ _) 0
    dsimp only [NlsGge.Specification.SP05R1.uniformMutualACWithProbabilityProofs, UniformMutualAC] at hU0
    exact hU0.1
  refine ⟨compMod ω₂ ω₃, max L₃ (ℓ + 4), isMutualACModulus_compMod hω₂ hω₃'.1,
    fun θ hθ L hL hLL μ hcan D hD => ?_⟩
  have hL3 : L₃ ≤ L := (le_max_left _ _).trans hLL
  have hLℓ : ℓ + 4 ≤ L := (le_max_right _ _).trans hLL
  obtain ⟨hOm, hRm, hUm⟩ := h3 L hL hL3 (x - 2)
  dsimp only [NlsGge.Specification.SP05R1.uniformMutualACWithProbabilityProofs, UniformMutualAC] at hUm
  -- the window map `g : f ↦ τ_{-x} (f 0)` and its identities
  let g : (∀ j : Fin 1, SmoothField (fixedPatch ((fun _ : Fin 1 => ℓ) j))) → SmoothField U :=
    fun f => translateSmoothField (-x) hsub (f 0)
  have hg : Measurable g := hT.comp (measurable_pi_apply 0)
  have hrt : Measurable (fun u : SmoothLocal =>
      SmoothField.restrict (le_top : fixedPatch ℓ ≤ ⊤) (SmoothField.translate x u)) :=
    (smooth_structure_maps_measurable.1 (le_top : fixedPatch ℓ ≤ ⊤)).comp
      (smooth_structure_maps_measurable.2.2.1 x)
  have e1 : patchRestriction (μ.map Subtype.val) U =
      ((μ.map Subtype.val).map (targetTuple (fun _ : Fin 1 => ℓ) (fun _ : Fin 1 => x))).map g := by
    rw [P1SP06a.sp06a_patch_factor U x ℓ hsub, Measure.map_map hT hrt,
      Measure.map_map hg (SP05CanonP14.measurable_targetTuple' _ _)]
    rfl
  have e2 : (targetReference hp hb hsc (fun _ : Fin 1 => ℓ)).map g = Gℓ := by
    rw [hGℓ, ← P1SP06a.sp06a_target_one hp hb hsc ℓ, Measure.map_map hT (measurable_pi_apply 0)]
    rfl
  have hmem : μ.map Subtype.val ∈ {ν | ∃ μ' : Measure (SmoothPeriodic L), IsProbabilityMeasure μ' ∧
      (∃ θ ∈ Kθ, PR07Support.TiltLaw hp hb β hsc idx θ L hL μ') ∧
      ν = μ'.map (fun u : SmoothPeriodic L => u.val)} := ⟨μ, hcan.1, ⟨θ, hθ, hcan⟩, rfl⟩
  have hunion : (⋃ j : Fin 1, Metric.thickening 1 (Set.Ioo ((fun _ : Fin 1 => x) j)
      ((fun _ : Fin 1 => x) j + (fun _ : Fin 1 => ℓ) j))) ⊆ Set.Ioo (x - 2) (x - 2 + L) := by
    intro y hy
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hy
    obtain ⟨w, hw, hd⟩ := Metric.mem_thickening_iff.1 hj
    have hw' : x < w ∧ w < x + ℓ := hw
    rw [Real.dist_eq, abs_lt] at hd
    exact ⟨by linarith [hw'.1, hd.1], by linarith [hw'.2, hd.2]⟩
  obtain ⟨a1, a2⟩ := hUm.2 ⟨((fun _ : Fin 1 => x), μ.map Subtype.val),
    fun j k hjk => absurd (Subsingleton.elim j k) hjk, hunion, hmem⟩ (g ⁻¹' D) (hg hD)
  have c1 : ((μ.map Subtype.val).map (targetTuple (fun _ : Fin 1 => ℓ) (fun _ : Fin 1 => x))).real (g ⁻¹' D) =
      (patchRestriction (μ.map Subtype.val) U).real D := by
    rw [e1, map_measureReal_apply hg hD]
  have c2 : (targetReference hp hb hsc (fun _ : Fin 1 => ℓ)).real (g ⁻¹' D) = Gℓ.real D := by
    rw [← e2, map_measureReal_apply hg hD]
  have b1 : (patchRestriction (μ.map Subtype.val) U).real D ≤ ω₂ (Gℓ.real D) := by
    rw [← c1, ← c2]; exact a1
  have b2 : Gℓ.real D ≤ ω₂ ((patchRestriction (μ.map Subtype.val) U).real D) := by
    rw [← c1, ← c2]; exact a2
  obtain ⟨d1, d2⟩ := hω₃'.2 () D hD
  haveI : IsProbabilityMeasure (μ.map Subtype.val) := by
    haveI := hcan.1
    exact (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure (patchRestriction (μ.map Subtype.val) U) := by
    unfold patchRestriction
    exact (Measure.isProbabilityMeasure_map_iff (SmoothField.continuous_restrict _).measurable.aemeasurable).2
      inferInstance
  have i1 : Gℓ.real D ∈ Set.Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  have i2 : G.real D ∈ Set.Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  have i3 : (patchRestriction (μ.map Subtype.val) U).real D ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨measureReal_nonneg, measureReal_le_one⟩
  refine ⟨?_, ?_⟩
  · refine b1.trans ((hω₂.mono i1 (hω₃'.1.mem _ i2) d1).trans (le_max_left _ _))
  · refine d2.trans ((hω₃'.1.mono i1 (hω₂.mem _ i3) b2).trans (le_max_right _ _))

end NlsGge.Specification.PR07Support


-- ===== p12-pr07: close the 12 anonymous sections left open by the D-29 chain, then the wrapper =====
end
end
end
end
end
end
end
end
end
end
end
end
end P12D29ChainWrap
