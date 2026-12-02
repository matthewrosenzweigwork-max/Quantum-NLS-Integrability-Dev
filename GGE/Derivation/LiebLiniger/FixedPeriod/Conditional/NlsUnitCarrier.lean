import LiebLiniger.FixedPeriod.Conditional.NlsUnit
import NlsGge.Atomic.G6.G6014

/-! The same physical inverse on the genuine square-summable coordinate carrier. -/

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology BigOperators BoundedContinuousFunction
open NlsGge.Pilot NlsGge.Measure NlsGge.Weights NlsGge.Sobolev38
open NlsGge.Birkhoff NlsGge.HierarchyRiccati.Core NlsGge.GKDefinitionDesign
open NlsGge.ThirdConsultation NlsGge.ThirdConsultation.Common

namespace LiebLiniger.FixedPeriod.Conditional.NlsUnit

-- The genuine h⁰ carrier carries its norm Borel sigma algebra.
local instance : MeasurableSpace NlsGge.GK38.Lib.L2Z := borel _
local instance : BorelSpace NlsGge.GK38.Lib.L2Z := ⟨rfl⟩

/-- The source's raw-coordinate lift, expressed using the actual inverse pair.
`unitCoordinateLift_eq` identifies its entire body with the source's h⁰ branch. -/
def unitCoordinateLift (z : ℤ → ℂ) : NlsGge.GK38.Lib.L2Z :=
  actualPhi (I.physicalOfSequence z)

open scoped Classical in
theorem unitCoordinateLift_eq (z : ℤ → ℂ) :
    unitCoordinateLift z = if h : Memℓp z 2 then ⟨z, h⟩ else 0 :=
  G6013.2.2.2.2.2 _

theorem measurable_unitCoordinateLift : Measurable unitCoordinateLift := by
  have hphi : Continuous actualPhi :=
    continuous_iff_continuousAt.mpr fun u => (G6014.2.2.1 u (Set.mem_univ u)).continuousAt
  have hinv : Measurable I.physicalOfSequence := by
    have heq : I.physicalOfSequence = PDE.actualBirkhoffTop38.cleanΦinv :=
      funext fun z => (I.actual_inverse_eq_physicalOfSequence z).symm
    rw [heq]
    exact PDE.actualBirkhoffTop38.measurable_cleanΦinv
  exact hphi.measurable.comp hinv

/-- The carrier lift keeps the original coordinates almost everywhere under
both the free Gaussian and its normalized Gibbs density. -/
theorem unitCoordinateLift_ae {lo up : ℝ} (c : BoundedCoefficients lo up) :
    (fun z => (unitCoordinateLift z : ℤ → ℂ)) =ᵐ[fullWeightSequenceGaussian c.val] id ∧
    (fun z => (unitCoordinateLift z : ℤ → ℂ)) =ᵐ[unitWeightedGaussianRaw c] id := by
  have hfree : (fun z => (unitCoordinateLift z : ℤ → ℂ))
      =ᵐ[fullWeightSequenceGaussian c.val] id := by
    filter_upwards [ae_mem_Omega038 lo up c.val c.property.1
      (coef_bound38 c) (coef_upper38 c)] with z hz
    have hmem : Memℓp z 2 := (mem_seqSobolev38_zero_iff z).1
      ((mem_seqSobolev38_natCast_zero_iff z).1
        (BirkhoffTop38.mem_seqSobolev38_of_Omega038 c.val hz 0))
    rw [unitCoordinateLift_eq, dite_eq_left hmem]
    rfl
  refine ⟨hfree, ?_⟩
  have hac : unitWeightedGaussianRaw c ≪ fullWeightSequenceGaussian c.val := by
    rw [unitWeightedGaussianRaw_density]
    exact withDensity_absolutelyContinuous _ _
  exact hac.ae_eq hfree

/-- The I weighted Gaussian lifted to h⁰, with the source lift fixed above. -/
def unitWeightedGaussian {lo up : ℝ} (c : BoundedCoefficients lo up) :
    Measure NlsGge.GK38.Lib.L2Z :=
  (unitWeightedGaussianRaw c).map unitCoordinateLift

/-- The physical limiting law uses the literal inverse `Common.actualPhiInv`. -/
theorem unitTargetLawL2_eq_actual_inverse {lo up : ℝ} (c : BoundedCoefficients lo up) :
    unitTargetLawL2 c = Measure.map actualPhiInv (unitWeightedGaussian c) := by
  have hinv : Continuous actualPhiInv :=
    continuous_iff_continuousAt.mpr fun z =>
      (G6014.2.2.2.1 z (Set.mem_univ z)).continuousAt
  rw [unitWeightedGaussian, Measure.map_map hinv.measurable measurable_unitCoordinateLift]
  have heq : actualPhiInv ∘ unitCoordinateLift = I.physicalOfSequence :=
    funext fun z => G6013.2.2.2.2.1 (I.physicalOfSequence z)
  rw [heq]
  rfl

/-- Unit-period full-energy Fourier convergence, with the same physical inverse.
No abstract Birkhoff/smoothing provider is assumed. This supporting theorem uses
NLS's physical/Sobolev carriers; the LLFP consumer interface is still proposed. -/
theorem unit_full_weight_limit {lo up : ℝ} (c : BoundedCoefficients lo up) :
    0 < unitTargetZ c ∧
    Tendsto (unitRelativeZ c) atTop (𝓝 (unitTargetZ c)) ∧
    (∀ r : ℝ, 0 ≤ r → ∀ F : UnitSobolev r →ᵇ ℝ,
      Tendsto (fun N => ∫ u, F u ∂unitFourierLaw c r N) atTop
        (𝓝 (∫ u, F u ∂unitTargetLaw c r))) ∧
    unitTargetLawL2 c = Measure.map actualPhiInv (unitWeightedGaussian c) :=
  ⟨(unit_normalizers c).1, (unit_normalizers c).2.1,
    unit_weak_all_fixedSobolev c, unitTargetLawL2_eq_actual_inverse c⟩

end LiebLiniger.FixedPeriod.Conditional.NlsUnit
