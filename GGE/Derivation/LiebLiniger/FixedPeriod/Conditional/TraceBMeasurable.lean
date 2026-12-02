import LiebLiniger.FixedPeriod.Conditional.TraceBRankOne
import LiebLiniger.FixedPeriod.Atomic.Q6.LLFP_Q6_005CFC

/-!
# TRACEB (M part, steps 9-10): strong measurability of trace-class-valued maps

SUPPORT-ONLY.  (i) A map factoring through a countable discrete label set is strongly measurable
into any normed space (no separability assumption on the target).  (ii) The ACTUAL physical
rank-one tensor `u ↦ |u^{⊗k}⟩⟨u^{⊗k}|` (the repository's `pureSymmetricTensor` on the closed
symmetric sector) lifted to the quotient trace-class space is continuous, hence strongly measurable
along every strongly measurable field `u : α → L²(μ)`.  Its operator image is the repository's
`RankOneTensor.physicalRankOneTensor` and its quotient norm is `‖u‖ ^ (2*k)`.
-/

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Filter
open scoped Topology
open LiebLiniger.FixedPeriod.Quantum

/-- TRACEB-09: countable discrete factorization gives strong measurability. -/
theorem LLFPB6_stronglyMeasurable_countable_factor
    {α β F : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Countable β] [MeasurableSingletonClass β]
    [NormedAddCommGroup F] (g : α → β) (hg : Measurable g) (f : β → F) :
    StronglyMeasurable (fun a => f (g a)) := by
  let _ : MeasurableSpace F := borel F
  have _ : BorelSpace F := ⟨rfl⟩
  have hmeas : Measurable (fun a => f (g a)) := (measurable_of_countable f).comp hg
  have hsep : TopologicalSpace.IsSeparable (Set.range (fun a => f (g a))) :=
    ((Set.countable_range f).isSeparable).mono (by
      rintro _ ⟨a, rfl⟩
      exact ⟨g a, rfl⟩)
  exact stronglyMeasurable_iff_measurable_separable.2 ⟨hmeas, hsep⟩

/-- Generic form (plain Hilbert space, no sector instances): the diagonal rank-one lift of a
continuous map is continuous. -/
theorem LLFPB6_tcRankOne_self_comp_continuous
    {E K : Type*} [TopologicalSpace E] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {T : E → K} (hT : Continuous T) :
    Continuous (fun e => LLFPB6_tcRankOne (T e) (T e)) :=
  LLFPB6_tcRankOne_continuous.comp (hT.prodMk hT)

section Physical

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]

theorem LLFPB6_pureSymmetricTensor_continuous (k : ℕ) (hk : 1 ≤ k) :
    Continuous (fun u : Lp ℂ 2 μ => pureSymmetricTensor μ k u) := by
  rw [continuous_iff_continuousAt]
  intro v
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _)
    (fun u => RankOneTensor.pureSymmetricTensor_norm_sub_le μ k hk u v) ?_
  have hc : Continuous (fun u : Lp ℂ 2 μ =>
      (k : ℝ) * max ‖u‖ ‖v‖ ^ (k - 1) * ‖u - v‖) := by
    fun_prop
  simpa using hc.tendsto v

/-- The lifted physical rank-one tensor, as a function of the field. -/
def LLFPB6_physicalTC (k : ℕ) (u : Lp ℂ 2 μ) : LLFPB6_TraceClass (SymmetricSector μ k) :=
  LLFPB6_tcRankOne (pureSymmetricTensor μ k u) (pureSymmetricTensor μ k u)

theorem LLFPB6_physicalTC_continuous (k : ℕ) (hk : 1 ≤ k) :
    Continuous (LLFPB6_physicalTC μ k) := by
  exact LLFPB6_tcRankOne_self_comp_continuous (K := SymmetricSector μ k)
    (LLFPB6_pureSymmetricTensor_continuous μ k hk)

/-- TRACEB-10. -/
theorem LLFPB6_physicalRankOne_stronglyMeasurable
    {α : Type*} [MeasurableSpace α] (k : ℕ) (hk : 1 ≤ k)
    (u : α → Lp ℂ 2 μ) (hu : StronglyMeasurable u) :
    StronglyMeasurable (fun a => LLFPB6_physicalTC μ k (u a)) :=
  (LLFPB6_physicalTC_continuous μ k hk).comp_stronglyMeasurable hu

/-- The operator image of the lift is the repository's `physicalRankOneTensor`. -/
theorem LLFPB6_physicalTC_toOperator (k : ℕ) (u : Lp ℂ 2 μ) :
    LLFPB6_toOperator (LLFPB6_physicalTC μ k u) = RankOneTensor.physicalRankOneTensor μ k u :=
  LLFPB6_tcRankOne_toOperator _ _

/-- The quotient norm of the lift is `‖u‖ ^ (2*k)`: no factorial, no normalization. -/
theorem LLFPB6_physicalTC_norm (k : ℕ) (u : Lp ℂ 2 μ) :
    ‖LLFPB6_physicalTC μ k u‖ = ‖u‖ ^ (2 * k) := by
  unfold LLFPB6_physicalTC
  rw [LLFPB6_tcRankOne_norm, RankOneTensor.pureSymmetricTensor_norm, ← pow_add, two_mul]

end Physical

end LiebLiniger.FixedPeriod.Conditional
