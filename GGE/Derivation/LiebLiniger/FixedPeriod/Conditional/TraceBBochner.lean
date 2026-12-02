import LiebLiniger.FixedPeriod.Conditional.TraceBTrace
import LiebLiniger.FixedPeriod.Conditional.TraceBMeasurable

/-!
# TRACEB (L part, steps 11-13, 31-32): the positive Bochner integral of the physical rank-one tensor

SUPPORT-ONLY.  For a measure `ν` and a strongly measurable field `u : α → L²(μ)` with integrable
moment `‖u‖^(2*k)`, the physical rank-one lift `a ↦ |u_a^{⊗k}⟩⟨u_a^{⊗k}|` is Bochner integrable in the
quotient trace-class space, and its integral `T` satisfies `τ(T) = ∫ ‖u‖^(2*k)` and
`‖T‖₁ = ∫ ‖u‖^(2*k)` (equality needs the exact trace: the triangle inequality alone gives `≤`).
On a probability measure with `‖u‖² = M` almost everywhere both equal `M^k`.  The operator image
`J T` is positive.
-/

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory
open LiebLiniger.FixedPeriod.Quantum
open scoped ComplexConjugate

section Generic

variable {α : Type*} [MeasurableSpace α] {ν : Measure α}
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- TRACEB-31 (generic exact norm).  If `R` is a.e. strongly measurable, `‖R a‖ = r a` and
`τ (R a) = r a` a.e. with `r` integrable, then `R` is Bochner integrable, the exact trace of the
integral is `∫ r` and so is its trace norm. -/
theorem LLFPB6_bochner_exact_norm (R : α → LLFPB6_TraceClass K) (r : α → ℝ)
    (hR : AEStronglyMeasurable R ν) (hr : Integrable r ν)
    (hnorm : ∀ᵐ a ∂ν, ‖R a‖ = r a) (htr : ∀ᵐ a ∂ν, LLFPB6_trace (R a) = (r a : ℂ)) :
    Integrable R ν ∧ LLFPB6_trace (∫ a, R a ∂ν) = ((∫ a, r a ∂ν : ℝ) : ℂ) ∧
      ‖∫ a, R a ∂ν‖ = ∫ a, r a ∂ν := by
  have hint : Integrable R ν :=
    hr.mono' hR (by filter_upwards [hnorm] with a ha; rw [ha])
  have h1 : LLFPB6_trace (∫ a, R a ∂ν) = ((∫ a, r a ∂ν : ℝ) : ℂ) := by
    rw [← ContinuousLinearMap.integral_comp_comm LLFPB6_trace hint]
    rw [← integral_complex_ofReal]
    exact integral_congr_ae htr
  have hrnn : 0 ≤ ∫ a, r a ∂ν := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hnorm] with a ha
    rw [← ha]
    exact norm_nonneg _
  have h2 : ‖∫ a, R a ∂ν‖ ≤ ∫ a, r a ∂ν := by
    calc ‖∫ a, R a ∂ν‖ ≤ ∫ a, ‖R a‖ ∂ν := norm_integral_le_integral_norm R
      _ = ∫ a, r a ∂ν := integral_congr_ae hnorm
  have h3 : ∫ a, r a ∂ν ≤ ‖∫ a, R a ∂ν‖ := by
    have := (LLFPB6_trace (H := K)).le_opNorm (∫ a, R a ∂ν)
    rw [h1, Complex.norm_real, Real.norm_of_nonneg hrnn] at this
    exact this.trans (mul_le_of_le_one_left (norm_nonneg _) LLFPB6_trace_norm_le)
  exact ⟨hint, h1, le_antisymm h2 h3⟩

end Generic

section Physical

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  {α : Type*} [MeasurableSpace α] (ν : Measure α)

theorem LLFPB6_physicalTC_trace (k : ℕ) (u : Lp ℂ 2 μ) :
    LLFPB6_trace (LLFPB6_physicalTC μ k u) = ((‖u‖ ^ (2 * k) : ℝ) : ℂ) := by
  unfold LLFPB6_physicalTC
  rw [LLFPB6_trace_tcRankOne, inner_self_eq_norm_sq_to_K,
    RankOneTensor.pureSymmetricTensor_norm]
  push_cast
  rw [← pow_mul, mul_comm]
  rfl

/-- Q6-006 core: integrability, exact trace and exact trace norm of the physical rank-one integral. -/
theorem LLFPB6_physicalTC_bochner (k : ℕ) (hk : 1 ≤ k)
    (u : α → Lp ℂ 2 μ) (hu : StronglyMeasurable u)
    (hmom : Integrable (fun a => ‖u a‖ ^ (2 * k)) ν) :
    Integrable (fun a => LLFPB6_physicalTC μ k (u a)) ν ∧
      LLFPB6_trace (H := SymmetricSector μ k) (∫ a, LLFPB6_physicalTC μ k (u a) ∂ν) =
        ((∫ a, ‖u a‖ ^ (2 * k) ∂ν : ℝ) : ℂ) ∧
      ‖∫ a, LLFPB6_physicalTC μ k (u a) ∂ν‖ = ∫ a, ‖u a‖ ^ (2 * k) ∂ν := by
  have hR : AEStronglyMeasurable (fun a => LLFPB6_physicalTC μ k (u a)) ν :=
    (LLFPB6_physicalRankOne_stronglyMeasurable μ k hk u hu).aestronglyMeasurable
  have hn : ∀ᵐ a ∂ν, ‖LLFPB6_physicalTC μ k (u a)‖ = ‖u a‖ ^ (2 * k) :=
    Filter.Eventually.of_forall (fun a => LLFPB6_physicalTC_norm μ k (u a))
  have ht : ∀ᵐ a ∂ν, LLFPB6_trace (LLFPB6_physicalTC μ k (u a)) = ((‖u a‖ ^ (2 * k) : ℝ) : ℂ) :=
    Filter.Eventually.of_forall (fun a => LLFPB6_physicalTC_trace μ k (u a))
  exact LLFPB6_bochner_exact_norm (K := SymmetricSector μ k) (ν := ν)
    (fun a => LLFPB6_physicalTC μ k (u a)) (fun a => ‖u a‖ ^ (2 * k)) hR hmom hn ht

/-- Same, with the moment named. -/
theorem LLFPB6_physicalTC_bochner_of_moment (k : ℕ) (hk : 1 ≤ k)
    (u : α → Lp ℂ 2 μ) (hu : StronglyMeasurable u)
    (hmom : Integrable (fun a => ‖u a‖ ^ (2 * k)) ν) (m : ℝ)
    (hm : ∫ a, ‖u a‖ ^ (2 * k) ∂ν = m) :
    Integrable (fun a => LLFPB6_physicalTC μ k (u a)) ν ∧
      LLFPB6_trace (H := SymmetricSector μ k) (∫ a, LLFPB6_physicalTC μ k (u a) ∂ν) = (m : ℂ) ∧
      ‖∫ a, LLFPB6_physicalTC μ k (u a) ∂ν‖ = m := by
  subst hm
  exact LLFPB6_physicalTC_bochner μ ν k hk u hu hmom

/-- On a probability measure with `‖u‖² = M` almost everywhere: trace and trace norm are `M^k`. -/
theorem LLFPB6_physicalTC_bochner_sphere [IsProbabilityMeasure ν] (k : ℕ) (hk : 1 ≤ k)
    (u : α → Lp ℂ 2 μ) (hu : StronglyMeasurable u) (M : ℝ)
    (hM : ∀ᵐ a ∂ν, ‖u a‖ ^ 2 = M) :
    Integrable (fun a => LLFPB6_physicalTC μ k (u a)) ν ∧
      LLFPB6_trace (H := SymmetricSector μ k) (∫ a, LLFPB6_physicalTC μ k (u a) ∂ν) =
        ((M ^ k : ℝ) : ℂ) ∧
      ‖∫ a, LLFPB6_physicalTC μ k (u a) ∂ν‖ = M ^ k := by
  have hae : ∀ᵐ a ∂ν, ‖u a‖ ^ (2 * k) = M ^ k := by
    filter_upwards [hM] with a ha
    rw [pow_mul, ha]
  have hmom : Integrable (fun a => ‖u a‖ ^ (2 * k)) ν :=
    (integrable_const (M ^ k)).congr (hae.mono fun a ha => ha.symm)
  have hint : ∫ a, ‖u a‖ ^ (2 * k) ∂ν = M ^ k := by
    rw [integral_congr_ae hae]
    simp
  exact LLFPB6_physicalTC_bochner_of_moment μ ν k hk u hu hmom (M ^ k) hint

end Physical

end LiebLiniger.FixedPeriod.Conditional
