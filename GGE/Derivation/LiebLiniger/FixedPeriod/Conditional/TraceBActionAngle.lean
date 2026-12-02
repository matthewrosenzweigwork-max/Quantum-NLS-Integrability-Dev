import LiebLiniger.FixedPeriod.Conditional.TraceBMeasurable
import Mathlib.MeasureTheory.Group.Circle

/-!
# TRACEB (M part): the action-angle coordinate field is strongly measurable into `ℓ²(ℤ)`

SUPPORT-ONLY, provider-free.  For a finite-mass action `E : ℤ → ℝ` (`E ≥ 0`, `Summable E`), a phase
family `θ : ℤ → Circle` and a bijection `σ` of the index set (the source's reflection
`n ↦ -n` is `σ = Equiv.neg ℤ`: the amplitude at Birkhoff index `n = -m` is `sqrt (E m) * exp (i θ_{-m})`,
the phase being indexed by the Birkhoff index itself), the coordinate sequence
`z_n = sqrt (E (σ n)) * θ n` lies in `ℓ²(ℤ)`, and `(E, θ) ↦ z` is strongly measurable along every
pair of measurable maps `E : α → (ℤ → ℝ)`, `θ : α → (ℤ → Circle)` with finite mass: the finite
truncations are measurable, and the squared `ℓ²` error is the omitted action mass, which tends to zero.
No joint or inverse Birkhoff map appears here; the composition with a continuous `ℓ² → L²` map
(the inverse Birkhoff map) and the rank-one tensor lift is `LLFPB6_actionAngle_physicalTC_stronglyMeasurable`.
-/

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Filter
open scoped Topology ENNReal

/-- Finite-mass action carrier: nonnegative and summable. -/
def LLFPB6_FiniteMass : Set (ℤ → ℝ) := {E | (∀ m, 0 ≤ E m) ∧ Summable E}

theorem LLFPCond_aux_TB_aa_memℓp (σ : ℤ ≃ ℤ) (E : ℤ → ℝ) (θ : ℤ → Circle)
    (hE : E ∈ LLFPB6_FiniteMass) :
    Memℓp (fun n : ℤ => ((Real.sqrt (E (σ n)) : ℝ) : ℂ) * ((θ n : Circle) : ℂ)) 2 := by
  refine memℓp_gen ?_
  have hs : Summable (fun n : ℤ => E (σ n)) := (σ.summable_iff).2 hE.2
  refine hs.congr (fun n => ?_)
  rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, ENNReal.toReal_ofNat,
    Real.rpow_two, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hE.1 _)]

/-- The coordinate sequence as an element of `ℓ²(ℤ; ℂ)`. -/
def LLFPB6_actionAngleCoord (σ : ℤ ≃ ℤ) (E : ℤ → ℝ) (θ : ℤ → Circle)
    (hE : E ∈ LLFPB6_FiniteMass) : lp (fun _ : ℤ => ℂ) 2 :=
  ⟨_, LLFPCond_aux_TB_aa_memℓp σ E θ hE⟩

theorem LLFPB6_actionAngleCoord_apply (σ : ℤ ≃ ℤ) (E : ℤ → ℝ) (θ : ℤ → Circle)
    (hE : E ∈ LLFPB6_FiniteMass) (n : ℤ) :
    LLFPB6_actionAngleCoord σ E θ hE n =
      ((Real.sqrt (E (σ n)) : ℝ) : ℂ) * ((θ n : Circle) : ℂ) := rfl

/-- Squared coordinate modulus is the action. -/
theorem LLFPB6_actionAngleCoord_norm_sq_apply (σ : ℤ ≃ ℤ) (E : ℤ → ℝ) (θ : ℤ → Circle)
    (hE : E ∈ LLFPB6_FiniteMass) (n : ℤ) :
    ‖LLFPB6_actionAngleCoord σ E θ hE n‖ ^ 2 = E (σ n) := by
  rw [LLFPB6_actionAngleCoord_apply, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hE.1 _)]

/-- Mass Parseval: `‖z‖² = ∑ E`. -/
theorem LLFPB6_actionAngleCoord_norm_sq (σ : ℤ ≃ ℤ) (E : ℤ → ℝ) (θ : ℤ → Circle)
    (hE : E ∈ LLFPB6_FiniteMass) :
    ‖LLFPB6_actionAngleCoord σ E θ hE‖ ^ 2 = ∑' m, E m := by
  have h := lp.hasSum_norm (p := (2 : ℝ≥0∞)) (by norm_num) (LLFPB6_actionAngleCoord σ E θ hE)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  have h2 : HasSum (fun n : ℤ => E (σ n)) (‖LLFPB6_actionAngleCoord σ E θ hE‖ ^ 2) := by
    convert h using 1
    funext n
    exact (LLFPB6_actionAngleCoord_norm_sq_apply σ E θ hE n).symm
  exact ((σ.hasSum_iff (f := E)).1 h2).tsum_eq.symm

theorem LLFPCond_aux_TB_aa_icc_tendsto :
    Tendsto (fun N : ℕ => Finset.Icc (-(N : ℤ)) (N : ℤ)) atTop atTop := by
  refine tendsto_atTop_finset_of_monotone (fun a b hab => ?_) (fun x => ?_)
  · exact Finset.Icc_subset_Icc (by simpa using hab) (by exact_mod_cast hab)
  · refine ⟨x.natAbs, Finset.mem_Icc.2 ⟨?_, ?_⟩⟩ <;> omega

/-- The action-angle coordinate field is strongly measurable into `ℓ²(ℤ)`. -/
theorem LLFPB6_actionAngleCoord_stronglyMeasurable
    {α : Type*} [MeasurableSpace α] (σ : ℤ ≃ ℤ)
    (E : α → ℤ → ℝ) (θ : α → ℤ → Circle) (hEm : Measurable E) (hθm : Measurable θ)
    (hE : ∀ a, E a ∈ LLFPB6_FiniteMass) :
    StronglyMeasurable (fun a => LLFPB6_actionAngleCoord σ (E a) (θ a) (hE a)) := by
  set z : α → lp (fun _ : ℤ => ℂ) 2 := fun a => LLFPB6_actionAngleCoord σ (E a) (θ a) (hE a)
    with hz
  have hcoord : ∀ n : ℤ, Measurable (fun a => z a n) := by
    intro n
    have h1 : Measurable fun a => (E a) (σ n) := (measurable_pi_apply _).comp hEm
    have h2 : Measurable fun a => (θ a) n := (measurable_pi_apply _).comp hθm
    have h3 : Measurable fun a => ((Real.sqrt ((E a) (σ n)) : ℝ) : ℂ) :=
      Complex.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp h1)
    have h4 : Measurable fun a => (((θ a) n : Circle) : ℂ) :=
      (Continuous.measurable (by fun_prop)).comp h2
    exact h3.mul h4
  let zN : ℕ → α → lp (fun _ : ℤ => ℂ) 2 :=
    fun N a => ∑ i ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), lp.single 2 i (z a i)
  have hzN : ∀ N, StronglyMeasurable (zN N) := by
    intro N
    refine Finset.stronglyMeasurable_fun_sum _ (fun i _ => ?_)
    exact (lp.isometry_single (E := fun _ : ℤ => ℂ) (p := 2) i).continuous.comp_stronglyMeasurable
      (hcoord i).stronglyMeasurable
  refine stronglyMeasurable_of_tendsto atTop hzN (tendsto_pi_nhds.2 fun a => ?_)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsum := (lp.hasSum_norm (p := (2 : ℝ≥0∞)) (by norm_num) (z a))
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hsum
  have hpart : Tendsto (fun N : ℕ => ∑ i ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖z a i‖ ^ 2) atTop
      (𝓝 (‖z a‖ ^ 2)) :=
    (by simpa [HasSum] using hsum : Tendsto (fun s : Finset ℤ => ∑ i ∈ s, ‖z a i‖ ^ 2) atTop
      (𝓝 (‖z a‖ ^ 2))).comp LLFPCond_aux_TB_aa_icc_tendsto
  have key : Tendsto (fun N : ℕ => ‖z a - zN N a‖ ^ 2) atTop (𝓝 0) := by
    have heq : ∀ N : ℕ, ‖z a - zN N a‖ ^ 2 =
        ‖z a‖ ^ 2 - ∑ i ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖z a i‖ ^ 2 := by
      intro N
      have := lp.norm_compl_sum_single (p := (2 : ℝ≥0∞)) (by norm_num) (z a)
        (Finset.Icc (-(N : ℤ)) (N : ℤ))
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using this
    simp_rw [heq]
    have := (tendsto_const_nhds (x := ‖z a‖ ^ 2)).sub hpart
    rwa [sub_self] at this
  have h3 := (Real.continuous_sqrt.tendsto 0).comp key
  rw [Real.sqrt_zero] at h3
  refine h3.congr (fun N => ?_)
  simp only [Function.comp, Real.sqrt_sq (norm_nonneg _), norm_sub_rev]

section Compose

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]

/-- The physical field `Ψ (z (E, θ))` for any continuous `ℓ² → L²` map `Ψ` (the inverse Birkhoff
map, supplied by the caller) is strongly measurable. -/
theorem LLFPB6_actionAngle_field_stronglyMeasurable
    {α : Type*} [MeasurableSpace α] (σ : ℤ ≃ ℤ)
    (E : α → ℤ → ℝ) (θ : α → ℤ → Circle) (hEm : Measurable E) (hθm : Measurable θ)
    (hE : ∀ a, E a ∈ LLFPB6_FiniteMass)
    (Ψ : lp (fun _ : ℤ => ℂ) 2 → Lp ℂ 2 μ) (hΨ : Continuous Ψ) :
    StronglyMeasurable (fun a => Ψ (LLFPB6_actionAngleCoord σ (E a) (θ a) (hE a))) :=
  hΨ.comp_stronglyMeasurable (LLFPB6_actionAngleCoord_stronglyMeasurable σ E θ hEm hθm hE)

/-- Joint strong measurability of the integrand `(E, θ) ↦ |u^{⊗k}⟩⟨u^{⊗k}|` into the quotient
trace-class space, `u = Ψ (z (E, θ))`. -/
theorem LLFPB6_actionAngle_physicalTC_stronglyMeasurable
    {α : Type*} [MeasurableSpace α] (σ : ℤ ≃ ℤ)
    (E : α → ℤ → ℝ) (θ : α → ℤ → Circle) (hEm : Measurable E) (hθm : Measurable θ)
    (hE : ∀ a, E a ∈ LLFPB6_FiniteMass)
    (Ψ : lp (fun _ : ℤ => ℂ) 2 → Lp ℂ 2 μ) (hΨ : Continuous Ψ) (k : ℕ) (hk : 1 ≤ k) :
    StronglyMeasurable (fun a =>
      LLFPB6_physicalTC μ k (Ψ (LLFPB6_actionAngleCoord σ (E a) (θ a) (hE a)))) :=
  LLFPB6_physicalRankOne_stronglyMeasurable μ k hk _
    (LLFPB6_actionAngle_field_stronglyMeasurable μ σ E θ hEm hθm hE Ψ hΨ)

/-- For a norm-preserving `Ψ` (mass relation of the Birkhoff map) the integrand has quotient norm
`(∑ E)^k` at every phase. -/
theorem LLFPB6_actionAngle_physicalTC_norm
    (σ : ℤ ≃ ℤ) (E : ℤ → ℝ) (θ : ℤ → Circle) (hE : E ∈ LLFPB6_FiniteMass)
    (Ψ : lp (fun _ : ℤ => ℂ) 2 → Lp ℂ 2 μ) (hΨn : ∀ z, ‖Ψ z‖ = ‖z‖) (k : ℕ) :
    ‖LLFPB6_physicalTC μ k (Ψ (LLFPB6_actionAngleCoord σ E θ hE))‖ = (∑' m, E m) ^ k := by
  rw [LLFPB6_physicalTC_norm, hΨn, pow_mul, LLFPB6_actionAngleCoord_norm_sq]

end Compose

end LiebLiniger.FixedPeriod.Conditional
