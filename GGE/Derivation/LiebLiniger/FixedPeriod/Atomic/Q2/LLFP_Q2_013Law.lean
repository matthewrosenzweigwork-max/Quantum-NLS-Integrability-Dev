import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_013Borel
import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_012

/-! LLFP-Q2-013 (part 2): restriction of a countable-coordinate law to `ℓ²`.

Let `μ` be a probability on `ℂ^ℕ` (product σ-algebra = Borel of the product topology, LLFP-Q2-011) with
`μ(ℓ²) = 1`, i.e. `μ`-almost every `u` has `∑_j ‖u j‖² < ∞`. Using the measurable embedding
`ℓ² ↪ ℂ^ℕ` of `LLFP_Q2_013Borel` (Borel on `ℓ²`, product on `ℂ^ℕ`) we get a Borel probability
`ell2Law μ` on `ℓ²(ℕ, ℂ)` with the same coordinate laws; it is the unique Borel probability on `ℓ²`
whose image in `ℂ^ℕ` is `μ`, and `ell2Law μ (B) = μ (B)` for every Borel set `B ⊆ ℓ²`
(`ell2Law_apply`). If `μ`-a.e. `∑_j ‖u j‖² ≤ M` then `ell2Law μ {x | ‖x‖² ≤ M} = 1`.

Definition. `ell2Law μ` is the push-forward of `μ` under `ofSummable : ℂ^ℕ → ℓ²`, which is the
identity on `ℓ²` and `0` elsewhere (a choice of junk value on a `μ`-null set; `ofSummable` is
Borel measurable because the inclusion is a measurable embedding with measurable range). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace LiebLiniger.FixedPeriod.Quantum

namespace LLFPQ2013

open Classical in
/-- The identity on `ℓ²` (as a subset of `ℂ^ℕ`) and `0` on the complement of `ℓ²`. -/
def ofSummable (u : ℕ → ℂ) : Ell2 :=
  if h : u ∈ sqSummableSet then
    ⟨u, by
      have hu : Summable fun j => ‖u j‖ ^ 2 := h
      refine (memℓp_gen_iff (p := (2 : ℝ≥0∞)) (by norm_num)).2 ?_
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hu⟩
  else 0

theorem coe_ofSummable_of_mem {u : ℕ → ℂ} (h : u ∈ sqSummableSet) :
    ((ofSummable u : Ell2) : ℕ → ℂ) = u := by
  simp [ofSummable, h]

theorem coe_ofSummable_of_notMem {u : ℕ → ℂ} (h : u ∉ sqSummableSet) :
    ((ofSummable u : Ell2) : ℕ → ℂ) = 0 := by
  simp only [ofSummable, h, dite_false]
  rfl

/-- `ofSummable` is Borel measurable. -/
theorem measurable_ofSummable : Measurable ofSummable := by
  refine measurableEmbedding_coe_ell2.measurable_comp_iff.1 ?_
  classical
  have : ((fun x : Ell2 => (x : ℕ → ℂ)) ∘ ofSummable) =
      fun u => if u ∈ sqSummableSet then u else 0 := by
    funext u
    by_cases h : u ∈ sqSummableSet
    · simp [h, coe_ofSummable_of_mem h]
    · simp [h, coe_ofSummable_of_notMem h]
  rw [this]
  exact Measurable.ite measurableSet_sqSummable measurable_id measurable_const

/-- The Borel probability on `ℓ²` obtained by restricting `μ` to `ℓ²`. -/
def ell2Law (μ : ProbabilityMeasure (ℕ → ℂ)) : ProbabilityMeasure Ell2 :=
  μ.map ofSummable

theorem toMeasure_ell2Law (μ : ProbabilityMeasure (ℕ → ℂ)) :
    (ell2Law μ : Measure Ell2) = (μ : Measure (ℕ → ℂ)).map ofSummable := by
  simp only [ell2Law, ProbabilityMeasure.toMeasure_map]

/-- **Coordinate laws are preserved.** If `μ(ℓ²) = 1`, the image of `ell2Law μ` under the
inclusion `ℓ² ↪ ℂ^ℕ` is `μ`. -/
theorem map_coe_ell2Law {μ : ProbabilityMeasure (ℕ → ℂ)}
    (hS : ∀ᵐ u ∂(μ : Measure (ℕ → ℂ)), u ∈ sqSummableSet) :
    (ell2Law μ : Measure Ell2).map (fun x : Ell2 => (x : ℕ → ℂ)) = (μ : Measure (ℕ → ℂ)) := by
  rw [toMeasure_ell2Law, Measure.map_map measurable_coe_ell2 measurable_ofSummable]
  have hae : ((fun x : Ell2 => (x : ℕ → ℂ)) ∘ ofSummable) =ᵐ[(μ : Measure (ℕ → ℂ))] id := by
    filter_upwards [hS] with u hu
    exact coe_ofSummable_of_mem hu
  rw [Measure.map_congr hae, Measure.map_id]

/-- Finite-dimensional marginals of `ell2Law μ` are the marginals of `μ`. -/
theorem map_proj_ell2Law {μ : ProbabilityMeasure (ℕ → ℂ)}
    (hS : ∀ᵐ u ∂(μ : Measure (ℕ → ℂ)), u ∈ sqSummableSet) (d : ℕ) :
    (ell2Law μ : Measure Ell2).map (fun x : Ell2 => fun i : Fin d => x i) =
      (μ : Measure (ℕ → ℂ)).map (fun z : ℕ → ℂ => fun i : Fin d => z i) := by
  have h1 : (fun x : Ell2 => fun i : Fin d => x i) =
      (fun z : ℕ → ℂ => fun i : Fin d => z i) ∘ (fun x : Ell2 => (x : ℕ → ℂ)) := rfl
  rw [h1, ← Measure.map_map (LLFPQ2012.measurable_proj d) measurable_coe_ell2, map_coe_ell2Law hS]

/-- A Borel set of `ℓ²` has the same mass as its image in `ℂ^ℕ`: `ell2Law` is the restriction of
`μ` to `ℓ²`. -/
theorem ell2Law_apply {μ : ProbabilityMeasure (ℕ → ℂ)}
    (hS : ∀ᵐ u ∂(μ : Measure (ℕ → ℂ)), u ∈ sqSummableSet) {s : Set Ell2} :
    (ell2Law μ : Measure Ell2) s = (μ : Measure (ℕ → ℂ)) ((fun x : Ell2 => (x : ℕ → ℂ)) '' s) := by
  have h := measurableEmbedding_coe_ell2.map_apply (ell2Law μ : Measure Ell2)
    ((fun x : Ell2 => (x : ℕ → ℂ)) '' s)
  rw [map_coe_ell2Law hS, Set.preimage_image_eq _ measurableEmbedding_coe_ell2.injective] at h
  exact h.symm

/-- **Uniqueness.** A Borel probability on `ℓ²` is determined by its image in `ℂ^ℕ`. -/
theorem eq_ell2Law {μ : ProbabilityMeasure (ℕ → ℂ)}
    (hS : ∀ᵐ u ∂(μ : Measure (ℕ → ℂ)), u ∈ sqSummableSet) (ν' : ProbabilityMeasure Ell2)
    (h : (ν' : Measure Ell2).map (fun x : Ell2 => (x : ℕ → ℂ)) = (μ : Measure (ℕ → ℂ))) :
    ν' = ell2Law μ := by
  apply ProbabilityMeasure.toMeasure_injective
  ext s _
  have h1 := measurableEmbedding_coe_ell2.map_apply (ν' : Measure Ell2)
    ((fun x : Ell2 => (x : ℕ → ℂ)) '' s)
  rw [h, Set.preimage_image_eq _ measurableEmbedding_coe_ell2.injective] at h1
  rw [ell2Law_apply hS, h1]

/-- The closed ball of squared radius `M` in `ℓ²` is a Borel set. -/
theorem measurableSet_sqNorm_le (M : ℝ) : MeasurableSet {x : Ell2 | ‖x‖ ^ 2 ≤ M} :=
  (isClosed_le (continuous_norm.pow 2) continuous_const).measurableSet

/-- **Support.** If `μ`-a.e. `∑_j ‖u j‖² ≤ M` (which includes square summability), then
`ell2Law μ` is carried by `{‖x‖² ≤ M}`. -/
theorem ell2Law_support {μ : ProbabilityMeasure (ℕ → ℂ)} {M : ℝ}
    (hM : ∀ᵐ u ∂(μ : Measure (ℕ → ℂ)), Summable (fun j => ‖u j‖ ^ 2) ∧ ∑' j, ‖u j‖ ^ 2 ≤ M) :
    (ell2Law μ : Measure Ell2) {x : Ell2 | ‖x‖ ^ 2 ≤ M} = 1 := by
  rw [toMeasure_ell2Law, Measure.map_apply measurable_ofSummable (measurableSet_sqNorm_le M)]
  have hmeas : MeasurableSet (ofSummable ⁻¹' {x : Ell2 | ‖x‖ ^ 2 ≤ M}) :=
    measurable_ofSummable (measurableSet_sqNorm_le M)
  refine (prob_compl_eq_zero_iff hmeas).1 ?_
  have hae : ∀ᵐ u ∂(μ : Measure (ℕ → ℂ)), u ∈ ofSummable ⁻¹' {x : Ell2 | ‖x‖ ^ 2 ≤ M} := by
    filter_upwards [hM] with u hu
    obtain ⟨hsum, hle⟩ := hu
    have hmem : u ∈ sqSummableSet := hsum
    have hj : ∀ j, (ofSummable u : Ell2) j = u j := fun j =>
      congrFun (coe_ofSummable_of_mem hmem) j
    have h := (hasSum_sq_ell2 (ofSummable u)).tsum_eq
    simp only [hj] at h
    change ‖ofSummable u‖ ^ 2 ≤ M
    rw [← h]
    exact hle
  exact ae_iff.1 hae

end LLFPQ2013

end LiebLiniger.FixedPeriod.Quantum
