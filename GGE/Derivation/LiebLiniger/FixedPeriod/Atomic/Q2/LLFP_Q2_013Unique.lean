import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_013

/-! LLFP-Q2-013 (part 3): the Hilbert-space law from a consistent family is unique, and carried by
`‖h‖² ≤ M`.

For a projectively consistent family `ν_d` (the Q2-010 packaging), the Q2-011 extension `μ` on the
product space `ℂ^ℕ` is unique. Every Borel probability `P` on the physical Hilbert space `ℋ` whose
Fourier-frame coordinate marginals are the `ν_d` pushes (via the Fourier isometry and the inclusion
`ℓ² ↪ ℂ^ℕ`) to a probability on `ℂ^ℕ` with the same marginals, hence to `μ`; so `P = physicalLaw μ`.
Consequently the Borel law on `ℋ` with the prescribed Fourier marginals is unique among ALL Borel
probabilities on `ℋ` (no support assumption is needed for uniqueness), and, under the Q2-012 moment
hypotheses, it is supported on `{‖h‖² ≤ M}`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace LiebLiniger.FixedPeriod.Quantum

namespace LLFPQ2013

variable (L : ℝ) [Fact (0 < L)]

/-- Pushing a measure on `ℋ` through the Fourier isometry and the inclusion `ℓ² ↪ ℂ^ℕ`, then
projecting to the first `d` coordinates, is the same as taking the frame coordinates. -/
theorem map_map_coe_physicalFourierIso
    (P : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))) (d : ℕ) :
    ((P.map (physicalFourierIso L)).map (fun x : Ell2 => (x : ℕ → ℂ))).map
        (fun z : ℕ → ℂ => fun i : Fin d => z i) = P.map (frameCoord L d) := by
  rw [Measure.map_map measurable_coe_ell2 (measurable_physicalFourierIso L),
    Measure.map_map (LLFPQ2012.measurable_proj d)
      (measurable_coe_ell2.comp (measurable_physicalFourierIso L))]
  congr 1
  funext h i
  exact physicalFourierIso_apply L h i.val

theorem map_physicalFourierIso_symm_map
    (P : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))) :
    (P.map (physicalFourierIso L)).map (physicalFourierIso L).symm = P := by
  rw [Measure.map_map (measurable_physicalFourierIso_symm L) (measurable_physicalFourierIso L)]
  have : ((physicalFourierIso L).symm ∘ physicalFourierIso L) = id := by
    funext h
    exact LinearIsometryEquiv.symm_apply_apply _ h
  rw [this, Measure.map_id]

/-- **LLFP-Q2-013 (consistent family; existence, uniqueness, support).** Let `ν_d` be a
projectively consistent family of probabilities on `ℂ^d` satisfying the radial moment bounds of
LLFP-Q2-012. Then there is exactly one Borel probability `P` on the physical Hilbert space
`ℋ = L²(AddCircle L)` whose Fourier-frame coordinate marginals are the `ν_d`, and it satisfies
`P{‖h‖² ≤ M} = 1`. -/
theorem llfpQ2013_consistent_physical_law {M : ℝ} (hM : 0 ≤ M)
    (ν : (d : ℕ) → ProbabilityMeasure (Fin d → ℂ))
    (hν : ∀ (d e : ℕ) (h : d ≤ e),
      ν d = (ν e).map (fun z : Fin e → ℂ => fun i : Fin d => z (Fin.castLE h i)))
    (hint : ∀ d : ℕ, 1 ≤ d → ∀ r : ℕ, 1 ≤ r →
      Integrable (fun z : Fin d → ℂ => (∑ j, ‖z j‖ ^ 2) ^ r) (ν d : Measure (Fin d → ℂ)))
    (hmom : ∀ d : ℕ, 1 ≤ d → ∀ r : ℕ, 1 ≤ r →
      ∫ z, (∑ j, ‖z j‖ ^ 2) ^ r ∂(ν d : Measure (Fin d → ℂ)) ≤ M ^ r) :
    (∃! P : ProbabilityMeasure (Lp ℂ 2 (volume : Measure (AddCircle L))),
      ∀ d : ℕ, (P : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))).map (frameCoord L d) =
        (ν d : Measure (Fin d → ℂ))) ∧
    ∀ P : ProbabilityMeasure (Lp ℂ 2 (volume : Measure (AddCircle L))),
      (∀ d : ℕ, (P : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))).map (frameCoord L d) =
        (ν d : Measure (Fin d → ℂ))) →
      (P : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))) {h | ‖h‖ ^ 2 ≤ M} = 1 := by
  obtain ⟨μ, hμ, huniq⟩ := LLFPQ2011.llfpQ2011_projective_extension ν hν
  have hM' := LLFPQ2012.llfpQ2012_countable_radial_bound hM ν μ hμ hint hmom
  have hS := ae_mem_sqSummableSet hM'
  have hP0 : ∀ d : ℕ, (physicalLaw L μ : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))).map
      (frameCoord L d) = (ν d : Measure (Fin d → ℂ)) := fun d => by
    rw [map_frameCoord_physicalLaw L hS d, ← hμ d, ProbabilityMeasure.toMeasure_map]
  -- uniqueness among all Borel probabilities on `ℋ`
  have hunique : ∀ P : ProbabilityMeasure (Lp ℂ 2 (volume : Measure (AddCircle L))),
      (∀ d : ℕ, (P : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))).map (frameCoord L d) =
        (ν d : Measure (Fin d → ℂ))) → P = physicalLaw L μ := by
    intro P hP
    let Q : ProbabilityMeasure Ell2 := P.map (physicalFourierIso L)
    let μ' : ProbabilityMeasure (ℕ → ℂ) := Q.map (fun x : Ell2 => (x : ℕ → ℂ))
    have hμ' : ∀ d : ℕ, μ'.map (fun z : ℕ → ℂ => fun i : Fin d => z i) = ν d := by
      intro d
      apply ProbabilityMeasure.toMeasure_injective
      simp only [μ', Q, ProbabilityMeasure.toMeasure_map]
      rw [map_map_coe_physicalFourierIso L (P : Measure _) d]
      exact hP d
    have hμeq : μ' = μ := huniq μ' hμ'
    have hQ : Q = ell2Law μ := by
      refine eq_ell2Law hS Q ?_
      have : (Q : Measure Ell2).map (fun x : Ell2 => (x : ℕ → ℂ)) = (μ' : Measure (ℕ → ℂ)) := by
        simp only [μ', ProbabilityMeasure.toMeasure_map]
      rw [this, hμeq]
    apply ProbabilityMeasure.toMeasure_injective
    rw [toMeasure_physicalLaw, ← hQ, ← map_physicalFourierIso_symm_map L (P : Measure _)]
    simp only [Q, ProbabilityMeasure.toMeasure_map]
  refine ⟨⟨physicalLaw L μ, hP0, fun P hP => hunique P hP⟩, fun P hP => ?_⟩
  rw [hunique P hP]
  exact physicalLaw_support L hM'

end LLFPQ2013

end LiebLiniger.FixedPeriod.Quantum
