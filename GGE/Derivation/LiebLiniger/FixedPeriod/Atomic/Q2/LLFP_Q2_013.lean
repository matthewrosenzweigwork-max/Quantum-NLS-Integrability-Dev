import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_013Law
import LiebLiniger.FixedPeriod.Quantum.Q2003PhysicalNestedFourier

/-! LLFP-Q2-013: `ℓ²` as a measurable subset, Borel agreement, and the Hilbert-space law.

Source (frozen TeX line 1021): the product law of the countable Fourier coordinates is supported on
`ℓ²` with squared norm at most `M`; "the product and Hilbert Borel structures agree on `ℓ²` … Thus this
is a Borel probability on `ℋ`."

The Hilbert space. `ℋ` is the physical one-particle space `Lp ℂ 2 (volume : Measure (AddCircle L))`
used by the Q2-001…Q2-010 chain. The d-mode Husimi laws of Q2-010 are laws of the coefficients
`z_j` of the scaled point `∑_j (z_j/√ε) e_j` (`scaledFiniteModePoint`) against the physical Fourier
frame `e = q2003PhysicalFourierFrame L d`, a length-`d` prefix of the global nested order
`q2003PhysicalModeIndex = ℕ ≃ ℤ` of the modes `physicalFourierMode L m`. Accordingly the Fourier
coordinate of `h ∈ ℋ` is `⟨e_j, h⟩ = periodFourierCoefficient L h (q2003PhysicalModeIndex j)`
(`periodFourierCoefficient_eq_physicalInner`).

Fourier isometry. The orthonormal family `j ↦ physicalFourierMode L (q2003PhysicalModeIndex j)` is a
Hilbert basis (`physicalHilbertBasis`; completeness via the Parseval series
`hasSum_periodFourierCoefficient_sq`). Its `repr` is a linear isometric equivalence
`physicalFourierIso L : ℋ ≃ₗᵢ[ℂ] ℓ²(ℕ, ℂ)`, `h ↦ (⟨e_j, h⟩)_j`; the inverse transports `ℓ²` to `ℋ`.

Borel structures. `ℓ²` carries its Hilbert Borel σ-algebra (`ell2MeasurableSpace`), `ℋ` carries
`borel ℋ` (`physicalHMeasurableSpace`, installed here as an instance as for `PhysicalL2`). The isometry is
a homeomorphism, hence a Borel isomorphism.

Scope. Only the support `‖h‖² ≤ M` is claimed (no equality of mass). No Kolmogorov extension is applied
in a norm topology: the extension of Q2-011 lives on the product space `ℂ^ℕ` with its product
(= Borel product-topology) σ-algebra, and the law is restricted to `ℓ²` afterwards. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace LiebLiniger.FixedPeriod.Quantum

namespace LLFPQ2013

variable (L : ℝ) [Fact (0 < L)]

/-- The Borel σ-algebra of the physical Hilbert space. -/
instance physicalHMeasurableSpace :
    MeasurableSpace (Lp ℂ 2 (volume : Measure (AddCircle L))) := borel _

instance physicalHBorelSpace : BorelSpace (Lp ℂ 2 (volume : Measure (AddCircle L))) := ⟨rfl⟩

/-- The nested physical Fourier modes in the global order of `q2003PhysicalModeIndex`. -/
def physicalModeVec (j : ℕ) : Lp ℂ 2 (volume : Measure (AddCircle L)) :=
  physicalFourierMode L (q2003PhysicalModeIndex j)

theorem physicalModeVec_orthonormal : Orthonormal ℂ (physicalModeVec L) :=
  (orthonormal_physicalFourierMode L).comp _ q2003PhysicalModeIndex_injective

theorem physicalModeVec_eq_frame (d : ℕ) (i : Fin d) :
    q2003PhysicalFourierFrame L d i = physicalModeVec L i.val := rfl

/-- A physical vector orthogonal to all modes vanishes (Parseval). -/
theorem eq_zero_of_forall_inner_physicalModeVec
    {x : Lp ℂ 2 (volume : Measure (AddCircle L))} (hx : ∀ j, inner ℂ (physicalModeVec L j) x = 0) :
    x = 0 := by
  have hc : ∀ m : ℤ, periodFourierCoefficient L x m = 0 := by
    intro m
    rw [periodFourierCoefficient_eq_physicalInner]
    have := hx (Equiv.intEquivNat m)
    simpa only [physicalModeVec, q2003PhysicalModeIndex, Equiv.symm_apply_apply] using this
  have hs := hasSum_periodFourierCoefficient_sq L x
  have hz : (fun m : ℤ => ‖periodFourierCoefficient L x m‖ ^ 2) = fun _ => (0 : ℝ) := by
    funext m
    simp [hc m]
  rw [hz] at hs
  have h0 : ‖x‖ ^ 2 = 0 := hs.unique hasSum_zero
  exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h0)

/-- The physical modes form a Hilbert basis of `ℋ` indexed by `ℕ`. -/
def physicalHilbertBasis : HilbertBasis ℕ ℂ (Lp ℂ 2 (volume : Measure (AddCircle L))) :=
  HilbertBasis.mkOfOrthogonalEqBot (physicalModeVec_orthonormal L) (by
    rw [Submodule.eq_bot_iff]
    intro x hx
    refine eq_zero_of_forall_inner_physicalModeVec L fun j => ?_
    exact (Submodule.mem_orthogonal _ _).1 hx _ (Submodule.subset_span ⟨j, rfl⟩))

theorem coe_physicalHilbertBasis : ⇑(physicalHilbertBasis L) = physicalModeVec L :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

/-- The Fourier isometry `ℋ ≃ₗᵢ ℓ²(ℕ, ℂ)`, `h ↦ (⟨e_j, h⟩)_j`. -/
def physicalFourierIso : Lp ℂ 2 (volume : Measure (AddCircle L)) ≃ₗᵢ[ℂ] Ell2 :=
  (physicalHilbertBasis L).repr

theorem physicalFourierIso_apply (h : Lp ℂ 2 (volume : Measure (AddCircle L))) (j : ℕ) :
    physicalFourierIso L h j = inner ℂ (physicalModeVec L j) h := by
  rw [physicalFourierIso, HilbertBasis.repr_apply_apply, coe_physicalHilbertBasis]

/-- Source Fourier convention: the `j`-th coordinate is the literal `\hat u(m_j)` of
`periodFourierCoefficient`. -/
theorem physicalFourierIso_apply_eq_coefficient
    (h : Lp ℂ 2 (volume : Measure (AddCircle L))) (j : ℕ) :
    physicalFourierIso L h j = periodFourierCoefficient L h (q2003PhysicalModeIndex j) := by
  rw [physicalFourierIso_apply, periodFourierCoefficient_eq_physicalInner]
  rfl

/-- The coordinates against the frame `q2003PhysicalFourierFrame L d`, as a map `ℋ → ℂ^d`. -/
def frameCoord (d : ℕ) (h : Lp ℂ 2 (volume : Measure (AddCircle L))) : Fin d → ℂ :=
  fun i => inner ℂ (q2003PhysicalFourierFrame L d i) h

theorem measurable_frameCoord (d : ℕ) : Measurable (frameCoord L d) :=
  (continuous_pi fun _ => continuous_const.inner continuous_id).measurable

theorem frameCoord_comp_symm (d : ℕ) :
    frameCoord L d ∘ (physicalFourierIso L).symm = fun x : Ell2 => fun i : Fin d => x i := by
  funext x i
  have h := physicalFourierIso_apply L ((physicalFourierIso L).symm x) i.val
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  exact h.symm

/-- The transported law on `ℋ`: restrict `μ` to `ℓ²` and push by the inverse Fourier isometry. -/
def physicalLaw (μ : ProbabilityMeasure (ℕ → ℂ)) :
    ProbabilityMeasure (Lp ℂ 2 (volume : Measure (AddCircle L))) :=
  (ell2Law μ).map (physicalFourierIso L).symm

theorem toMeasure_physicalLaw (μ : ProbabilityMeasure (ℕ → ℂ)) :
    (physicalLaw L μ : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))) =
      (ell2Law μ : Measure Ell2).map (physicalFourierIso L).symm := by
  simp only [physicalLaw, ProbabilityMeasure.toMeasure_map]

theorem measurable_physicalFourierIso_symm :
    Measurable (physicalFourierIso L).symm :=
  (physicalFourierIso L).symm.continuous.measurable

theorem measurable_physicalFourierIso :
    Measurable (physicalFourierIso L) :=
  (physicalFourierIso L).continuous.measurable

theorem measurableSet_physicalSqNorm_le (M : ℝ) :
    MeasurableSet {h : Lp ℂ 2 (volume : Measure (AddCircle L)) | ‖h‖ ^ 2 ≤ M} :=
  (isClosed_le (continuous_norm.pow 2) continuous_const).measurableSet

/-- Fourier-coordinate marginals of `physicalLaw μ` are the marginals of `μ`. -/
theorem map_frameCoord_physicalLaw {μ : ProbabilityMeasure (ℕ → ℂ)}
    (hS : ∀ᵐ u ∂(μ : Measure (ℕ → ℂ)), u ∈ sqSummableSet) (d : ℕ) :
    (physicalLaw L μ : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))).map (frameCoord L d) =
      (μ : Measure (ℕ → ℂ)).map (fun z : ℕ → ℂ => fun i : Fin d => z i) := by
  rw [toMeasure_physicalLaw, Measure.map_map (measurable_frameCoord L d)
    (measurable_physicalFourierIso_symm L), frameCoord_comp_symm, map_proj_ell2Law hS]

/-- Support of `physicalLaw μ` in `‖h‖² ≤ M`. -/
theorem physicalLaw_support {μ : ProbabilityMeasure (ℕ → ℂ)} {M : ℝ}
    (hM : ∀ᵐ u ∂(μ : Measure (ℕ → ℂ)), Summable (fun j => ‖u j‖ ^ 2) ∧ ∑' j, ‖u j‖ ^ 2 ≤ M) :
    (physicalLaw L μ : Measure (Lp ℂ 2 (volume : Measure (AddCircle L))))
      {h | ‖h‖ ^ 2 ≤ M} = 1 := by
  rw [toMeasure_physicalLaw, Measure.map_apply (measurable_physicalFourierIso_symm L)
    (measurableSet_physicalSqNorm_le L M)]
  have : (physicalFourierIso L).symm ⁻¹'
      {h : Lp ℂ 2 (volume : Measure (AddCircle L)) | ‖h‖ ^ 2 ≤ M} = {x : Ell2 | ‖x‖ ^ 2 ≤ M} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, LinearIsometryEquiv.norm_map]
  rw [this]
  exact ell2Law_support hM

/-- Square summability a.e. gives the a.e. membership in `ℓ²`. -/
theorem ae_mem_sqSummableSet {μ : ProbabilityMeasure (ℕ → ℂ)} {M : ℝ}
    (hM : ∀ᵐ u ∂(μ : Measure (ℕ → ℂ)), Summable (fun j => ‖u j‖ ^ 2) ∧ ∑' j, ‖u j‖ ^ 2 ≤ M) :
    ∀ᵐ u ∂(μ : Measure (ℕ → ℂ)), u ∈ sqSummableSet := by
  filter_upwards [hM] with u hu using hu.1

/-- **LLFP-Q2-013 (Hilbert-space law).** Under the hypotheses of LLFP-Q2-012, there is a Borel
probability `P` on the physical Hilbert space `ℋ = L²(AddCircle L)` with `P{‖h‖² ≤ M} = 1` whose
physical Fourier-frame coordinate marginals are exactly the finite-dimensional laws `ν_d`. -/
theorem llfpQ2013_physical_law {M : ℝ} (hM : 0 ≤ M)
    (ν : (d : ℕ) → ProbabilityMeasure (Fin d → ℂ))
    (μ : ProbabilityMeasure (ℕ → ℂ))
    (hμ : ∀ d : ℕ, μ.map (fun z : ℕ → ℂ => fun i : Fin d => z i) = ν d)
    (hint : ∀ d : ℕ, 1 ≤ d → ∀ r : ℕ, 1 ≤ r →
      Integrable (fun z : Fin d → ℂ => (∑ j, ‖z j‖ ^ 2) ^ r) (ν d : Measure (Fin d → ℂ)))
    (hmom : ∀ d : ℕ, 1 ≤ d → ∀ r : ℕ, 1 ≤ r →
      ∫ z, (∑ j, ‖z j‖ ^ 2) ^ r ∂(ν d : Measure (Fin d → ℂ)) ≤ M ^ r) :
    ∃ P : ProbabilityMeasure (Lp ℂ 2 (volume : Measure (AddCircle L))),
      (P : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))) {h | ‖h‖ ^ 2 ≤ M} = 1 ∧
      ∀ d : ℕ, (P : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))).map (frameCoord L d) =
        (ν d : Measure (Fin d → ℂ)) := by
  have hM' := LLFPQ2012.llfpQ2012_countable_radial_bound hM ν μ hμ hint hmom
  refine ⟨physicalLaw L μ, physicalLaw_support L hM', fun d => ?_⟩
  rw [map_frameCoord_physicalLaw L (ae_mem_sqSummableSet hM') d, ← hμ d,
    ProbabilityMeasure.toMeasure_map]

end LLFPQ2013

end LiebLiniger.FixedPeriod.Quantum
