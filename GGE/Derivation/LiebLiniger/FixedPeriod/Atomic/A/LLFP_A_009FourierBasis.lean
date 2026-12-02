import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_009FormProperties
import Mathlib.Analysis.Fourier.AddCircleMulti

/-! Completeness on the physical product torus, without a unit-period or
probability-Haar substitution. The Stone–Weierstrass argument follows pinned
Mathlib's AddCircleMulti proof, with product coordinates and physical period L. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Algebra Submodule
open scoped ComplexConjugate ENNReal
namespace LiebLiniger.FixedPeriod
open AddCircle LLFP.A009Reuse
variable (L : ℝ) [Fact (0 < L)]

def physicalProductCharacter (p : ℤ × ℤ) : C(AddCircle L × AddCircle L, ℂ) :=
  ⟨fun z => fourier p.1 z.1 * fourier p.2 z.2, by fun_prop⟩

omit [Fact (0 < L)] in
theorem physicalProductCharacter_add (p q : ℤ × ℤ) :
    physicalProductCharacter L (p + q) =
      physicalProductCharacter L p * physicalProductCharacter L q := by
  ext z
  simp only [physicalProductCharacter, ContinuousMap.coe_mk,
    Prod.fst_add, Prod.snd_add, fourier_add, ContinuousMap.mul_apply]
  ring

omit [Fact (0 < L)] in
theorem physicalProductCharacter_zero : physicalProductCharacter L 0 = 1 := by
  ext z
  simp [physicalProductCharacter]

omit [Fact (0 < L)] in
theorem physicalProductCharacter_neg (p : ℤ × ℤ) :
    physicalProductCharacter L (-p) = star (physicalProductCharacter L p) := by
  ext z
  simp [physicalProductCharacter]

def physicalProductCharacterAlgebra : StarSubalgebra ℂ C(AddCircle L × AddCircle L, ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (range (physicalProductCharacter L))
  star_mem' := by
    change Algebra.adjoin ℂ (range (physicalProductCharacter L)) ≤
      star (Algebra.adjoin ℂ (range (physicalProductCharacter L)))
    refine adjoin_le ?_
    rintro _ ⟨p, rfl⟩
    refine subset_adjoin ⟨-p, ?_⟩
    exact physicalProductCharacter_neg L p

omit [Fact (0 < L)] in
theorem physicalProductCharacterAlgebra_span :
    (physicalProductCharacterAlgebra L).toSubalgebra.toSubmodule =
      span ℂ (range (physicalProductCharacter L)) := by
  apply adjoin_eq_span_of_subset
  refine .trans (fun x => Submonoid.closure_induction (fun _ => id) ⟨0, ?_⟩ ?_) subset_span
  · exact physicalProductCharacter_zero L
  · rintro _ _ _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
    exact ⟨p + q, physicalProductCharacter_add L p q⟩

theorem physicalProductCharacterAlgebra_separatesPoints :
    (physicalProductCharacterAlgebra L).SeparatesPoints := by
  intro x y hxy
  by_cases h1 : x.1 = y.1
  · have h2 : x.2 ≠ y.2 := by
      intro h
      exact hxy (Prod.ext h1 h)
    refine ⟨_, ⟨physicalProductCharacter L (0, 1), subset_adjoin ⟨(0, 1), rfl⟩, rfl⟩, ?_⟩
    simp only [physicalProductCharacter, ContinuousMap.coe_mk, fourier_zero,
      one_mul, fourier_one, ne_eq]
    exact fun h => h2 (AddCircle.injective_toCircle (ne_of_gt (Fact.out : 0 < L)) (Subtype.ext h))
  · refine ⟨_, ⟨physicalProductCharacter L (1, 0), subset_adjoin ⟨(1, 0), rfl⟩, rfl⟩, ?_⟩
    simp only [physicalProductCharacter, ContinuousMap.coe_mk, fourier_zero,
      mul_one, fourier_one, ne_eq]
    exact fun h => h1 (AddCircle.injective_toCircle (ne_of_gt (Fact.out : 0 < L)) (Subtype.ext h))

theorem physicalProductCharacter_span_dense :
    (span ℂ (range (physicalProductCharacter L))).topologicalClosure = ⊤ := by
  rw [← physicalProductCharacterAlgebra_span]
  exact congrArg (Subalgebra.toSubmodule ∘ StarSubalgebra.toSubalgebra)
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _
      (physicalProductCharacterAlgebra_separatesPoints L))

/-- Completeness of the unnormalized characters in physical L². -/
theorem physicalProductCharacterLp_span_dense :
    (span ℂ (range (fun p =>
      (ContinuousMap.toLp 2 (volume : Measure (AddCircle L × AddCircle L)) ℂ)
        (physicalProductCharacter L p)))).topologicalClosure = ⊤ := by
  simpa only [map_span, ContinuousLinearMap.coe_coe, ← range_comp, Function.comp_def] using
    (ContinuousMap.toLp_denseRange ℂ
      (volume : Measure (AddCircle L × AddCircle L)) ℂ (by simp : (2 : ℝ≥0∞) ≠ ⊤)).topologicalClosure_map_submodule (physicalProductCharacter_span_dense L)

/-- Physical normalized modes are exactly L⁻¹ times the continuous characters. -/
theorem physicalFourierMode_eq_toLp (p : ℤ × ℤ) :
    physicalTwoParticleFourierModeLp L p = (1 / (L : ℂ)) •
      (ContinuousMap.toLp 2 (volume : Measure (AddCircle L × AddCircle L)) ℂ)
        (physicalProductCharacter L p) := by
  apply Lp.ext
  have h := ContinuousMap.coeFn_toLp (p := 2)
    (volume : Measure (AddCircle L × AddCircle L)) (𝕜 := ℂ)
    ((1 / (L : ℂ)) • physicalProductCharacter L p)
  rw [map_smul] at h
  filter_upwards [physicalTwoParticleFourierModeLp_ae L p, h] with z hz ht
  rw [hz, ht]
  rfl

/-- The actual physical Fourier family is complete, including every zero mode. -/
theorem physicalFourierMode_span_dense :
    (span ℂ (range (physicalTwoParticleFourierModeLp L))).topologicalClosure = ⊤ := by
  apply top_unique
  rw [← physicalProductCharacterLp_span_dense L]
  apply Submodule.topologicalClosure_mono
  apply span_le.mpr
  rintro _ ⟨p, rfl⟩
  have hL : (L : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (Fact.out : 0 < L))
  have h := (span ℂ (range (physicalTwoParticleFourierModeLp L))).smul_mem
    (L : ℂ) (subset_span (mem_range_self p))
  rw [physicalFourierMode_eq_toLp, smul_smul, mul_one_div_cancel hL, one_smul] at h
  exact h

/-- The complete normalized physical Fourier Hilbert basis. -/
def physicalTwoParticleFourierBasis : HilbertBasis (ℤ × ℤ) ℂ (PhysicalTwoParticleL2 L) :=
  HilbertBasis.mk (physicalTwoParticleFourierModeLp_orthonormal L)
    (physicalFourierMode_span_dense L).ge

@[simp] theorem physicalTwoParticleFourierBasis_apply (p : ℤ × ℤ) :
    physicalTwoParticleFourierBasis L p = physicalTwoParticleFourierModeLp L p :=
  congrFun (HilbertBasis.coe_mk _ _) p

end LiebLiniger.FixedPeriod
