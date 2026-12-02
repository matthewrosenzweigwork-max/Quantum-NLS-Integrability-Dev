import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_009SecondPartials

/-! LLFP-A-002, torus layer (part 1): Fourier coefficients of a two-particle vector and bosonic
symmetry.  Symmetry is the honest vector-level condition `ψ(x₂,x₁) = ψ(x₁,x₂)` (invariance under
the measure preserving coordinate swap of the physical torus); it is shown equivalent to the
coefficient symmetry `ψ̂(p₂,p₁) = ψ̂(p₁,p₂)`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal

namespace LiebLiniger.FixedPeriod.A002
open LLFP.A009Reuse LiebLiniger.FixedPeriod.A009

variable (L : ℝ) [Fact (0 < L)]

/-- The coefficient `⟨e_p, u⟩` of `u` with respect to the physical Fourier basis. -/
def coef (u : PhysicalTwoParticleL2 L) (p : ℤ × ℤ) : ℂ :=
  ⟪physicalTwoParticleFourierModeLp L p, u⟫_ℂ

/-- The coordinate swap `(x₁,x₂) ↦ (x₂,x₁)` as a linear isometry of the physical torus `L²`. -/
def swapL : PhysicalTwoParticleL2 L →ₗᵢ[ℂ] PhysicalTwoParticleL2 L :=
  Lp.compMeasurePreservingₗᵢ ℂ Prod.swap
    (Measure.measurePreserving_swap (μ := (volume : Measure (AddCircle L)))
      (ν := (volume : Measure (AddCircle L))))

/-- Bosonic symmetry: invariance under the swap of the two particle coordinates. -/
def IsSymmetric (u : PhysicalTwoParticleL2 L) : Prop := swapL L u = u

theorem swapL_ae (u : PhysicalTwoParticleL2 L) :
    (swapL L u : AddCircle L × AddCircle L → ℂ) =ᵐ[volume.prod volume]
      fun z => u z.swap :=
  Lp.coeFn_compMeasurePreserving u _

theorem swapL_mode (p : ℤ × ℤ) :
    swapL L (physicalTwoParticleFourierModeLp L p) =
      physicalTwoParticleFourierModeLp L p.swap := by
  apply Lp.ext
  have h1 := swapL_ae L (physicalTwoParticleFourierModeLp L p)
  have h2 := (Measure.measurePreserving_swap (μ := (volume : Measure (AddCircle L)))
    (ν := (volume : Measure (AddCircle L)))).quasiMeasurePreserving.ae_eq_comp
    (physicalTwoParticleFourierModeLp_ae L p)
  have h3 := physicalTwoParticleFourierModeLp_ae L p.swap
  filter_upwards [h1, h2, h3] with z hz1 hz2 hz3
  rw [hz1, hz3]
  simp only [Function.comp] at hz2
  rw [hz2]
  simp only [physicalTwoParticleFourierMode, Prod.fst_swap, Prod.snd_swap]
  ring

theorem swapL_swapL (u : PhysicalTwoParticleL2 L) : swapL L (swapL L u) = u := by
  apply Lp.ext
  have h1 := swapL_ae L (swapL L u)
  have h2 := (Measure.measurePreserving_swap (μ := (volume : Measure (AddCircle L)))
    (ν := (volume : Measure (AddCircle L)))).quasiMeasurePreserving.ae_eq_comp (swapL_ae L u)
  filter_upwards [h1, h2] with z hz1 hz2
  rw [hz1]
  simp only [Function.comp, Prod.swap_swap] at hz2
  exact hz2

theorem coef_swapL (u : PhysicalTwoParticleL2 L) (p : ℤ × ℤ) :
    coef L (swapL L u) p = coef L u p.swap := by
  unfold coef
  have : physicalTwoParticleFourierModeLp L p = swapL L (physicalTwoParticleFourierModeLp L p.swap) := by
    rw [swapL_mode, Prod.swap_swap]
  conv_lhs => rw [this]
  exact LinearIsometry.inner_map_map _ _ _

theorem eq_of_coef_eq {u v : PhysicalTwoParticleL2 L} (h : ∀ p, coef L u p = coef L v p) :
    u = v :=
  basis_ext (physicalTwoParticleFourierBasis L) (fun i => by
    simpa only [physicalTwoParticleFourierBasis_apply, coef] using h i)

theorem isSymmetric_iff (u : PhysicalTwoParticleL2 L) :
    IsSymmetric L u ↔ ∀ p, coef L u p.swap = coef L u p := by
  constructor
  · intro h p
    have := congrArg (fun v => coef L v p) h
    simp only [coef_swapL] at this
    exact this
  · intro h
    apply eq_of_coef_eq
    intro p
    rw [coef_swapL, h]

end LiebLiniger.FixedPeriod.A002
