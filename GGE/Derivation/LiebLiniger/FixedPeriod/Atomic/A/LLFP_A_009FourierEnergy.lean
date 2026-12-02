import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_009Identification
import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_009ReuseLpFourierInner
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! The standard extended positive Fourier energy on the physical two-torus.
These definitions do not assert that its associated self-adjoint operator has
already been constructed, or identify its domain with weak derivatives. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ENNReal
namespace LiebLiniger.FixedPeriod
open LLFP.A009Reuse
variable (L : ℝ) [Fact (0 < L)]

/-- Physical two-torus Hilbert space with unnormalized product volume. -/
abbrev PhysicalTwoParticleL2 :=
  Lp ℂ 2 ((volume : Measure (AddCircle L)).prod (volume : Measure (AddCircle L)))

/-- Extended positive fourth energy, retaining every Fourier mode and both
fourth powers. No divergent real-valued sum is used. -/
def physicalFourthEnergy (u : PhysicalTwoParticleL2 L) : ℝ≥0∞ :=
  ∑' p : ℤ × ℤ, ENNReal.ofReal (physicalFreeFourthFourierWeight L p *
    ‖⟪physicalTwoParticleFourierModeLp L p, u⟫_ℂ‖ ^ 2)

/-- The finite-energy domain of the standard fourth-order Fourier form. -/
def physicalFourthFourierFormDomain : Set (PhysicalTwoParticleL2 L) :=
  {u | physicalFourthEnergy L u < ⊤}

/-- Exact real summability criterion for the extended positive energy. -/
theorem physicalFourthEnergy_ne_top_iff (u : PhysicalTwoParticleL2 L) :
    physicalFourthEnergy L u ≠ ⊤ ↔
      Summable (fun p : ℤ × ℤ => physicalFreeFourthFourierWeight L p *
        ‖⟪physicalTwoParticleFourierModeLp L p, u⟫_ℂ‖ ^ 2) := by
  constructor
  · intro h
    have hs := ENNReal.summable_toReal h
    have hn (p : ℤ × ℤ) :
        0 ≤ physicalFreeFourthFourierWeight L p *
        ‖⟪physicalTwoParticleFourierModeLp L p, u⟫_ℂ‖ ^ 2 := by
      unfold physicalFreeFourthFourierWeight
      positivity
    simpa only [ENNReal.toReal_ofReal (hn _)] using hs
  · exact Summable.tsum_ofReal_ne_top

/-- Infinite extended Fourier energy of the very same accepted A-007 wave,
for every positive amplitude and the whole source momentum interval. -/
theorem contact_physicalFourthEnergy_eq_top (k C : ℝ)
    (hk : k ∈ Set.Ioo 0 (Real.pi / L)) (hC : 0 < C) :
    physicalFourthEnergy L (contactTwoParticleLp L k C) = ⊤ := by
  by_contra h
  rw [contactTwoParticleLp_eq_bethe] at h
  have hs := (physicalFourthEnergy_ne_top_iff L _).mp h
  exact (bethePhysicalHilbertFourthTerm_not_summable L C k hC Fact.out hk.1 hk.2) hs

/-- The accepted physical contact wave lies outside the finite-energy
Fourier form domain. Operator/weak-derivative identification is separate. -/
theorem contact_not_mem_physicalFourthFourierFormDomain (k C : ℝ)
    (hk : k ∈ Set.Ioo 0 (Real.pi / L)) (hC : 0 < C) :
    contactTwoParticleLp L k C ∉ physicalFourthFourierFormDomain L := by
  change ¬ physicalFourthEnergy L (contactTwoParticleLp L k C) < ⊤
  rw [contact_physicalFourthEnergy_eq_top L k C hk hC]
  exact lt_irrefl _

end LiebLiniger.FixedPeriod
