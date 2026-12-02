import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_009WeakPartials

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ENNReal
namespace LiebLiniger.FixedPeriod
open LLFP.A009Reuse
variable (L : ℝ) [Fact (0 < L)]

/-- Canonical isometric regrouping of the two physical coordinates. -/
def physicalTwoCoordinateTransport : PhysicalTwoParticleL2 L →ₗᵢ[ℂ]
    Quantum.ProductL2 (volume : Measure (AddCircle L)) (Fin 2) :=
  Lp.compMeasurePreservingₗᵢ ℂ
    (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => AddCircle L))
    (measurePreserving_piFinTwo (fun _ : Fin 2 =>
      (volume : Measure (AddCircle L))))

/-- Restriction of the same extended physical fourth form to the accepted
symmetric sector. Fourier modes are tested in the ambient physical sector;
individual product modes need not themselves be symmetric. -/
def physicalSymmetricFourthEnergy
    (u : Quantum.SymmetricSector (volume : Measure (AddCircle L)) 2) : ℝ≥0∞ :=
  ∑' p : ℤ × ℤ, ENNReal.ofReal (physicalFreeFourthFourierWeight L p *
    ‖⟪physicalTwoCoordinateTransport L (physicalTwoParticleFourierModeLp L p),
      (u : Quantum.ProductL2 (volume : Measure (AddCircle L)) (Fin 2))⟫_ℂ‖ ^ 2)

def physicalSymmetricFourthFormDomain :
    Set (Quantum.SymmetricSector (volume : Measure (AddCircle L)) 2) :=
  {u | physicalSymmetricFourthEnergy L u < ⊤}

/-- Exact equality of fourth energies across the accepted A-007 transport. -/
theorem contactSymmetricSector_fourthEnergy_eq (k C : ℝ) :
    physicalSymmetricFourthEnergy L (contactSymmetricSector L k C) =
      physicalFourthEnergy L (contactTwoParticleLp L k C) := by
  unfold physicalSymmetricFourthEnergy physicalFourthEnergy
  rw [contactSymmetricSector_coe_eq_bethe_transport, contactTwoParticleLp_eq_bethe]
  congr 1
  funext p
  rw [← physicalTwoCoordinateTransport]
  rw [(physicalTwoCoordinateTransport L).inner_map_map]

/-- Infinite fourth form energy of the actual accepted symmetric-sector vector. -/
theorem contactSymmetricSector_fourthEnergy_eq_top (k C : ℝ)
    (hk : k ∈ Set.Ioo 0 (Real.pi / L)) (hC : 0 < C) :
    physicalSymmetricFourthEnergy L (contactSymmetricSector L k C) = ⊤ := by
  rw [contactSymmetricSector_fourthEnergy_eq]
  exact contact_physicalFourthEnergy_eq_top L k C hk hC

theorem contactSymmetricSector_not_mem_fourthFormDomain (k C : ℝ)
    (hk : k ∈ Set.Ioo 0 (Real.pi / L)) (hC : 0 < C) :
    contactSymmetricSector L k C ∉ physicalSymmetricFourthFormDomain L := by
  change ¬ physicalSymmetricFourthEnergy L (contactSymmetricSector L k C) < ⊤
  rw [contactSymmetricSector_fourthEnergy_eq_top L k C hk hC]
  exact lt_irrefl _

/-- The very witnesses supplied by accepted A-007 have infinite extended
physical fourth energy and lie outside its finite-energy form domain, for
every positive physical coupling and period. -/
theorem exists_normalized_symmetric_contactSector_infinite_fourthEnergy
    (ε : ℝ) (hε : 0 < ε) :
    ∃ k C : ℝ, k ∈ Set.Ioo 0 (Real.pi / L) ∧
      2 * k * Real.tan (k * L / 2) = ε ∧ 0 < C ∧
      ‖contactSymmetricSector L k C‖ = 1 ∧
      physicalSymmetricFourthEnergy L (contactSymmetricSector L k C) = ⊤ ∧
      contactSymmetricSector L k C ∉ physicalSymmetricFourthFormDomain L := by
  obtain ⟨k, C, hk, hr, hC, hn, _, _⟩ :=
    exists_normalized_symmetric_contactSector ε L hε
  exact ⟨k, C, hk, hr, hC, hn,
    contactSymmetricSector_fourthEnergy_eq_top L k C hk hC,
    contactSymmetricSector_not_mem_fourthFormDomain L k C hk hC⟩

end LiebLiniger.FixedPeriod
