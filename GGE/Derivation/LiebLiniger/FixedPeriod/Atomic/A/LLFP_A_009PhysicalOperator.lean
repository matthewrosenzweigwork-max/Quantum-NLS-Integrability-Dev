import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_009MultiplierDomain

/-! The actual maximal physical free fourth multiplier on the complete physical
Fourier basis. The operator has its genuine Hilbert-vector domain, rather than
an everywhere-defined real sum. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ENNReal
namespace LiebLiniger.FixedPeriod
open LLFP.A009Reuse A009
variable (L : ℝ) [Fact (0 < L)]

/-- `D₁⁴ + D₂⁴`, D=-i∂, as the maximal physical Fourier multiplier.
The physical period, product volume and the zero modes are retained. -/
def physicalFourthOperator : PhysicalTwoParticleL2 L →ₗ.[ℂ] PhysicalTwoParticleL2 L :=
  diagonalOperator (physicalTwoParticleFourierBasis L) (physicalFreeFourthFourierWeight L)

/-- Self-adjointness is proved for the constructed operator. -/
theorem physicalFourthOperator_isSelfAdjoint : IsSelfAdjoint (physicalFourthOperator L) :=
  diagonalOperator_isSelfAdjoint _ _

theorem physicalFourthOperator_isClosed : (physicalFourthOperator L).IsClosed :=
  (physicalFourthOperator_isSelfAdjoint L).isClosed

/-- Nonnegativity on the actual unbounded-operator domain. -/
theorem physicalFourthOperator_nonneg (u : (physicalFourthOperator L).domain) :
    0 ≤ (⟪(u : PhysicalTwoParticleL2 L), physicalFourthOperator L u⟫_ℂ).re := by
  apply diagonalOperator_nonneg
  intro p
  unfold physicalFreeFourthFourierWeight
  positivity

/-- Exact operator-domain criterion, which uses squared fourth-order
weights and is stronger than the quadratic-form-domain criterion. -/
theorem physicalFourthOperator_mem_domain_iff (u : PhysicalTwoParticleL2 L) :
    u ∈ (physicalFourthOperator L).domain ↔
      Summable (fun p : ℤ × ℤ =>
        ‖(physicalFreeFourthFourierWeight L p : ℂ) *
          ⟪physicalTwoParticleFourierModeLp L p, u⟫_ℂ‖ ^ 2) := by
  simpa only [physicalFourthOperator, physicalTwoParticleFourierBasis_apply] using
    mem_diagonalDomain_iff_summable (physicalTwoParticleFourierBasis L)
      (physicalFreeFourthFourierWeight L) u

/-- The positive square-root spectral multiplier, with its genuine maximal
domain. Its domain is identified with the finite-energy form below. -/
def physicalFourthRootOperator : PhysicalTwoParticleL2 L →ₗ.[ℂ] PhysicalTwoParticleL2 L :=
  diagonalOperator (physicalTwoParticleFourierBasis L)
    (fun p => Real.sqrt (physicalFreeFourthFourierWeight L p))

theorem physicalFourthRootOperator_isSelfAdjoint :
    IsSelfAdjoint (physicalFourthRootOperator L) := diagonalOperator_isSelfAdjoint _ _

/-- The standard physical fourth form domain is exactly the domain of its
positive square-root Fourier multiplier. -/
theorem physicalFourthFourierFormDomain_eq_rootDomain :
    physicalFourthFourierFormDomain L = (physicalFourthRootOperator L).domain := by
  ext u
  change physicalFourthEnergy L u < ⊤ ↔ _
  rw [lt_top_iff_ne_top, physicalFourthEnergy_ne_top_iff]
  change _ ↔ u ∈ (diagonalOperator (physicalTwoParticleFourierBasis L)
    (fun p => Real.sqrt (physicalFreeFourthFourierWeight L p))).domain
  rw [mem_diagonalDomain_iff_summable]
  simp only [physicalTwoParticleFourierBasis_apply]
  have he (p : ℤ × ℤ) :
      ‖(Real.sqrt (physicalFreeFourthFourierWeight L p) : ℂ) *
        ⟪physicalTwoParticleFourierModeLp L p, u⟫_ℂ‖ ^ 2 =
      physicalFreeFourthFourierWeight L p *
        ‖⟪physicalTwoParticleFourierModeLp L p, u⟫_ℂ‖ ^ 2 := by
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt]
    unfold physicalFreeFourthFourierWeight
    positivity
  simp_rw [he]

/-- The A-007 physical wave has no form-root image for the actual constructed
self-adjoint positive Fourier multiplier, on the full source parameter range. -/
theorem contact_not_mem_physicalFourthRootOperator_domain (k C : ℝ)
    (hk : k ∈ Set.Ioo 0 (Real.pi / L)) (hC : 0 < C) :
    contactTwoParticleLp L k C ∉ (physicalFourthRootOperator L).domain := by
  change contactTwoParticleLp L k C ∉
    ((physicalFourthRootOperator L).domain : Set (PhysicalTwoParticleL2 L))
  rw [← physicalFourthFourierFormDomain_eq_rootDomain]
  exact contact_not_mem_physicalFourthFourierFormDomain L k C hk hC

end LiebLiniger.FixedPeriod
