import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_009PhysicalOperator

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ENNReal
namespace LiebLiniger.FixedPeriod
open LLFP.A009Reuse A009
variable (L : ℝ) [Fact (0 < L)]

/-- The physical multiplier of minus a second derivative. -/
def physicalSecondFrequency (n : ℤ) : ℝ := (2 * Real.pi * (n : ℝ) / L) ^ 2

/-- The maximal spectral realization of `-∂₁²` and `-∂₂²`, respectively. -/
def physicalSecondPartialOperator (j : Fin 2) :
    PhysicalTwoParticleL2 L →ₗ.[ℂ] PhysicalTwoParticleL2 L :=
  diagonalOperator (physicalTwoParticleFourierBasis L)
    (fun p => physicalSecondFrequency L (if j = 0 then p.1 else p.2))

theorem physicalFourthWeight_eq_secondSquares (p : ℤ × ℤ) :
    physicalFreeFourthFourierWeight L p =
      physicalSecondFrequency L p.1 ^ 2 + physicalSecondFrequency L p.2 ^ 2 := by
  unfold physicalFreeFourthFourierWeight physicalSecondFrequency
  ring

theorem physicalSecondFrequency_norm_sq (n : ℤ) (c : ℂ) :
    ‖(physicalSecondFrequency L n : ℂ) * c‖ ^ 2 =
      physicalSecondFrequency L n ^ 2 * ‖c‖ ^ 2 := by
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- The fourth Fourier form domain is precisely the intersection of the
maximal domains of the two second-partial Fourier operators. The identification
of these with distributional weak derivatives is a separate analytic statement. -/
theorem physicalFourthFormDomain_iff_secondPartials (u : PhysicalTwoParticleL2 L) :
    u ∈ physicalFourthFourierFormDomain L ↔
      u ∈ (physicalSecondPartialOperator L 0).domain ∧
      u ∈ (physicalSecondPartialOperator L 1).domain := by
  change physicalFourthEnergy L u < ⊤ ↔ _
  rw [lt_top_iff_ne_top, physicalFourthEnergy_ne_top_iff]
  have hdom (j : Fin 2) : u ∈ (physicalSecondPartialOperator L j).domain ↔
      Summable (fun p : ℤ × ℤ =>
        physicalSecondFrequency L (if j = 0 then p.1 else p.2) ^ 2 *
          ‖⟪physicalTwoParticleFourierModeLp L p, u⟫_ℂ‖ ^ 2) := by
    simpa only [physicalSecondPartialOperator, physicalTwoParticleFourierBasis_apply,
      physicalSecondFrequency_norm_sq] using
      mem_diagonalDomain_iff_summable (physicalTwoParticleFourierBasis L)
        (fun p => physicalSecondFrequency L (if j = 0 then p.1 else p.2)) u
  rw [hdom, hdom]
  simp only [ite_true, Fin.one_eq_zero_iff, OfNat.ofNat_ne_zero, ite_false]
  have he (p : ℤ × ℤ) :
      physicalFreeFourthFourierWeight L p *
          ‖⟪physicalTwoParticleFourierModeLp L p, u⟫_ℂ‖ ^ 2 =
      physicalSecondFrequency L p.1 ^ 2 * ‖⟪physicalTwoParticleFourierModeLp L p, u⟫_ℂ‖ ^ 2 +
      physicalSecondFrequency L p.2 ^ 2 * ‖⟪physicalTwoParticleFourierModeLp L p, u⟫_ℂ‖ ^ 2 := by
    rw [physicalFourthWeight_eq_secondSquares, add_mul]
  simp_rw [he]
  constructor
  · intro hs
    constructor
    · apply Summable.of_nonneg_of_le (fun p => by positivity) (fun p => ?_) hs
      exact le_add_of_nonneg_right (by positivity)
    · apply Summable.of_nonneg_of_le (fun p => by positivity) (fun p => ?_) hs
      exact le_add_of_nonneg_left (by positivity)
  · rintro ⟨hs, ht⟩
    exact hs.add ht

end LiebLiniger.FixedPeriod
