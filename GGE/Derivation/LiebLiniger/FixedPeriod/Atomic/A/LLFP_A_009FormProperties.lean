import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_009FourierEnergy
import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_009ReuseLpFourierOrthonormal
import Mathlib.Topology.Semicontinuity.Basic

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ENNReal
namespace LiebLiniger.FixedPeriod
open LLFP.A009Reuse
variable (L : ℝ) [Fact (0 < L)]

/-- Lower semicontinuity of the extended fourth Fourier energy in the actual
physical Hilbert norm. This is the analytic closedness property of the positive
form, independent of the still-open differential-operator identification. -/
theorem physicalFourthEnergy_lowerSemicontinuous :
    LowerSemicontinuous (physicalFourthEnergy L) := by
  have he : physicalFourthEnergy L = fun u =>
      ⨆ s : Finset (ℤ × ℤ), ∑ p ∈ s,
        ENNReal.ofReal (physicalFreeFourthFourierWeight L p *
          ‖⟪physicalTwoParticleFourierModeLp L p, u⟫_ℂ‖ ^ 2) := by
    funext u
    exact ENNReal.tsum_eq_iSup_sum
  rw [he]
  apply lowerSemicontinuous_iSup
  intro s
  apply Continuous.lowerSemicontinuous
  apply continuous_finsetSum
  intro p hp
  apply ENNReal.continuous_ofReal.comp
  exact continuous_const.mul ((continuous_const.inner continuous_id).norm.pow 2)

/-- Each bounded-energy sublevel is Hilbert-norm closed. -/
theorem physicalFourthEnergy_sublevel_isClosed (b : ℝ≥0∞) :
    IsClosed {u : PhysicalTwoParticleL2 L | physicalFourthEnergy L u ≤ b} := by
  exact (physicalFourthEnergy_lowerSemicontinuous L).isClosed_preimage b

/-- A genuine normalized physical Fourier mode has exactly its prescribed
fourth-order energy; the zero mode is included. -/
theorem physicalFourthEnergy_fourierMode (p : ℤ × ℤ) :
    physicalFourthEnergy L (physicalTwoParticleFourierModeLp L p) =
      ENNReal.ofReal (physicalFreeFourthFourierWeight L p) := by
  have ho := orthonormal_iff_ite.mp (physicalTwoParticleFourierModeLp_orthonormal L)
  classical
  unfold physicalFourthEnergy
  rw [tsum_eq_single p]
  · rw [ho p p]
    simp
  · intro q hq
    simp [ho, hq]

/-- Each physical Fourier eigenmode lies in the finite-energy domain. -/
theorem fourierMode_mem_physicalFourthFourierFormDomain (p : ℤ × ℤ) :
    physicalTwoParticleFourierModeLp L p ∈ physicalFourthFourierFormDomain L := by
  change physicalFourthEnergy L _ < ⊤
  rw [physicalFourthEnergy_fourierMode]
  exact ENNReal.ofReal_lt_top

end LiebLiniger.FixedPeriod
