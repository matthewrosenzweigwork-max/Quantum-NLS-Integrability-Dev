import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_007SymmetricCarrier
import Mathlib.Data.Finite.Perm
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod

theorem contact_perm_finTwo_cases (σ : Equiv.Perm (Fin 2)) :
    σ = 1 ∨ σ = Equiv.swap 0 1 := by
  decide +revert

/-- Exact permutation symmetry of the original physical wave when the two
coordinates are indexed by Fin 2. -/
theorem contactFinTwo_wave_fixed (L k C : ℝ) [Fact (0 < L)]
    (σ : Equiv.Perm (Fin 2)) (z : Fin 2 → AddCircle L) :
    contactTwoParticleWave L k C (z (σ 0), z (σ 1)) =
      contactTwoParticleWave L k C (z 0, z 1) := by
  rcases contact_perm_finTwo_cases σ with h | h
  · subst σ
    simp
  · subst σ
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
    change contactTwoParticleContinuous L k C (z 1, z 0) =
      contactTwoParticleContinuous L k C (z 0, z 1)
    exact (contactTwoParticleContinuous_swap L k C (z 0) (z 1)).symm

end LiebLiniger.FixedPeriod
end
