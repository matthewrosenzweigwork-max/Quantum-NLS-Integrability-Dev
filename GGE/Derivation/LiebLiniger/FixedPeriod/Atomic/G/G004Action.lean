import LiebLiniger.FixedPeriod.Discharged.G002Discharged
import LiebLiniger.FixedPeriod.Discharged.Q6003Discharged
import LiebLiniger.FixedPeriod.Atomic.G.LLFP_G_003
import LiebLiniger.FixedPeriod.Atomic.S5.LLFP_S5_008
import LiebLiniger.FixedPeriod.Conditional.Nls004NodeGibbs

/-!
# G-004: bounded convergence on the full action space

The only mathematical inputs are accepted statements of G-002, G-003,
Q6-003, S4-016, S5-008 and NLS-GIBBS. All coefficients, actions and zero
modes are retained. No Birkhoff or Wigner premise is introduced.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Set NlsGge NlsGge.Pilot
open scoped Topology ENNReal

namespace LiebLiniger.FixedPeriod.G004

open Conditional Conditional.Nls004 Spectral PhysicalQuantiles S5Density Discharged

variable {c : ℕ → ℝ} (cb : CoefficientBounds c) (L : ℝ) [Fact (0 < L)]

/-- The retained classical action density has unit mass. -/
theorem classical_density_integral :
    ∫ E, classicalDensity L (c := c) E ∂fullWeightActionLaw cb L = 1 := by
  rcases Nls004Node.gibbs_node_statement L c cb with
    ⟨_, _, _, _, _, hZ, hZpos, _, _, _, _, _, _⟩
  change (∫ E, Real.exp (-g30Remainder L c E) / g30TargetNormalizer L c
    ∂fullWeightActionLaw cb L) = 1
  rw [integral_div, ← hZ]
  exact div_self hZpos.ne'

/-- The discharged full-sequence eigenstate limit holds almost surely under
the unchanged exponential action law. The null-complement extension is G-002's. -/
theorem diagonal_weyl_tendsto_ae (f : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    ∀ᵐ E ∂fullWeightActionLaw cb L,
      Tendsto (fun ε : ℝ => LLFPQ6_weylExpectation cb L ε E f) (𝓝[>] 0)
        (𝓝 (LLFPG002_classicalWeyl cb L Phi_actual f E)) := by
  have hg := LLFPG002_discharged cb L 1 (by norm_num) f
  filter_upwards [admissibleActionSet_ae cb L] with E hE
  let D : Actions := ⟨L, Fact.out, c, cb, E, hE.1,
    (fullWeightActionSum_ne_top_iff cb L E hE.1).1 hE.2.ne⟩
  rw [hg.2.2.2.2 E hE]
  exact LLFPQ6003_discharged D f

/-- Integrating the bounded diagonal Weyl limit against the exact quantum
densities gives its retained classical action-mixture integral. -/
theorem action_weyl_tendsto (f : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    Tendsto (fun ε : ℝ => ∫ E,
      quantumDensity L cb ε E • LLFPQ6_weylExpectation cb L ε E f
        ∂fullWeightActionLaw cb L) (𝓝[>] 0)
      (𝓝 (∫ E, classicalDensity L (c := c) E •
        LLFPG002_classicalWeyl cb L Phi_actual f E ∂fullWeightActionLaw cb L)) := by
  have hg := LLFPG002_discharged cb L 1 (by norm_num) f
  have hd := llfp_s5_008 L cb
  have hp := hd.2.2.1 1 le_rfl
  simp only [ENNReal.ofReal_one] at hp
  exact G003.bounded_test_density_tendsto (fullWeightActionLaw cb L)
    (classicalDensity L (c := c)) (quantumDensity L cb)
    (LLFPG002_classicalWeyl cb L Phi_actual f)
    (fun ε E => LLFPQ6_weylExpectation cb L ε E f)
    (memLp_one_iff_integrable.mp hp.2.1)
    (Eventually.of_forall fun E => (hd.2.2.2.2 E).1)
    (classical_density_integral cb L)
    (fun ε _ => memLp_one_iff_integrable.mp (hp.1 ε)) hp.2.2
    hg.2.2.1
    (fun ε hε => (LLFPG002_discharged cb L ε hε f).1)
    hg.2.2.2.1
    (fun ε hε => (LLFPG002_discharged cb L ε hε f).2.1)
    (diagonal_weyl_tendsto_ae cb L f)

end LiebLiniger.FixedPeriod.G004
