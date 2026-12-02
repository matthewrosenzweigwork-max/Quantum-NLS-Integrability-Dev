import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_010Defs

/-!
LLFP-A-010: on the two-particle sector the general `dΓ` form of this node is exactly the physical
two-torus Fourier form of accepted A-009. The `N = 2` product mode is the A-009 mode transported along the
canonical regrouping `physicalTwoCoordinateTransport`.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal InnerProductSpace
namespace LiebLiniger.FixedPeriod.A010
open LiebLiniger.FixedPeriod.Quantum AddCircle LLFP.A009Reuse

variable (L : ℝ) [Fact (0 < L)]

theorem productMode_two (m : Fin 2 → ℤ) :
    productMode L 2 m =
      physicalTwoCoordinateTransport L (physicalTwoParticleFourierModeLp L (m 0, m 1)) := by
  apply Lp.ext
  have h1 : (productMode L 2 m : (Fin 2 → AddCircle L) → ℂ) =ᵐ[Measure.pi fun _ : Fin 2 =>
      (volume : Measure (AddCircle L))] productCharacter L 2 m :=
    ContinuousMap.coeFn_toLp _ _
  have h2 := Lp.coeFn_compMeasurePreserving (physicalTwoParticleFourierModeLp L (m 0, m 1))
    (measurePreserving_piFinTwo (fun _ : Fin 2 => (volume : Measure (AddCircle L))))
  have h3 := (measurePreserving_piFinTwo (fun _ : Fin 2 =>
    (volume : Measure (AddCircle L)))).quasiMeasurePreserving.ae_eq_comp
      (physicalTwoParticleFourierModeLp_ae L (m 0, m 1))
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  have hL : ((Real.sqrt L : ℂ) ^ 2) = (L : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Fact.out : 0 < L).le]
  have hx2' : (physicalTwoCoordinateTransport L
      (physicalTwoParticleFourierModeLp L (m 0, m 1)) : (Fin 2 → AddCircle L) → ℂ) x =
      (physicalTwoParticleFourierModeLp L (m 0, m 1) :
        AddCircle L × AddCircle L → ℂ) (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => AddCircle L) x) :=
    hx2
  rw [hx1, hx2']
  refine Eq.trans ?_ hx3.symm
  simp only [productCharacter, ContinuousMap.coe_mk, Function.comp_apply, Fin.prod_univ_two,
    physicalTwoParticleFourierMode, hL, one_div]
  rfl

end LiebLiniger.FixedPeriod.A010
