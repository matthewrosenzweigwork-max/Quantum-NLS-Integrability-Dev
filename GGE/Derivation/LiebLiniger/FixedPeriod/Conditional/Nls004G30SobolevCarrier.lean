import LiebLiniger.FixedPeriod.Conditional.Nls004G30Base
import LiebLiniger.FixedPeriod.Conditional.Nls004G28Carriers

/-! Support-only coefficient-preserving adapter for the frozen G30 carrier. -/
set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional.Nls004
open NlsGge.Pilot NlsGge.Sobolev38 NlsGge.Birkhoff
open LiebLiniger.FixedPeriod.Quantum

private def g30CarrierIdentity (r : ℝ) : SobolevCarrier38 r ≃L[ℝ] SobolevHilbert r where
  toFun := ofCarrier38 r
  invFun := toCarrier38 r
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := continuous_ofCarrier38 r
  continuous_invFun := continuous_toCarrier38 r

/-- Identity on coefficients; the two physical dilation factors cancel. -/
def g30CarrierEquiv (L r : ℝ) [Fact (0 < L)] :
    SobolevCarrier38 r ≃L[ℝ] PhysicalHr L r :=
  (((g30CarrierIdentity r).trans (physicalHrOneToSobolevHilbert r).symm).trans
    (physicalHrScale L r).symm).trans
      (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := PhysicalHr L r)
        (Units.mk0 (Real.sqrt L) (Real.sqrt_pos.mpr (Fact.out : 0 < L)).ne'))

theorem g30CarrierEquiv_apply (L r : ℝ) [Fact (0 < L)]
    (u : SobolevCarrier38 r) (m : ℤ) :
    (g30CarrierEquiv L r u : ℤ → ℂ) m = carrierCoe38 r u m := by
  change (Real.sqrt L : ℂ) *
    ((physicalHrScale L r).symm ((physicalHrOneToSobolevHilbert r).symm
      (ofCarrier38 r u)) : ℤ → ℂ) m = _
  rw [physicalHrScale_symm_apply, physicalHrOneToSobolevHilbert_symm_apply,
    ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr (Fact.out : 0 < L)).ne',
    Complex.ofReal_one, one_mul]
  rfl

theorem g30CarrierEquiv_symm_apply (L r : ℝ) [Fact (0 < L)]
    (x : PhysicalHr L r) (m : ℤ) :
    carrierCoe38 r ((g30CarrierEquiv L r).symm x) m = (x : ℤ → ℂ) m := by
  rw [← g30CarrierEquiv_apply L r, (g30CarrierEquiv L r).apply_symm_apply]

#print axioms g30CarrierIdentity

end LiebLiniger.FixedPeriod.Conditional.Nls004
