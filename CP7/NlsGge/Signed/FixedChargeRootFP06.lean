import NlsGge.Signed.FixedChargeRoot
import NlsGge.Signed.FiniteGapLimit

/-! Round 97 (hard-chain): FP-11 conditional only on FP-06, FP-04 being discharged by `fp04Statement_holds`. -/
set_option autoImplicit false

namespace NlsGge.Signed.Periodic.FixedChargeRoot

theorem fixed_charge_reference_reserve_of_FP06 : FP06Statement → FP11Statement :=
  fixed_charge_reference_reserve_of_FP04_FP06 NlsGge.Signed.Periodic.fp04Statement_holds

end NlsGge.Signed.Periodic.FixedChargeRoot

