import NlsGge.InfiniteVolume.Specification.SP01FullAssembly
import NlsGge.Signed.FP06Chain
import NlsGge.Signed.FP05Main
import NlsGge.Signed.FP01Signed
import NlsGge.InfiniteVolume.Moments.MO01Root

/-! ===== SP-05 GRAND: unconditional composition (author sp05-canon2, 2026-11-21). No statement is changed. ===== -/
namespace NlsGge.Specification.SP05Grand

/-- the lane `MO03Cond.MO01Statement` (Lane.MO03ProofData) is definitionally the MO01Root statement (inlined text, route (i)). -/
theorem mo01_pin : NlsGge.InfiniteVolume.Moments.MO03Cond.MO01Statement =
    NlsGge.InfiniteVolume.Moments.MO01Statement := rfl

theorem fp05_holds : NlsGge.Signed.Periodic.FP05Statement :=
  NlsGge.Signed.Periodic.FP05Root1121.FP05_of_FP04_FP06_FP11 NlsGge.Signed.Periodic.fp04Statement_holds
    NlsGge.Signed.Periodic.FP06ChainD1.fp06_holds NlsGge.Signed.Periodic.FP06ChainD1.fp11_holds

theorem fp01_signed_holds : NlsGge.Signed.Periodic.FP01SignedStatement :=
  NlsGge.Signed.Periodic.signed_fixed_period_identification_signed_of_FP05 fp05_holds

theorem sp01_holds : NlsGge.Specification.SP01R4.SP01Full :=
  NlsGge.Specification.SP01C3.sp01Full_of_FP01 fp01_signed_holds

theorem mo01_lane_holds : NlsGge.InfiniteVolume.Moments.MO03Cond.MO01Statement :=
  cast mo01_pin.symm NlsGge.Signed.Periodic.FP06ChainD1.mo01_holds

/-- **SP-05**, with no hypotheses. -/
theorem sp05_unconditional : NlsGge.Specification.SP05Cond.SP05Statement :=
  NlsGge.Specification.SP05Final.sp05_final sp01_holds fp01_signed_holds mo01_lane_holds

end NlsGge.Specification.SP05Grand

example : type_of% @NlsGge.Specification.SP05Grand.sp05_unconditional = NlsGge.Specification.SP05Cond.SP05Statement := rfl

#print axioms NlsGge.Specification.SP05Grand.mo01_pin
#print axioms NlsGge.Specification.SP05Grand.fp05_holds
#print axioms NlsGge.Specification.SP05Grand.fp01_signed_holds
#print axioms NlsGge.Specification.SP05Grand.sp01_holds
#print axioms NlsGge.Specification.SP05Grand.mo01_lane_holds
#print axioms NlsGge.Specification.SP05Grand.sp05_unconditional
