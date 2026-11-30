import NlsGge.Signed.GaussianJacobianPhysical
import NlsGge.Signed.FourierLikelihoodIdentification
import NlsGge.Signed.FourierLikelihoodInProbability
import NlsGge.Signed.FourierLikelihoodLimitLocalized

/-! PROPOSED module `NlsGge.Signed.FP06Reduction` (static2, unreviewed).
The built period-one physical Jacobian bridge `physicalJacobianBridgeOne_holds` discharges FP-06 propositions 1 and 2;
`FP06Statement` then reduces to the single localized normalizer limit `FP06LocalizedNormalizer`. -/
set_option autoImplicit false
namespace NlsGge.Signed.Periodic.FP06HC

/-- FP-06 proposition 1 (likelihood identification), unconditionally from the built bridge. -/
theorem fp06Prop1_holds : FP06LikelihoodIdentification :=
  NlsGge.Signed.Periodic.fp06Prop1_of_bridgeOne NlsGge.Signed.Periodic.physicalJacobianBridgeOne_holds

/-- FP-06 proposition 2 (likelihood converges in probability), unconditionally from the built bridge. -/
theorem fp06Prop2_holds : FP06LikelihoodInProbability :=
  NlsGge.Signed.Periodic.SonnetA2.fp06LikelihoodInProbability_of_bridgeOne
    NlsGge.Signed.Periodic.physicalJacobianBridgeOne_holds

/-- `FP06Statement` conditional only on the localized normalizer limit. -/
theorem FP06Statement_of_localized (hloc : FP06LocalizedNormalizer) :
    NlsGge.Signed.Periodic.FixedChargeRoot.FP06Statement :=
  fp06Statement_of_localized fp06Prop1_holds fp06Prop2_holds hloc

end NlsGge.Signed.Periodic.FP06HC

