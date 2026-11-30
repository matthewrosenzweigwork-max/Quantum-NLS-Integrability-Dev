import Mathlib
import NlsGge.ThirdConsultation.M.M033Host

/-
   NlsGge/ThirdConsultation/M/SpectralRadiusHost.lean, namespace NlsGge.ThirdConsultation.MEstimates.

   "If MEstimates.spectralRadius has not been hosted yet, its sole design body is unchanged").
   grep NlsGge/ (2026-11-02): no `spectralRadius` anywhere (the namespace MEstimates exists in M/Round5b.lean with
   derivativeSupNorm only). MTwoMode.H1Norm and M.SobolevR are the landed M033Host / M005 owners. -/
set_option autoImplicit false
noncomputable section

namespace NlsGge.ThirdConsultation.MEstimates

def spectralRadius (u : M.SobolevR 1) : ℝ :=
  8 * Real.pi * MTwoMode.H1Norm u ^ 2

end NlsGge.ThirdConsultation.MEstimates
