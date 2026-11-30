import NlsGge.InfiniteVolume.Fields.Smooth
import NlsGge.Hierarchy.Positive.Definitions

/-!
# DEF-CHARGE-DENSITY: the integrable point-density mean


in `spec/roles/E01_definition_crosswalk.json`, DEF-CHARGE-DENSITY.
This module defines the mean under an arbitrary measure with explicit
integrability. The canonical specialization requires the actual thermodynamic
law from ST-02 and its local moments from MO-02; it is not supplied here.
-/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Pressure

open NlsGge.InfiniteVolume NlsGge.Hierarchy.Positive MeasureTheory

/-- Mean of the actual full graded density at the spatial origin. Integrability
is required before forming this real mean. This is a point-density expectation;
identification with a period-normalized charge requires translation invariance. -/
def chargeDensityMean (μ : Measure SmoothLocal) (j : ℕ)
    (_h_integrable : Integrable (fun u : SmoothLocal => density j u.toFun 0) μ) : ℝ :=
  ∫ u : SmoothLocal, density j u.toFun 0 ∂μ

end NlsGge.Pressure
