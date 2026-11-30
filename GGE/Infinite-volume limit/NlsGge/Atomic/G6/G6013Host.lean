import Mathlib
import NlsGge.ThirdConsultation.G6.RealCartesianBirkhoff

/-
   Hosts the one design name the G6-013/G6-014 heads need that no NlsGge module defines (grep of NlsGge/, Armstrong/ and


   NlsGge/ThirdConsultation/G6/RealCartesianBirkhoff.lean declarations (not redeclared). -/
set_option autoImplicit false

open Set Filter Topology MeasureTheory
open NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.GK38

namespace NlsGge.GKDefinitionDesign
noncomputable section

def inverseBirkhoffCartesian : CartesianReal → PhysicalL2 :=
  Function.invFun realBirkhoffCartesian

end
end NlsGge.GKDefinitionDesign
