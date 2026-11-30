import Mathlib
import NlsGge.ThirdConsultation.G5033Host

/-
   Hosts pairGradient, pairHamiltonianField, pairPoisson. Bodies are byte-identical extractions from Pro round 9


   worker folders (2026-10-31). Armstrong imports reach only through G5033Host (Armstrong.Work.ActualCartesianXYModels, in the X-006 closure). -/
set_option autoImplicit false

open Set Filter Topology
open NlsGge.Pilot NlsGge.GK38

namespace NlsGge.GKDefinitionDesign
noncomputable section

def pairGradient (f : PotPair → ℂ) (φ : PotPair) : PotPair :=
  pairGradientCLM (fderiv ℂ f φ)

def pairHamiltonianField (g : PotPair → ℂ) (φ : PotPair) : PotPair :=
  (-Complex.I • (pairGradient g φ).2, Complex.I • (pairGradient g φ).1)

def pairPoisson (f g : PotPair → ℂ) (φ : PotPair) : ℂ :=
  fderiv ℂ f φ (pairHamiltonianField g φ)

end
end NlsGge.GKDefinitionDesign
