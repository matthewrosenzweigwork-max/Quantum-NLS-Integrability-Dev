import NlsGge.InfiniteVolume.PositiveEnergy.UndampedDivergenceAssembly
import NlsGge.InfiniteVolume.PositiveEnergy.GaussianDivergence

/-! CP7 MO-06 (LEAN_CORE): the completed pointwise energy divergence, proved from the
certified MO-17 `physicalGaussian_completed_jet_trace` through the assembly helper. -/
noncomputable section
open MeasureTheory NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Specification

namespace NlsGge.InfiniteVolume.PositiveEnergy

theorem completed_pointwise_energy_divergence
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : IsConvexReference p b sc)
    (β : ℕ → ℝ) (hβ : IsAdmissible p b β)
    (P : Measure SmoothLocal) [IsProbabilityMeasure P]
    (hP : LocallyGaussianAC p b hp hb sc hsc P) :
    (∀ x : ℝ, ∀ᵐ u ∂P, energy p 0 b u x = ⊤) ∧
    (∃ E : Set SmoothLocal, MeasurableSet E ∧ P E = 1 ∧
      ∀ u ∈ E, ∀ᵐ x ∂(volume : Measure ℝ), energy p 0 b u x = ⊤) ∧
    ((∃ c : ℝ, 0 < c ∧ ∃ J₁ : ℕ, ∀ j : ℕ, J₁ ≤ j → c * factorialWeight p b j ≤ |β j|) →
      (∀ (J₀ : ℕ) (x : ℝ), ∀ᵐ u ∂P, absoluteEnergy β 0 J₀ u x = ⊤) ∧
      (∃ E : Set SmoothLocal, MeasurableSet E ∧ P E = 1 ∧
        ∀ u ∈ E, ∀ J₀ : ℕ, ∀ᵐ x ∂(volume : Measure ℝ), absoluteEnergy β 0 J₀ u x = ⊤)) :=
  completed_pointwise_energy_divergence_of_trace p b hp hb sc hsc β hβ P hP
    (fun L hL x => (physicalGaussian_completed_jet_trace p b hp hb sc hsc L hL x).2.2.2.2)

end NlsGge.InfiniteVolume.PositiveEnergy
