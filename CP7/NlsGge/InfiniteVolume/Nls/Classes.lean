import NlsGge.InfiniteVolume.Nls.PathSpaces
import NlsGge.InfiniteVolume.PositiveEnergy.InverseNorms

/-! # CP7 DEF-NS-AVERAGED-CLASS
Literal independently approved averaged-energy predicates.
-/

noncomputable section
open scoped ContDiff ENNReal NNReal Topology
open MeasureTheory Filter NlsGge.InfiniteVolume

namespace NlsGge.InfiniteVolume.Nls

/-- Nonnegative extended density, locally integrable on space-time. -/
def LocalEnergyIntegrable (D : ℝ × ℝ → ℝ≥0∞) : Prop :=
  AEMeasurable D volume ∧ ∀ R : ℝ, 0 < R →
    (∫⁻ z in Set.Icc (-R, -R) (R, R), D z) < ⊤

/-- An absolutely continuous upper bound for spatially averaged time measures. -/
def AveragedUpperBound (D : ℝ × ℝ → ℝ≥0∞) (g : ℝ → ℝ) : Prop :=
  (∀ t : ℝ, 0 ≤ g t) ∧ LocallyIntegrable g volume ∧
    ∀ τ₀ τ₁ : ℝ, τ₀ < τ₁ →
      Filter.limsup (fun R : ℝ => (ENNReal.ofReal (2 * R))⁻¹ *
        ∫⁻ t in Set.Icc τ₀ τ₁, ∫⁻ x in Set.Icc (-R) R, D (t, x)) atTop ≤
        ENNReal.ofReal (∫ t in Set.Icc τ₀ τ₁, g t)

/-- The full deterministic comparison class; no jet-growth condition. -/
def InAveragedEnergyClass (p a b : ℝ) (u : SmoothNlsPath) : Prop :=
  IsSolution u ∧
    let D := fun z : ℝ × ℝ => PositiveEnergy.energy p a b (evaluate z.1 u) z.2
    LocalEnergyIntegrable D ∧ ∃ g : ℝ → ℝ, AveragedUpperBound D g

end NlsGge.InfiniteVolume.Nls
