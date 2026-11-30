import Mathlib
import NlsGge.InfiniteVolume.Probability.TightSubsequence

/-!
# Tight sequences with a unique subsequential limit (spec `thm:PB-23`)

Production module for CP7 node PB-23.
Crosswalk path: NlsGge/Probability/UniqueWeakLimit.lean (spec/LEAN_CROSSWALK.csv line 46).



Depends on PB-12 (`NlsGge.InfiniteVolume.Probability.exists_tight_subsequence`).
-/

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

namespace NlsGge.Probability

/-- Tightness and a unique weak subsequential limit (spec `thm:PB-23`).
Hypothesis `hunique`: whenever a strictly increasing subsequence `φ` converges weakly
(bounded continuous tests) to a Borel probability `ν`, `ν` equals the given limit `μ`.
Conclusion: `λ_n → μ` weakly, tested against every bounded continuous real `f`. -/
theorem weak_convergence_of_unique_subsequential_limit
    {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (lam : ℕ → Measure X) [∀ n, IsProbabilityMeasure (lam n)]
    (htight : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set X, IsCompact K ∧ ∀ n, 1 - ε ≤ lam n K)
    (μ : Measure X) [IsProbabilityMeasure μ]
    (hunique : ∀ (φ : ℕ → ℕ) (ν : Measure X), StrictMono φ → IsProbabilityMeasure ν →
        (∀ f : X →ᵇ ℝ, Tendsto (fun k => ∫ x, f x ∂(lam (φ k))) atTop (𝓝 (∫ x, f x ∂ν))) →
        ν = μ) :
    ∀ f : X →ᵇ ℝ, Tendsto (fun n => ∫ x, f x ∂(lam n)) atTop (𝓝 (∫ x, f x ∂μ)) := by
  intro f
  by_contra hnot
  rw [Metric.tendsto_nhds] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  obtain ⟨ns, hns_mono, hns⟩ := Filter.extraction_of_frequently_atTop hfreq
  have htight' : ∀ ε' : ℝ≥0∞, 0 < ε' → ∃ K : Set X, IsCompact K ∧
      ∀ n, 1 - ε' ≤ lam (ns n) K := by
    intro ε' hε'
    obtain ⟨K, hK, h⟩ := htight ε' hε'
    exact ⟨K, hK, fun n => h (ns n)⟩
  obtain ⟨⟨φ', ν, hφ', hν, hconv⟩, -⟩ :=
    NlsGge.InfiniteVolume.Probability.exists_tight_subsequence (lam := fun k => lam (ns k)) htight'
  have hνμ : ν = μ :=
    hunique (fun k => ns (φ' k)) ν (hns_mono.comp hφ') hν (fun g => hconv g)
  have hlim := hconv f
  rw [hνμ] at hlim
  have hev := Metric.tendsto_nhds.mp hlim ε hε
  obtain ⟨k, h1, h2⟩ := (hev.and (Eventually.of_forall fun k => hns (φ' k))).exists
  exact absurd h1 (not_lt.mpr h2)

end NlsGge.Probability
