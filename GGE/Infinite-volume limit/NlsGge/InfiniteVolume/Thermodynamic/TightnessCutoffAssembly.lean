import NlsGge.InfiniteVolume.Thermodynamic.TightnessCompactEmbedding
import NlsGge.InfiniteVolume.Thermodynamic.TightnessCompatibleProduct

/-! Generic cutoff-tail to compatible-product tightness, for proof:ST-01.
The physical use requires deriving the tail bound from FP-01/FP-08/MO-01
and certified ST-09. This file does not assert that still-open bridge. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal NNReal
namespace NlsGge.Thermodynamic.ST01Product
open NlsGge.InfiniteVolume NlsGge.Signed

/-- Stronger local squared-norm bounds in probability give compact cutoff
containment at the same precision and circles. No probabilistic compactness
or compatibility is supplied as an assumption. -/
theorem compact_cutoffs_of_stronger_norm_tails
    (S : ℝ → ℝ) (hS : ∀ r, 0 < S r) {σ : ℝ} (sys : GevreyCutoffSystem σ)
    {t s : ℝ} (hts : t < s)
    (P : ℕ → ProbabilityMeasure (LocalWeighted S hS s sys))
    (htail : ∀ m, ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ≥0,
      ∀ n, (P n : Measure (LocalWeighted S hS s sys)) {u | (R : ℝ≥0∞) <
        localNormSq sys (sobolevWeight S hS t) m u.val} ≤ ε) :
    ∀ m, ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ K : Set (WeightedCircle (sobolevWeight S hS s) (sys.T m)),
      IsCompact K ∧ ∀ n, (P n : Measure _) ((fun u =>
        localCoords sys (sobolevWeight S hS s) u m) ⁻¹' K)ᶜ ≤ ε := by
  intro m ε hε
  obtain ⟨R, hR⟩ := htail m ε hε
  obtain ⟨K, hK, hcontains⟩ := ST01Compact.compact_contains_stronger_normSq_sublevel
    S hS (sys.T_pos m) hts R
  refine ⟨K, hK, fun n => (measure_mono ?_).trans (hR n)⟩
  intro u hu
  change (R : ℝ≥0∞) < localNormSq sys (sobolevWeight S hS t) m u.val
  apply lt_of_not_ge
  intro hle
  exact hu (hcontains (localCoords sys (sobolevWeight S hS s) u m) hle)

end NlsGge.Thermodynamic.ST01Product
