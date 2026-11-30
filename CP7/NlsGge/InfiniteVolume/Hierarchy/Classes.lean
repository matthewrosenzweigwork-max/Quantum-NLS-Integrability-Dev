import NlsGge.InfiniteVolume.Hierarchy.PathSpaces
import NlsGge.InfiniteVolume.Hierarchy.Energy
import NlsGge.InfiniteVolume.Hierarchy.Generators

/-!



`DEF-HI-GROWTH-CLASS` (𝒢, proposed `mixedJetClass`) and `DEF-HI-COMMON-CLASS` (𝓗, proposed `canonicalPathClass`);
crosswalk module 95 `Hierarchy/Classes.lean`.  Definitions only: no theorem, no `sorry`.  Paths, jets and compatibility
are the admitted HI-11 objects (PathSpaces.lean); the energy summand is the admitted DEF-HI-ENERGY summand.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal ContDiff

namespace NlsGge.InfiniteVolume.Hierarchy

/-- `e^H_{r,N}(u;x)`: the hierarchy energy density summed through level `N` (the literal `positiveEnergy` summand, `k ≤ N`) -/
def truncatedEnergy (c : ℕ → ℝ≥0) (aH rH : ℝ) (N : ℕ) (u : ℝ → ℂ) (x : ℝ) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range (N + 1), ENNReal.ofReal
    (((c k : ℝ) * rH ^ (2 * k) /
      ((k.factorial : ℝ) ^ 4 * ((k : ℝ) + 1) ^ aH)) *
      NlsGge.Hierarchy.Positive.density k u x)

/-- the spatial slice `f_n(t, ·)` of a compatible path -/
def levelSlice (f : CompatiblePath) (n : ℕ) (t : Fin (n + 1) → ℝ) : ℝ → ℂ :=
  fun x => (f.val n).toFun (t, x)

/-- every component equation `∂_{t_j} f_n = P_j(f_n)`, `0 ≤ j ≤ n`, pointwise -/
def IsComponentSolution (f : CompatiblePath) : Prop :=
  ∀ (n : ℕ) (j : Fin (n + 1)) (t : Fin (n + 1) → ℝ) (x : ℝ),
    HasDerivAt (fun s => (f.val n).toFun (Function.update t j s, x))
      (hiGenerator j.val (levelSlice f n t) x) (t j)

/-- the countable mixed-jet conditions: for every level `n`, word `α` in the `n+2` variables and integers
`T, k ≥ 1`, one `M ∈ ℕ` (before `R`) bounds `⟨x⟩^{-1/k} |∂^α f_n(t,x)|` on `[-T,T]^{n+1} × [-R,R]` for every integer
`R ≥ 1` -/
def HasMixedJetBounds (f : CompatiblePath) : Prop :=
  ∀ (n : ℕ) (α : LevelPath.JetIndex n) (T k : ℕ), 1 ≤ T → 1 ≤ k → ∃ M : ℕ, ∀ R : ℕ, 1 ≤ R →
    ∀ t : Fin (n + 1) → ℝ, (∀ i, t i ∈ Icc (-(T : ℝ)) T) → ∀ x : ℝ, |x| ≤ R →
      (1 + x ^ 2) ^ (-(1 / (k : ℝ)) / 2) * ‖(f.val n).jet α (t, x)‖ ≤ M

/-- `𝒢` (DEF-HI-GROWTH-CLASS) -/
def mixedJetClass : Set CompatiblePath := {f | IsComponentSolution f ∧ HasMixedJetBounds f}

/-- `sup_{t ∈ [-T,T]^{n+1}} ∫_{-L}^{L} e^H_{1/2,N}(f_n(t); x) dx` (extended nonnegative) -/
def levelBoxEnergy (c : ℕ → ℝ≥0) (aH : ℝ) (f : CompatiblePath) (n T L N : ℕ) : ℝ≥0∞ :=
  ⨆ t ∈ {t : Fin (n + 1) → ℝ | ∀ i, t i ∈ Icc (-(T : ℝ)) T},
    ∫⁻ x in Icc (-(L : ℝ)) L, truncatedEnergy c aH (1 / 2) N (levelSlice f n t) x

/-- `𝓗 = 𝒢 ∩ ⋂_{n, T,k≥1} ⋃_{M} ⋂_{L≥1, N} {levelBoxEnergy ≤ M L^{1+1/k}}` (DEF-HI-COMMON-CLASS) -/
def canonicalPathClass (c : ℕ → ℝ≥0) (aH : ℝ) : Set CompatiblePath :=
  mixedJetClass ∩ {f | ∀ (n T k : ℕ), 1 ≤ T → 1 ≤ k → ∃ M : ℕ, ∀ L N : ℕ, 1 ≤ L →
    levelBoxEnergy c aH f n T L N ≤ ENNReal.ofReal ((M : ℝ) * (L : ℝ) ^ (1 + 1 / (k : ℝ)))}

end NlsGge.InfiniteVolume.Hierarchy
