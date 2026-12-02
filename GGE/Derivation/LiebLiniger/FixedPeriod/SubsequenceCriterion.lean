import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Sequences

/-! LLFP-Q6-002: the full positive-parameter limit, not just a chosen sequence.
Source: frozen consolidated TeX line 1189. The only countable-generation
instance used is the actual real one-sided neighbourhood filter. No compactness,
completeness, separability, countability of tests, or chosen-sequence hypothesis
is added. Values of F outside the positive half-line do not enter the limit.
UNCOMPILED author candidate; independent statement review remains required. -/
set_option autoImplicit false
noncomputable section
open Filter Set
open scoped Topology

namespace LiebLiniger.FixedPeriod.SubsequenceCriterion

/-- Every positive sequence approaching zero admits a subsequence with the
same prescribed limit. This forces convergence of the whole positive family. -/
theorem tendsto_zero_right_of_subsequence {Y : Type*} [MetricSpace Y]
    (F : ℝ → Y) (y : Y)
    (h : ∀ e : ℕ → ℝ, (∀ n : ℕ, 0 < e n) →
      Tendsto e atTop (𝓝 (0 : ℝ)) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (F ∘ e ∘ φ) atTop (𝓝 y)) :
    Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 y) := by
  apply Filter.tendsto_of_subseq_tendsto
  intro e he
  have hepos : ∀ᶠ n : ℕ in atTop, 0 < e n :=
    he.eventually self_mem_nhdsWithin
  obtain ⟨N, hN⟩ := eventually_atTop.mp hepos
  let e' : ℕ → ℝ := fun n => e (n + N)
  have he'pos : ∀ n : ℕ, 0 < e' n := fun n =>
    hN (n + N) (Nat.le_add_left N n)
  have he'zero : Tendsto e' atTop (𝓝 (0 : ℝ)) :=
    (he.mono_right nhdsWithin_le_nhds).comp (tendsto_add_atTop_nat N)
  obtain ⟨φ, _, hφ⟩ := h e' he'pos he'zero
  refine ⟨fun n => φ n + N, ?_⟩
  change Tendsto (fun n : ℕ => F (e (φ n + N))) atTop (𝓝 y) at hφ
  exact hφ

/-- Direct observable-family consumer of the common subsequence supplied by
semiclassical compactness and identification. Every test gets its full
positive-parameter limit; the test carrier need not be countable. -/
theorem observable_limits_zero_right_of_subsequence
    {Test Y : Type*} [MetricSpace Y]
    (F : ℝ → Test → Y) (target : Test → Y)
    (h : ∀ e : ℕ → ℝ, (∀ n : ℕ, 0 < e n) →
      Tendsto e atTop (𝓝 (0 : ℝ)) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ t : Test, Tendsto (fun n : ℕ => F (e (φ n)) t) atTop (𝓝 (target t))) :
    ∀ t : Test, Tendsto (fun ε : ℝ => F ε t) (𝓝[>] (0 : ℝ)) (𝓝 (target t)) := by
  intro t
  apply tendsto_zero_right_of_subsequence (fun ε => F ε t) (target t)
  intro e hepos hezero
  obtain ⟨φ, hφ, hlim⟩ := h e hepos hezero
  exact ⟨φ, hφ, hlim t⟩

end LiebLiniger.FixedPeriod.SubsequenceCriterion
