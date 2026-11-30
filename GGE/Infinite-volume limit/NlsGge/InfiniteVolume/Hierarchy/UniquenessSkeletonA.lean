import NlsGge.InfiniteVolume.Hierarchy.UniquenessGeneric
import NlsGge.InfiniteVolume.Hierarchy.GeneratorsBasic
import NlsGge.InfiniteVolume.Hierarchy.Energy

/-!
# HI-01 conditional skeleton, part A (hard-chain, round 57) — NOT a root, NOT the production theorem


  approved Terra r44), with its three probe-local literal definitions restated verbatim
  (`hi01IsHierarchySolution`, `hi01SubpolynomialGrowth`, `hi01ComparisonEnergy`).
* `eq_of_hierarchySolution_zero`: the case `j = 0` (proof:HI-01 first sentence) from `hiGenerator_zero` and
  `UniquenessGeneric.eq_of_linear_phase`.
* `HI01IntervalStatement j`: the `j ≥ 1` core in interval form (equality on every compact `J ∋ t_*`, under
  the same hypotheses) — "fix a nondegenerate compact time interval `J` containing `t_*`; it suffices to prove
  equality on `J × ℝ`" (proof:HI-01).
* `HI01Statement_of_interval`: the approved statement follows from `HI01IntervalStatement j` for all `j ≥ 1`.
Remaining (later parts): `HI01IntervalStatement j` for `j ≥ 1` under `HI14Statement` and the two HI-15 Props.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal NNReal ComplexConjugate ContDiff

namespace NlsGge.InfiniteVolume.Hierarchy.UniquenessSkeleton

open NlsGge.InfiniteVolume.Hierarchy

/-- HI-01 probe-local `IsHierarchySolution` (verbatim) -/
def hi01IsHierarchySolution (j : ℕ) (u : ℝ → ℝ → ℂ) : Prop :=
  ContDiff ℝ ∞ (fun p : ℝ × ℝ => u p.1 p.2) ∧
    ∀ t x : ℝ, HasDerivAt (fun s => u s x) (hiGenerator j (u t) x) t

/-- HI-01 probe-local `SubpolynomialGrowth` (verbatim) -/
def hi01SubpolynomialGrowth (u : ℝ → ℝ → ℂ) (m : ℕ) : Prop :=
  ∀ T : ℝ, 0 < T → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ t x : ℝ, |t| ≤ T →
    ‖iteratedDeriv m (u t) x‖ ≤ C * (1 + x ^ 2) ^ (ε / 2)

/-- HI-01 probe-local `ComparisonEnergy` (verbatim) -/
def hi01ComparisonEnergy (c : ℕ → ℝ≥0) (aH : ℝ) (u v : ℝ → ℝ → ℂ) : Prop :=
  ∃ rH : ℝ, 0 < rH ∧ ∃ q : ℝ, q < 2 ∧ ∀ a b : ℝ, a ≤ b → ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
    ∫⁻ t in Set.Icc a b, ∫⁻ x in Set.Icc (-3 * (L : ℝ)) (3 * (L : ℝ)),
        (positiveEnergy c aH rH (u t) x + positiveEnergy c aH rH (v t) x)
      ≤ ENNReal.ofReal (C * (L : ℝ) ^ q)

/-- the exact approved statement of `thm:HI-01` -/
def HI01Statement : Prop :=
    ∀ (c : ℕ → ℝ≥0) (cminus cplus : ℝ), 0 < cminus → (∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) →
    ∀ (aH : ℝ), 2 < aH →
    ∀ (j : ℕ) (u v : ℝ → ℝ → ℂ), hi01IsHierarchySolution j u → hi01IsHierarchySolution j v →
      ((∀ m : ℕ, hi01SubpolynomialGrowth u m ∧ hi01SubpolynomialGrowth v m) ∨
        (1 ≤ j ∧ ∀ m : ℕ, m ≤ 5 * j - 3 → hi01SubpolynomialGrowth u m ∧ hi01SubpolynomialGrowth v m)) →
      hi01ComparisonEnergy c aH u v →
      ∀ t₀ : ℝ, u t₀ = v t₀ → ∀ t x : ℝ, u t x = v t x

/-- the case `j = 0` -/
theorem eq_of_hierarchySolution_zero {u v : ℝ → ℝ → ℂ} (hu : hi01IsHierarchySolution 0 u)
    (hv : hi01IsHierarchySolution 0 v) (t₀ : ℝ) (h₀ : u t₀ = v t₀) : ∀ t x : ℝ, u t x = v t x := by
  refine UniquenessGeneric.eq_of_linear_phase (fun t x => ?_) (fun t x => ?_) t₀ h₀
  · have := hu.2 t x; rwa [hiGenerator_zero] at this
  · have := hv.2 t x; rwa [hiGenerator_zero] at this

/-- the `j ≥ 1` core on compact intervals -/
def HI01IntervalStatement (j : ℕ) : Prop :=
    ∀ (c : ℕ → ℝ≥0) (cminus cplus : ℝ), 0 < cminus → (∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) →
    ∀ (aH : ℝ), 2 < aH →
    ∀ (u v : ℝ → ℝ → ℂ), hi01IsHierarchySolution j u → hi01IsHierarchySolution j v →
      (∀ m : ℕ, m ≤ 5 * j - 3 → hi01SubpolynomialGrowth u m ∧ hi01SubpolynomialGrowth v m) →
      hi01ComparisonEnergy c aH u v →
      ∀ (a b t₀ : ℝ), a < b → t₀ ∈ Set.Icc a b → u t₀ = v t₀ → ∀ t ∈ Set.Icc a b, u t = v t

theorem HI01Statement_of_interval (hI : ∀ j, 1 ≤ j → HI01IntervalStatement j) : HI01Statement := by
  intro c cminus cplus hcm hc aH haH j u v hu hv hgrowth hE t₀ h₀ t x
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj; exact eq_of_hierarchySolution_zero hu hv t₀ h₀ t x
  have hg : ∀ m : ℕ, m ≤ 5 * j - 3 → hi01SubpolynomialGrowth u m ∧ hi01SubpolynomialGrowth v m := by
    rcases hgrowth with h | h
    · exact fun m _ => h m
    · exact h.2
  have hJ := hI j hj c cminus cplus hcm hc aH haH u v hu hv hg hE (min t₀ t - 1) (max t₀ t + 1) t₀
    (by linarith [min_le_left t₀ t, le_max_left t₀ t])
    ⟨by linarith [min_le_left t₀ t], by linarith [le_max_left t₀ t]⟩ h₀ t
    ⟨by linarith [min_le_right t₀ t], by linarith [le_max_right t₀ t]⟩
  rw [hJ]

end NlsGge.InfiniteVolume.Hierarchy.UniquenessSkeleton
