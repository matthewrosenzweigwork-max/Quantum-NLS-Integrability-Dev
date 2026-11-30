import Mathlib

/-!
# MO-01 generic helper (hard-chain, round 61): truncation and monotone convergence


... independently of `R`. Monotone convergence as `R ↑ ∞` first proves finiteness of the charge mean and then the
assertion."

`lintegral_le_of_truncations_le`: if every truncation `min(f, R)` (`R ∈ ℕ`) has extended mean `≤ A`, then so does `f`
(measurable `f`). Statement-independent.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter

namespace NlsGge.InfiniteVolume.Moments.ChargeMeansGeneric

theorem lintegral_le_of_truncations_le {α : Type*} [MeasurableSpace α] {ν : Measure α} {f : α → ℝ}
    (hf : Measurable f) {A : ENNReal}
    (h : ∀ R : ℕ, ∫⁻ x, ENNReal.ofReal (min (f x) R) ∂ν ≤ A) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂ν ≤ A := by
  have hsup : ∀ x, ENNReal.ofReal (f x) = ⨆ R : ℕ, ENNReal.ofReal (min (f x) R) := by
    intro x
    refine le_antisymm ?_ (iSup_le fun R => ENNReal.ofReal_le_ofReal (min_le_left _ _))
    obtain ⟨R, hR⟩ := exists_nat_ge (f x)
    exact le_iSup_of_le R (by rw [min_eq_left hR])
  have hmono : Monotone fun (R : ℕ) (x : α) => ENNReal.ofReal (min (f x) R) := by
    intro R S hRS x
    exact ENNReal.ofReal_le_ofReal (min_le_min_left _ (by exact_mod_cast hRS))
  have hmeas : ∀ R : ℕ, Measurable fun x => ENNReal.ofReal (min (f x) R) := fun R =>
    ENNReal.measurable_ofReal.comp (hf.min measurable_const)
  simp_rw [hsup]
  rw [lintegral_iSup hmeas hmono]
  exact iSup_le h

end NlsGge.InfiniteVolume.Moments.ChargeMeansGeneric
