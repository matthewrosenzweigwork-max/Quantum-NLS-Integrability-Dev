import NlsGge.Signed.FP06Chain


/-! MO-01: exported root. The statement is the approved packet text verbatim; the proof is the existing
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Hierarchy.Positive NlsGge.Signed NlsGge.Signed.Periodic
open scoped ENNReal ContDiff

namespace NlsGge.InfiniteVolume.Moments
open NlsGge.Signed.Periodic.CP7FP01Probe NlsGge.Signed.Periodic.CP7MO01Probe

/-- Formal statement. -/
theorem factorial_charge_means :
    -- (1) every admissible physical symbol: one constant `C_W` before `j` and `L`; finiteness before division
    (∀ (p b : ℝ), 2 < p → 0 < b → ∀ β : ℕ → ℝ, IsAdmissible p b β →
      ∃ CW : ℝ, 0 ≤ CW ∧
        ∀ (j : ℕ) (L : ℝ) (hL : 1 ≤ L) (μ : Measure (SmoothPeriodic L)),
          IsFourierCanonicalLimit β L (lt_of_lt_of_le one_pos hL) μ →
          chargeMeanExt j L μ < ⊤ ∧
          factorialWeight p b j / L * (chargeMeanExt j L μ).toReal ≤ CW * ((j : ℝ) + 1) ^ (p / 2 - 1)) ∧
    -- (2) one fixed convex reference `S` and finite polynomial support `0..m`: one constant for all correction
    --     coefficient vectors in a compact set (no sign or nonvanishing condition on any coefficient)
    (∀ (p b : ℝ), 2 < p → 0 < b → ∀ (σ : ℕ → ℝ) (BS η : ℝ), IsConvexReferenceWith p b σ BS η →
      ∀ (m : ℕ) (K : Set (Fin (m + 1) → ℝ)), IsCompact K →
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ a ∈ K, ∀ (j : ℕ) (L : ℝ) (hL : 1 ≤ L) (μ : Measure (SmoothPeriodic L)),
          IsFourierCanonicalLimit (correctedCoefficients σ m a) L (lt_of_lt_of_le one_pos hL) μ →
          chargeMeanExt j L μ < ⊤ ∧
          factorialWeight p b j / L * (chargeMeanExt j L μ).toReal ≤ C * ((j : ℝ) + 1) ^ (p / 2 - 1)) :=
  NlsGge.Signed.Periodic.FP06ChainD1.mo01_holds

end NlsGge.InfiniteVolume.Moments
