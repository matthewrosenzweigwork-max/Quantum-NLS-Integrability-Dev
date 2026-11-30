import NlsGge.Signed.ExtensivePartitionLowerBoundAbs
import NlsGge.Signed.FourierPartialParseval
import NlsGge.Signed.EnsembleTransportMain
import NlsGge.Signed.FourierPartialChargeSummability

/-! R44: FP-12 clauses (i) and (ii) assembled in the literal FP-12 form: pointwise (every `z`) summability from
the proved FP-02 plane bound, Gaussian integrability and expectation bounds from the absolute lemmas, and the
quadratic part in the literal `∫₀ᴸ‖∂ʲ P_N z‖²` form via the Parseval bridge. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace NlsGge.Signed.Periodic
open NlsGge.Signed NlsGge.Hierarchy.Positive

/-- Pointwise absolute charge summability from the FP-02 plane bound (needs only `|σ_j| ≤ B_S ω_j`). -/
theorem absolute_charge_summable {p b : ℝ} (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ) (B_S : ℝ)
    (hc : ∀ j : ℕ, |σ j| ≤ B_S * factorialWeight p b j) (L : ℝ) (hL : 0 < L) (N : ℕ) (z : ℤ → ℂ) :
    Summable (fun j : ℕ => |σ j| * periodCharge j L (fourierPartial L N z)) := by
  obtain ⟨M, hM, hb'⟩ := plane_bound_physical hp hb L hL σ B_S hc N
    (∑ i, ‖z (CP7PhysicalPeriodProbe.mode N i)‖)
  have key := hb' (fun i => z (CP7PhysicalPeriodProbe.mode N i)) le_rfl
  refine Summable.of_nonneg_of_le (fun j => mul_nonneg (abs_nonneg _)
    (NlsGge.Hierarchy.Positive.periodCharge_nonneg j L hL.le _)) (fun j => ?_) hM
  rw [fourierPartial_eq_planeField, ← abs_of_nonneg (NlsGge.Hierarchy.Positive.periodCharge_nonneg j L hL.le
    (CP7PhysicalPeriodProbe.planeField L N (fun i => z (CP7PhysicalPeriodProbe.mode N i)))), ← abs_mul]
  exact key j

/-- FP-12 clauses (i) and (ii), literal form (same hypotheses, quantifier order and constants as
`extensive_reference_partition_lower`, restricted to these conjuncts). -/
theorem extensive_clauses_i_ii (p b B_S η : ℝ) (hp : 2 < p) (hb : 0 < b)
    (hB : 0 < B_S) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧
      (∀ σ : ℕ → ℝ, (∀ j : ℕ, |σ j| ≤ B_S * factorialWeight p b j) →
        (∀ r : ℝ, η * factorialSymbol p b r ≤ evenSeries σ r) →
        ∀ L : ℝ, 1 ≤ L → ∀ N : ℕ,
          IsProbabilityMeasure (fourierCoordinateLaw (evenSeries σ) L) ∧
          (∀ z : ℤ → ℂ, Summable (fun j : ℕ => |σ j| * periodCharge j L (fourierPartial L N z))) ∧
          Integrable (fun z => ∑' j : ℕ, |σ j| * periodCharge j L (fourierPartial L N z))
            (fourierCoordinateLaw (evenSeries σ) L) ∧
          ∫ z, (∑' j : ℕ, |σ j| * periodCharge j L (fourierPartial L N z))
              ∂(fourierCoordinateLaw (evenSeries σ) L) ≤ (B_S / η) * (2 * N + 1) + C * L ∧
          (∀ z : ℤ → ℂ, Summable (fun j : ℕ => |σ j| *
            ∫ x in (0 : ℝ)..L, ‖iteratedDeriv j (fourierPartial L N z) x‖ ^ 2)) ∧
          Integrable (fun z => ∑' j : ℕ, |σ j| *
            ∫ x in (0 : ℝ)..L, ‖iteratedDeriv j (fourierPartial L N z) x‖ ^ 2)
            (fourierCoordinateLaw (evenSeries σ) L) ∧
          ∫ z, (∑' j : ℕ, |σ j| * ∫ x in (0 : ℝ)..L, ‖iteratedDeriv j (fourierPartial L N z) x‖ ^ 2)
              ∂(fourierCoordinateLaw (evenSeries σ) L) ≤ (B_S / η) * (2 * N + 1)) := by
  obtain ⟨C, hC, hE⟩ := extensive_absolute_energy_integrable p b B_S η hp hb hB hη
  refine ⟨C, hC, fun σ hc hS L hL N => ?_⟩
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  obtain ⟨-, hi, hle⟩ := hE σ hc hS L hL N
  obtain ⟨hq1, hq2, hq3⟩ := extensive_absolute_quadratic_integrable p b B_S η hp hB hη σ hc hS L hL0 N
  have hfun : ∀ z : ℤ → ℂ, (fun j : ℕ => |σ j| *
      ∫ x in (0 : ℝ)..L, ‖iteratedDeriv j (fourierPartial L N z) x‖ ^ 2) =
      fun j : ℕ => |σ j| * ∑ n ∈ NlsGge.Pilot.symmetricModes N,
        physicalFrequency L n ^ (2 * j) * ‖z n‖ ^ 2 := fun z => by
    funext j; rw [fourierPartial_parseval_iteratedDeriv L hL0 N j z]
  refine ⟨?_, fun z => absolute_charge_summable hp hb σ B_S hc L hL0 N z, hi, hle, ?_, ?_, ?_⟩
  · unfold fourierCoordinateLaw; infer_instance
  · intro z; rw [hfun z]; exact hq1 z
  · simpa only [hfun] using hq2
  · simpa only [hfun] using hq3

end NlsGge.Signed.Periodic
