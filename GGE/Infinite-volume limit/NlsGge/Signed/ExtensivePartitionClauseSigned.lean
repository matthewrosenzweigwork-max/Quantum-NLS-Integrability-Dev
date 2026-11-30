import NlsGge.Signed.ExtensivePartitionClausesIII
import NlsGge.InfiniteVolume.Moments.ReferenceReservesGaussianRemainder

/-! R45: FP-12 clause (iii) — signed full energy integrable, pointwise absolute summability of the
remainder hierarchy, integrability of `∑'|s_j R_j|` and of `V = ∑' s_j R_j`, and `|E V| ≤ C L`, all in the literal
`R_j = Q_{2j}(P_N z) − ∫₀ᴸ‖∂ʲP_N z‖²` form, derived from hierarchy's coefficient-form
`gaussian_full_nonlinear_remainder_bound` through the Parseval bridge. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace NlsGge.Signed.Periodic
open NlsGge.Signed NlsGge.Hierarchy.Positive NlsGge.InfiniteVolume.Moments.ReferenceReserves

theorem extensive_clause_iii (p b B_S η : ℝ) (hp : 2 < p) (hb : 0 < b)
    (hB : 0 < B_S) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ : ℕ → ℝ, (∀ j : ℕ, |σ j| ≤ B_S * factorialWeight p b j) →
      (∀ r : ℝ, η * factorialSymbol p b r ≤ evenSeries σ r) →
      ∀ L : ℝ, 1 ≤ L → ∀ N : ℕ,
        Integrable (fun z => ∑' j : ℕ, σ j * periodCharge j L (fourierPartial L N z))
          (fourierCoordinateLaw (evenSeries σ) L) ∧
        (∀ z : ℤ → ℂ, Summable (fun j : ℕ => |σ j * (periodCharge j L (fourierPartial L N z) -
          ∫ x in (0 : ℝ)..L, ‖iteratedDeriv j (fourierPartial L N z) x‖ ^ 2)|)) ∧
        Integrable (fun z => ∑' j : ℕ, |σ j * (periodCharge j L (fourierPartial L N z) -
          ∫ x in (0 : ℝ)..L, ‖iteratedDeriv j (fourierPartial L N z) x‖ ^ 2)|)
          (fourierCoordinateLaw (evenSeries σ) L) ∧
        Integrable (fun z => ∑' j : ℕ, σ j * (periodCharge j L (fourierPartial L N z) -
          ∫ x in (0 : ℝ)..L, ‖iteratedDeriv j (fourierPartial L N z) x‖ ^ 2))
          (fourierCoordinateLaw (evenSeries σ) L) ∧
        |∫ z, ∑' j : ℕ, σ j * (periodCharge j L (fourierPartial L N z) -
          ∫ x in (0 : ℝ)..L, ‖iteratedDeriv j (fourierPartial L N z) x‖ ^ 2)
          ∂(fourierCoordinateLaw (evenSeries σ) L)| ≤ C * L := by
  obtain ⟨C1, hC1, hE⟩ := gaussian_full_absolute_charge_integrability p b B_S η hp hb hB hη
  obtain ⟨C2, hC2, hV⟩ := gaussian_full_nonlinear_remainder_bound p b B_S η hp hb hB hη
  refine ⟨C2, hC2, fun σ hc hS L hL N => ?_⟩
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hpar : ∀ (j : ℕ) (z : ℤ → ℂ), ∫ x in (0 : ℝ)..L, ‖iteratedDeriv j (fourierPartial L N z) x‖ ^ 2 =
      ∑ n ∈ NlsGge.Pilot.symmetricModes N, physicalFrequency L n ^ (2 * j) * ‖z n‖ ^ 2 :=
    fun j z => fourierPartial_parseval_iteratedDeriv L hL0 N j z
  simp only [hpar]
  have hV' := hV σ hc hS L hL N
  dsimp only at hV'
  obtain ⟨h1, h2, h3, h4⟩ := hV'
  refine ⟨(hE σ hc hS L hL N).2.2.2.1, ?_, h1, h2, h4⟩
  intro z
  have hq := absolute_charge_summable hp hb σ B_S hc L hL0 N z
  obtain ⟨hq1, -, -⟩ := extensive_absolute_quadratic_integrable p b B_S η hp hB hη σ hc hS L hL0 N
  have hdsum := hq1 z
  refine Summable.of_nonneg_of_le (fun j => abs_nonneg _) (fun j => ?_) (hq.add hdsum)
  have hQ := NlsGge.Hierarchy.Positive.periodCharge_nonneg j L hL0.le (fourierPartial L N z)
  have hD : 0 ≤ ∑ n ∈ NlsGge.Pilot.symmetricModes N, physicalFrequency L n ^ (2 * j) * ‖z n‖ ^ 2 :=
    Finset.sum_nonneg fun n _ => mul_nonneg (by rw [pow_mul]; positivity) (by positivity)
  show |σ j * (periodCharge j L (fourierPartial L N z) - ∑ n ∈ NlsGge.Pilot.symmetricModes N,
      physicalFrequency L n ^ (2 * j) * ‖z n‖ ^ 2)| ≤
    |σ j| * periodCharge j L (fourierPartial L N z) + |σ j| * ∑ n ∈ NlsGge.Pilot.symmetricModes N,
      physicalFrequency L n ^ (2 * j) * ‖z n‖ ^ 2
  rw [abs_mul, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [abs_le]
  constructor <;> linarith

end NlsGge.Signed.Periodic
