import NlsGge.InfiniteVolume.Fields.SupportedParseval
import NlsGge.InfiniteVolume.Fields.SupportedEnergySeries

/-! The supported intrinsic CM energy is an absolutely convergent physical
derivative series and is independent of the containing circle. -/
set_option autoImplicit false
open MeasureTheory Set
open scoped ContDiff Topology ENNReal
noncomputable section
namespace NlsGge.Thermodynamic.GaussianLocalization
open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Signed.Periodic

/-- Finite supported intrinsic energy gives the absolute derivative formula and
exact equality on every other containing circle. -/
theorem supported_energy_circle_independent {p b : ℝ} (hp : 0 < p)
    {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc)
    {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    {T T' : ℝ} (hT : 0 < T) (hT' : 0 < T')
    (hsupp : ∃ a : ℝ, tsupport f ⊆ Ioo a (a + T))
    (hsupp' : ∃ a : ℝ, tsupport f ⊆ Ioo a (a + T'))
    (hfin : 2 * cellWeightedNormSq (sobolevWeight (evenSeries sc)
      (hsc.evenSeries_pos hp) 0) T f < ⊤) :
    2 * cellWeightedNormSq (sobolevWeight (evenSeries sc) (hsc.evenSeries_pos hp) 0) T' f =
      2 * cellWeightedNormSq (sobolevWeight (evenSeries sc) (hsc.evenSeries_pos hp) 0) T f ∧
    Summable (fun j : ℕ => |sc j| * ∫ x : ℝ, ‖iteratedDeriv j f x‖ ^ 2) ∧
    (∀ j : ℕ, Integrable (fun x : ℝ => ‖iteratedDeriv j f x‖ ^ 2)) ∧
    (2 * cellWeightedNormSq (sobolevWeight (evenSeries sc) (hsc.evenSeries_pos hp) 0) T f).toReal =
      2 * ∑' j : ℕ, sc j * ∫ x : ℝ, ‖iteratedDeriv j f x‖ ^ 2 := by
  obtain ⟨a, ha⟩ := hsupp
  obtain ⟨a', ha'⟩ := hsupp'
  have hcell : cellWeightedNormSq (sobolevWeight (evenSeries sc)
      (hsc.evenSeries_pos hp) 0) T f < ⊤ :=
    lt_of_le_of_lt (le_mul_of_one_le_left' (by norm_num : (1 : ℝ≥0∞) ≤ 2)) hfin
  have hs := summable_of_coeffNormSq_lt_top
    (sobolevWeight (evenSeries sc) (hsc.evenSeries_pos hp) 0) T
    (cellFourierCoeff T f) hcell
  have hsS : Summable (fun n : ℤ => evenSeries sc (freq T n) *
      ‖cellFourierCoeff T f n‖ ^ 2) := by
    simpa only [sobolevWeight, neg_zero, Real.rpow_zero, mul_one] using hs
  let q := fun j : ℕ => ∫ x : ℝ, ‖iteratedDeriv j f x‖ ^ 2
  have hmom (j : ℕ) : HasSum
      (fun n : ℤ => freq T n ^ (2 * j) * ‖cellFourierCoeff T f n‖ ^ 2) (q j) :=
    cellFourierCoeff_moment hT hf hc ha j
  have hmom' (j : ℕ) : HasSum
      (fun n : ℤ => freq T' n ^ (2 * j) * ‖cellFourierCoeff T' f n‖ ^ 2) (q j) :=
    cellFourierCoeff_moment hT' hf hc ha' j
  have habs := summable_absolute_moments hp hsc T (cellFourierCoeff T f) q hmom hsS
  obtain ⟨_, hnn, he⟩ := convex_energy_of_absolute_moments hp hsc T
    (cellFourierCoeff T f) q hmom habs
  obtain ⟨_, _, he'⟩ := convex_energy_of_absolute_moments hp hsc T'
    (cellFourierCoeff T' f) q hmom' habs
  rw [physicalCMEnergy_cell_eq _ (hsc.evenSeries_pos hp)] at he he'
  refine ⟨he'.trans he.symm, habs, integrable_sq_iteratedDeriv hf hc, ?_⟩
  rw [he, ENNReal.toReal_ofReal (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hnn)]

end NlsGge.Thermodynamic.GaussianLocalization
