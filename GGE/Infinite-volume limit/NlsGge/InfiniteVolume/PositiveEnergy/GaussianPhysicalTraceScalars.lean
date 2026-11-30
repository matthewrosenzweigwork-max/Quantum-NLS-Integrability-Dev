import NlsGge.Signed.PeriodicGaussian
import NlsGge.InfiniteVolume.PositiveEnergy.GaussianTraceSums
/-! Scalar source-reference wrappers for MO-17 using admitted DEF-GAUSSIAN
physical frequencies. These are summability/trace-divergence and circle-cutoff
positivity lemmas, not the unproved physical Gaussian-image realization. -/
open MeasureTheory Filter
open NlsGge.Signed NlsGge.Signed.Periodic
open scoped Topology
noncomputable section
namespace NlsGge.InfiniteVolume.PositiveEnergy

/-- Source-reference finiteness, using the admitted physical frequency. -/
theorem physical_covariance_row_summable
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : IsConvexReference p b sc)
    (L : ℝ) (hL : 0 < L) (a : ℕ → ℝ) (s : Finset ℕ) :
    Summable (fun n : ℤ => (∑ j ∈ s, a j * physicalFrequency L n ^ (2 * j)) /
      evenSeries sc (physicalFrequency L n)) := by
  obtain ⟨B, η, h⟩ := hsc
  exact summable_finite_jet_covariance hp hb h.2.1 sc B h.2.2.1
    (h.le_evenSeries (by linarith)) a s hL

/-- Every individual physical derivative covariance is summable. -/
theorem physical_derivative_covariance_summable
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : IsConvexReference p b sc)
    (L : ℝ) (hL : 0 < L) (a : ℕ → ℝ) (j : ℕ) :
    Summable (fun n : ℤ => a j * physicalFrequency L n ^ (2 * j) /
      evenSeries sc (physicalFrequency L n)) := by
  simpa only [Finset.sum_singleton] using
    physical_covariance_row_summable p b hp hb sc hsc L hL a {j}

/-- Exact finite-row interchange, only after establishing covariance summability. -/
theorem physical_covariance_finite_sum_tsum
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : IsConvexReference p b sc)
    (L : ℝ) (hL : 0 < L) (a : ℕ → ℝ) (s : Finset ℕ) :
    (∑' n : ℤ, (∑ j ∈ s, a j * physicalFrequency L n ^ (2 * j)) /
      evenSeries sc (physicalFrequency L n)) =
    ∑ j ∈ s, ∑' n : ℤ, a j * physicalFrequency L n ^ (2 * j) /
      evenSeries sc (physicalFrequency L n) := by
  simp_rw [Finset.sum_div]
  exact Summable.tsum_finsetSum (fun j hj =>
    physical_derivative_covariance_summable p b hp hb sc hsc L hL a j)

/-- Inclusive completed traces diverge for every fixed L>0 with the source reference. -/
theorem physical_completed_covariance_trace_tendsto
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : IsConvexReference p b sc)
    (L : ℝ) (hL : 0 < L) :
    Tendsto (fun J : ℕ => L⁻¹ * ∑' n : ℤ,
      (∑ j ∈ Finset.range (J + 1), factorialWeight p b j * physicalFrequency L n ^ (2 * j)) /
        evenSeries sc (physicalFrequency L n)) atTop atTop := by
  simp_rw [physical_covariance_finite_sum_tsum p b hp hb sc hsc L hL]
  obtain ⟨B, η, h⟩ := hsc
  have ht := completed_derivative_trace_tendsto_atTop hp hb h.2.1 h.1 sc h.2.2.1
    (h.le_evenSeries (by linarith)) hL
  simpa only [Function.comp_def, one_div, physicalFrequency] using
    ht.comp (tendsto_add_atTop_nat 1)

/-- Nonzero real smooth circle cutoffs have strictly positive spatial square mass. -/
theorem periodic_cutoff_square_integral_pos
    (L : ℝ) (hL : 0 < L) (χ : ℝ → ℝ)
    (hc : Continuous χ) (hper : Function.Periodic χ L) (hne : χ ≠ 0) :
    IntervalIntegrable (fun x => χ x ^ 2) volume 0 L ∧
    0 < ∫ x in (0 : ℝ)..L, χ x ^ 2 := by
  refine ⟨(hc.pow 2).intervalIntegrable 0 L, ?_⟩
  have hex : ∃ x, χ x ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨x, hx⟩ := hex
  obtain ⟨y, hy, heq⟩ := hper.exists_mem_Ico₀ hL x
  apply intervalIntegral.integral_pos hL (hc.pow 2).continuousOn
    (fun y hy => sq_nonneg _)
  exact ⟨y, ⟨hy.1, hy.2.le⟩, sq_pos_of_ne_zero (heq ▸ hx)⟩

/-- Inclusive absolute-tail covariance traces have the exact positive spatial
prefactor and diverge, with no individual coefficient lower bounds. -/
theorem physical_absolute_tail_covariance_trace_tendsto
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : IsConvexReference p b sc)
    (β : ℕ → ℝ) (hβ : IsAdmissible p b β)
    (L : ℝ) (hL : 0 < L) (J₀ : ℕ) (c : ℝ) (hc : 0 < c) :
    Tendsto (fun J : ℕ => (c / L) * ∑' n : ℤ,
      (∑ j ∈ Finset.Icc J₀ J, |β j| * physicalFrequency L n ^ (2 * j)) /
        evenSeries sc (physicalFrequency L n)) atTop atTop := by
  simp_rw [physical_covariance_finite_sum_tsum p b hp hb sc hsc L hL]
  let row : ℕ → ℝ := fun j => ∑' n : ℤ,
    |β j| * physicalFrequency L n ^ (2 * j) / evenSeries sc (physicalFrequency L n)
  have hrow (j : ℕ) : 0 ≤ row j := tsum_nonneg fun n => div_nonneg
    (mul_nonneg (abs_nonneg _) (by rw [pow_mul]; positivity))
    (hsc.evenSeries_pos (by linarith) _).le
  have hmono : Monotone (fun J : ℕ => (c / L) * ∑ j ∈ Finset.Icc J₀ J, row j) := by
    intro J K hJK
    apply mul_le_mul_of_nonneg_left _ (div_pos hc hL).le
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl hJK)
      (fun j hj hj' => hrow j)
  obtain ⟨B, η, h⟩ := hsc
  obtain ⟨Bβ, κ, R, hβ⟩ := hβ
  have ht := absolute_tail_derivative_trace_tendsto_atTop hp hb h.2.1 h.1 sc h.2.2.1
    (h.le_evenSeries (by linarith)) β hβ J₀ hL
  have htc : Tendsto (fun N : ℕ => (c / L) * ∑ j ∈ Finset.range (N + 1), row (j + J₀))
      atTop atTop := by
    simpa only [Function.comp_def, one_div, div_eq_mul_inv, mul_assoc, one_mul, physicalFrequency, row] using
      Tendsto.const_mul_atTop hc (ht.comp (tendsto_add_atTop_nat 1))
  apply tendsto_atTop_atTop_of_monotone hmono
  intro B
  obtain ⟨N, hN⟩ := (tendsto_atTop.1 htc B).exists
  refine ⟨N + J₀, ?_⟩
  have heq : (∑ j ∈ Finset.Icc J₀ (N + J₀), row j) =
      ∑ j ∈ Finset.range (N + 1), row (j + J₀) := by
    rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    have hlen : Order.succ (N + J₀) - J₀ = N + 1 := by
      change N + J₀ + 1 - J₀ = N + 1
      omega
    simp only [hlen, Nat.add_comm J₀]
  rw [heq]
  exact hN

end NlsGge.InfiniteVolume.PositiveEnergy
