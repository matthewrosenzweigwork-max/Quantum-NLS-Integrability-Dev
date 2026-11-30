import NlsGge.InfiniteVolume.Moments.MO13Interface
import NlsGge.InfiniteVolume.Moments.ReferenceReservesEntropyAssembly
import NlsGge.InfiniteVolume.Moments.ReferenceReservesContinuumReserve
import NlsGge.Signed.FiniteTiltsRealization

/-! MO-13 (sonnet-b author, PROPOSED production module, unreviewed): generic helpers without physical input. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open NlsGge.Hierarchy.Positive NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Signed.Periodic.FiniteGap
open scoped ENNReal

namespace NlsGge.InfiniteVolume.Moments.MO13Reserves


/-- Normalizer identity from two limits of the same finite-gap partitions against two Gaussian
references, and the product limit of their precision ratios (no square root). -/
theorem identity_core (σ τ : ℕ → ℝ) (hσ : ∀ r, 0 < evenSeries σ r) (hτ : ∀ r, 0 < evenSeries τ r)
    (L : ℝ) (Z0 Zd M s : ℝ) (hZ0 : 0 < Z0) (X : ℕ → ℝ) (S : ℕ → Finset ℤ)
    (hmono : Monotone S) (hexh : ∀ n : ℤ, ∃ k, n ∈ S k)
    (hP : Tendsto (fun k => X k / ∏ n ∈ S k, Real.pi / evenSeries σ (physicalFrequency L n))
      atTop (𝓝 (Z0 * M)))
    (hD : Tendsto (fun k => X k / ∏ n ∈ S k, Real.pi / evenSeries τ (physicalFrequency L n))
      atTop (𝓝 Zd))
    (hR : HasProd (fun n : ℤ => evenSeries σ (physicalFrequency L n) /
      evenSeries τ (physicalFrequency L n)) (Real.exp s)) :
    M = Zd / Z0 * Real.exp s := by
  have hR' := hR.comp (hmono.tendsto_atTop_finset hexh)
  have hDR := hD.mul hR'
  have hDR' : Tendsto (fun k => X k / ∏ n ∈ S k, Real.pi / evenSeries σ (physicalFrequency L n))
      atTop (𝓝 (Zd * Real.exp s)) := by
    apply hDR.congr
    intro k
    dsimp only [Function.comp_def]
    rw [← ReferenceReserves.finite_free_partition_ratio (S k) _ _
      (fun n _ => hσ _) (fun n _ => hτ _)]
    have hdG : (∏ n ∈ S k, Real.pi / evenSeries τ (physicalFrequency L n)) ≠ 0 :=
      (Finset.prod_pos (fun n _ => div_pos Real.pi_pos (hτ _))).ne'
    exact div_mul_div_cancel₀ hdG
  have heq := tendsto_nhds_unique hP hDR'
  apply (mul_left_cancel₀ hZ0.ne')
  rw [heq]
  field_simp [hZ0.ne']

/-- The tilt of the finite coefficient polynomial is the literal `Fin (m+1)` sum. -/
theorem tilt_finiteCoefficients (m : ℕ) (a : Fin (m + 1) → ℝ) (L : ℝ) (u : SmoothPeriodic L) :
    CP7MO13Probe.tilt (CP7MO13Probe.finiteCoefficients m a) L u =
      -(∑ i : Fin (m + 1), a i * periodCharge i.val L u.val.toFun) := by
  unfold CP7MO13Probe.tilt CP7MO13Probe.finiteCoefficients
  congr 1
  change (∑ i : Fin (m + 1), Finsupp.single i.val (a i)).sum
    (fun j c => c * periodCharge j L u.val.toFun) = _
  rw [← Finsupp.sum_finsetSum_index (by simp) (by intros; ring)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.sum_single_index (by simp)]

/-- A single-monomial polynomial: the exponent of the one-monomial tilt. -/
theorem single_tilt (j : ℕ) (c : ℝ) (L : ℝ) (u : SmoothPeriodic L) :
    -FiniteTiltsFP05.polyCharge (Finsupp.single j (-c)) L u = c * periodCharge j L u.val.toFun := by
  change -((Finsupp.single j (-c) : ℕ →₀ ℝ).sum (fun i a => a * periodCharge i L u.val.toFun)) = _
  rw [Finsupp.sum_single_index (by simp only [zero_mul])]
  ring


end NlsGge.InfiniteVolume.Moments.MO13Reserves

