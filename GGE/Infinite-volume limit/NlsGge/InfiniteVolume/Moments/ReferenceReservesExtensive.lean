import NlsGge.InfiniteVolume.Moments.ReferenceReservesCompact

/-!
# Extensive estimates after a reference reserve

Analytic and deterministic implications in proof:MO-13 and proof:MO-04.
Measures are arbitrary probability measures on the literal smooth-field carrier.
No canonical-law construction, fixed-period convergence, or extensive reference
reserve is claimed here. The constants are chosen before the physical period.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open NlsGge.Hierarchy.Positive NlsGge.Signed NlsGge.Signed.Periodic
open scoped ENNReal

namespace NlsGge.InfiniteVolume.Moments.ReferenceReserves

/-- The scalar end of the all-index reserve argument: the extensive reference
lower bound and the convex numerator bound contribute to ONE uniform constant. -/
theorem log_reserve_of_partition_ratio
    {p C₀ C L Z Zd s M : ℝ} (hp : 2 < p) (hC₀ : 0 ≤ C₀)
    (hL : 0 ≤ L) (j : ℕ) (hZ : 0 < Z) (hZd : 0 < Zd) (hZd1 : Zd ≤ 1)
    (hlower : Real.exp (-(C₀ * L)) ≤ Z)
    (hs : s ≤ C * L * ((j : ℝ) + 1) ^ (p / 2 - 1))
    (hid : M = (Zd / Z) * Real.exp s) :
    0 < M ∧ Real.log M ≤ (C₀ + C) * L * ((j : ℝ) + 1) ^ (p / 2 - 1) := by
  have hM : 0 < M := hid ▸ mul_pos (div_pos hZd hZ) (Real.exp_pos s)
  have hlogZ : -(C₀ * L) ≤ Real.log Z := by
    have h := Real.log_le_log (Real.exp_pos _) hlower
    rwa [Real.log_exp] at h
  have hlogZd : Real.log Zd ≤ 0 := Real.log_nonpos hZd.le hZd1
  have hr : 1 ≤ ((j : ℝ) + 1) ^ (p / 2 - 1) :=
    Real.one_le_rpow (by have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith only [hj])
      (by linarith only [hp])
  have hscale : C₀ * L ≤ C₀ * L * ((j : ℝ) + 1) ^ (p / 2 - 1) :=
    le_mul_of_one_le_right (mul_nonneg hC₀ hL) hr
  refine ⟨hM, ?_⟩
  rw [hid, Real.log_mul (div_pos hZd hZ).ne' (Real.exp_pos s).ne',
    Real.log_div hZd.ne' hZ.ne', Real.log_exp]
  calc Real.log Zd - Real.log Z + s ≤ C₀ * L +
        C * L * ((j : ℝ) + 1) ^ (p / 2 - 1) := by
          linarith only [hlogZd, hlogZ, hs]
    _ ≤ (C₀ + C) * L * ((j : ℝ) + 1) ^ (p / 2 - 1) := by
      nlinarith only [hscale]

/-- Multiplying the same-reference normalizer by the physical tilt expectation
preserves two-sided extensive bounds. No upper bound one is asserted for Z*M. -/
theorem normalizer_mul_bounds {C₀ D L Z M : ℝ}
    (hC₀ : 0 ≤ C₀) (hL : 0 ≤ L)
    (hZlo : Real.exp (-(C₀ * L)) ≤ Z) (hZhi : Z ≤ 1)
    (hMlo : Real.exp (-(D * L / 2)) ≤ M)
    (hMhi : M ≤ Real.exp (D * L / 2)) :
    Real.exp (-((C₀ + D / 2) * L)) ≤ Z * M ∧
      Z * M ≤ Real.exp ((C₀ + D / 2) * L) := by
  have hZ : 0 ≤ Z := (Real.exp_pos _).le.trans hZlo
  have hM : 0 ≤ M := (Real.exp_pos _).le.trans hMlo
  constructor
  · calc Real.exp (-((C₀ + D / 2) * L)) =
          Real.exp (-(C₀ * L)) * Real.exp (-(D * L / 2)) := by
            rw [← Real.exp_add]; congr 1; ring
      _ ≤ Z * M := mul_le_mul hZlo hMlo (Real.exp_nonneg _) hZ
  · calc Z * M ≤ M := mul_le_of_le_one_left hM hZhi
      _ ≤ Real.exp (D * L / 2) := hMhi
      _ ≤ Real.exp ((C₀ + D / 2) * L) := by
        apply Real.exp_le_exp.mpr
        nlinarith only [mul_nonneg hC₀ hL]

/-- On a fixed compact coefficient/strength set, one higher reserve yields an
extensive logarithmic bound for the full exponential under every actual tilt.
The constant is chosen before L, the measure, and all parameters in K. -/
theorem compact_physical_log_moments_of_reserve
    (m r : ℕ) (J : Fin r → ℕ)
    (K : Set ((Fin (m + 1) → ℝ) × (Fin r → ℝ))) (hK : IsCompact K)
    (k : ℕ) (hmk : m < k) (hJ : ∀ i, J i < k) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ) (_hL : 0 < L)
      (μ : Measure (SmoothPeriodic L)) [IsProbabilityMeasure μ],
      Integrable (fun u : SmoothPeriodic L =>
        Real.exp (ε * periodCharge k L u.val.toFun)) μ →
      ∀ E : ℝ, Real.log (∫ u : SmoothPeriodic L,
        Real.exp (ε * periodCharge k L u.val.toFun) ∂μ) ≤ E * L →
      ∀ a ∈ K, (∀ i, 0 ≤ a.2 i) →
        let F := fun u : SmoothPeriodic L =>
          -(∑ i : Fin (m + 1), a.1 i * periodCharge i.val L u.val.toFun)
        let A := fun u : SmoothPeriodic L =>
          ∑ i : Fin r, a.2 i * periodCharge (J i) L u.val.toFun
        Integrable (fun u => Real.exp (F u)) μ ∧
        IsProbabilityMeasure (μ.tilted F) ∧
        Integrable (fun u => Real.exp (A u)) (μ.tilted F) ∧
        0 < ∫ u, Real.exp (A u) ∂μ.tilted F ∧
        Real.log (∫ u, Real.exp (A u) ∂μ.tilted F) ≤ 2 * (C + E) * L := by
  obtain ⟨C, hC, hdom⟩ := compact_tilt_charge_absorption m r J K hK 2 (by norm_num)
    k hmk hJ ε hε
  refine ⟨C, hC, fun L hL μ _ hres E hlog a ha ht => ?_⟩
  intro F A
  have hFm : Measurable F := (Finset.measurable_sum Finset.univ (fun i _ =>
    ((FiniteGap.measurable_periodCharge_smoothLocal L i.val).comp
      measurable_subtype_coe).const_mul (a.1 i))).neg
  have hAm : Measurable A := Finset.measurable_sum Finset.univ (fun i _ =>
    ((FiniteGap.measurable_periodCharge_smoothLocal L (J i)).comp
      measurable_subtype_coe).const_mul (a.2 i))
  have hA0 : ∀ u, 0 ≤ A u := fun u => Finset.sum_nonneg fun i _ =>
    mul_nonneg (ht i) (periodCharge_nonneg _ L hL.le _)
  let G := fun u : SmoothPeriodic L => ε * periodCharge k L u.val.toFun + C * L
  have hGi : Integrable (fun u => Real.exp (G u)) μ := by
    simp only [G, Real.exp_add]
    exact hres.mul_const _
  have hGA : ∀ u, |F u| + 2 * A u ≤ G u := by
    intro u
    simpa only [F, A, G, abs_neg] using hdom a ha L hL u
  obtain ⟨-, he, hR, -, -, hprob, hsq, hsqbound⟩ :=
    tilted_square_moment_of_reserve μ F A G hFm hAm hA0 hGi hGA
  let := hprob
  have hi := integrable_of_integrable_square (μ.tilted F) _
    (Real.measurable_exp.comp hAm) hsq
  have hle : (∫ u, Real.exp (A u) ∂μ.tilted F) ≤
      (∫ u, Real.exp (G u) ∂μ) ^ 2 := by
    refine (integral_mono hi hsq (fun u => ?_)).trans hsqbound
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    change A u ≤ 2 * A u
    linarith only [hA0 u]
  have hlogR : Real.log (∫ u, Real.exp (G u) ∂μ) ≤ (C + E) * L := by
    simp only [G, Real.exp_add, integral_mul_const]
    rw [Real.log_mul (integral_exp_pos hres).ne' (Real.exp_pos _).ne', Real.log_exp]
    linarith only [hlog]
  refine ⟨he, hprob, hi, integral_exp_pos hi, ?_⟩
  have hh := Real.log_le_log (integral_exp_pos hi) hle
  rw [Real.log_pow] at hh
  norm_num only [Nat.cast_ofNat] at hh
  exact hh.trans (by simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_left hlogR (by norm_num : (0 : ℝ) ≤ 2))

end NlsGge.InfiniteVolume.Moments.ReferenceReserves
