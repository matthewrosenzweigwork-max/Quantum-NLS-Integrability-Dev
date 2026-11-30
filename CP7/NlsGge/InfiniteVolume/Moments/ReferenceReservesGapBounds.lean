import NlsGge.Signed.FiniteGapLimitNorm

/-!
# Actual finite-gap reference partition bounds

The convex comparison and finite-gap energy identity give a nonnegative
remainder on every actual chart field. Hence the OWN-reference relative
partition is in (0,1], uniformly over all finite active sets. No continuum
normalizer, Fourier identification or FP-06 input is used.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Pilot NlsGge.Probability
open NlsGge.SpectralFoundations NlsGge.GKDefinitionDesign
open NlsGge.Hierarchy.Positive NlsGge.Signed.Periodic.FiniteGap
open scoped ContDiff ENNReal

namespace NlsGge.InfiniteVolume.Moments.ReferenceReserves

/-- Convexity follows from the literal curvature margin, with arbitrary signed
coefficients allowed. This is not a coefficientwise positivity assumption. -/
theorem convexOn_evenSeries_reference {p b : ℝ} (hp : 0 < p)
    {σ : ℕ → ℝ} (hσ : IsConvexReference p b σ) :
    ContDiff ℝ ∞ (evenSeries σ) ∧ ConvexOn ℝ Set.univ (evenSeries σ) := by
  obtain ⟨B, η, hW⟩ := hσ
  have hs := abs_summable_of_abs_bound (b := b) hp hW.2.2.1
  have hω := abs_summable_of_abs_bound (b := b) (a := factorialWeight p b) (B := 1) hp
    (fun j => by simpa only [one_mul, abs_of_nonneg (factorialWeight_nonneg p b j)] using
      (le_refl (factorialWeight p b j)))
  have hc := contDiff_evenSeries σ hs
  have hc2 : ContDiff ℝ 2 (evenSeries σ) := hc.of_le (by norm_num)
  refine ⟨hc, convexOn_univ_of_deriv2_nonneg (hc.differentiable (by norm_num))
    ((hc2.iterate_deriv' 1 1).differentiable (by norm_num)) ?_⟩
  intro r
  rw [← iteratedDeriv_eq_iterate]
  have hcurv := hW.2.2.2.2 r
  have hpos : 0 ≤ iteratedDeriv 2 (factorialSymbol p b) r := by
    change 0 ≤ iteratedDeriv 2 (evenSeries (factorialWeight p b)) r
    rw [iteratedDeriv_evenSeries _ hω]
    exact evenSeriesDeriv_two_nonneg (fun j => factorialWeight_nonneg p b j) r
  exact (mul_nonneg hW.2.1.le hpos).trans hcurv

/-- The actual physical finite-gap remainder is a genuine absolutely convergent
sum and is nonnegative, including the empty active set. -/
theorem finiteGap_remainder_nonneg {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    {σ : ℕ → ℝ} (hσ : IsConvexReference p b σ)
    (L : ℝ) (hL : 0 < L) (Λ : Finset ℤ) (z : Λ → ℂ) :
    Summable (fun n : ℤ => |remainderTermFP (evenSeries σ) L (unitChartL2 L Λ z) n|) ∧
      0 ≤ remainderLFP (evenSeries σ) L (unitChartL2 L Λ z) := by
  obtain ⟨hc, hconv⟩ := convexOn_evenSeries_reference (by linarith : 0 < p) hσ
  let W : ℝ → ℝ := fun x => evenSeries σ (x / L)
  have hW : ContDiff ℝ 2 W := (hc.comp (contDiff_id.div_const L)).of_le (by norm_num)
  have hWconv : ConvexOn ℝ Set.univ W := by
    refine ⟨convex_univ, fun a _ b _ s t hs ht hst => ?_⟩
    change evenSeries σ ((s • a + t • b) / L) ≤
      s • evenSeries σ (a / L) + t • evenSeries σ (b / L)
    rw [show (s • a + t • b) / L = s • (a / L) + t • (b / L) by
      simp only [smul_eq_mul]; ring]
    exact hconv.2 (Set.mem_univ _) (Set.mem_univ _) hs ht hst
  let u := finiteGapChart L hL Λ z
  have hfg := chart_finiteGap L hL Λ z
  have hfin : {n : ℤ | actualGapLowerAllE02_38 (CP7PhysicalPeriodProbe.unitL2 L u) n <
      actualGapUpperAllE02_38 (CP7PhysicalPeriodProbe.unitL2 L u) n}.Finite :=
    hfg.subset (fun _ hn => ne_of_lt hn)
  have hsob : SobolevSquareSummable 1 (physicalFourier (CP7PhysicalPeriodProbe.unitL2 L u)) := by
    rw [physical_unitL2_eq_smoothL2]
    exact NlsGge.HierarchyRiccati.Core.smoothL2_38_sobolev _
      (smoothPeriodic_contDiff 1 (periodUnitize L u)) (periodUnitize L u).property
  have h := (NlsGge.ThirdConsultation.I038F.finiteGap_remainder W hW hWconv _ hsob hfin).2.2
  have heq : remainderLFP (evenSeries σ) L (CP7PhysicalPeriodProbe.unitL2 L u) =
      L⁻¹ * NlsGge.ThirdConsultation.I.remainderForWeight W (CP7PhysicalPeriodProbe.unitL2 L u) := by
    unfold remainderLFP NlsGge.ThirdConsultation.I.remainderForWeight
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    unfold remainderTermFP gapRemainderTermE02_38 W
    ring
  refine ⟨(remainder_identity hp hb hσ L hL Λ z).1, ?_⟩
  rw [← chart_unitL2 L hL Λ z, heq]
  exact mul_nonneg (inv_nonneg.mpr hL.le) h

/-- The actual OWN-reference finite-gap relative partitions obey the common
upper bound one for every finite active set and every summability witness. -/
theorem finiteGap_relative_partition_pos_le_one {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    {σ : ℕ → ℝ} (hσ : IsConvexReference p b σ)
    (L : ℝ) (hL : 0 < L) (Λ : Finset ℤ)
    (hE : FiniteGapEnergySummable σ L hL Λ) :
    0 < finiteGapRelNorm σ L hL Λ hE ∧ finiteGapRelNorm σ L hL Λ hE ≤ 1 := by
  have : Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ) :=
    ⟨IsConvexReference.evenSeries_pos (by linarith) hσ⟩
  obtain ⟨Γ, hΓ, hΓmap⟩ := gamma_exists (σ := σ) (by linarith : 0 < p) L hL 1 (by norm_num)
  let := hΓ
  obtain ⟨ℓ, hℓ⟩ := ell_exists (by linarith : 0 < p) hb hσ L 1 zero_le_one
  obtain ⟨-, hi, hid⟩ := finiteGap_relNorm_eq hp hb hσ L hL 1 Γ hΓmap ℓ hℓ Λ hE
  rw [hid]
  refine ⟨integral_exp_pos hi, ?_⟩
  calc (∫ x, Real.exp (-remainderLFP (evenSeries σ) L
      (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ
        (weightedRealProjectionContinuous (cmPhysicalAmbientWeight (evenSeries σ) L 1) Λ x)))) ∂Γ)
      ≤ ∫ _x, (1 : ℝ) ∂Γ := by
        apply integral_mono hi (integrable_const 1)
        intro x
        apply Real.exp_le_one_iff.mpr
        rw [projected_field L 1 Λ ℓ hℓ]
        exact neg_nonpos.mpr (finiteGap_remainder_nonneg hp hb hσ L hL Λ _).2
    _ = 1 := by simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]

end NlsGge.InfiniteVolume.Moments.ReferenceReserves
