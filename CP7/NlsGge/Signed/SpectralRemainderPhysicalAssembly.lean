import NlsGge.Signed.SpectralRemainderUnitAssembly
import NlsGge.Signed.PhysicalGapTransport
import NlsGge.Signed.PhysicalPeriodSymbols

/-! R48 (FP-03 physical clause (1), general weighted `w`): the physical-variable gap series of every unit class
`w` whose physical weighted series `∑ S(ξ_n)(1+ξ_n²)^{-s}‖û_L(n)‖²` is finite is a genuine series:
interval integrability (unit and physical variables), absolute summability, the exact `x = Lλ` term identity,
the sum identity with `remainderLFP`, and `0 ≤ remainderLFP`.  Uses the proved `weighted_birkhoff_smoothing`
and `actual_birkhoff_interface` through the hierarchy carrier theorems and `physGap_bridge`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Filter Set
open NlsGge.Pilot NlsGge.Birkhoff NlsGge.Sobolev38
open NlsGge.Signed NlsGge.Signed.Periodic NlsGge.InfiniteVolume NlsGge.SpectralFoundations
open NlsGge.Hierarchy.Positive NlsGge.Signed.Periodic.CP7PhysicalPeriodProbe

namespace NlsGge.InfiniteVolume.Moments.ReferenceReserves

/-- `L`-dependent comparison of the physical weight with the weight of the rescaled reference at period one. -/
theorem physical_weight_comparison {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {sc : ℕ → ℝ}
    (hS : IsConvexReference p b sc) {s : ℝ} (hs : 0 < s) (L : ℝ) (hL : 0 < L)
    (hσ₁ : IsConvexReference p (b / L) (scaledCoefficients L sc)) (w : PhysicalL2)
    (hw : Summable (fun n : ℤ => (convexSobolevWeight (lt_trans zero_lt_two hp) hS s).toFun (freq L n) *
      ‖-((Real.sqrt L : ℂ)⁻¹ * fourierSeq38 w (-n))‖ ^ 2)) :
    Summable (fun n : ℤ => (convexEWeight (lt_trans zero_lt_two hp) hσ₁ s).toFun (freq 1 n) *
      ‖fourierSeq38 w n‖ ^ 2) := by
  have hSpos := IsConvexReference.evenSeries_pos (lt_trans zero_lt_two hp) hS
  obtain ⟨B, η, hW⟩ := hS
  have hsc := (convexReference_physical_period L hL p b hp hb sc B η hW).1
  have hw' := (Equiv.neg ℤ).summable_iff.2 hw
  set M : ℝ := max 1 (4 * Real.pi ^ 2 / L ^ 2) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM2 : 4 * Real.pi ^ 2 / L ^ 2 ≤ M := le_max_right _ _
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg ((convexEWeight _ _ s).pos _).le (sq_nonneg _))
    (fun n => ?_) (hw'.mul_left (M ^ s))
  simp only [Function.comp, Equiv.neg_apply, neg_neg]
  have hz : ‖-((Real.sqrt L : ℂ)⁻¹ * fourierSeq38 w n)‖ ^ 2 = L⁻¹ * ‖fourierSeq38 w n‖ ^ 2 := by
    rw [norm_neg, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt hL.le]
  have hfreq1 : freq 1 n = 2 * Real.pi * n := by simp [freq]
  have hfreqL : freq L (-n) = -(freq L n) := by simp [freq]; ring
  have hX : (convexEWeight (lt_trans zero_lt_two hp) hσ₁ s).toFun (freq 1 n) =
      L⁻¹ * evenSeries sc (freq L n) * (1 + (n : ℝ) ^ 2) ^ (-s) := by
    show evenSeries (scaledCoefficients L sc) (freq 1 n) * (1 + (freq 1 n / (2 * Real.pi)) ^ 2) ^ (-s) = _
    rw [hsc, hfreq1]
    have h1 : 2 * Real.pi * (n : ℝ) / L = freq L n := rfl
    have h2 : 2 * Real.pi * (n : ℝ) / (2 * Real.pi) = n := by field_simp
    rw [h1, h2]
  have hY : (convexSobolevWeight (lt_trans zero_lt_two hp) ⟨B, η, hW⟩ s).toFun (freq L (-n)) =
      evenSeries sc (freq L n) * (1 + (freq L n) ^ 2) ^ (-s) := by
    show evenSeries sc (freq L (-n)) * (1 + (freq L (-n)) ^ 2) ^ (-s) = _
    rw [hfreqL, NlsGge.Signed.WeightedAux.evenSeries_neg, neg_sq]
  have hcM : 1 + (freq L n) ^ 2 ≤ M * (1 + (n : ℝ) ^ 2) := by
    have h3 : (freq L n) ^ 2 = 4 * Real.pi ^ 2 / L ^ 2 * (n : ℝ) ^ 2 := by
      simp only [freq]; field_simp; ring
    rw [h3]
    have h4 : 4 * Real.pi ^ 2 / L ^ 2 * (n : ℝ) ^ 2 ≤ M * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hM2 (sq_nonneg _)
    nlinarith
  have hapos : 0 < 1 + (n : ℝ) ^ 2 := by positivity
  have hcpos : 0 < 1 + (freq L n) ^ 2 := by positivity
  have key : (1 + (n : ℝ) ^ 2) ^ (-s) ≤ M ^ s * (1 + (freq L n) ^ 2) ^ (-s) := by
    have h5 : (1 + (freq L n) ^ 2) ^ s ≤ M ^ s * (1 + (n : ℝ) ^ 2) ^ s := by
      rw [← Real.mul_rpow hM0.le hapos.le]
      exact Real.rpow_le_rpow hcpos.le hcM hs.le
    rw [Real.rpow_neg hapos.le, Real.rpow_neg hcpos.le]
    have hcs : 0 < (1 + (freq L n) ^ 2) ^ s := Real.rpow_pos_of_pos hcpos _
    have has : 0 < (1 + (n : ℝ) ^ 2) ^ s := Real.rpow_pos_of_pos hapos _
    have hMs : 0 < M ^ s := Real.rpow_pos_of_pos hM0 _
    calc ((1 + (n : ℝ) ^ 2) ^ s)⁻¹ = M ^ s * (M ^ s * (1 + (n : ℝ) ^ 2) ^ s)⁻¹ := by
          field_simp
      _ ≤ M ^ s * ((1 + (freq L n) ^ 2) ^ s)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ hcs h5) hMs.le
  rw [hX, hY, hz]
  have hSn : 0 ≤ evenSeries sc (freq L n) := (hSpos _).le
  calc L⁻¹ * evenSeries sc (freq L n) * (1 + (n : ℝ) ^ 2) ^ (-s) * ‖fourierSeq38 w n‖ ^ 2
      = (L⁻¹ * evenSeries sc (freq L n) * ‖fourierSeq38 w n‖ ^ 2) * (1 + (n : ℝ) ^ 2) ^ (-s) := by ring
    _ ≤ (L⁻¹ * evenSeries sc (freq L n) * ‖fourierSeq38 w n‖ ^ 2) *
        (M ^ s * (1 + (freq L n) ^ 2) ^ (-s)) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = _ := by ring


/-- Continuity of every period-`L` unit-variable gap integrand. -/
theorem gap_integrand_intervalIntegrable_L {p b : ℝ} (hp : 2 < p) {sc : ℕ → ℝ}
    (hS : IsConvexReference p b sc) (L : ℝ) (u : PhysicalL2) (n : ℤ) :
    IntervalIntegrable (fun x : ℝ => (evenSeries sc (2 * x / L) - evenSeries sc (2 * Real.pi * n / L)) *
      actualGapHeightE02_38 u x) volume (actualGapLowerAllE02_38 u n) (actualGapUpperAllE02_38 u n) := by
  obtain ⟨BS, η, hσW⟩ := hS
  have hS' : Continuous (evenSeries sc) :=
    (contDiff_evenSeries sc (summable_abs_mul_pow_of_bound (B := BS)
      (by linarith : 0 < p) sc hσW.2.2.1)).continuous
  have hc : Continuous (fun x : ℝ => evenSeries sc (2 * x / L)) :=
    hS'.comp ((continuous_const.mul continuous_id).div_const L)
  exact ((hc.sub continuous_const).mul (continuous_actualGapHeightE02_38 u)).intervalIntegrable _ _

/-- FP-03 physical clause (1) for every weighted unit class `w` (rev5 conjuncts, before any totalized sum). -/
theorem physical_clause_one {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {sc : ℕ → ℝ}
    (hS : IsConvexReference p b sc) {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p)
    (L : ℝ) (hL : 0 < L) (w : PhysicalL2)
    (hw : Summable (fun n : ℤ => (convexSobolevWeight (lt_trans zero_lt_two hp) hS s).toFun (freq L n) *
      ‖-((Real.sqrt L : ℂ)⁻¹ * fourierSeq38 w (-n))‖ ^ 2)) :
    (∀ n : ℤ, IntervalIntegrable (fun x : ℝ => (evenSeries sc (2 * x / L) -
        evenSeries sc (2 * Real.pi * n / L)) * actualGapHeightE02_38 w x) volume
      (actualGapLowerAllE02_38 w n) (actualGapUpperAllE02_38 w n)) ∧
    Summable (fun n : ℤ => |(2 / (Real.pi * L)) *
      ∫ x in (actualGapLowerAllE02_38 w n)..(actualGapUpperAllE02_38 w n),
        (evenSeries sc (2 * x / L) - evenSeries sc (2 * Real.pi * n / L)) *
          actualGapHeightE02_38 w x|) ∧
    (∀ n : ℤ, IntervalIntegrable (fun lam : ℝ =>
        (evenSeries sc (2 * lam) - evenSeries sc (2 * Real.pi * n / L)) *
          (L⁻¹ * actualGapHeightE02_38 w (L * lam))) volume
      (actualGapLowerAllE02_38 w n / L) (actualGapUpperAllE02_38 w n / L)) ∧
    Summable (fun n : ℤ => |(2 * L / Real.pi) *
      ∫ lam in (actualGapLowerAllE02_38 w n / L)..(actualGapUpperAllE02_38 w n / L),
        (evenSeries sc (2 * lam) - evenSeries sc (2 * Real.pi * n / L)) *
          (L⁻¹ * actualGapHeightE02_38 w (L * lam))|) ∧
    (∀ n : ℤ, (2 * L / Real.pi) *
      ∫ lam in (actualGapLowerAllE02_38 w n / L)..(actualGapUpperAllE02_38 w n / L),
        (evenSeries sc (2 * lam) - evenSeries sc (2 * Real.pi * n / L)) *
          (L⁻¹ * actualGapHeightE02_38 w (L * lam)) =
      (2 / (Real.pi * L)) * ∫ x in (actualGapLowerAllE02_38 w n)..(actualGapUpperAllE02_38 w n),
        (evenSeries sc (2 * x / L) - evenSeries sc (2 * Real.pi * n / L)) *
          actualGapHeightE02_38 w x) ∧
    ∑' n : ℤ, (2 * L / Real.pi) *
      ∫ lam in (actualGapLowerAllE02_38 w n / L)..(actualGapUpperAllE02_38 w n / L),
        (evenSeries sc (2 * lam) - evenSeries sc (2 * Real.pi * n / L)) *
          (L⁻¹ * actualGapHeightE02_38 w (L * lam)) = remainderLFP (evenSeries sc) L w ∧
    0 ≤ remainderLFP (evenSeries sc) L w := by
  obtain ⟨B, η, hW⟩ := hS
  have hS : IsConvexReference p b sc := ⟨B, η, hW⟩
  have hσ₁ : IsConvexReference p (b / L) (scaledCoefficients L sc) :=
    ⟨B / L, η / L, (convexReference_physical_period L hL p b hp hb sc B η hW).2.1⟩
  have hu1 := physical_weight_comparison hp hb hS (by linarith) L hL hσ₁ w hw
  obtain ⟨x, hx⟩ := exists_convexE_carrier hp (div_pos hb hL) hσ₁ s w hu1
  have hsm := (physical_weighted_remainder_continuous_conditional @weighted_birkhoff_smoothing
    actual_birkhoff_interface hp hb B η hW L hL hs1 hs2).1
  have hnn := physical_weighted_remainder_nonneg_conditional @weighted_birkhoff_smoothing
    actual_birkhoff_interface hp hb B η hW L hL hs1 hs2
  have h1 := hsm x
  have h2 := hnn x
  rw [hx] at h1 h2
  have hi := gap_integrand_intervalIntegrable_L hp hS L w
  have hbr := physGap_bridge (evenSeries sc) L hL (fun n => actualGapLowerAllE02_38 w n)
    (fun n => actualGapUpperAllE02_38 w n) (actualGapHeightE02_38 w) hi h1
  exact ⟨hi, h1, hbr.1, hbr.2.1, hbr.2.2.1, hbr.2.2.2, h2⟩

end NlsGge.InfiniteVolume.Moments.ReferenceReserves
