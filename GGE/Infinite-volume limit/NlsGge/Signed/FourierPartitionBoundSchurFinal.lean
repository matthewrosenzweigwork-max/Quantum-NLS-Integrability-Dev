import NlsGge.Signed.FourierPartitionBoundSchurCharge
import NlsGge.Signed.FourierPartitionBoundSchurGaps

/-! CP7 FP-13 item (6): the unit-period energy lower bound `UnitEnergyLower p s` for every convex reference, proved
directly as in the source proof of FP-13: `E_S(u) = (2/π)∫ S(2l) v_u ≥ ∑ (labelled gaps)`, on each retained gap
`S(2l) ≥ exp(-K R³|n|^{ρ-2}) S(2πn)` (logarithmic symbol derivative, gap location from `physical_schur_estimates`), and
`I_n ≥ exp(-C R⁴/n²)|q_n|²`.  No convexity/finite-gap approximation is used. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.GKDefinitionDesign NlsGge.Schur
namespace NlsGge.Signed.Periodic
open CP7PhysicalPeriodProbe NlsGge.Hierarchy.Positive NlsGge.Signed

theorem gap_term_lower (u : PhysicalL2) (W : ℝ → ℝ) (hW0 : ∀ r, 0 ≤ W r)
    (hint : Integrable (fun t : ℝ => W (2 * t) * actualGapHeightE02_38 u t)) (m : ℤ) (c : ℝ) (hc : 0 ≤ c)
    (hcW : ∀ l ∈ Set.Icc (actualGapLowerAllE02_38 u m) (actualGapUpperAllE02_38 u m), c ≤ W (2 * l)) :
    c * actualGapActionAllE02_38 u m ≤
      (2 / Real.pi) * ∫ t in (actualGapLowerAllE02_38 u m)..(actualGapUpperAllE02_38 u m),
        W (2 * t) * actualGapHeightE02_38 u t := by
  have hle := gap_lower_le_upper u m
  have hv0 := actualGapHeightE02_38_nonneg u
  have hWv : IntervalIntegrable (fun t : ℝ => W (2 * t) * actualGapHeightE02_38 u t) volume
      (actualGapLowerAllE02_38 u m) (actualGapUpperAllE02_38 u m) := hint.intervalIntegrable
  have hpi : 0 < 2 / Real.pi := by positivity
  unfold actualGapActionAllE02_38
  by_cases hvi : IntervalIntegrable (actualGapHeightE02_38 u) volume
      (actualGapLowerAllE02_38 u m) (actualGapUpperAllE02_38 u m)
  · have hmono := intervalIntegral.integral_mono_on hle (hvi.const_mul c) hWv (fun x hx =>
      mul_le_mul_of_nonneg_right (hcW x hx) (hv0 x))
    rw [intervalIntegral.integral_const_mul] at hmono
    calc c * ((2 / Real.pi) * ∫ x in (actualGapLowerAllE02_38 u m)..(actualGapUpperAllE02_38 u m),
          actualGapHeightE02_38 u x)
        = (2 / Real.pi) * (c * ∫ x in (actualGapLowerAllE02_38 u m)..(actualGapUpperAllE02_38 u m),
          actualGapHeightE02_38 u x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmono hpi.le
  · rw [intervalIntegral.integral_undef hvi, mul_zero, mul_zero]
    refine mul_nonneg hpi.le ?_
    exact intervalIntegral.integral_nonneg hle (fun t _ => mul_nonneg (hW0 _) (hv0 t))

theorem unitEnergyLower_of_convexReference {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {s : ℕ → ℝ}
    (hs : IsConvexReference p b s) : UnitEnergyLower p s := by
  classical
  have hp0 : 0 < p := by linarith
  have hpos : ∀ r, 0 < evenSeries s r := IsConvexReference.evenSeries_pos hp0 hs
  obtain ⟨C, hC, hB⟩ := physical_schur_estimates
  obtain ⟨K, hK0, hK⟩ := symbol_local_lower hp hb hs
  refine ⟨C, C + 1, K * C, hC.le, by positivity, by positivity, fun R hR M N hM y hy => ?_⟩
  rw [tailQ_psiE_eq N (tailSet M N) (tailSet_subset M N)]
  obtain ⟨hint, hEq⟩ := plane_energy_eq_height_integral hp hb hs N y
  rw [hEq]
  set v : SchurH1 := embE N y with hv
  set u := physicalH1ComplexCarrierToL2Actual22 v with hu
  have hW0 : ∀ r, 0 ≤ evenSeries s r := fun r => (hpos r).le
  have hR1 : (1 : ℝ) ≤ R ^ 6 := one_le_pow₀ hR
  have hR3 : R ^ 3 ≤ R ^ 6 := pow_le_pow_right₀ hR (by norm_num)
  have hterm : ∀ n ∈ tailSet M N,
      Real.exp (-(C * R ^ 4 / (n : ℝ) ^ 2)) * (Real.exp (-(K * C * R ^ 3 * |(n : ℝ)| ^ (2 / p - 2))) *
          evenSeries s (2 * Real.pi * n)) *
        ‖actualSchurQnCanonical38 n (v, actualH1Conj38 v)‖ ^ 2 ≤
      (2 / Real.pi) * ∫ t in (actualGapLowerAllE02_38 u (-n))..(actualGapUpperAllE02_38 u (-n)),
        evenSeries s (2 * t) * actualGapHeightE02_38 u t := by
    intro n hn
    have habs : (M : ℝ) < |(n : ℝ)| := tailSet_abs_gt M N n hn
    have hM1 : (C + 1) * R ^ 6 ≤ (M : ℝ) := hM
    have hMge : (1 : ℝ) ≤ M := by nlinarith
    have hn1 : 1 ≤ |(n : ℝ)| := by linarith
    have hnpos : 0 < |(n : ℝ)| := by linarith
    have hCn : C * R ^ 3 ≤ |(n : ℝ)| := by
      have : C * R ^ 3 ≤ C * R ^ 6 := mul_le_mul_of_nonneg_left hR3 hC.le
      nlinarith
    have hest := (hB R hR n hCn).2 v hy.le
    have hgap := hest.2.2.2.2.1
    have hexp := hest.2.2.2.2.2
    set δ : ℝ := C * R ^ 3 / |(n : ℝ)| with hδ
    have hδ1 : δ ≤ 1 := (div_le_one hnpos).2 hCn
    obtain ⟨hlo, hup⟩ := hgap
    rw [abs_le] at hlo hup
    set c : ℝ := Real.exp (-(K * C * R ^ 3 * |(n : ℝ)| ^ (2 / p - 2))) * evenSeries s (2 * Real.pi * n) with hc
    have hc0 : 0 ≤ c := mul_nonneg (Real.exp_pos _).le (hpos _).le
    have hcW : ∀ l ∈ Set.Icc (actualGapLowerAllE02_38 u (-n)) (actualGapUpperAllE02_38 u (-n)),
        c ≤ evenSeries s (2 * l) := by
      intro l hl
      have hl1 : |l - Real.pi * ((-n : ℤ) : ℝ)| ≤ δ := by
        rw [abs_le]
        push_cast
        constructor <;> nlinarith [hl.1, hl.2, hlo.1, hlo.2, hup.1, hup.2]
      have hm1 : 1 ≤ |(((-n : ℤ)) : ℝ)| := by push_cast; rwa [abs_neg]
      have h1 := hK (-n) l hm1 (hl1.trans hδ1)
      have hSeq : evenSeries s (2 * Real.pi * ((-n : ℤ) : ℝ)) = evenSeries s (2 * Real.pi * n) := by
        rw [← evenSeries_even s (2 * Real.pi * n)]; congr 1; push_cast; ring
      rw [hSeq] at h1
      refine le_trans ?_ h1
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hpos _).le
      have habsn : |(((-n : ℤ)) : ℝ)| = |(n : ℝ)| := by push_cast; rw [abs_neg]
      rw [habsn]
      have hpe : |(n : ℝ)| ^ (2 / p - 2) = |(n : ℝ)| ^ (2 / p - 1) / |(n : ℝ)| := by
        rw [show 2 / p - 2 = (2 / p - 1) - 1 by ring, Real.rpow_sub_one hnpos.ne']
      have hid : K * C * R ^ 3 * |(n : ℝ)| ^ (2 / p - 2) = K * δ * |(n : ℝ)| ^ (2 / p - 1) := by
        rw [hpe, hδ]; field_simp
      rw [hid]
      have : K * |l - Real.pi * ((-n : ℤ) : ℝ)| * |(n : ℝ)| ^ (2 / p - 1) ≤ K * δ * |(n : ℝ)| ^ (2 / p - 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl1 hK0) (by positivity)
      linarith
    have hlow := gap_term_lower u (fun r => evenSeries s r) hW0 hint (-n) c hc0 hcW
    refine le_trans ?_ hlow
    have hexp' : Real.exp (-(C * R ^ 4 / (n : ℝ) ^ 2)) * ‖actualSchurQnCanonical38 n (v, actualH1Conj38 v)‖ ^ 2 ≤
        actualGapActionAllE02_38 u (-n) := by
      rw [← sq_abs (n : ℝ)]; exact hexp
    calc Real.exp (-(C * R ^ 4 / (n : ℝ) ^ 2)) * c * ‖actualSchurQnCanonical38 n (v, actualH1Conj38 v)‖ ^ 2
        = c * (Real.exp (-(C * R ^ 4 / (n : ℝ) ^ 2)) * ‖actualSchurQnCanonical38 n (v, actualH1Conj38 v)‖ ^ 2) := by
          ring
      _ ≤ c * actualGapActionAllE02_38 u (-n) := mul_le_mul_of_nonneg_left hexp' hc0
  calc ∑ n ∈ tailSet M N, (fun n : ℤ => Real.exp (-(C * R ^ 4 / (n : ℝ) ^ 2)) *
          (Real.exp (-(K * C * R ^ 3 * |(n : ℝ)| ^ (2 / p - 2))) * evenSeries s (2 * Real.pi * n))) n *
        ‖actualSchurQnCanonical38 n (v, actualH1Conj38 v)‖ ^ 2
      ≤ ∑ n ∈ tailSet M N, (2 / Real.pi) * ∫ t in (actualGapLowerAllE02_38 u (-n))..(actualGapUpperAllE02_38 u (-n)),
          evenSeries s (2 * t) * actualGapHeightE02_38 u t := Finset.sum_le_sum hterm
    _ = (2 / Real.pi) * ∑ m ∈ (tailSet M N).image (fun n : ℤ => -n),
          ∫ t in (actualGapLowerAllE02_38 u m)..(actualGapUpperAllE02_38 u m),
            evenSeries s (2 * t) * actualGapHeightE02_38 u t := by
        rw [Finset.sum_image (fun a _ b _ hab => neg_injective hab), Finset.mul_sum]
    _ ≤ (2 / Real.pi) * ∫ t : ℝ, evenSeries s (2 * t) * actualGapHeightE02_38 u t :=
        mul_le_mul_of_nonneg_left (gap_sum_le_integral u (fun r => evenSeries s r) hW0 hint _) (by positivity)

#print axioms unitEnergyLower_of_convexReference

/-- **FP-13** (approved statement, unchanged): uniform Fourier partition bound.  The proof uses the physical Dirac Schur
coordinates (`physical_schur_estimates`), the gap-localized energy bound `unitEnergyLower_of_convexReference`, and the
Schur change of variables; no Birkhoff canonicity of `q_n` and no spectral convexity are used. -/
theorem fourier_partition_upper_bound (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ)
    (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L) :
    (∃ C : ℝ, ∀ N : ℕ, ∃ hE : EnergySummable σ L N, rawCanonical σ L N hE < ⊤ ∧
        relativeFourierPartition σ σ L N hE ≤ C) ∧
    (∀ (k : ℕ) (B η : ℝ), IsConvexReferenceWith p b σ B η → ∀ ε : ℝ, 0 < ε → ε ≤ η / 2 →
      (∃ C : ℝ, ∀ N : ℕ, ∃ hE : EnergySummable (decreaseCoeff p b σ k ε) L N,
        rawCanonical (decreaseCoeff p b σ k ε) L N hE < ⊤ ∧
        relativeFourierPartition (decreaseCoeff p b σ k ε) (decreaseCoeff p b σ k ε) L N hE ≤ C) ∧
      (∃ C : ℝ, ∀ N : ℕ, ∃ hE : EnergySummable (decreaseCoeff p b σ k ε) L N,
        rawCanonical (decreaseCoeff p b σ k ε) L N hE < ⊤ ∧
        relativeFourierPartition (decreaseCoeff p b σ k ε) σ L N hE ≤ C)) :=
  fourier_partition_upper_bound_of_energy p b hp hb σ hσ L hL fun b' hb' _ hs =>
    unitEnergyLower_of_convexReference hp hb' hs

#print axioms fourier_partition_upper_bound

end NlsGge.Signed.Periodic
