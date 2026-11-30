import NlsGge.Signed.FourierChartIdentification
import NlsGge.Signed.ScalarLikelihoodFP09Algebra
import NlsGge.Signed.EnsembleTransportMain

/-!
# The complete quadratic series on the shared physical Fourier chart

The full series in the charge index is summed before its finite Fourier sum.
Every derivative integral and every series convergence assertion is proved
before its value is used. All integer modes, including zero, are retained.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory NlsGge.InfiniteVolume NlsGge.Signed

namespace NlsGge.Signed.Periodic.ScalarLikelihood

/-- The quadratic part of a physical charge on the shared Fourier chart. -/
theorem fourierChart_quadratic_integral (L : ℝ) (hL : 0 < L) (N j : ℕ)
    (z : FourierChart.Modes N → ℂ) :
    IntervalIntegrable (fun x =>
      ‖iteratedDeriv j (FourierChart.fourierChart L hL N z).val.toFun x‖ ^ 2) volume 0 L ∧
    (∫ x in (0 : ℝ)..L,
      ‖iteratedDeriv j (FourierChart.fourierChart L hL N z).val.toFun x‖ ^ 2) =
      ∑ n : FourierChart.Modes N, physicalFrequency L n ^ (2 * j) * ‖z n‖ ^ 2 := by
  classical
  refine ⟨smoothPeriodic_derivative_integrable L _ j, ?_⟩
  rw [← (smoothFourierCoefficients_moment L hL (FourierChart.fourierChart L hL N z) j).tsum_eq]
  simp_rw [FourierChart.fourierChart_coeff]
  rw [tsum_eq_sum (s := FourierChart.Modes N)]
  · rw [← Finset.sum_coe_sort]
    apply Finset.sum_congr rfl
    intro n _
    simp only [FiniteGap.extZeroFun, dite_eq_left n.property, pow_mul]
  · intro n hn
    simp only [FiniteGap.extZeroFun, dite_eq_right hn, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]

/-- Under a genuine coefficient majorant, the complete quadratic charge
series is summable and equals the finite Gaussian precision exponent. -/
theorem fourierChart_quadratic_series {p b B : ℝ} (hp : 0 < p) (σ : ℕ → ℝ)
    (hσ : ∀ j, |σ j| ≤ B * factorialWeight p b j)
    (L : ℝ) (hL : 0 < L) (N : ℕ) (z : FourierChart.Modes N → ℂ) :
    Summable (fun j => σ j * ∫ x in (0 : ℝ)..L,
      ‖iteratedDeriv j (FourierChart.fourierChart L hL N z).val.toFun x‖ ^ 2) ∧
    chargeEnergy σ (fun j => ∫ x in (0 : ℝ)..L,
      ‖iteratedDeriv j (FourierChart.fourierChart L hL N z).val.toFun x‖ ^ 2) =
      ∑ n : FourierChart.Modes N, evenSeries σ (freq L n) * ‖z n‖ ^ 2 := by
  classical
  have hs (n : FourierChart.Modes N) :
      HasSum (fun j => (σ j * physicalFrequency L n ^ (2 * j)) * ‖z n‖ ^ 2)
        (evenSeries σ (freq L n) * ‖z n‖ ^ 2) :=
    (evenSeries_summable_of_bound hp hσ (physicalFrequency L n)).hasSum.mul_right _
  have ht := hasSum_sum (s := Finset.univ) (fun n _ => hs n)
  have heq (j : ℕ) :
      (∑ n : FourierChart.Modes N, (σ j * physicalFrequency L n ^ (2 * j)) * ‖z n‖ ^ 2) =
        σ j * ∫ x in (0 : ℝ)..L,
          ‖iteratedDeriv j (FourierChart.fourierChart L hL N z).val.toFun x‖ ^ 2 := by
    rw [(fourierChart_quadratic_integral L hL N j z).2, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    ring
  have hsum := ht.congr_fun (fun j => (heq j).symm)
  exact ⟨hsum.summable, hsum.tsum_eq⟩

/-- The actual order-preserving enumeration of all cutoff modes. -/
def planeModeEquiv (N : ℕ) : Fin (2 * N + 1) ≃ FourierChart.Modes N where
  toFun i := ⟨CP7PhysicalPeriodProbe.mode N i, by
    simp only [FourierChart.Modes, Finset.mem_Icc, CP7PhysicalPeriodProbe.mode]
    omega⟩
  invFun n := ⟨(n.val + (N : ℤ)).toNat, by
    have hn := n.property
    simp only [FourierChart.Modes, Finset.mem_Icc] at hn
    omega⟩
  left_inv i := by
    apply Fin.ext
    simp only [CP7PhysicalPeriodProbe.mode]
    omega
  right_inv n := by
    apply Subtype.ext
    have hn := n.property
    simp only [FourierChart.Modes, Finset.mem_Icc] at hn
    dsimp only [CP7PhysicalPeriodProbe.mode]
    omega

/-- The shared chart is exactly the physical Fourier plane used by FP-02. -/
theorem fourierChart_toFun_eq_planeField (L : ℝ) (hL : 0 < L) (N : ℕ)
    (z : FourierChart.Modes N → ℂ) :
    (FourierChart.fourierChart L hL N z).val.toFun =
      CP7PhysicalPeriodProbe.planeField L N (fun i => z (planeModeEquiv N i)) := by
  funext x
  rw [FourierChart.fourierChart_toFun,
    ← Equiv.sum_comp (planeModeEquiv N) (fun n => fourierTerm L (z n) n x)]
  unfold CP7PhysicalPeriodProbe.planeField
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hphase : Complex.I * (freq L (planeModeEquiv N i) : ℂ) * (x : ℂ) =
      (((physicalFrequency L (CP7PhysicalPeriodProbe.mode N i) * x : ℝ) : ℂ) * Complex.I) := by
    change Complex.I * (freq L (CP7PhysicalPeriodProbe.mode N i) : ℂ) * (x : ℂ) = _
    dsimp only [physicalFrequency, freq]
    push_cast
    ring
  dsimp only [fourierTerm]
  rw [hphase]
  ring

/-- FP-02's proved physical plane bound gives absolute convergence of the
complete charge energy on this same chart. -/
theorem fourierChart_charge_absSummable {p b B : ℝ} (hp : 2 < p) (hb : 0 < b)
    (β : ℕ → ℝ) (hβ : ∀ j, |β j| ≤ B * factorialWeight p b j)
    (L : ℝ) (hL : 0 < L) (N : ℕ) (z : FourierChart.Modes N → ℂ) :
    Summable (fun j => |β j * NlsGge.Hierarchy.Positive.periodCharge j L
      (FourierChart.fourierChart L hL N z).val.toFun|) := by
  have h := plane_absSummable hp hb L hL β B hβ N
    (fun i => z (planeModeEquiv N i)) (FourierChart.fourierChart L hL N z)
    (fourierChart_toFun_eq_planeField L hL N z)
  simpa only [abs_mul, abs_of_nonneg (periodCharge_nonneg L hL _ _)] using h

/-- The exact finite scalar likelihood identity, including the complete two
charge compensations. All summability assertions are proved from source bounds. -/
theorem fourierChart_likelihood_eq_remainder {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    (β : ℕ → ℝ) (hβ : IsAdmissible p b β) (a₀ a₂ : ℝ)
    (hσ : IsConvexReference p b (physicalCorrection β a₀ a₂))
    (L : ℝ) (hL : 0 < L) (N : ℕ) (z : FourierChart.Modes N → ℂ) :
    let u := (FourierChart.fourierChart L hL N z).val.toFun
    Summable (fun j => physicalCorrection β a₀ a₂ j *
      (NlsGge.Hierarchy.Positive.periodCharge j L u - ∫ x in (0 : ℝ)..L, ‖iteratedDeriv j u x‖ ^ 2)) ∧
    Real.exp (-chargeEnergy β (fun j => NlsGge.Hierarchy.Positive.periodCharge j L u) +
      ∑ n : FourierChart.Modes N, evenSeries (physicalCorrection β a₀ a₂) (freq L n) * ‖z n‖ ^ 2) =
    Real.exp (-chargeEnergy (physicalCorrection β a₀ a₂) (fun j =>
        NlsGge.Hierarchy.Positive.periodCharge j L u - ∫ x in (0 : ℝ)..L, ‖iteratedDeriv j u x‖ ^ 2) +
      a₀ * NlsGge.Hierarchy.Positive.periodCharge 0 L u +
      a₂ * NlsGge.Hierarchy.Positive.periodCharge 1 L u) := by
  dsimp only
  obtain ⟨B, κ, R, hβw⟩ := hβ
  obtain ⟨Bσ, η, hσw⟩ := hσ
  have hQ := (fourierChart_charge_absSummable hp hb β hβw.2.2.2.1 L hL N z).of_abs
  obtain ⟨hk, hkval⟩ := fourierChart_quadratic_series (lt_trans two_pos hp)
    (physicalCorrection β a₀ a₂) hσw.2.2.1 L hL N z
  obtain ⟨hr, heq⟩ := likelihood_eq_exp_remainder β
    (fun j => NlsGge.Hierarchy.Positive.periodCharge j L
      (FourierChart.fourierChart L hL N z).val.toFun)
    (fun j => ∫ x in (0 : ℝ)..L,
      ‖iteratedDeriv j (FourierChart.fourierChart L hL N z).val.toFun x‖ ^ 2)
    a₀ a₂ hQ hk
  exact ⟨hr, by rw [← hkval]; exact heq⟩

end NlsGge.Signed.Periodic.ScalarLikelihood
