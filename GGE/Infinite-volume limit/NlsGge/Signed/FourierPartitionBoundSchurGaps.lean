import NlsGge.Signed.FourierPartitionBoundSchurLocal
import NlsGge.Spectral.ActualQuasimomentumMonotoneE02_38
import NlsGge.Spectral.ActualLabelledGapActionAllNE02_38

/-! CP7 FP-13 item (5b): the energy dominates the sum over finitely many labelled gaps.  The labelled gaps `g_m` are the
closed level sets `{p = mπ}` of the monotone boundary quasimomentum (`monotone_actualQuasimomentumRealPartE02_38`), hence
pairwise disjoint; with `W ≥ 0` and `v ≥ 0`, `(2/π)∫ W(2t) v ≥ ∑_{m∈F} (2/π) ∫_{g_m} W(2t) v`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open NlsGge.Pilot NlsGge.SpectralFoundations
namespace NlsGge.Signed.Periodic

theorem gap_lower_le_upper (u : PhysicalL2) (m : ℤ) :
    actualGapLowerAllE02_38 u m ≤ actualGapUpperAllE02_38 u m := by
  obtain ⟨hne, heq⟩ := actualGapLevelSet_eq_Icc_of_monotone_E02_38 u
    (monotone_actualQuasimomentumRealPartE02_38 u) m
  rw [heq] at hne
  exact Set.nonempty_Icc.mp hne

theorem gap_sum_le_integral (u : PhysicalL2) (W : ℝ → ℝ) (hW0 : ∀ r, 0 ≤ W r)
    (hint : Integrable (fun t : ℝ => W (2 * t) * actualGapHeightE02_38 u t)) (F : Finset ℤ) :
    ∑ m ∈ F, ∫ t in (actualGapLowerAllE02_38 u m)..(actualGapUpperAllE02_38 u m),
        W (2 * t) * actualGapHeightE02_38 u t ≤
      ∫ t : ℝ, W (2 * t) * actualGapHeightE02_38 u t := by
  classical
  have hmono := monotone_actualQuasimomentumRealPartE02_38 u
  have heq := fun m => (actualGapLevelSet_eq_Icc_of_monotone_E02_38 u hmono m).2
  have hf0 : ∀ t, 0 ≤ W (2 * t) * actualGapHeightE02_38 u t := fun t =>
    mul_nonneg (hW0 _) (actualGapHeightE02_38_nonneg u t)
  have hI : ∀ m, ∫ t in (actualGapLowerAllE02_38 u m)..(actualGapUpperAllE02_38 u m),
        W (2 * t) * actualGapHeightE02_38 u t =
      ∫ t in Set.Icc (actualGapLowerAllE02_38 u m) (actualGapUpperAllE02_38 u m),
        W (2 * t) * actualGapHeightE02_38 u t := fun m => by
    rw [intervalIntegral.integral_of_le (gap_lower_le_upper u m), integral_Icc_eq_integral_Ioc]
  simp_rw [hI]
  have hdisj : Set.Pairwise (↑F : Set ℤ) (Function.onFun Disjoint fun m =>
      Set.Icc (actualGapLowerAllE02_38 u m) (actualGapUpperAllE02_38 u m)) := by
    intro a _ b _ hab
    simp only [Function.onFun]
    rw [← heq a, ← heq b]
    rw [Set.disjoint_left]
    intro x hxa hxb
    have h1 : actualQuasimomentumRealPartE02_38 u x = (a : ℝ) * Real.pi := hxa
    have h2 : actualQuasimomentumRealPartE02_38 u x = (b : ℝ) * Real.pi := hxb
    have : (a : ℝ) = b := by
      have := h1.symm.trans h2
      exact mul_right_cancel₀ Real.pi_pos.ne' this
    exact hab (by exact_mod_cast this)
  rw [← integral_biUnion_finset F (fun m _ => measurableSet_Icc) hdisj
    (fun m _ => hint.integrableOn)]
  exact setIntegral_le_integral hint (Filter.Eventually.of_forall hf0)

end NlsGge.Signed.Periodic
