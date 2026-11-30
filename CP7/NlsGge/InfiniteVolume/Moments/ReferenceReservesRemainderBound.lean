import NlsGge.Signed.SpectralRemainderSymbol
import NlsGge.Spectral.ActualGapLocalizationAllUE02_38
import NlsGge.Spectral.ActualSpectralRemainderE02_38

/-! The summand estimate in proof:FP-03, derived from symbol localization
and the actual labelled-gap localization theorem. Signed convex references
are retained. This is a supporting estimate, not the full FP-03 theorem.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Set
open NlsGge.Signed NlsGge.Pilot NlsGge.SpectralFoundations

namespace NlsGge.InfiniteVolume.Moments.ReferenceReserves

/-- On every bounded H¹ set, the complete signed convex symbol's actual
gap-difference term has the source exponent `2/p - 2`. The constant precedes
the field and every integer label, including zero and collapsed gaps. -/
theorem convex_remainder_summand_bound {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    {σ : ℕ → ℝ} (hσ : IsConvexReference p b σ) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : PhysicalL2)
      (hu : SobolevSquareSummable 1 (physicalFourier u)),
      ‖physicalSobolevL2 1 u hu‖ ≤ B → ∀ n : ℤ,
      |gapRemainderTermE02_38 (evenSeries σ) u n| ≤
        C * evenSeries σ (2 * Real.pi * n) * actualGapActionAllE02_38 u n *
          japaneseBracket n ^ (2 / p - 2) := by
  obtain ⟨BS, η, hσW⟩ := hσ
  have hσ : IsConvexReference p b σ := ⟨BS, η, hσW⟩
  obtain ⟨K, hK, hloc⟩ := actualGapLocalization_allU_E02_38 (max 1 B) (le_max_left _ _)
  obtain ⟨C, c, hC, -, hsymbol⟩ :=
    convex_symbol_localization_lattice hp hb hσW (2 * K) (by positivity)
  refine ⟨C, hC, fun u hu hB n => ?_⟩
  have hnear := hloc u hu (hB.trans (le_max_right _ _)) n
  have hsym : ∀ x ∈ Icc (actualGapLowerAllE02_38 u n) (actualGapUpperAllE02_38 u n),
      |evenSeries σ (2 * x) - evenSeries σ (2 * Real.pi * n)| ≤
        C * evenSeries σ (2 * Real.pi * n) * japaneseBracket n ^ (2 / p - 2) := by
    intro x hx
    apply (hsymbol n (2 * x) ?_).1
    change |2 * x - 2 * Real.pi * n| ≤ (2 * K) / japaneseBracket n
    rw [show 2 * x - 2 * Real.pi * n = 2 * (x - (n : ℝ) * Real.pi) by ring,
      abs_mul, abs_two]
    calc
      2 * |x - (n : ℝ) * Real.pi| ≤ 2 * (K / japaneseBracket n) :=
        mul_le_mul_of_nonneg_left (hnear x hx) (by norm_num)
      _ = (2 * K) / japaneseBracket n := by ring
  have hS : Continuous (evenSeries σ) :=
    (contDiff_evenSeries σ (summable_abs_mul_pow_of_bound (B := BS)
      (by linarith : 0 < p) σ hσW.2.2.1)).continuous
  have hh := continuous_actualGapHeightE02_38 u
  have hg : Continuous (fun x => (evenSeries σ (2 * x) - evenSeries σ (2 * Real.pi * n)) *
      actualGapHeightE02_38 u x) :=
    ((hS.comp (continuous_const.mul continuous_id)).sub continuous_const).mul hh
  have hab : actualGapLowerAllE02_38 u n ≤ actualGapUpperAllE02_38 u n := by
    obtain ⟨x, hx⟩ := (actualGapLevelSet_eq_Icc_E02_38 u n).1
    rw [(actualGapLevelSet_eq_Icc_E02_38 u n).2] at hx
    exact hx.1.trans hx.2
  let A := C * evenSeries σ (2 * Real.pi * n) * japaneseBracket n ^ (2 / p - 2)
  have hmono : (∫ x in (actualGapLowerAllE02_38 u n)..(actualGapUpperAllE02_38 u n),
      |(evenSeries σ (2 * x) - evenSeries σ (2 * Real.pi * n)) * actualGapHeightE02_38 u x|) ≤
      ∫ x in (actualGapLowerAllE02_38 u n)..(actualGapUpperAllE02_38 u n),
        A * actualGapHeightE02_38 u x := by
    apply intervalIntegral.integral_mono_on hab (hg.abs.intervalIntegrable _ _)
      ((continuous_const.mul hh).intervalIntegrable _ _)
    intro x hx
    rw [abs_mul, abs_of_nonneg (actualGapHeightE02_38_nonneg u x)]
    exact mul_le_mul_of_nonneg_right (hsym x hx) (actualGapHeightE02_38_nonneg u x)
  unfold gapRemainderTermE02_38
  rw [abs_mul, abs_of_pos (div_pos (by norm_num) Real.pi_pos)]
  calc
    (2 / Real.pi) * |∫ x in (actualGapLowerAllE02_38 u n)..(actualGapUpperAllE02_38 u n),
        (evenSeries σ (2 * x) - evenSeries σ (2 * Real.pi * n)) * actualGapHeightE02_38 u x| ≤
        (2 / Real.pi) * (∫ x in (actualGapLowerAllE02_38 u n)..(actualGapUpperAllE02_38 u n),
          A * actualGapHeightE02_38 u x) :=
      mul_le_mul_of_nonneg_left
        ((intervalIntegral.abs_integral_le_integral_abs hab).trans hmono) (by positivity)
    _ = C * evenSeries σ (2 * Real.pi * n) * actualGapActionAllE02_38 u n *
        japaneseBracket n ^ (2 / p - 2) := by
      rw [intervalIntegral.integral_const_mul]
      unfold A actualGapActionAllE02_38
      ring

end NlsGge.InfiniteVolume.Moments.ReferenceReserves
