import NlsGge.Signed.GapContinuity
import NlsGge.Signed.FiniteGapLimitEnergy

/-! The finite-gap-summand part of the full weighted remainder argument.
These statements use the actual physical normalization and include collapsed
gaps and label zero. They do not claim continuity of an unproved infinite sum.
-/
set_option autoImplicit false
noncomputable section
open Filter MeasureTheory
open scoped Topology
open NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.Schur
open NlsGge.Signed.Periodic

namespace NlsGge.InfiniteVolume.Moments.ReferenceReserves

/-- Every interval integral defining a physical remainder summand is genuine,
for every L² field and continuous symbol, before any summation is performed. -/
theorem remainderTerm_intervalIntegrable (S : ℝ → ℝ) (hS : Continuous S)
    (L : ℝ) (w : PhysicalL2) (n : ℤ) :
    IntervalIntegrable
      (fun x => (S (2 * x / L) - S (2 * Real.pi * n / L)) * actualGapHeightE02_38 w x)
      volume (actualGapLowerAllE02_38 w n) (actualGapUpperAllE02_38 w n) := by
  exact (((hS.comp ((continuous_const.mul continuous_id).div_const L)).sub
    continuous_const).mul (continuous_actualGapHeightE02_38 w)).intervalIntegrable _ _

/-- The actual physical gap-difference summand is continuous on the H¹
carrier. No sign is asserted for a single summand. -/
theorem continuous_remainderTerm_h1 (S : ℝ → ℝ) (hS : Continuous S)
    (L : ℝ) (n : ℤ) :
    Continuous (fun w : WeightedHilbert (sobolevModeWeight (1 : ℝ)) =>
      remainderTermFP S L (physicalH1ComplexCarrierToL2Actual22 w) n) := by
  have h := labelled_gap_continuity_source n
    (fun x => S (2 * x / L) - S (2 * Real.pi * n / L))
    ((hS.comp ((continuous_const.mul continuous_id).div_const L)).sub continuous_const)
  have hc := h.const_mul L⁻¹
  apply hc.congr
  intro w
  unfold remainderTermFP
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Every finite partial sum is continuous with the full physical coefficient
`2/(π L)`, for arbitrary active sets rather than only symmetric cutoffs. -/
theorem continuous_remainder_partialSum_h1 (S : ℝ → ℝ) (hS : Continuous S)
    (L : ℝ) (F : Finset ℤ) :
    Continuous (fun w : WeightedHilbert (sobolevModeWeight (1 : ℝ)) =>
      ∑ n ∈ F, remainderTermFP S L (physicalH1ComplexCarrierToL2Actual22 w) n) := by
  exact continuous_finsetSum F (fun n _ => continuous_remainderTerm_h1 S hS L n)

/-- The exact multiplier in FP-03's weighted tail bound vanishes in both
directions of the integer label set, and is bounded by one, including zero. -/
theorem remainder_weighted_decay (p s : ℝ) (hs : s < 1 - 1 / p) :
    (∀ n : ℤ, 0 ≤ japaneseBracket n ^ (2 / p - 2 + 2 * s) ∧
      japaneseBracket n ^ (2 / p - 2 + 2 * s) ≤ 1) ∧
    Tendsto (fun n : ℤ => japaneseBracket n ^ (2 / p - 2 + 2 * s)) cofinite (𝓝 0) := by
  have he : 2 / p - 2 + 2 * s < 0 := by
    simp only [div_eq_mul_inv, one_mul] at hs ⊢
    linarith only [hs]
  refine ⟨fun n => ⟨Real.rpow_nonneg (japaneseBracket_pos n).le _,
    Real.rpow_le_one_of_one_le_of_nonpos (japaneseBracket_one_le n) he.le⟩, ?_⟩
  have habs : Tendsto (fun n : ℤ => ‖(n : ℝ)‖) cofinite atTop :=
    tendsto_norm_comp_cofinite_atTop_of_isClosedEmbedding Int.isClosedEmbedding_coe_real
  have hj : Tendsto (fun n : ℤ => japaneseBracket n) cofinite atTop := by
    refine tendsto_atTop_mono (fun n => ?_) habs
    rw [Real.norm_eq_abs]
    unfold japaneseBracket
    exact Real.le_sqrt_of_sq_le (by nlinarith only [sq_abs (n : ℝ)])
  simpa only [neg_neg, Function.comp_def] using
    (tendsto_rpow_neg_atTop (neg_pos.mpr he)).comp hj

/-- Exact extraction of the decaying multiplier from the source summand
bound; the remaining factor is the weighted action energy. -/
theorem remainder_weighted_factor (p s : ℝ) (n : ℤ) (a I : ℝ) :
    a * I * japaneseBracket n ^ (2 / p - 2) =
      japaneseBracket n ^ (2 / p - 2 + 2 * s) *
        (a * japaneseBracket n ^ (-2 * s) * I) := by
  have he : 2 / p - 2 = (2 / p - 2 + 2 * s) + (-2 * s) := by ring
  conv_lhs => rw [he, Real.rpow_add (japaneseBracket_pos n)]
  ring

end NlsGge.InfiniteVolume.Moments.ReferenceReserves
