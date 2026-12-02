/-
LLFP-Q3-004 support (contract-free): removal of the truncation on the classical mass ball.

For a probability measure `ν` on `L²(T_L)` carried by `{‖u‖² ≤ M}` and any scalar `c`,
`∫ ‖τ_{≤R}(u) - c‖² dν → ∫ ‖τ_ζ(u) - c‖² dν` as `R → ∞`.  Route: the accepted Q1-008 majorant
`transferSymbolDerivativeMajorant 0 ρ |Im ζ|` (summable, `ρ = √M`) bounds every coefficient on the ball, hence all
partial sums and the full series; the integrands converge pointwise (the series converges); dominated convergence.
-/
import LiebLiniger.FixedPeriod.Conditional.Q3003Transfer

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Quantum.LLFPQ3003

open MeasureTheory Filter Topology
open scoped BigOperators

variable (L : ℝ) [Fact (0 < L)]

theorem continuous_classicalTrunc (ζ : ℂ) (R : ℕ) : Continuous (ClassicalTrunc L ζ R) := by
  unfold ClassicalTrunc
  exact continuous_finsetSum _ fun r _ => (transferSymbolCoefficient_contDiff_real L ζ r).continuous

theorem continuous_transferSymbolSeries (ζ : ℂ) : Continuous (transferSymbolSeries L ζ) :=
  (transferSymbolSeries_contDiff_real L ζ).continuous

/-- Dominated convergence of the squared distances to a constant on the support ball. -/
theorem tendsto_integral_trunc_sub_const (ζ : ℂ) (c : ℂ) (ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle L))))
    [IsProbabilityMeasure ν] (M : ℝ) (hM : ν {u | ‖u‖ ^ 2 ≤ M} = 1) :
    Tendsto (fun R : ℕ => ∫ u, ‖ClassicalTrunc L ζ R u - c‖ ^ 2 ∂ν) atTop
      (𝓝 (∫ u, ‖transferSymbolSeries L ζ u - c‖ ^ 2 ∂ν)) := by
  set ρ : ℝ := Real.sqrt M with hρ
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg M
  set m : ℕ → ℝ := transferSymbolDerivativeMajorant L 0 ρ |ζ.im| with hm
  have hms : Summable m := summable_transferSymbolDerivativeMajorant L 0 ρ |ζ.im|
  have hm0 : ∀ r, 0 ≤ m r := fun r =>
    (norm_nonneg _).trans (norm_iteratedFDeriv_transferSymbolCoefficient_le L 0 r ζ (u := 0) hρ0 le_rfl
      (by simpa using hρ0))
  have hball : ∀ᵐ u ∂ν, ‖u‖ ≤ ρ := by
    have hmeas : MeasurableSet {u : Lp ℂ 2 (volume : Measure (AddCircle L)) | ‖u‖ ^ 2 ≤ M} :=
      measurableSet_le (by fun_prop) measurable_const
    have h0 : ν {u : Lp ℂ 2 (volume : Measure (AddCircle L)) | ‖u‖ ^ 2 ≤ M}ᶜ = 0 :=
      (prob_compl_eq_zero_iff hmeas).2 hM
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with u hu
    have : ‖u‖ ^ 2 ≤ M := by simpa using hu
    exact (le_abs_self _).trans ((Real.abs_le_sqrt this))
  set S : ℝ := ∑' r, m r with hS
  have hcoef : ∀ u : Lp ℂ 2 (volume : Measure (AddCircle L)), ‖u‖ ≤ ρ →
      ∀ r, ‖transferSymbolCoefficient L ζ r u‖ ≤ m r := fun u hu r => by
    simpa only [norm_iteratedFDeriv_zero] using
      norm_iteratedFDeriv_transferSymbolCoefficient_le L 0 r ζ (u := u) hρ0 le_rfl hu
  have hpart : ∀ u : Lp ℂ 2 (volume : Measure (AddCircle L)), ‖u‖ ≤ ρ → ∀ R : ℕ,
      ‖ClassicalTrunc L ζ R u‖ ≤ S := fun u hu R => by
    unfold ClassicalTrunc
    calc ‖∑ r ∈ Finset.range (R + 1), transferSymbolCoefficient L ζ r u‖
        ≤ ∑ r ∈ Finset.range (R + 1), ‖transferSymbolCoefficient L ζ r u‖ := norm_sum_le _ _
      _ ≤ ∑ r ∈ Finset.range (R + 1), m r := Finset.sum_le_sum fun r _ => hcoef u hu r
      _ ≤ S := hms.sum_le_tsum _ fun r _ => hm0 r
  refine tendsto_integral_of_dominated_convergence (fun _ => (S + ‖c‖) ^ 2) ?_ (integrable_const _) ?_ ?_
  · intro R
    exact ((continuous_classicalTrunc L ζ R).sub continuous_const).norm.pow 2 |>.aestronglyMeasurable
  · intro R
    filter_upwards [hball] with u hu
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : ‖ClassicalTrunc L ζ R u - c‖ ≤ S + ‖c‖ :=
      (norm_sub_le _ _).trans (add_le_add (hpart u hu R) le_rfl)
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  · refine Eventually.of_forall fun u => ?_
    have hsum : Summable fun r => transferSymbolCoefficient L ζ r u := summable_transferSymbolCoefficient L ζ u
    have h1 := hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    exact ((h1.sub_const c).norm).pow 2

end LiebLiniger.FixedPeriod.Quantum.LLFPQ3003
