import LiebLiniger.FixedPeriod.Quantum.Q2003PositiveTraceBasisIndependence
import LiebLiniger.FixedPeriod.Quantum.Q2003PositiveNuclearColumnBound
import LiebLiniger.FixedPeriod.Quantum.Q2003PositiveNuclearSynthesis

/-! The genuine basis-independent positive trace pair equals the column
pairing for ANY actual positive nuclear decomposition. The proof uses exact
finite matrix identities followed by uniformly bounded STRONG compressions
and absolute nuclear Tannery. No assumed trace-duality identity. SOURCE ONLY. -/
set_option autoImplicit false
noncomputable section
open Filter
open scoped BigOperators InnerProductSpace Topology
namespace LiebLiniger.FixedPeriod.Quantum
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Nuclear synthesis earns offdiagonal rank-one trace tests as actual
convergent series; every x,y and conjugate-first orientation are retained. -/
theorem positiveNuclearSynthesis_rankOne_pair_hasSum (v : I → H)
    (hv : Summable (fun i => ‖v i‖ ^ 2)) (x y : H) :
    HasSum (fun i => inner ℂ (v i) (InnerProductSpace.rankOne ℂ x y (v i)))
      (inner ℂ y (positiveNuclearSynthesis v x)) := by
  have hs := ((positiveNuclearSynthesis_hasSum v hv).mapL
    (ContinuousLinearMap.apply ℂ H x)).mapL (innerSL ℂ y)
  convert hs using 1
  funext i
  simp only [ContinuousLinearMap.apply_apply, innerSL_apply_apply,
    InnerProductSpace.inner_right_rankOne_apply]
  exact mul_comm _ _
  all_goals simp only [ContinuousLinearMap.apply_apply, innerSL_apply_apply]

/-- Every finite compression has the same true trace, computed using actual
arbitrary nuclear columns or using the actual positive square-root columns. -/
theorem positiveNuclearSynthesis_compression_pair_hasSum {κ : Type*}
    (b : HilbertBasis κ ℂ H) (v : I → H)
    (hv : Summable (fun i => ‖v i‖ ^ 2)) (A : H →L[ℂ] H) (s : Finset κ) :
    HasSum (fun i => inner ℂ (v i) (hilbertBasisFiniteCompression b A s (v i)))
      (positiveOperatorTracePair b (positiveNuclearSynthesis v)
        (hilbertBasisFiniteCompression b A s)) := by
  have h := hasSum_sum (fun a (ha : a ∈ s) => hasSum_sum (fun c (hc : c ∈ s) =>
    (positiveNuclearSynthesis_rankOne_pair_hasSum v hv (b a) (b c)).mul_left
      (inner ℂ (b a) (A (b c)))))
  convert h using 1
  · funext i
    rw [hilbertBasisFiniteCompression_eq_sum_rankOne]
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
      inner_sum, inner_smul_right]
  · exact positiveOperatorTracePair_compression_eq_matrix b b (positiveNuclearSynthesis v)
      A (positiveNuclearSynthesis_isPositive v hv) (positiveNuclearSynthesis_sqrt_HS b v hv) s

/-- Genuine positive nuclear trace pairing for an arbitrary decomposition.
This is the all-bounded identity needed by the actual reduced-state columns;
no operatornorm-density or finite-rank restriction appears. -/
theorem positiveNuclearSynthesis_tracePair_eq_columns {κ : Type*}
    (b : HilbertBasis κ ℂ H) (v : I → H)
    (hv : Summable (fun i => ‖v i‖ ^ 2)) (A : H →L[ℂ] H) :
    positiveOperatorTracePair b (positiveNuclearSynthesis v) A =
      ∑' i : I, inner ℂ (v i) (A (v i)) := by
  have habs := positiveNuclearSynthesis_columnPair_summable_norm v hv A
  have hcol : Tendsto
      (fun s : Finset κ => ∑' i : I, inner ℂ (v i) (hilbertBasisFiniteCompression b A s (v i)))
      atTop (𝓝 (∑' i : I, inner ℂ (v i) (A (v i)))) := by
    apply tendsto_tsum_of_dominated_convergence (hv.mul_left ‖A‖)
    · intro i
      exact (continuous_const.inner continuous_id).continuousAt.tendsto.comp
        (hilbertBasisFiniteCompression_tendsto b A (v i))
    · exact Eventually.of_forall fun s i =>
        (positiveNuclearColumn_bound (v i) (hilbertBasisFiniteCompression b A s)).trans
          (mul_le_mul_of_nonneg_right (hilbertBasisFiniteCompression_norm_le b A s)
            (sq_nonneg _))
  have htrace := positiveOperatorTracePair_finiteCompression_tendsto b b
    (positiveNuclearSynthesis v) A (positiveNuclearSynthesis_sqrt_HS b v hv)
  have heq : (fun s : Finset κ => positiveOperatorTracePair b (positiveNuclearSynthesis v)
      (hilbertBasisFiniteCompression b A s)) =
      (fun s : Finset κ => ∑' i : I, inner ℂ (v i) (hilbertBasisFiniteCompression b A s (v i))) := by
    funext s
    exact (positiveNuclearSynthesis_compression_pair_hasSum b v hv A s).tsum_eq.symm
  rw [heq] at htrace
  exact tendsto_nhds_unique htrace hcol

end LiebLiniger.FixedPeriod.Quantum

end
