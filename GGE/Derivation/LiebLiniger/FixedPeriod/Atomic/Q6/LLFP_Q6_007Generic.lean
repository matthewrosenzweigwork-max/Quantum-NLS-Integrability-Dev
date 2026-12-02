import LiebLiniger.FixedPeriod.Quantum.Q2003PositiveNuclearTracePair
import LiebLiniger.FixedPeriod.Atomic.Q6.LLFP_Q6_012Trace

/-! LLFP-Q6-007, generic Hilbert-space step. For a square-summable column
family `w` the positive nuclear synthesis `ρ = ∑ |w_i><w_i|` (constructed in
the Q2-003 same-state partial-trace route) is positive trace class and obeys the
bounded-observable duality `Tr(Aρ) = ∑ <w_i, A w_i>` on EVERY Hilbert basis.
The diagonal sums are proved to be genuinely summable before they are
identified; no finite-rank approximation or basis-specific premise occurs. -/
set_option autoImplicit false
noncomputable section
open Filter
open scoped BigOperators InnerProductSpace Topology ENNReal ComplexOrder
namespace LiebLiniger.FixedPeriod.Q6007
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.TraceCompression

set_option linter.unusedSectionVars false

variable {H I κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Parseval for the squared basis coefficients, as a convergent real series. -/
theorem hilbertBasis_norm_sq_hasSum (b : HilbertBasis κ ℂ H) (y : H) :
    HasSum (fun a => ‖inner ℂ (b a) y‖ ^ 2) (‖y‖ ^ 2) := by
  have h := b.hasSum_inner_mul_inner y y
  have hc : HasSum (fun a => ((‖inner ℂ (b a) y‖ ^ 2 : ℝ) : ℂ)) ((‖y‖ ^ 2 : ℝ) : ℂ) := by
    convert h using 1
    · funext a
      rw [← inner_conj_symm (𝕜 := ℂ) y (b a), mul_comm, Complex.mul_conj']
      simp [Complex.ofReal_pow]
    · rw [inner_self_eq_norm_sq_to_K]
      simp [Complex.ofReal_pow]
  exact Complex.hasSum_ofReal.mp hc

/-- Absolute convergence of the double series that exchanges the basis sum with
the nuclear column sum. -/
theorem nuclear_pair_summable (b : HilbertBasis κ ℂ H) (w : I → H)
    (hw : Summable fun i => ‖w i‖ ^ 2) (A : H →L[ℂ] H) :
    Summable (fun p : I × κ =>
      ‖inner ℂ (w p.1) (b p.2) * inner ℂ (b p.2) (A (w p.1))‖) := by
  have hpt : ∀ i a, ‖inner ℂ (w i) (b a) * inner ℂ (b a) (A (w i))‖ ≤
      (‖inner ℂ (b a) (w i)‖ ^ 2 + ‖inner ℂ (b a) (A (w i))‖ ^ 2) / 2 := by
    intro i a
    rw [norm_mul, norm_inner_symm (w i) (b a)]
    nlinarith [sq_nonneg (‖inner ℂ (b a) (w i)‖ - ‖inner ℂ (b a) (A (w i))‖),
      norm_nonneg (inner ℂ (b a) (w i)), norm_nonneg (inner ℂ (b a) (A (w i)))]
  have hfib : ∀ i, HasSum (fun a => (‖inner ℂ (b a) (w i)‖ ^ 2 +
      ‖inner ℂ (b a) (A (w i))‖ ^ 2) / 2) ((‖w i‖ ^ 2 + ‖A (w i)‖ ^ 2) / 2) := fun i =>
    ((hilbertBasis_norm_sq_hasSum b (w i)).add
      (hilbertBasis_norm_sq_hasSum b (A (w i)))).div_const 2
  rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
  refine ⟨fun i => Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun a => hpt i a) (hfib i).summable, ?_⟩
  refine Summable.of_nonneg_of_le
    (fun i => tsum_nonneg fun _ => norm_nonneg _) (fun i => ?_)
    (hw.mul_left ((1 + ‖A‖ ^ 2) / 2))
  refine (Summable.tsum_le_tsum (fun a => hpt i a)
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun a => hpt i a) (hfib i).summable) (hfib i).summable).trans ?_
  rw [(hfib i).tsum_eq]
  have hA : ‖A (w i)‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖w i‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm _) 2
  nlinarith [sq_nonneg ‖w i‖]

/-- Bounded-observable trace duality for the nuclear synthesis on every
Hilbert basis: the basis sum of `<b_a, A ρ b_a>` converges to the column sum. -/
theorem nuclearSynthesis_tracePair_hasSum (b : HilbertBasis κ ℂ H) (w : I → H)
    (hw : Summable fun i => ‖w i‖ ^ 2) (A : H →L[ℂ] H) :
    HasSum (fun a => inner ℂ (b a) (A (positiveNuclearSynthesis w (b a))))
      (∑' i, inner ℂ (w i) (A (w i))) := by
  set f : I × κ → ℂ := fun p => inner ℂ (w p.1) (b p.2) * inner ℂ (b p.2) (A (w p.1))
    with hf
  have hsum : Summable f := (nuclear_pair_summable b w hw A).of_norm
  have hfa : ∀ a, HasSum (fun i => f (i, a))
      (inner ℂ (b a) (A (positiveNuclearSynthesis w (b a)))) := by
    intro a
    have h := ((positiveNuclearSynthesis_hasSum w hw).mapL
      (ContinuousLinearMap.apply ℂ H (b a))).mapL ((innerSL ℂ (b a)).comp A)
    convert h using 1
    · funext i
      simp only [hf, ContinuousLinearMap.apply_apply, ContinuousLinearMap.comp_apply,
        innerSL_apply_apply, InnerProductSpace.rankOne_apply, map_smul, smul_eq_mul]
    · simp only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.comp_apply,
        innerSL_apply_apply]
  have hfi : ∀ i, HasSum (fun a => f (i, a)) (inner ℂ (w i) (A (w i))) := fun i =>
    b.hasSum_inner_mul_inner (w i) (A (w i))
  have h1 : HasSum (fun a => inner ℂ (b a) (A (positiveNuclearSynthesis w (b a))))
      (∑' p, f p) := by
    have hs : HasSum (fun p : κ × I => f p.swap) (∑' p, f p) :=
      (Equiv.prodComm κ I).hasSum_iff.mpr hsum.hasSum
    exact hs.prod_fiberwise hfa
  have h2 : (∑' i, inner ℂ (w i) (A (w i))) = ∑' p, f p :=
    (hsum.hasSum.prod_fiberwise hfi).tsum_eq
  rw [h2]
  exact h1

/-- A positive operator with convergent diagonal is trace class. -/
theorem isTraceClass_of_positive_diagonal (b : HilbertBasis κ ℂ H) (T : H →L[ℂ] H)
    (hT : T.IsPositive) (s : ℝ)
    (hs : HasSum (fun a => (inner ℂ (b a) (T (b a))).re) s) :
    IsTraceClass b T := by
  unfold IsTraceClass traceNormENN
  rw [CFC.abs_of_nonneg T (ContinuousLinearMap.nonneg_iff_isPositive.mpr hT)]
  have h0 : ∀ a, 0 ≤ (inner ℂ (b a) (T (b a))).re := fun a => hT.re_inner_nonneg_right (b a)
  rw [← ENNReal.ofReal_tsum_of_nonneg h0 hs.summable]
  exact ENNReal.ofReal_ne_top

end LiebLiniger.FixedPeriod.Q6007

end
