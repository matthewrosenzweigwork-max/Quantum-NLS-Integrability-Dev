import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-! LLFP-Q2-004, step 7a: cyclicity of the basis trace for Hilbert-Schmidt factors.

For a Hilbert basis `b` and bounded `P Q` with square-summable columns, the families
`⟪b a, P Q b a⟫` and `⟪b c, Q P b c⟫` are summable with the same sum. -/
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace ComplexConjugate BigOperators ENNReal
namespace LiebLiniger.FixedPeriod.Quantum

section
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (b : HilbertBasis ι ℂ H)

/-- Parseval with real squares, for the column of an operator. -/
theorem q2004_hasSum_column (T : H →L[ℂ] H) (c : ι) :
    HasSum (fun a : ι => ‖⟪b a, T (b c)⟫_ℂ‖ ^ 2) (‖T (b c)‖ ^ 2) := by
  have h := lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) (b.repr (T (b c)))
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, HilbertBasis.repr_apply_apply,
    LinearIsometryEquiv.norm_map] using h

/-- Expansion of `⟪b a, S T b a⟫` through the matrix elements of `S` and `T`. -/
theorem q2004_expand_product (S T : H →L[ℂ] H) (a : ι) :
    HasSum (fun c : ι => ⟪b a, S (b c)⟫_ℂ * ⟪b c, T (b a)⟫_ℂ) ⟪b a, S (T (b a))⟫_ℂ := by
  have h := b.hasSum_repr (T (b a))
  have h2 := ((innerSL ℂ (b a)).comp S).hasSum h
  have h3 : (fun c : ι => ((innerSL ℂ (b a)).comp S) (b.repr (T (b a)) c • b c)) =
      fun c : ι => ⟪b a, S (b c)⟫_ℂ * ⟪b c, T (b a)⟫_ℂ := by
    funext c
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, map_smul, inner_smul_right,
      HilbertBasis.repr_apply_apply]
    ring
  rw [h3] at h2
  exact h2

theorem q2004_summable_of_energy_ne_top (T : H →L[ℂ] H)
    (hT : (∑' i : ι, ENNReal.ofReal (‖T (b i)‖ ^ 2)) ≠ ⊤) :
    Summable (fun i : ι => ‖T (b i)‖ ^ 2) := by
  have h := ENNReal.summable_toReal hT
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using h

theorem q2004_summable_entries (P : H →L[ℂ] H) (hP : Summable (fun i : ι => ‖P (b i)‖ ^ 2)) :
    Summable (fun p : ι × ι => ‖⟪b p.1, P (b p.2)⟫_ℂ‖ ^ 2) := by
  have hsw : Summable (fun p : ι × ι => ‖⟪b p.2, P (b p.1)⟫_ℂ‖ ^ 2) := by
    rw [summable_prod_of_nonneg (fun _ => sq_nonneg _)]
    refine ⟨fun c => (q2004_hasSum_column b P c).summable, ?_⟩
    simpa only [(q2004_hasSum_column b P _).tsum_eq] using hP
  exact (Equiv.summable_iff (Equiv.prodComm ι ι)).mpr hsw

theorem q2004_trace_comm (P Q : H →L[ℂ] H)
    (hP : Summable (fun i : ι => ‖P (b i)‖ ^ 2)) (hQ : Summable (fun i : ι => ‖Q (b i)‖ ^ 2)) :
    Summable (fun a : ι => ⟪b a, P (Q (b a))⟫_ℂ) ∧
    Summable (fun c : ι => ⟪b c, Q (P (b c))⟫_ℂ) ∧
    ∑' a : ι, ⟪b a, P (Q (b a))⟫_ℂ = ∑' c : ι, ⟪b c, Q (P (b c))⟫_ℂ := by
  let t : ι × ι → ℂ := fun p => ⟪b p.1, P (b p.2)⟫_ℂ * ⟪b p.2, Q (b p.1)⟫_ℂ
  have h1 := q2004_summable_entries b P hP
  have h2 : Summable (fun p : ι × ι => ‖⟪b p.2, Q (b p.1)⟫_ℂ‖ ^ 2) := by
    rw [summable_prod_of_nonneg (fun _ => sq_nonneg _)]
    refine ⟨fun a => (q2004_hasSum_column b Q a).summable, ?_⟩
    simpa only [(q2004_hasSum_column b Q _).tsum_eq] using hQ
  have ht : Summable t := by
    refine Summable.of_norm_bounded ((h1.add h2).div_const 2) ?_
    intro p
    simp only [t, norm_mul]
    nlinarith [sq_nonneg (‖⟪b p.1, P (b p.2)⟫_ℂ‖ - ‖⟪b p.2, Q (b p.1)⟫_ℂ‖)]
  have hrow : ∀ a : ι, ∑' c : ι, t (a, c) = ⟪b a, P (Q (b a))⟫_ℂ :=
    fun a => (q2004_expand_product b P Q a).tsum_eq
  have hcol : ∀ c : ι, ∑' a : ι, t (a, c) = ⟪b c, Q (P (b c))⟫_ℂ := by
    intro c
    have := (q2004_expand_product b Q P c).tsum_eq
    rw [← this]
    apply tsum_congr
    intro a
    simp only [t]
    ring
  have hts : Summable (t ∘ Prod.swap) := (Equiv.summable_iff (Equiv.prodComm ι ι)).mpr ht
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hrow] using ht.prod
  · simpa only [Function.comp_apply, Prod.swap, hcol] using hts.prod
  · calc ∑' a : ι, ⟪b a, P (Q (b a))⟫_ℂ = ∑' a : ι, ∑' c : ι, t (a, c) := by
          simp only [hrow]
      _ = ∑' c : ι, ∑' a : ι, t (a, c) := (Summable.tsum_comm (f := fun a c => t (a, c)) ht).symm
      _ = ∑' c : ι, ⟪b c, Q (P (b c))⟫_ℂ := by simp only [hcol]

end

end LiebLiniger.FixedPeriod.Quantum
end
