/-
Batch005 E5 (completeness) statement skeleton, Part 6 of 16 (support-only, not rooted, no node credit).
Pieces: 0013-314, 0013-316, 0013-317, 0013-318.
`E5Statements.lean` (monolithic reference) is NOT imported: it declares the same `LLFPB4_B5_*` names as the parts.
Auxiliary lemmas must be named `LLFPB5_aux_E5P6_*` and wrapped in `-- AUX-BEGIN <name>` / `-- AUX-END` markers.
-/
import Mathlib
import LiebLiniger.FixedPeriod.Quantum.BetheOccupationLabels
import LiebLiniger.FixedPeriod.Quantum.BetheOccupationConfigurations
import LiebLiniger.FixedPeriod.Quantum.FockSpace
import LiebLiniger.FixedPeriod.Spectral.LocalizationTheorem
import LiebLiniger.FixedPeriod.Consultations.Batch004b.P1Part09
import LiebLiniger.FixedPeriod.Atomic.EXT.LLFP_EXT_BetheHamN
import LiebLiniger.FixedPeriod.Consultations.Batch005.E5Part1
import LiebLiniger.FixedPeriod.Consultations.Batch005.E5Part4
import LiebLiniger.FixedPeriod.Consultations.Batch005.E5Part5

noncomputable section
open scoped BigOperators ComplexConjugate InnerProductSpace Topology NNReal
open MeasureTheory Filter
open LiebLiniger.FixedPeriod.EXT.HamN
universe u
namespace LiebLiniger.FixedPeriod.Quantum

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

-- B4-0013-314
-- AUX-BEGIN LLFPB4_B5_ordered_compact_eigenbasis
theorem LLFPB5_aux_E5P6_norm_sq_hasSum {ι : Type*} (b : HilbertBasis ι ℂ H) (x : H) :
    HasSum (fun i => ‖b.repr x i‖ ^ 2) (‖x‖ ^ 2) := by
  have h := b.hasSum_inner_mul_inner x x
  have hre := Complex.hasSum_re h
  convert hre using 1
  · funext i
    rw [HilbertBasis.repr_apply_apply]
    have : inner ℂ x (b i) = (starRingEnd ℂ) (inner ℂ (b i) x) := (inner_conj_symm _ _).symm
    rw [this, Complex.conj_mul']
    simp [← Complex.ofReal_pow]
  · rw [inner_self_eq_norm_sq_to_K]
    simp [sq, Complex.mul_re]
-- AUX-END
theorem LLFPB4_B5_ordered_compact_eigenbasis
    (R : H →L[ℂ] H) (hc : IsCompactOperator R)
    (hs : R.IsSymmetric)
    (hp : ∀ x : H, 0 ≤ (inner ℂ x (R x)).re)
    (hi : Function.Injective R) (hinf : ¬ FiniteDimensional ℂ H) :
    ∃ (b : HilbertBasis ℕ ℂ H) (μ : ℕ → ℝ),
      (∀ n, 0 < μ n) ∧ Antitone μ ∧
      Filter.Tendsto μ Filter.atTop (nhds 0) ∧
      (∀ n, R (b n) = (μ n : ℂ) • b n) := by
  classical
  obtain ⟨ι, b0, μ0, hμ0, he0⟩ := LLFPB4_B5_positive_compact_eigenbasis R hc hs hp hi
  have hfin0 : ∀ δ : ℝ, 0 < δ → Set.Finite {i : ι | δ ≤ μ0 i} :=
    fun δ hδ => LLFPB4_B5_finite_above_positive_threshold R hc (fun i => b0 i) b0.orthonormal
      μ0 he0 δ hδ
  have hcount : Countable ι := LLFPB4_B5_countable_positive_weights μ0 hμ0 hfin0
  have hinfι : Infinite ι := by
    by_contra hfinι
    rw [not_infinite_iff_finite] at hfinι
    apply hinf
    have h1 : FiniteDimensional ℂ (Submodule.span ℂ (Set.range b0)) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
    have h2 : Submodule.span ℂ (Set.range b0) = ⊤ := by
      have hcl : IsClosed (Submodule.span ℂ (Set.range b0) : Set H) :=
        Submodule.closed_of_finiteDimensional _
      have := b0.dense_span
      rwa [hcl.submodule_topologicalClosure_eq] at this
    rw [h2] at h1
    exact Module.Finite.of_surjective (Submodule.topEquiv (R := ℂ) (M := H)).toLinearMap
      (Submodule.topEquiv (R := ℂ) (M := H)).surjective
  have : Encodable ι := Encodable.ofCountable ι
  have : Denumerable ι := Denumerable.ofEncodableOfInfinite ι
  let e : ℕ ≃ ι := (Denumerable.eqv ι).symm
  have hw : ∀ n, 0 < μ0 (e n) := fun n => hμ0 _
  have hwf : ∀ δ : ℝ, 0 < δ → Set.Finite {n : ℕ | δ ≤ μ0 (e n)} :=
    fun δ hδ => Set.Finite.preimage (f := e) e.injective.injOn (hfin0 δ hδ)
  let π := LLFPB4_B5_rankPermutation (fun n => μ0 (e n)) hw hwf
  let eq2 : ℕ ≃ ι := π.trans e
  refine ⟨LLFPB4_B5_reindexBasis b0 eq2, fun n => μ0 (eq2 n), fun n => hμ0 _, ?_, ?_, ?_⟩
  · exact LLFPB4_B5_rankPermutation_antitone (fun n => μ0 (e n)) hw hwf
  · exact LLFPB4_B5_rankPermutation_tendsto_zero (fun n => μ0 (e n)) hw hwf
  · intro n
    rw [LLFPB4_B5_reindexBasis_apply]
    exact he0 _

-- B4-0013-316
theorem LLFPB4_B5_rayleigh_tail_bound
    (R : H →L[ℂ] H) (b : HilbertBasis ℕ ℂ H) (μ : ℕ → ℝ)
    (he : ∀ i, R (b i) = (μ i : ℂ) • b i) (hm : Antitone μ)
    (j : ℕ) (x : H) (hx : ∀ i, i < j → b.repr x i = 0) :
    (inner ℂ x (R x)).re ≤ μ j * ‖x‖ ^ 2 := by
  obtain ⟨hsum, hform⟩ := LLFPB4_B5_diagonal_quadratic_expansion R b μ he x
  have hx2 := LLFPB5_aux_E5P6_norm_sq_hasSum b x
  rw [hform]
  have hle : ∀ i, μ i * ‖b.repr x i‖ ^ 2 ≤ μ j * ‖b.repr x i‖ ^ 2 := by
    intro i
    by_cases hij : i < j
    · rw [hx i hij]; simp
    · exact mul_le_mul_of_nonneg_right (hm (not_lt.1 hij)) (sq_nonneg _)
  have hs1 : Summable (fun i => μ i * ‖b.repr x i‖ ^ 2) := by
    refine Summable.of_norm_bounded hsum fun i => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖b.repr x i‖)]
  calc ∑' i, μ i * ‖b.repr x i‖ ^ 2 ≤ ∑' i, μ j * ‖b.repr x i‖ ^ 2 :=
        hs1.tsum_le_tsum hle (hx2.summable.mul_left (μ j))
    _ = μ j * ‖x‖ ^ 2 := by rw [tsum_mul_left, hx2.tsum_eq]

theorem LLFPB4_B5_rayleigh_head_bound
    (R : H →L[ℂ] H) (b : HilbertBasis ℕ ℂ H) (μ : ℕ → ℝ)
    (he : ∀ i, R (b i) = (μ i : ℂ) • b i) (hm : Antitone μ)
    (j : ℕ) (x : H) (hx : ∀ i, j < i → b.repr x i = 0) :
    μ j * ‖x‖ ^ 2 ≤ (inner ℂ x (R x)).re := by
  obtain ⟨hsum, hform⟩ := LLFPB4_B5_diagonal_quadratic_expansion R b μ he x
  have hx2 := LLFPB5_aux_E5P6_norm_sq_hasSum b x
  rw [hform]
  have hle : ∀ i, μ j * ‖b.repr x i‖ ^ 2 ≤ μ i * ‖b.repr x i‖ ^ 2 := by
    intro i
    by_cases hij : j < i
    · rw [hx i hij]; simp
    · exact mul_le_mul_of_nonneg_right (hm (not_lt.1 hij)) (sq_nonneg _)
  have hs1 : Summable (fun i => μ i * ‖b.repr x i‖ ^ 2) := by
    refine Summable.of_norm_bounded hsum fun i => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖b.repr x i‖)]
  calc μ j * ‖x‖ ^ 2 = ∑' i, μ j * ‖b.repr x i‖ ^ 2 := by rw [tsum_mul_left, hx2.tsum_eq]
    _ ≤ ∑' i, μ i * ‖b.repr x i‖ ^ 2 := (hx2.summable.mul_left (μ j)).tsum_le_tsum hle hs1

-- B4-0013-317
theorem LLFPB4_B5_compact_maxmin_witness
    (R : H →L[ℂ] H) (b : HilbertBasis ℕ ℂ H) (μ : ℕ → ℝ)
    (he : ∀ i, R (b i) = (μ i : ℂ) • b i) (hm : Antitone μ)
    (j : ℕ) :
    ∃ V : Submodule ℂ H, FiniteDimensional ℂ V ∧
      Module.finrank ℂ V = j + 1 ∧
      ∀ x : H, x ∈ V → μ j * ‖x‖ ^ 2 ≤ (inner ℂ x (R x)).re := by
  classical
  set f : Fin (j + 1) → H := fun i => b i.val with hf
  refine ⟨Submodule.span ℂ (Set.range f), FiniteDimensional.span_of_finite ℂ (Set.finite_range _), ?_, ?_⟩
  · have hli : LinearIndependent ℂ f := b.orthonormal.linearIndependent.comp _ Fin.val_injective
    simpa using finrank_span_eq_card hli
  · intro x hx
    refine LLFPB4_B5_rayleigh_head_bound R b μ he hm j x fun i hi => ?_
    rw [Submodule.mem_span_range_iff_exists_fun] at hx
    obtain ⟨c, rfl⟩ := hx
    rw [HilbertBasis.repr_apply_apply, inner_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [inner_smul_right, (orthonormal_iff_ite.1 b.orthonormal) i k.val]
    have : i ≠ k.val := by have := k.2; omega
    simp [this]

theorem LLFPB4_B5_compact_maxmin_upper
    (R : H →L[ℂ] H) (b : HilbertBasis ℕ ℂ H) (μ : ℕ → ℝ)
    (he : ∀ i, R (b i) = (μ i : ℂ) • b i) (hm : Antitone μ)
    (j : ℕ) (V : Submodule ℂ H) [FiniteDimensional ℂ V]
    (hd : Module.finrank ℂ V = j + 1) :
    ∃ x : H, x ∈ V ∧ ‖x‖ = 1 ∧ (inner ℂ x (R x)).re ≤ μ j := by
  classical
  have hlt : j < Module.finrank ℂ V := by omega
  obtain ⟨x, hxV, hx0, hxo⟩ := LLFPB4_B5_subspace_meets_finite_orthogonal V j (fun i : Fin j => b i.val) hlt
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx0
  refine ⟨((‖x‖ : ℝ) : ℂ)⁻¹ • x, V.smul_mem _ hxV, ?_, ?_⟩
  · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    exact inv_mul_cancel₀ hn
  · have h1 : ‖((‖x‖ : ℝ) : ℂ)⁻¹ • x‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
      exact inv_mul_cancel₀ hn
    have := LLFPB4_B5_rayleigh_tail_bound R b μ he hm j (((‖x‖ : ℝ) : ℂ)⁻¹ • x) (fun i hi => by
      rw [HilbertBasis.repr_apply_apply, inner_smul_right, hxo ⟨i, hi⟩, mul_zero])
    rwa [h1, one_pow, mul_one] at this

-- B4-0013-318
theorem LLFPB4_B5_ordered_eigenvalue_weyl
    (R S : H →L[ℂ] H)
    (bR bS : HilbertBasis ℕ ℂ H) (μ ν : ℕ → ℝ)
    (hR : ∀ i, R (bR i) = (μ i : ℂ) • bR i)
    (hS : ∀ i, S (bS i) = (ν i : ℂ) • bS i)
    (hm : Antitone μ) (hn : Antitone ν) (j : ℕ) :
    |μ j - ν j| ≤ ‖R - S‖ := by
  have key : ∀ (R S : H →L[ℂ] H) (bR bS : HilbertBasis ℕ ℂ H) (μ ν : ℕ → ℝ)
      (hR : ∀ i, R (bR i) = (μ i : ℂ) • bR i) (hS : ∀ i, S (bS i) = (ν i : ℂ) • bS i)
      (hm : Antitone μ) (hn : Antitone ν), μ j - ν j ≤ ‖R - S‖ := by
    intro R S bR bS μ ν hR hS hm hn
    obtain ⟨V, hVfin, hVd, hVb⟩ := LLFPB4_B5_compact_maxmin_witness R bR μ hR hm j
    obtain ⟨x, hxV, hx1, hxS⟩ := LLFPB4_B5_compact_maxmin_upper S bS ν hS hn j V hVd
    have h1 := hVb x hxV
    rw [hx1, one_pow, mul_one] at h1
    have h2 : (inner ℂ x ((R - S) x)).re ≤ ‖R - S‖ := by
      calc (inner ℂ x ((R - S) x)).re ≤ ‖inner ℂ x ((R - S) x)‖ := Complex.re_le_norm _
        _ ≤ ‖x‖ * ‖(R - S) x‖ := norm_inner_le_norm _ _
        _ ≤ ‖x‖ * (‖R - S‖ * ‖x‖) := mul_le_mul_of_nonneg_left ((R - S).le_opNorm x) (norm_nonneg _)
        _ = ‖R - S‖ := by rw [hx1]; ring
    have h3 : (inner ℂ x (R x)).re = (inner ℂ x (S x)).re + (inner ℂ x ((R - S) x)).re := by
      have : R x = S x + (R - S) x := by simp
      rw [this, inner_add_right, Complex.add_re]
    linarith
  have h1 := key R S bR bS μ ν hR hS hm hn
  have h2 := key S R bS bR ν μ hS hR hn hm
  rw [norm_sub_rev] at h2
  exact abs_le.2 ⟨by linarith, h1⟩

theorem LLFPB4_B5_ordered_eigenvalue_order
    (R S : H →L[ℂ] H)
    (bR bS : HilbertBasis ℕ ℂ H) (μ ν : ℕ → ℝ)
    (hR : ∀ i, R (bR i) = (μ i : ℂ) • bR i)
    (hS : ∀ i, S (bS i) = (ν i : ℂ) • bS i)
    (hm : Antitone μ) (hn : Antitone ν)
    (ho : ∀ x : H, (inner ℂ x (S x)).re ≤ (inner ℂ x (R x)).re)
    (j : ℕ) : ν j ≤ μ j := by
  obtain ⟨V, hVfin, hVd, hVb⟩ := LLFPB4_B5_compact_maxmin_witness S bS ν hS hn j
  obtain ⟨x, hxV, hx1, hxR⟩ := LLFPB4_B5_compact_maxmin_upper R bR μ hR hm j V hVd
  have h1 := hVb x hxV
  rw [hx1, one_pow, mul_one] at h1
  have h2 := ho x
  linarith

end LiebLiniger.FixedPeriod.Quantum
