import LiebLiniger.FixedPeriod.Quantum.Q2003PositiveTraceBasisCompression

/-! Genuine basis independence of the positive nuclear trace pairing, for
EVERY bounded observable. Finite-rank matrix identities are extended by
uniformly bounded STRONG finite-basis compressions and actual nuclear-column
Tannery, never by a false operator-norm density assertion. SOURCE ONLY. -/
set_option autoImplicit false
noncomputable section
open Filter
open scoped BigOperators InnerProductSpace Topology
namespace LiebLiniger.FixedPeriod.Quantum
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem positiveOperatorTracePair_add (b : HilbertBasis ι ℂ H)
    (rho A B : H →L[ℂ] H)
    (hfinite : NlsGge.Pilot.IsComplexHilbertSchmidt (CFC.sqrt rho)) :
    positiveOperatorTracePair b rho (A+B) =
      positiveOperatorTracePair b rho A + positiveOperatorTracePair b rho B := by
  unfold positiveOperatorTracePair
  simp only [ContinuousLinearMap.add_apply, inner_add_right]
  exact (positiveOperatorTracePair_summable_norm b rho A hfinite).of_norm.tsum_add
    (positiveOperatorTracePair_summable_norm b rho B hfinite).of_norm

theorem positiveOperatorTracePair_smul (b : HilbertBasis ι ℂ H)
    (rho A : H →L[ℂ] H) (z : ℂ)
    (hfinite : NlsGge.Pilot.IsComplexHilbertSchmidt (CFC.sqrt rho)) :
    positiveOperatorTracePair b rho (z • A) = z * positiveOperatorTracePair b rho A := by
  unfold positiveOperatorTracePair
  simp only [ContinuousLinearMap.smul_apply, inner_smul_right]
  exact tsum_mul_left

theorem positiveOperatorTracePair_finset_sum {κ : Type*}
    (b : HilbertBasis ι ℂ H) (rho : H →L[ℂ] H)
    (hfinite : NlsGge.Pilot.IsComplexHilbertSchmidt (CFC.sqrt rho))
    (s : Finset κ) (A : κ → H →L[ℂ] H) :
    positiveOperatorTracePair b rho (∑ i ∈ s, A i) =
      ∑ i ∈ s, positiveOperatorTracePair b rho (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, positiveOperatorTracePair,
      ContinuousLinearMap.zero_apply, inner_zero_right, tsum_zero]
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, positiveOperatorTracePair_add b rho _ _ hfinite,
        ih, Finset.sum_insert hi]

/-- Exact literal rank-one expansion of the actual double compression. -/
theorem hilbertBasisFiniteCompression_eq_sum_rankOne (b : HilbertBasis ι ℂ H)
    (A : H →L[ℂ] H) (s : Finset ι) :
    hilbertBasisFiniteCompression b A s =
      ∑ i ∈ s, ∑ j ∈ s, inner ℂ (b i) (A (b j)) •
        InnerProductSpace.rankOne ℂ (b i) (b j) := by
  ext x
  simp only [hilbertBasisFiniteCompression, ContinuousLinearMap.comp_apply,
    hilbertBasisFiniteProjection_apply, map_sum, map_smul, inner_sum,
    inner_smul_right, Finset.sum_smul, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, InnerProductSpace.rankOne_apply, smul_smul]
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [mul_comm]

/-- Every finite compression trace has the same finite actual rho matrix
formula, regardless of the Hilbert basis used for nuclear column synthesis. -/
theorem positiveOperatorTracePair_compression_eq_matrix {κ : Type*}
    (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ H)
    (rho A : H →L[ℂ] H) (hrho : rho.IsPositive)
    (hfinite : NlsGge.Pilot.IsComplexHilbertSchmidt (CFC.sqrt rho)) (s : Finset κ) :
    positiveOperatorTracePair b rho (hilbertBasisFiniteCompression c A s) =
      ∑ i ∈ s, ∑ j ∈ s, inner ℂ (c i) (A (c j)) * inner ℂ (c j) (rho (c i)) := by
  rw [hilbertBasisFiniteCompression_eq_sum_rankOne,
    positiveOperatorTracePair_finset_sum b rho hfinite]
  apply Finset.sum_congr rfl
  intro i hi
  rw [positiveOperatorTracePair_finset_sum b rho hfinite]
  apply Finset.sum_congr rfl
  intro j hj
  rw [positiveOperatorTracePair_smul b rho _ _ hfinite,
    positiveOperatorTracePair_rankOne b rho hrho hfinite]

/-- Genuine arbitrary-observable trace basis independence. This is a proof,
not a basis-independence premise or a relabeling of a state expectation. -/
theorem positiveOperatorTracePair_basis_independent {κ : Type*}
    (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ H)
    (rho A : H →L[ℂ] H) (hrho : rho.IsPositive)
    (hfinite : NlsGge.Pilot.IsComplexHilbertSchmidt (CFC.sqrt rho)) :
    positiveOperatorTracePair b rho A = positiveOperatorTracePair c rho A := by
  have hb := positiveOperatorTracePair_finiteCompression_tendsto b c rho A hfinite
  have hc := positiveOperatorTracePair_finiteCompression_tendsto c c rho A hfinite
  have heq : (fun s : Finset κ => positiveOperatorTracePair b rho
      (hilbertBasisFiniteCompression c A s)) =
      (fun s : Finset κ => positiveOperatorTracePair c rho
        (hilbertBasisFiniteCompression c A s)) := by
    funext s
    rw [positiveOperatorTracePair_compression_eq_matrix b c rho A hrho hfinite,
      positiveOperatorTracePair_compression_eq_matrix c c rho A hrho hfinite]
  rw [heq] at hb
  exact tendsto_nhds_unique hb hc

end LiebLiniger.FixedPeriod.Quantum

end
