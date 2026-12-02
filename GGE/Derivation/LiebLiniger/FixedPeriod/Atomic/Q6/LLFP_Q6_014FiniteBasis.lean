import LiebLiniger.FixedPeriod.Atomic.Q6.LLFP_Q6_014Tail

/-!
Actual Fourier/Hilbert-basis finite projections used in the source Q6-014
trace-norm limit. All operators remain on the original ambient Hilbert space.
-/
set_option autoImplicit false
noncomputable section
open Filter
open scoped BigOperators InnerProductSpace Topology ENNReal Classical
namespace LiebLiniger.FixedPeriod.TraceCompression

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem finiteBasisProjection_isStarProjection
    (b : HilbertBasis ι ℂ H) (s : Finset ι) :
    IsStarProjection (Quantum.hilbertBasisFiniteProjection b s) := by
  classical
  let K : Submodule ℂ H := Submodule.span ℂ (↑(s.image b) : Set H)
  have hP : K.starProjection = Quantum.hilbertBasisFiniteProjection b s := by
    have hp := (OrthonormalBasis.span b.orthonormal s).starProjection_eq_sum_rankOne
    simp only [OrthonormalBasis.span_apply] at hp
    have hsum : (∑ i : s, InnerProductSpace.rankOne ℂ (b i.1) (b i.1)) =
        ∑ i ∈ s, InnerProductSpace.rankOne ℂ (b i) (b i) :=
      Finset.sum_coe_sort s (fun i => InnerProductSpace.rankOne ℂ (b i) (b i))
    exact (by simpa only [K, Quantum.hilbertBasisFiniteProjection] using hp.trans hsum)
  rw [← hP]
  exact isStarProjection_starProjection

theorem finiteBasisProjection_apply_basis (b : HilbertBasis ι ℂ H)
    (s : Finset ι) (i : ι) :
    Quantum.hilbertBasisFiniteProjection b s (b i) =
      if i ∈ s then b i else 0 := by
  classical
  rw [Quantum.hilbertBasisFiniteProjection_apply]
  simp [orthonormal_iff_ite.mp b.orthonormal]

/-- A finite compression tested against any contraction has a uniform
bound involving only finitely many original matrix coefficients. -/
theorem finiteBasis_compression_test_bound
    (b : HilbertBasis ι ℂ H) (s t : Finset ι)
    (D U : H →L[ℂ] H) (hU : ∀ x, ‖U x‖ ≤ ‖x‖) :
    let P := Quantum.hilbertBasisFiniteProjection b s
    (∑ i ∈ t, (inner ℂ (b i) (U ((P ∘L D ∘L P) (b i)))).re) ≤
      ∑ i ∈ s, ∑ j ∈ s, ‖inner ℂ (b j) (D (b i))‖ := by
  classical
  let P : H →L[ℂ] H := Quantum.hilbertBasisFiniteProjection b s
  let f : ι → ℝ := fun i => ∑ j ∈ s, ‖inner ℂ (b j) (D (b i))‖
  have hfn (i : ι) : 0 ≤ f i := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hPnorm (i : ι) : ‖P (D (b i))‖ ≤ f i := by
    dsimp only [P, f]
    rw [Quantum.hilbertBasisFiniteProjection_apply]
    calc
      _ ≤ ∑ j ∈ s, ‖(inner ℂ (b j) (D (b i))) • b j‖ :=
        norm_sum_le s _
      _ = ∑ j ∈ s, ‖inner ℂ (b j) (D (b i))‖ := by
        apply Finset.sum_congr rfl
        intro j _
        rw [norm_smul, b.orthonormal.norm_eq_one j, mul_one]
  have hbound (i : ι) :
      (inner ℂ (b i) (U ((P ∘L D ∘L P) (b i)))).re ≤
        if i ∈ s then f i else 0 := by
    by_cases hi : i ∈ s
    · simp only [hi, ↓reduceIte]
      have hiP : P (b i) = b i := by
        simpa [P, hi] using finiteBasisProjection_apply_basis b s i
      calc
        _ ≤ ‖inner ℂ (b i) (U ((P ∘L D ∘L P) (b i)))‖ :=
          Complex.re_le_norm _
        _ ≤ ‖b i‖ * ‖U ((P ∘L D ∘L P) (b i))‖ := norm_inner_le_norm _ _
        _ = ‖U (P (D (b i)))‖ := by
          rw [b.orthonormal.norm_eq_one i, one_mul]
          simp only [ContinuousLinearMap.comp_apply, hiP]
        _ ≤ ‖P (D (b i))‖ := hU _
        _ ≤ f i := hPnorm i
    · simp only [hi, ↓reduceIte]
      have hiP : P (b i) = 0 := by
        simpa [P, hi] using finiteBasisProjection_apply_basis b s i
      simp [ContinuousLinearMap.comp_apply, hiP]
  calc
    _ ≤ ∑ i ∈ t, if i ∈ s then f i else 0 := Finset.sum_le_sum fun i _ => hbound i
    _ = ∑ i ∈ t.filter (fun i => i ∈ s), f i := by
      rw [Finset.sum_ite]
      simp
    _ ≤ ∑ i ∈ s, f i :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (by intro i hi; exact (Finset.mem_filter.mp hi).2)
        (by intro i hi _; exact hfn i)

end LiebLiniger.FixedPeriod.TraceCompression
end
