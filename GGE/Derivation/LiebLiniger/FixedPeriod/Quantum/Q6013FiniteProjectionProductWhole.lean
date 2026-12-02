import LiebLiniger.FixedPeriod.Quantum.Q6013FiniteProjectionProductDiagonal
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Source-facing finite-projection estimate for the actual product diagonal.
The complementary product trace is its absolutely convergent diagonal sum,
proved independent of the Hilbert basis by the direct parent. -/
set_option autoImplicit false
noncomputable section
open Filter
open scoped BigOperators ENNReal InnerProductSpace Topology
universe u
namespace LiebLiniger.FixedPeriod.Quantum

/-- The already established nonnegative positive diagonal is finite exactly
when the actual positive square root is Hilbert--Schmidt. -/
theorem q6013_positive_diagonal_finite_iff_sqrt_hs {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis ι ℂ H) (T : H →L[ℂ] H) (hT : T.IsPositive) :
    (∑' j : ι, ENNReal.ofReal (inner ℂ (b j) (T (b j))).re) ≠ ∞ ↔
      NlsGge.Pilot.IsComplexHilbertSchmidt (CFC.sqrt T) := by
  rw [positiveOperator_diagonal_eq_HS_sqrt b T hT]
  rfl

/-- For every positive operator with a finite nonnegative diagonal trace
and every positive error, there is a finite-dimensional orthogonal projection
whose actual complementary-product diagonal sum is nonnegative and smaller
than the error, in every Hilbert basis. No selected basis is assumed. -/
theorem q6013_positive_product_finiteProjection {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (hT : T.IsPositive)
    (hfinite : (∑' j : NlsGge.Pilot.chosenComplexHilbertBasisIndex (E := H),
      ENNReal.ofReal (inner ℂ (NlsGge.Pilot.chosenComplexHilbertBasis (E := H) j)
        (T (NlsGge.Pilot.chosenComplexHilbertBasis (E := H) j))).re) ≠ ∞)
    (eta : ℝ) (heta : 0 < eta) :
    ∃ (K : Submodule ℂ H) (hK : FiniteDimensional ℂ K)
      (hproj : K.HasOrthogonalProjection),
      letI : K.HasOrthogonalProjection := hproj
      ∃ z : ℂ, z.im = 0 ∧ 0 ≤ z.re ∧ z.re < eta ∧
        (∀ (κ : Type u) (c : HilbertBasis κ ℂ H),
          Summable (fun j : κ => ‖inner ℂ (c j) ((1 - K.starProjection) (T (c j)))‖) ∧
          (∑' j : κ, inner ℂ (c j) ((1 - K.starProjection) (T (c j)))) = z) ∧
        ∀ z' : ℂ, (∀ (κ : Type u) (c : HilbertBasis κ ℂ H),
          Summable (fun j : κ => ‖inner ℂ (c j) ((1 - K.starProjection) (T (c j)))‖) ∧
          (∑' j : κ, inner ℂ (c j) ((1 - K.starProjection) (T (c j)))) = z') → z' = z := by
  classical
  have hhs : NlsGge.Pilot.IsComplexHilbertSchmidt (CFC.sqrt T) :=
    (q6013_positive_diagonal_finite_iff_sqrt_hs
      (NlsGge.Pilot.chosenComplexHilbertBasis (E := H)) T hT).mp hfinite
  obtain ⟨w, b, hb⟩ := exists_hilbertBasis ℂ H
  let Q : Finset w → H →L[ℂ] H := fun s => 1 - hilbertBasisFiniteProjection b s
  have hstrong (x : H) : Tendsto (fun s : Finset w => Q s x) atTop
      (𝓝 ((0 : H →L[ℂ] H) x)) := by
    simpa only [Q, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
      ContinuousLinearMap.zero_apply, sub_self] using
      ((tendsto_const_nhds : Tendsto (fun _ : Finset w => x) atTop (𝓝 x)).sub
        (hilbertBasisFiniteProjection_tendsto b x))
  have hbound (s : Finset w) : ‖Q s‖ ≤ (2 : ℝ) := by
    calc
      _ ≤ ‖(1 : H →L[ℂ] H)‖ + ‖hilbertBasisFiniteProjection b s‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add ContinuousLinearMap.norm_id_le
        (hilbertBasisFiniteProjection_norm_le_one b s)
      _ = 2 := by norm_num
  have hlim := positiveOperatorTracePair_tendsto_of_strong_bounded b T hhs Q
    (0 : H →L[ℂ] H) 2 hstrong (Eventually.of_forall hbound)
  have hzero : positiveOperatorTracePair b T (0 : H →L[ℂ] H) = 0 := by
    simp only [positiveOperatorTracePair, ContinuousLinearMap.zero_apply, inner_zero_right, tsum_zero]
  have hlim' : Tendsto (fun s : Finset w => positiveOperatorTracePair b T (Q s))
      atTop (𝓝 0) := by simpa only [hzero] using hlim
  have hsmall : ∀ᶠ s : Finset w in atTop,
      ‖positiveOperatorTracePair b T (Q s)‖ < eta := by
    have h := (Metric.tendsto_nhds.mp hlim') eta heta
    simpa only [dist_zero_right] using h
  obtain ⟨s, hs⟩ := hsmall.exists
  let K : Submodule ℂ H := Submodule.span ℂ (↑(s.image b) : Set H)
  haveI : FiniteDimensional ℂ K := by
    dsimp only [K]
    infer_instance
  haveI : K.HasOrthogonalProjection := inferInstance
  have hP : K.starProjection = hilbertBasisFiniteProjection b s := by
    have hp := (OrthonormalBasis.span b.orthonormal s).starProjection_eq_sum_rankOne
    simp only [OrthonormalBasis.span_apply] at hp
    have hsum : (∑ i : s, InnerProductSpace.rankOne ℂ (b i.1) (b i.1)) =
        ∑ i ∈ s, InnerProductSpace.rankOne ℂ (b i) (b i) :=
      Finset.sum_coe_sort s (fun i => InnerProductSpace.rankOne ℂ (b i) (b i))
    exact (by simpa only [K, hilbertBasisFiniteProjection] using hp.trans hsum)
  have him : (positiveOperatorTracePair b T (1 - K.starProjection)).im = 0 := by
    have hactual := q6013_finiteProjection_product_diagonal b b T hT hhs s
    rw [hP, ← hactual.2, Complex.im_tsum hactual.1.of_norm]
    have hterm (j : w) :
        (inner ℂ (b j) ((1 - hilbertBasisFiniteProjection b s) (T (b j)))).im = 0 := by
      rw [q6013_finiteProjection_product_diagonal_pointwise]
      split_ifs
      · simp
      · have hreal : (((inner ℂ (b j) (T (b j))).re : ℝ) : ℂ) =
            inner ℂ (b j) (T (b j)) :=
          hT.isSymmetric.coe_re_inner_self_apply (b j)
        rw [← hreal]
        exact Complex.ofReal_im _
    simp only [hterm, tsum_zero]
  have hnonneg : 0 ≤ (positiveOperatorTracePair b T (1 - K.starProjection)).re := by
    have habs := positiveOperatorTracePair_summable_norm b T (1 - K.starProjection) hhs
    unfold positiveOperatorTracePair
    rw [Complex.re_tsum habs.of_norm]
    apply tsum_nonneg
    intro a
    change 0 ≤ (inner ℂ (CFC.sqrt T (b a))
      ((ContinuousLinearMap.id ℂ H - K.starProjection) (CFC.sqrt T (b a)))).re
    rw [← K.starProjection_orthogonal]
    change 0 ≤ RCLike.re (inner ℂ (CFC.sqrt T (b a))
      (Kᗮ.starProjection (CFC.sqrt T (b a))))
    rw [inner_re_symm]
    exact Submodule.re_inner_starProjection_nonneg Kᗮ (CFC.sqrt T (b a))
  have hlt : (positiveOperatorTracePair b T (1 - K.starProjection)).re < eta := by
    apply lt_of_le_of_lt (Complex.re_le_norm _)
    simpa only [hP, Q] using hs
  refine ⟨K, inferInstance, inferInstance,
    positiveOperatorTracePair b T (1 - K.starProjection), him, hnonneg, hlt, ?_, ?_⟩
  · intro κ c
    have hc := q6013_finiteProjection_product_diagonal b c T hT hhs s
    constructor
    · simpa only [hP] using hc.1
    · simpa only [hP] using hc.2
  · intro z' hz'
    have hz := hz' w b
    have hc := q6013_finiteProjection_product_diagonal b b T hT hhs s
    calc
      z' = ∑' j : w, inner ℂ (b j) ((1 - K.starProjection) (T (b j))) := hz.2.symm
      _ = positiveOperatorTracePair b T (1 - K.starProjection) := by
        simpa only [hP] using hc.2

end LiebLiniger.FixedPeriod.Quantum
end
