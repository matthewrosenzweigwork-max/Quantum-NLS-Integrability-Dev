import LiebLiniger.FixedPeriod.Quantum.Q2003ComplexConjMulNorm
import LiebLiniger.FixedPeriod.Quantum.Q2003PositiveOperatorTracePair

/-! Finite actual Hilbert-basis compressions. They converge STRONGLY and are
uniformly contracting. No claim that finite rank is operator-norm dense in
all bounded operators is made. This is the genuine all-bounded trace-duality
extension ingredient. SOURCE ONLY / UNCOMPILED. -/
set_option autoImplicit false
noncomputable section
open Filter
open scoped BigOperators InnerProductSpace Topology ComplexConjugate
namespace LiebLiniger.FixedPeriod.Quantum
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Actual finite orthogonal projection, written using genuine rank-one maps. -/
def hilbertBasisFiniteProjection (b : HilbertBasis ι ℂ H) (s : Finset ι) : H →L[ℂ] H :=
  ∑ i ∈ s, InnerProductSpace.rankOne ℂ (b i) (b i)

theorem hilbertBasisFiniteProjection_apply (b : HilbertBasis ι ℂ H)
    (s : Finset ι) (x : H) :
    hilbertBasisFiniteProjection b s x = ∑ i ∈ s, inner ℂ (b i) x • b i := by
  simp only [hilbertBasisFiniteProjection, ContinuousLinearMap.sum_apply,
    InnerProductSpace.rankOne_apply]

/-- Bessel's inequality earns the uniform contraction on arbitrary vectors. -/
theorem hilbertBasisFiniteProjection_contract (b : HilbertBasis ι ℂ H)
    (s : Finset ι) (x : H) : ‖hilbertBasisFiniteProjection b s x‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg x)).mp
  rw [hilbertBasisFiniteProjection_apply, norm_sq_eq_re_inner (𝕜 := ℂ),
    b.orthonormal.inner_sum]
  change (∑ i ∈ s, (starRingEnd ℂ (inner ℂ (b i) x)) * inner ℂ (b i) x).re ≤ ‖x‖ ^ 2
  simp only [Complex.re_sum]
  have hterm (i : ι) :
      (starRingEnd ℂ (inner ℂ (b i) x) * inner ℂ (b i) x).re =
        ‖inner ℂ (b i) x‖ ^ 2 := by
    change (conj (inner ℂ (b i) x) * inner ℂ (b i) x).re = _
    exact q2003Complex_conj_mul_re_eq_norm_sq (inner ℂ (b i) x)
  simp_rw [hterm]
  exact b.orthonormal.sum_inner_products_le x

theorem hilbertBasisFiniteProjection_norm_le_one (b : HilbertBasis ι ℂ H) (s : Finset ι) :
    ‖hilbertBasisFiniteProjection b s‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  simpa only [one_mul] using hilbertBasisFiniteProjection_contract b s x

/-- Actual complete basis reconstruction gives strong convergence atTop over
finite subsets. Arbitrary finite/empty occupation index types are included. -/
theorem hilbertBasisFiniteProjection_tendsto (b : HilbertBasis ι ℂ H) (x : H) :
    Tendsto (fun s : Finset ι => hilbertBasisFiniteProjection b s x) atTop (𝓝 x) := by
  simpa only [HasSum, SummationFilter.unconditional,
    hilbertBasisFiniteProjection_apply, b.repr_apply_apply] using
    b.hasSum_repr x

/-- Actual Qs A Qs finite compression, no truncation assumption on A or x. -/
def hilbertBasisFiniteCompression (b : HilbertBasis ι ℂ H)
    (A : H →L[ℂ] H) (s : Finset ι) : H →L[ℂ] H :=
  (hilbertBasisFiniteProjection b s).comp (A.comp (hilbertBasisFiniteProjection b s))

theorem hilbertBasisFiniteCompression_norm_le (b : HilbertBasis ι ℂ H)
    (A : H →L[ℂ] H) (s : Finset ι) : ‖hilbertBasisFiniteCompression b A s‖ ≤ ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A)
  intro x
  change ‖hilbertBasisFiniteProjection b s (A (hilbertBasisFiniteProjection b s x))‖ ≤ _
  exact (hilbertBasisFiniteProjection_contract b s _).trans
    ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (hilbertBasisFiniteProjection_contract b s x) (norm_nonneg A)))

/-- Strong convergence of Qs A Qs uses the proved contraction and complete
basis reconstruction. Neither Qs nor Qs A Qs need operator-norm convergence. -/
theorem hilbertBasisFiniteCompression_tendsto (b : HilbertBasis ι ℂ H)
    (A : H →L[ℂ] H) (x : H) :
    Tendsto (fun s : Finset ι => hilbertBasisFiniteCompression b A s x) atTop (𝓝 (A x)) := by
  have hx := (hilbertBasisFiniteProjection_tendsto b x).sub_const x
  have hAx := (hilbertBasisFiniteProjection_tendsto b (A x)).sub_const (A x)
  have hzero : Tendsto (fun s : Finset ι =>
      ‖A‖ * ‖hilbertBasisFiniteProjection b s x - x‖ +
        ‖hilbertBasisFiniteProjection b s (A x) - A x‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero, mul_zero, add_zero] using
      (tendsto_const_nhds.mul hx.norm).add hAx.norm
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_) hzero
  change ‖hilbertBasisFiniteProjection b s (A (hilbertBasisFiniteProjection b s x)) - A x‖ ≤ _
  calc
    _ = ‖hilbertBasisFiniteProjection b s (A (hilbertBasisFiniteProjection b s x - x)) +
        (hilbertBasisFiniteProjection b s (A x) - A x)‖ := by
      congr 1
      simp only [map_sub]
      abel
    _ ≤ ‖hilbertBasisFiniteProjection b s (A (hilbertBasisFiniteProjection b s x - x))‖ +
        ‖hilbertBasisFiniteProjection b s (A x) - A x‖ := norm_add_le _ _
    _ ≤ _ := add_le_add
      ((hilbertBasisFiniteProjection_contract b s
        (A (hilbertBasisFiniteProjection b s x - x))).trans
        (A.le_opNorm (hilbertBasisFiniteProjection b s x - x))) le_rfl

/-- The SAME positive trace pairing is the strong compression limit, with
genuine absolute nuclear domination from the preceding trace-pair leaf. -/
theorem positiveOperatorTracePair_finiteCompression_tendsto
    {κ : Type*} (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ H)
    (rho A : H →L[ℂ] H)
    (hfinite : NlsGge.Pilot.IsComplexHilbertSchmidt (CFC.sqrt rho)) :
    Tendsto (fun s : Finset κ => positiveOperatorTracePair b rho
      (hilbertBasisFiniteCompression c A s)) atTop (𝓝 (positiveOperatorTracePair b rho A)) :=
  positiveOperatorTracePair_tendsto_of_strong_bounded b rho hfinite
    (hilbertBasisFiniteCompression c A) A ‖A‖
    (hilbertBasisFiniteCompression_tendsto c A)
    (Eventually.of_forall (hilbertBasisFiniteCompression_norm_le c A))

end LiebLiniger.FixedPeriod.Quantum

end
