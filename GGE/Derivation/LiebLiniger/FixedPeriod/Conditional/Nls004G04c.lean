import LiebLiniger.FixedPeriod.Conditional.Nls004G04a
import NlsGge.Sobolev.RealBasis
import NlsGge.Sobolev.SourceEmbeddings
import NlsGge.Measure.CountableSupport
import NlsGge.Analysis.RegularizedDeterminant.RealHilbertSchmidt

/-!
G04c: the literal geometric Cameron–Martin Hilbert carrier and its inclusion
into the geometric E_s carrier. The real basis has two directions per complex
mode; each image contributes half of the scalar Sobolev weight.
-/
set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace LiebLiniger.FixedPeriod.Conditional.Nls004

open NlsGge.Pilot
open NlsGge.Analysis.RegularizedDeterminant

variable {lo up : ℝ}

/-- The literal Cameron–Martin weight `2 a_n` for geometric rate `a_n`. -/
def geomCMWeight (b : ℝ) (d : BoundedCoefficients lo up) (n : ℤ) : ℝ :=
  2 * rate b d.val n

instance geomCMWeightPositive (b : ℝ) (d : BoundedCoefficients lo up) :
    Fact (∀ n : ℤ, 0 < geomCMWeight b d n) :=
  ⟨fun n => by
    unfold geomCMWeight
    exact mul_pos (by norm_num) (geomRate_pos b d n)⟩

/-- The actual real weighted-l2 Cameron–Martin Hilbert space. -/
abbrev GeomCM (b : ℝ) (d : BoundedCoefficients lo up) :=
  WeightedRealHilbert (geomCMWeight b d)

/-- Parseval's norm identity on `H`, as a convergent nonnegative series. -/
theorem geomCM_norm_hasSum (b : ℝ) (d : BoundedCoefficients lo up)
    (h : GeomCM b d) :
    HasSum
      (fun n : ℤ => 2 * rate b d.val n *
        ‖(show WeightedHilbert (geomCMWeight b d) from h) n‖ ^ 2)
      (‖h‖ ^ 2) := by
  exact weightedHilbert_hasSum (geomCMWeight b d) h

/-- The canonical real orthonormal basis, with one direction for each real
component of every complex coordinate. -/
def geomCMBasis (b : ℝ) (d : BoundedCoefficients lo up) :
    HilbertBasis (ℤ × Fin 2) ℝ (GeomCM b d) :=
  weightedRealHilbertBasis (geomCMWeight b d)

/-- For `s > 1/2`, the E_s weight is bounded above by half of the CM weight. -/
theorem geomModeWeight_le_half_geomCMWeight (b : ℝ) (d : BoundedCoefficients lo up)
    (s : ℝ) (hs : (1 : ℝ) / 2 < s) (n : ℤ) :
    geomModeWeight b d s n ≤ (1 / 2 : ℝ) * geomCMWeight b d n := by
  have hjn : 1 ≤ jn n := by
    unfold jn
    exact Real.one_le_sqrt.2 (by nlinarith [sq_nonneg (n : ℝ)])
  have hp : jn n ^ (-2 * s) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hjn (by linarith)
  have hr : 0 < rate b d.val n := geomRate_pos b d n
  unfold geomModeWeight geomCMWeight
  calc
    rate b d.val n * jn n ^ (-2 * s) ≤ rate b d.val n * 1 :=
      mul_le_mul_of_nonneg_left hp hr.le
    _ = (1 / 2 : ℝ) * (2 * rate b d.val n) := by ring

/-- The identity on complex coordinates, as a continuous real-linear map from
`H` to the actual geometric E_s Hilbert carrier. -/
def geomCMToGeomE (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ)
    (hs : (1 : ℝ) / 2 < s) : GeomCM b d →L[ℝ] GeomE b d s :=
  weightedRealComparisonContinuous (geomCMWeight b d) (geomModeWeight b d s)
    (1 / 2 : ℝ) (by norm_num)
    (geomModeWeight_le_half_geomCMWeight b d s hs)

theorem geomCMToGeomE_apply (b : ℝ) (d : BoundedCoefficients lo up)
    (s : ℝ) (hs : (1 : ℝ) / 2 < s) (x : GeomCM b d) (n : ℤ) :
    (show WeightedHilbert (geomModeWeight b d s) from geomCMToGeomE b d s hs x) n =
      (show WeightedHilbert (geomCMWeight b d) from x) n := by
  exact weightedRealComparison_apply (geomCMWeight b d) (geomModeWeight b d s)
    (1 / 2 : ℝ) (by norm_num)
    (geomModeWeight_le_half_geomCMWeight b d s hs) x n

theorem geomCMToGeomE_norm_sq_coordinates (b : ℝ) (d : BoundedCoefficients lo up)
    (s : ℝ) (hs : (1 : ℝ) / 2 < s) (x : GeomCM b d) :
    ‖geomCMToGeomE b d s hs x‖ ^ 2 =
      ∑' n : ℤ, geomModeWeight b d s n *
        ‖(show WeightedHilbert (geomCMWeight b d) from x) n‖ ^ 2 := by
  calc
    ‖geomCMToGeomE b d s hs x‖ ^ 2 =
        ∑' n : ℤ, geomModeWeight b d s n *
          ‖(show WeightedHilbert (geomModeWeight b d s) from
            geomCMToGeomE b d s hs x) n‖ ^ 2 := by
      change ‖(show WeightedHilbert (geomModeWeight b d s) from
        geomCMToGeomE b d s hs x)‖ ^ 2 = _
      exact weightedHilbert_norm_sq (geomModeWeight b d s)
        (show WeightedHilbert (geomModeWeight b d s) from geomCMToGeomE b d s hs x)
    _ = _ := by
      apply tsum_congr
      intro n
      rw [geomCMToGeomE_apply]

/-- Each real basis vector contributes exactly half the corresponding
`jn(n)^(-2s)` weight to the squared image norm. -/
theorem geomCMToGeomE_basis_norm_sq (b : ℝ) (d : BoundedCoefficients lo up)
    (s : ℝ) (hs : (1 : ℝ) / 2 < s) (p : ℤ × Fin 2) :
    ‖geomCMToGeomE b d s hs (geomCMBasis b d p)‖ ^ 2 =
      jn p.1 ^ (-2 * s) / 2 := by
  rw [geomCMToGeomE_norm_sq_coordinates]
  rw [geomCMBasis, weightedRealHilbertBasis_apply]
  rw [tsum_eq_single p.1]
  · rw [weightedRealBasisVector_apply]
    simp only [ite_true]
    have hr : 0 < rate b d.val p.1 := geomRate_pos b d p.1
    have he : ‖(Complex.orthonormalBasisOneI p.2 : ℂ)‖ = 1 :=
      Complex.orthonormalBasisOneI.orthonormal.norm_eq_one p.2
    have hsqrt : 0 < Real.sqrt (2 * rate b d.val p.1) :=
      Real.sqrt_pos.2 (mul_pos (by norm_num) hr)
    have hnorm :
        ‖(Complex.orthonormalBasisOneI p.2 : ℂ) /
          (Real.sqrt (2 * rate b d.val p.1) : ℂ)‖ ^ 2 =
          1 / (2 * rate b d.val p.1) := by
      rw [norm_div, he, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsqrt]
      rw [div_pow, one_pow,
        Real.sq_sqrt (mul_pos (by norm_num) hr).le]
    dsimp [geomModeWeight, geomCMWeight]
    rw [hnorm]
    field_simp [hr.ne']
  · intro n hn
    rw [weightedRealBasisVector_apply]
    simp [hn]

/-- The real orthonormal-basis sum for the inclusion. The two directions at a
mode add `(jn(n)^(-2s)/2) + (jn(n)^(-2s)/2)`. -/
theorem geomCMToGeomE_basis_square_sum (b : ℝ) (d : BoundedCoefficients lo up)
    (s : ℝ) (hs : (1 : ℝ) / 2 < s) :
    HasSum
      (fun p : ℤ × Fin 2 =>
        ‖geomCMToGeomE b d s hs (geomCMBasis b d p)‖ ^ 2)
      (∑' n : ℤ, jn n ^ (-2 * s)) := by
  let f : ℤ × Fin 2 → ℝ := fun p =>
    ‖geomCMToGeomE b d s hs (geomCMBasis b d p)‖ ^ 2
  have hfinite (n : ℤ) :
      HasSum (fun j : Fin 2 => f (n, j)) (jn n ^ (-2 * s)) := by
    convert (hasSum_fintype fun _ : Fin 2 => jn n ^ (-2 * s) / 2) using 1
    · funext j
      exact geomCMToGeomE_basis_norm_sq b d s hs (n, j)
    · simp
      ring
  have hnonneg (p : ℤ × Fin 2) : 0 ≤ f p := sq_nonneg _
  have hfinite_summable (n : ℤ) : Summable (fun j : Fin 2 => f (n, j)) :=
    (hfinite n).summable
  have hbase_summable : Summable (fun n : ℤ => ∑' j : Fin 2, f (n, j)) := by
    apply (NlsGge.Measure.summable_japaneseBracket_sobolev_decay s hs).congr
    intro n
    rw [(hfinite n).tsum_eq]
    rfl
  have hproduct_summable : Summable f :=
    (summable_prod_of_nonneg hnonneg).2 ⟨hfinite_summable, hbase_summable⟩
  have htsum :
      ∑' p : ℤ × Fin 2, f p = ∑' n : ℤ, jn n ^ (-2 * s) := by
    rw [hproduct_summable.tsum_prod' hfinite_summable]
    apply tsum_congr
    intro n
    exact (hfinite n).tsum_eq
  change HasSum f (∑' n : ℤ, jn n ^ (-2 * s))
  rw [← htsum]
  exact hproduct_summable.hasSum

/-- The inclusion, bundled in the project's real Hilbert–Schmidt space. -/
def geomCMToGeomEHS (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ)
    (hs : (1 : ℝ) / 2 < s) :
    HilbertSchmidt (GeomCM b d) (GeomE b d s) :=
  HilbertSchmidt.ofCLM (geomCMToGeomE b d s hs)
    (isHilbertSchmidt_of_summable (geomCMBasis b d)
      (geomCMToGeomE_basis_square_sum b d s hs).summable)

/-- In the NlsGge `IsHilbertSchmidt` predicate, the geometric inclusion is
Hilbert–Schmidt. -/
theorem geomCMToGeomE_isHilbertSchmidt (b : ℝ) (d : BoundedCoefficients lo up)
    (s : ℝ) (hs : (1 : ℝ) / 2 < s) :
    NlsGge.Analysis.RegularizedDeterminant.IsHilbertSchmidt
      (geomCMToGeomE b d s hs) :=
  (geomCMToGeomEHS b d s hs).membership

/-- The squared Hilbert–Schmidt norm of the real inclusion is exactly the
full scalar sum `Σ_n jn(n)^(-2s)`, with no factor two remaining. -/
theorem geomCMToGeomEHS_norm_sq (b : ℝ) (d : BoundedCoefficients lo up)
    (s : ℝ) (hs : (1 : ℝ) / 2 < s) :
    ‖geomCMToGeomEHS b d s hs‖ ^ 2 = ∑' n : ℤ, jn n ^ (-2 * s) := by
  calc
    ‖geomCMToGeomEHS b d s hs‖ ^ 2 =
        ∑' p : ℤ × Fin 2,
          ‖(geomCMToGeomEHS b d s hs).toCLM (geomCMBasis b d p)‖ ^ 2 :=
      (HilbertSchmidt.hasSum_basis_sq (geomCMToGeomEHS b d s hs)
        (geomCMBasis b d)).tsum_eq.symm
    _ = ∑' p : ℤ × Fin 2,
          ‖geomCMToGeomE b d s hs (geomCMBasis b d p)‖ ^ 2 := by
      apply tsum_congr
      intro p
      rfl
    _ = ∑' n : ℤ, jn n ^ (-2 * s) :=
      (geomCMToGeomE_basis_square_sum b d s hs).tsum_eq

end LiebLiniger.FixedPeriod.Conditional.Nls004
