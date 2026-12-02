import LiebLiniger.FixedPeriod.Conditional.G014Spectral
import LiebLiniger.FixedPeriod.Conditional.TraceBTrace
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! LLFP-G-014 support: nuclear series, multiplication on the RIGHT by a bounded
observable, and the descended trace identity. No CFC trace-norm identification
is asserted. No commutation of the observable and the polynomial is used. -/
set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional
open MeasureTheory NlsGge
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Spectral
  LiebLiniger.FixedPeriod.EXT LiebLiniger.FixedPeriod.S5003
  LiebLiniger.FixedPeriod.S5005 LiebLiniger.FixedPeriod.G001
open scoped ENNReal InnerProductSpace

section Series
variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (w : ι → ℂ) (v : ι → H) (A : H →L[ℂ] H)

/-- Nuclear series for the right product of a diagonal rank-one sum with `A`. -/
def G014nuclearSeries : LLFPB6_TraceClass H :=
  ∑' n, w n • LLFPB6_tcRankOne (v n) (A.adjoint (v n))

theorem G014nuclearSeries_summable (hw : Summable (fun n => ‖w n‖))
    (hv : ∀ n, ‖v n‖ = 1) :
    Summable (fun n => w n • LLFPB6_tcRankOne (v n) (A.adjoint (v n))) := by
  apply Summable.of_norm_bounded (hw.mul_right ‖A‖)
  intro n
  rw [norm_smul, LLFPB6_tcRankOne_norm, hv n, one_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa only [hv n, mul_one, LinearIsometryEquiv.norm_map] using A.adjoint.le_opNorm (v n)

theorem G014nuclearSeries_trace (hw : Summable (fun n => ‖w n‖))
    (hv : ∀ n, ‖v n‖ = 1) :
    LLFPB6_trace (G014nuclearSeries w v A) = ∑' n, w n * inner ℂ (v n) (A (v n)) := by
  rw [G014nuclearSeries, LLFPB6_trace.map_tsum (G014nuclearSeries_summable w v A hw hv)]
  apply tsum_congr
  intro n
  rw [map_smul, LLFPB6_trace_tcRankOne, ContinuousLinearMap.adjoint_inner_left, smul_eq_mul]

theorem G014nuclearSeries_toOperator (hw : Summable (fun n => ‖w n‖))
    (hv : ∀ n, ‖v n‖ = 1) :
    LLFPB6_toOperator (G014nuclearSeries w v A) =
      ∑' n, w n • InnerProductSpace.rankOne ℂ (v n) (A.adjoint (v n)) := by
  rw [G014nuclearSeries, LLFPB6_toOperator.map_tsum (G014nuclearSeries_summable w v A hw hv)]
  apply tsum_congr
  intro n
  rw [map_smul, LLFPB6_tcRankOne_toOperator]

/-- Right multiplication, derived from the actual rank-one operators. -/
theorem G014nuclearSeries_right_mul (hw : Summable (fun n => ‖w n‖))
    (hv : ∀ n, ‖v n‖ = 1) :
    LLFPB6_toOperator (G014nuclearSeries w v A) =
      LLFPB6_toOperator (G014nuclearSeries w v (1 : H →L[ℂ] H)) * A := by
  have hs := LLFPB6_toOperator.summable (G014nuclearSeries_summable w v 1 hw hv)
  simp only [map_smul, LLFPB6_tcRankOne_toOperator] at hs
  rw [G014nuclearSeries_toOperator w v A hw hv,
    G014nuclearSeries_toOperator w v 1 hw hv, ← hs.tsum_mul_right A]
  apply tsum_congr
  intro n
  ext x
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.mul_apply,
    InnerProductSpace.rankOne_apply, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.one_apply]

end Series

variable (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε)
  {c : ℕ → ℝ} (hc : CoefficientBounds c) (F : Finset ℕ) (P : MvPolynomial F ℂ)

/-- The literal polynomial-weighted GGE spectral coefficients. -/
def G014weight (n : ℤ →₀ ℕ) : ℂ :=
  (ggeSymbol L ε hε c (configLabel n) : ℂ) * G014configPolynomial L ε hε F P n

/-- The normalized Bethe eigenvectors indexed by occupation configurations. -/
def G014vector (n : ℤ →₀ ℕ) : FockSpace (volume : Measure (AddCircle L)) :=
  LLFPExtChargeFockBasis L ε hε (configLabel n)

theorem G014vector_norm (n : ℤ →₀ ℕ) : ‖G014vector L ε hε n‖ = 1 :=
  (LLFPExtChargeFockBasis L ε hε).orthonormal.norm_eq_one _

/-- Nuclear realization of the spectral polynomial followed by `A`. -/
def G014mixedNuclear
    (A : FockSpace (volume : Measure (AddCircle L)) →L[ℂ]
      FockSpace (volume : Measure (AddCircle L))) :
    LLFPB6_TraceClass (FockSpace (volume : Measure (AddCircle L))) :=
  G014nuclearSeries (G014weight L ε hε (c := c) F P) (G014vector L ε hε) A

/-- Supporting right-product and trace assertion. The quotient trace is descended
from the basis-independent rank-one trace, rather than postulated. -/
theorem LLFPG014_nuclear_support
    (A : FockSpace (volume : Measure (AddCircle L)) →L[ℂ]
      FockSpace (volume : Measure (AddCircle L))) :
    LLFPB6_toOperator (G014mixedNuclear L ε hε (c := c) F P A) =
      LLFPB6_toOperator (G014mixedNuclear L ε hε (c := c) F P 1) * A ∧
    LLFPB6_trace (G014mixedNuclear L ε hε (c := c) F P A) =
      ∫ E, (labelDensity L ε hε hc E : ℂ) * G014actionPolynomial L ε hε hc F P E *
        betheDiagonal L ε hε hc A E ∂fullWeightActionLaw hc L := by
  have hw : Summable (fun n => ‖G014weight L ε hε (c := c) F P n‖) :=
    G014spectral_norm_summable L ε hε hc F P
  have hv := G014vector_norm L ε hε
  constructor
  · exact G014nuclearSeries_right_mul (G014weight L ε hε (c := c) F P)
      (G014vector L ε hε) A hw hv
  · exact (G014nuclearSeries_trace (G014weight L ε hε (c := c) F P)
      (G014vector L ε hε) A hw hv).trans (G014mixed_sum L ε hε hc F P A).2.symm

/-- The requested Weyl trace integrand is the trace of this actual nuclear right product.
G-014 remains open pending the CFC norm and unbounded polynomial-domain bridges. -/
theorem LLFPG014_weyl_nuclear_support (f : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    let B := exponentialWeyl (volume : Measure (AddCircle L)) ε f
    LLFPB6_toOperator (G014mixedNuclear L ε hε (c := c) F P B) =
      LLFPB6_toOperator (G014mixedNuclear L ε hε (c := c) F P 1) * B ∧
    LLFPB6_trace (G014mixedNuclear L ε hε (c := c) F P B) =
      ∫ E, (labelDensity L ε hε hc E : ℂ) * G014actionPolynomial L ε hε hc F P E *
        betheDiagonal L ε hε hc B E ∂fullWeightActionLaw hc L :=
  LLFPG014_nuclear_support L ε hε hc F P _

end LiebLiniger.FixedPeriod.Conditional
