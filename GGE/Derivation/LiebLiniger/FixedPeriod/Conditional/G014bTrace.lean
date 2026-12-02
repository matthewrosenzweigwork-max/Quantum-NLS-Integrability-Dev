import LiebLiniger.FixedPeriod.Conditional.G014bProduct
import LiebLiniger.FixedPeriod.Conditional.G014Diagonal
import LiebLiniger.FixedPeriod.Conditional.TraceBNorm

/-! LLFP-G-014: trace-class bounded extension of Gamma P on the full maximal
complex polynomial domain, and its right Weyl product with the exact label trace. -/
set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional
open MeasureTheory NlsGge
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Spectral
  LiebLiniger.FixedPeriod.EXT LiebLiniger.FixedPeriod.S5003
  LiebLiniger.FixedPeriod.S5005 LiebLiniger.FixedPeriod.G001
open scoped ENNReal InnerProductSpace

variable (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε)
  {c : ℕ → ℝ} (hc : CoefficientBounds c) (F : Finset ℕ) (P : MvPolynomial F ℂ)

/-- The original mixed charge-Weyl assertion, with Gamma P represented by its
unique bounded extension from the full maximal joint-polynomial domain.
No commutation between the polynomial and the Weyl operator is used. -/
theorem LLFPG014b_mixed_charge_weyl_trace_identity
    (f : Lp ℂ 2 (volume : Measure (AddCircle L)))
    {ι : Type*} (b : HilbertBasis ι ℂ (FockSpace (volume : Measure (AddCircle L)))) :
    let B := exponentialWeyl (volume : Measure (AddCircle L)) ε f
    ∃! T : FockSpace (volume : Measure (AddCircle L)) →L[ℂ]
        FockSpace (volume : Measure (AddCircle L)),
      (∀ u : (G014bPolynomialOp L ε hε F P).domain,
        T (u : FockSpace (volume : Measure (AddCircle L))) =
          gge L ε hε c hc (G014bPolynomialOp L ε hε F P u)) ∧
      TraceCompression.IsTraceClass b T ∧
      TraceCompression.IsTraceClass b (T * B) ∧
      Integrable (fun E => (labelDensity L ε hε hc E : ℂ) *
        G014actionPolynomial L ε hε hc F P E * betheDiagonal L ε hε hc B E)
        (fullWeightActionLaw hc L) ∧
      TraceCompression.diagonalTrace b (T * B) =
        ∫ E, (labelDensity L ε hε hc E : ℂ) *
          G014actionPolynomial L ε hε hc F P E * betheDiagonal L ε hε hc B E
          ∂fullWeightActionLaw hc L := by
  dsimp only
  let B := exponentialWeyl (volume : Measure (AddCircle L)) ε f
  let T := LLFPB6_toOperator (G014mixedNuclear L ε hε (c := c) F P 1)
  have hprod := (LLFPG014_weyl_nuclear_support L ε hε hc F P f).1
  refine ⟨T, ⟨G014bProduct_eq_gge_polynomial L ε hε hc F P, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact (LLFPB6_traceNorm_toOperator b _).1
  · rw [← hprod]
    exact (LLFPB6_traceNorm_toOperator b _).1
  · exact G014mixed_integrable L ε hε hc F P B
  · rw [← hprod]
    exact (LLFPG014_diagonal_trace_support L ε hε hc F P f b).2
  · intro T' hT'
    exact G014bProduct_unique L ε hε hc F P T' hT'.1

/-- Explicit agreement of the right product on its natural composition domain.
There is no implicit assertion that Weyl preserves the polynomial domain. -/
theorem G014b_right_product_domain
    (A : FockSpace (volume : Measure (AddCircle L)) →L[ℂ]
      FockSpace (volume : Measure (AddCircle L)))
    (u : FockSpace (volume : Measure (AddCircle L)))
    (hu : A u ∈ (G014bPolynomialOp L ε hε F P).domain) :
    LLFPB6_toOperator (G014mixedNuclear L ε hε (c := c) F P A) u =
      gge L ε hε c hc (G014bPolynomialOp L ε hε F P ⟨A u, hu⟩) := by
  rw [(LLFPG014_nuclear_support L ε hε hc F P A).1,
    ContinuousLinearMap.mul_apply]
  exact G014bProduct_eq_gge_polynomial L ε hε hc F P ⟨A u, hu⟩

end LiebLiniger.FixedPeriod.Conditional
