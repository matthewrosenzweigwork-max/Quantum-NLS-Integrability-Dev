import LiebLiniger.FixedPeriod.Conditional.G014Nuclear

/-! G014 support: the descended nuclear trace is the ordinary absolutely
convergent diagonal trace in every Hilbert basis. This does not identify norms. -/
set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional
open MeasureTheory NlsGge
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Spectral
  LiebLiniger.FixedPeriod.EXT LiebLiniger.FixedPeriod.S5003
  LiebLiniger.FixedPeriod.S5005 LiebLiniger.FixedPeriod.G001
open scoped InnerProductSpace

section Generic
variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every quotient trace has its actual basis-diagonal sum. -/
theorem G014nuclear_diagonal_hasSum (b : HilbertBasis ι ℂ H) (T : LLFPB6_TraceClass H) :
    HasSum (fun i => inner ℂ (b i) (LLFPB6_toOperator T (b i))) (LLFPB6_trace T) := by
  induction T using Submodule.Quotient.induction_on with
  | _ a =>
    change HasSum (fun i => inner ℂ (b i) (LLFPB6_toOperator (LLFPB6_mk a) (b i)))
      (LLFPB6_trace (LLFPB6_mk a))
    rw [LLFPB6_toOperator_mk, LLFPB6_trace_mk]
    exact LLFPB6_diagonal_hasSum b a

/-- Basis-independent identification of the descended trace with the usual diagonal trace. -/
theorem G014nuclear_diagonalTrace (b : HilbertBasis ι ℂ H) (T : LLFPB6_TraceClass H) :
    TraceCompression.diagonalTrace b (LLFPB6_toOperator T) = LLFPB6_trace T :=
  (G014nuclear_diagonal_hasSum b T).tsum_eq

end Generic

variable (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε)
  {c : ℕ → ℝ} (hc : CoefficientBounds c) (F : Finset ℕ) (P : MvPolynomial F ℂ)

/-- The source Weyl expectation is the ordinary diagonal trace of the nuclear
operator constructed from the exact GGE spectral coefficients, in every basis.
This is supporting work, not the full G-014 CFC trace-class assertion. -/
theorem LLFPG014_diagonal_trace_support (f : Lp ℂ 2 (volume : Measure (AddCircle L)))
    {ι : Type*} (b : HilbertBasis ι ℂ (FockSpace (volume : Measure (AddCircle L)))) :
    let B := exponentialWeyl (volume : Measure (AddCircle L)) ε f
    Summable (fun i => inner ℂ (b i)
      (LLFPB6_toOperator (G014mixedNuclear L ε hε (c := c) F P B) (b i))) ∧
    TraceCompression.diagonalTrace b
      (LLFPB6_toOperator (G014mixedNuclear L ε hε (c := c) F P B)) =
      ∫ E, (labelDensity L ε hε hc E : ℂ) * G014actionPolynomial L ε hε hc F P E *
        betheDiagonal L ε hε hc B E ∂fullWeightActionLaw hc L := by
  dsimp only
  constructor
  · exact (G014nuclear_diagonal_hasSum b _).summable
  · exact (G014nuclear_diagonalTrace b _).trans
      (LLFPG014_weyl_nuclear_support L ε hε hc F P f).2

end LiebLiniger.FixedPeriod.Conditional
