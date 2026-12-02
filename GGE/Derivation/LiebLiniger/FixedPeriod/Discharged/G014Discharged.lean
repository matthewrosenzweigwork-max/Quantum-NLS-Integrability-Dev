import LiebLiniger.FixedPeriod.Conditional.NlsBirkhoffAdapter
import LiebLiniger.FixedPeriod.Conditional.G014bTrace

/-! Dry-run specialization for LLFP-G-014. No ledger acceptance or independent review claimed. -/
set_option autoImplicit false
noncomputable section

open LiebLiniger.FixedPeriod.Conditional
open MeasureTheory NlsGge
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Spectral LiebLiniger.FixedPeriod.EXT LiebLiniger.FixedPeriod.S5003 LiebLiniger.FixedPeriod.S5005 LiebLiniger.FixedPeriod.G001
open scoped ENNReal InnerProductSpace
namespace LiebLiniger.FixedPeriod.Discharged

/-- Specialization of `LiebLiniger.FixedPeriod.Conditional.LLFPG014b_mixed_charge_weyl_trace_identity`; all other source binders are retained. -/
theorem LLFPG014_discharged
    (L : ℝ)
    [Fact (0 < L)]
    (ε : ℝ)
    (hε : 0 < ε)
    {c : ℕ → ℝ}
    (hc : CoefficientBounds c)
    (F : Finset ℕ)
    (P : MvPolynomial F ℂ)
    (f : Lp ℂ 2 (volume : Measure (AddCircle L)))
    {ι : Type*}
    (b : HilbertBasis ι ℂ (FockSpace (volume : Measure (AddCircle L)))) :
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
  exact LiebLiniger.FixedPeriod.Conditional.LLFPG014b_mixed_charge_weyl_trace_identity
    (L := L)
    (ε := ε)
    (hε := hε)
    (c := c)
    (hc := hc)
    (F := F)
    (P := P)
    (f := f)
    (ι := ι)
    (b := b)

end LiebLiniger.FixedPeriod.Discharged
