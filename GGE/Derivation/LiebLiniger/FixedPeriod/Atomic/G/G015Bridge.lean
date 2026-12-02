import LiebLiniger.FixedPeriod.Atomic.S5.LLFP_S5_013
import LiebLiniger.FixedPeriod.Discharged.G014Discharged
import LiebLiniger.FixedPeriod.Discharged.Q6003Discharged
import LiebLiniger.FixedPeriod.Conditional.Nls004NodeAngle

/-! Support-only LLFP-G-015, bridges.  (1) The G-014 polynomial/density integrand coincides
with the S5-013 lifted charge vector.  (2) The G-014 Bethe diagonal `<Psi_{eps,E}, B Psi_{eps,E}>`
is the Q6-003 expectation `LLFPQ6_weylExpectation` of the same eigenvector, for admissible `E`.
(3) The angle law `lambda_E` of Q6-003 is the Haar slice of the physical inverse used in the
Gibbs mixture.  No source theorem or node acceptance is claimed. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal
namespace LiebLiniger.FixedPeriod.G015
open Spectral Quantum S5003 S5005 Conditional Conditional.Nls004 Conditional.Nls004Node
open G001 S5Charge S5Density PhysicalQuantiles EXT NlsGge.Pilot
open Quantum.PeriodSpectralRescaling

attribute [local instance] S5Charge.physicalMeasurable S5Charge.physicalBorel

variable (L : ℝ) [Fact (0 < L)] {c : ℕ → ℝ} (hc : NlsGge.CoefficientBounds c) (F : Finset ℕ)
  (ε : ℝ) (hε : 0 < ε)

/-- G-014's spectral polynomial at the Bethe label of `n^eps(E)` is the S5-013 polynomial of the
lifted charge vector (all `E`, no admissibility needed). -/
theorem actionPolynomial_eq_polyEval (P : MvPolynomial F ℂ) (E : ℤ → ℝ) :
    G014actionPolynomial L ε hε hc F P E =
      polyEval P (labelChargeVector L hc F ε E) := by
  unfold G014actionPolynomial G014configPolynomial polyEval
  rw [labelChargeVector_of_pos L hc F ε hε E]
  rfl

/-- The literal G-014 joint symbol is the S5-013 polynomial of the joint eigenvalues. -/
theorem symbol_eq_polyEval (P : MvPolynomial F ℂ) (i : FockIdx) :
    G014bPolynomialSymbol L ε hε F P i = polyEval P (jointChargeEigenvalues L ε hε F i) := rfl

theorem basis_mem_polynomialOp_domain (P : MvPolynomial F ℂ) (i : FockIdx) :
    LLFPExtChargeFockBasis L ε hε i ∈ (G014bPolynomialOp L ε hε F P).domain :=
  basis_mem_G014bDomain (LLFPExtChargeFockBasis L ε hε) (G014bPolynomialSymbol L ε hε F P) i

/-- G-014's `P(eps Qhat)` has, on every Bethe basis vector, the S5-013 eigenvalue. -/
theorem polynomialOp_basis (P : MvPolynomial F ℂ) (i : FockIdx) :
    G014bPolynomialOp L ε hε F P ⟨LLFPExtChargeFockBasis L ε hε i,
        basis_mem_polynomialOp_domain L F ε hε P i⟩ =
      G014bPolynomialSymbol L ε hε F P i • LLFPExtChargeFockBasis L ε hε i :=
  G014bDiag_basis (LLFPExtChargeFockBasis L ε hε) (G014bPolynomialSymbol L ε hε F P) i

/-- The G-014 and S5-013 polynomial operators agree on every basis vector. -/
theorem polynomialOp_eq_polyChargeOp_basis (P : MvPolynomial F ℂ) (i : FockIdx) :
    G014bPolynomialOp L ε hε F P ⟨LLFPExtChargeFockBasis L ε hε i,
        basis_mem_polynomialOp_domain L F ε hε P i⟩ =
      polyChargeOp L ε hε F P ⟨LLFPExtChargeFockBasis L ε hε i,
        basis_mem_polyChargeOp_domain L ε hε F P i⟩ := by
  rw [polynomialOp_basis L F ε hε P i, polyChargeOp_basis L ε hε F P i,
    symbol_eq_polyEval L F ε hε P i]

/-- The G-014 Bethe diagonal is the Q6-003 expectation (admissible `E`). -/
theorem betheDiagonal_eq_weylExpectation (E : ℤ → ℝ) (hE : E ∈ admissibleActionSet c L)
    (f : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    betheDiagonal L ε hε hc (exponentialWeyl (volume : Measure (AddCircle L)) ε f) E =
      LLFPQ6_weylExpectation hc L ε E f := by
  let D := actionsOfAdmissible L hc E hE
  have h := LLFPQ6003_weylExpectation_eq D ε hε f
  have hn : occupationConfig L ε hc E = D.configuration ε := by
    ext m
    exact admissibleOccupationConfiguration_apply hc L Fact.out ε E hE m
  have hb : LLFPExtChargeFockBasis L ε hε (configLabel (D.configuration ε)) =
      lp.single (E := fun n : ℕ => SymmetricSector (volume : Measure (AddCircle L)) n) 2
        (D.count ε) (LLFPQ6003_vec D ε hε) :=
    congrFun (LLFPExtChargeFockBasis_coe L ε hε) (configLabel (D.configuration ε))
  unfold betheDiagonal betheEigenstate
  rw [hn, hb]
  exact h.symm

end LiebLiniger.FixedPeriod.G015
