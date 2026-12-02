import LiebLiniger.FixedPeriod.Discharged.G014Discharged
import LiebLiniger.FixedPeriod.Discharged.G002Discharged
import LiebLiniger.FixedPeriod.Atomic.S5.LLFP_S5_008

/-!
# G-004: trace class and the exact label trace

Specialize the accepted G-014 export to the constant polynomial `1` on the
empty set of charges. Its maximal operator is the identity on the entire
Fock space. This proves trace class before using the label-trace equality.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory NlsGge
open scoped InnerProductSpace

namespace LiebLiniger.FixedPeriod.G004

open Conditional Quantum Spectral EXT S5003 S5005 G001 S5Density Discharged

private theorem bethe_diagonal_weyl {c : ℕ → ℝ} (cb : CoefficientBounds c)
    (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε)
    (f : Lp ℂ 2 (volume : Measure (AddCircle L))) (E : ℤ → ℝ) :
    betheDiagonal L ε hε cb (exponentialWeyl (volume : Measure (AddCircle L)) ε f) E =
      LLFPQ6_weylExpectation cb L ε E f := by
  rw [LLFPQ6_weylExpectation, dite_eq_left hε]
  unfold betheDiagonal betheEigenstate
  rw [LLFPExtChargeFockBasis_coe]
  rfl

/-- For every positive epsilon and every Hilbert basis, both Gamma and its
right Weyl product are trace class; the exact label integrand is integrable,
and its integral is the ordinary diagonal trace of that product. -/
theorem weyl_trace_identity {c : ℕ → ℝ} (cb : CoefficientBounds c)
    (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε)
    (f : Lp ℂ 2 (volume : Measure (AddCircle L)))
    {ι : Type*} (b : HilbertBasis ι ℂ (FockSpace (volume : Measure (AddCircle L)))) :
    TraceCompression.IsTraceClass b (gge L ε hε c cb) ∧
    TraceCompression.IsTraceClass b
      (gge L ε hε c cb * exponentialWeyl (volume : Measure (AddCircle L)) ε f) ∧
    Integrable (fun E => quantumDensity L cb ε E • LLFPQ6_weylExpectation cb L ε E f)
      (fullWeightActionLaw cb L) ∧
    TraceCompression.diagonalTrace b
      (gge L ε hε c cb * exponentialWeyl (volume : Measure (AddCircle L)) ε f) =
        ∫ E, quantumDensity L cb ε E • LLFPQ6_weylExpectation cb L ε E f
          ∂fullWeightActionLaw cb L := by
  let O := G014bPolynomialOp L ε hε (∅ : Finset ℕ) (1 : MvPolynomial (∅ : Finset ℕ) ℂ)
  have hmem (u : FockSpace (volume : Measure (AddCircle L))) : u ∈ O.domain := by
    refine ⟨u, fun i => ?_⟩
    simp only [G014bPolynomialSymbol, map_one, one_mul]
  have hop (u : O.domain) : O u = (u : FockSpace (volume : Measure (AddCircle L))) := by
    apply (LLFPExtChargeFockBasis L ε hε).repr.injective
    apply lp.ext
    funext i
    simp only [(LLFPExtChargeFockBasis L ε hε).repr_apply_apply]
    change inner ℂ (LLFPExtChargeFockBasis L ε hε i) (O u) =
      inner ℂ (LLFPExtChargeFockBasis L ε hε i)
        (u : FockSpace (volume : Measure (AddCircle L)))
    have hcoeff : inner ℂ (LLFPExtChargeFockBasis L ε hε i) (O u) =
        G014bPolynomialSymbol L ε hε (∅ : Finset ℕ)
          (1 : MvPolynomial (∅ : Finset ℕ) ℂ) i *
            inner ℂ (LLFPExtChargeFockBasis L ε hε i)
              (u : FockSpace (volume : Measure (AddCircle L))) :=
      u.property.choose_spec i
    simpa only [G014bPolynomialSymbol, map_one, one_mul] using hcoeff
  obtain ⟨T, hT, _⟩ := LLFPG014_discharged L ε hε cb
    (∅ : Finset ℕ) (1 : MvPolynomial (∅ : Finset ℕ) ℂ) f b
  have hTΓ : T = gge L ε hε c cb := by
    apply ContinuousLinearMap.ext
    intro u
    exact (hT.1 ⟨u, hmem u⟩).trans (congrArg (gge L ε hε c cb) (hop ⟨u, hmem u⟩))
  rw [hTΓ] at hT
  have ha (E : ℤ → ℝ) :
      G014actionPolynomial L ε hε cb (∅ : Finset ℕ)
        (1 : MvPolynomial (∅ : Finset ℕ) ℂ) E = 1 := by
    change MvPolynomial.eval _ 1 = 1
    exact map_one _
  simp only [ha, mul_one] at hT
  have he (E : ℤ → ℝ) :
      (labelDensity L ε hε cb E : ℂ) *
          betheDiagonal L ε hε cb (exponentialWeyl (volume : Measure (AddCircle L)) ε f) E =
        quantumDensity L cb ε E • LLFPQ6_weylExpectation cb L ε E f := by
    rw [(llfp_s5_008 L cb).1 ε hε E, bethe_diagonal_weyl cb L ε hε f E,
      Complex.real_smul]
  have hi := hT.2.2.2.1.congr (Filter.Eventually.of_forall he)
  refine ⟨hT.2.1, hT.2.2.1, hi, ?_⟩
  exact hT.2.2.2.2.trans (integral_congr_ae (Filter.Eventually.of_forall he))

end LiebLiniger.FixedPeriod.G004
