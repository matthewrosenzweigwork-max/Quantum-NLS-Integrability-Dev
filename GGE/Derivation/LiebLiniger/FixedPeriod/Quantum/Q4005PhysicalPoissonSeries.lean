import LiebLiniger.FixedPeriod.Quantum.Q4005FullSectorCommutator

/-! Actual classical consumption for Q4-004/005: the convergent series of
source canonical coefficient brackets is precisely the real-Frechet/Riesz
canonical bracket of the SAME transferSymbolSeries. No supplied bracket-series
identity, derivative convergence or vacuum identification is used.
SOURCE ONLY / UNCOMPILED. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace LiebLiniger.FixedPeriod.Quantum
variable (L : ℝ) [Fact (0 < L)]

/-- Fixing the actual second real derivative gives a bounded real-linear
functional of the first derivative, with source -1/2 and complex structure. -/
def q4005CanonicalBracketLeftCLM
    (g : Lp ℂ 2 (volume : Measure (AddCircle L)) → ℂ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    (Lp ℂ 2 (volume : Measure (AddCircle L)) →L[ℝ] ℂ) →L[ℝ] ℂ :=
  (-1 / 2 : ℂ) •
    (ContinuousLinearMap.apply ℝ ℂ (Complex.I • q4001RealGradientRe (volume : Measure (AddCircle L)) g u) +
      Complex.I • ContinuousLinearMap.apply ℝ ℂ (Complex.I • q4001RealGradientIm (volume : Measure (AddCircle L)) g u))

/-- This functional is exactly the already checked real Poisson definition. -/
theorem q4005CanonicalBracketLeftCLM_apply
    (f g : Lp ℂ 2 (volume : Measure (AddCircle L)) → ℂ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    q4005CanonicalBracketLeftCLM L g u (fderiv ℝ f u) =
      q4001CanonicalRealPoisson (volume : Measure (AddCircle L)) f g u := by
  simp only [q4005CanonicalBracketLeftCLM, q4001CanonicalRealPoisson,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.apply_apply, smul_eq_mul]
  ring

/-- The actual derivative series is summable as bounded REAL-linear maps. -/
theorem summable_fderiv_transferSymbolCoefficient (zeta : ℂ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    Summable (fun r : ℕ => fderiv ℝ (transferSymbolCoefficient L zeta r) u) := by
  apply Summable.of_norm_bounded
    (summable_transferSymbolDerivativeMajorant L 1 ‖u‖ |zeta.im|)
  intro r
  rw [← norm_iteratedFDeriv_one]
  exact norm_iteratedFDeriv_transferSymbolCoefficient_le L 1 r zeta (norm_nonneg u) le_rfl le_rfl

/-- Actual real Frechet derivative of the full source value series equals the
summable derivative series, obtained by the genuine one-variable currying
isometry from the checked iterated derivative theorem. -/
theorem transferSymbolSeries_fderiv_eq_tsum (zeta : ℂ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    fderiv ℝ (transferSymbolSeries L zeta) u =
      ∑' r : ℕ, fderiv ℝ (transferSymbolCoefficient L zeta r) u := by
  let E := Lp ℂ 2 (volume : Measure (AddCircle L))
  let curry := continuousMultilinearCurryFin1 ℝ E ℂ
  have hc (f : E → ℂ) : curry (iteratedFDeriv ℝ 1 f u) = fderiv ℝ f u := by
    ext v
    simp only [curry, continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply]
    rfl
  have hs : iteratedFDeriv ℝ 1 (transferSymbolSeries L zeta) u =
      ∑' r : ℕ, iteratedFDeriv ℝ 1 (transferSymbolCoefficient L zeta r) u :=
    congrFun (transferSymbolSeries_iteratedFDeriv L 1 zeta) u
  calc
    _ = curry (iteratedFDeriv ℝ 1 (transferSymbolSeries L zeta) u) := (hc _).symm
    _ = curry (∑' r : ℕ, iteratedFDeriv ℝ 1 (transferSymbolCoefficient L zeta r) u) := congrArg curry hs
    _ = ∑' r : ℕ, curry (iteratedFDeriv ℝ 1 (transferSymbolCoefficient L zeta r) u) :=
      curry.toContinuousLinearEquiv.map_tsum
    _ = _ := tsum_congr (fun r => hc _)

/-- The full source classical bracket is literally the already absolutely
convergent canonical coefficient series, for every physical field. Its r=0
source term is the actual constant-vacuum derivative, handled by the checked
symbol coefficient construction. -/
theorem transferSymbolSeries_canonicalPoisson_eq_tsum (zeta : ℂ) {p q : ℕ}
    (B : SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) q)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    q4001CanonicalRealPoisson (volume : Measure (AddCircle L)) (transferSymbolSeries L zeta)
        (wickKernelPolynomial (volume : Measure (AddCircle L)) B) u =
      ∑' r : ℕ, q4001CanonicalRealPoisson (volume : Measure (AddCircle L)) (transferSymbolCoefficient L zeta r)
        (wickKernelPolynomial (volume : Measure (AddCircle L)) B) u := by
  let g := wickKernelPolynomial (volume : Measure (AddCircle L)) B
  change q4001CanonicalRealPoisson (volume : Measure (AddCircle L))
    (transferSymbolSeries L zeta) g u =
      ∑' r : ℕ, q4001CanonicalRealPoisson (volume : Measure (AddCircle L))
        (transferSymbolCoefficient L zeta r) g u
  simp only [← q4005CanonicalBracketLeftCLM_apply]
  rw [transferSymbolSeries_fderiv_eq_tsum]
  exact (q4005CanonicalBracketLeftCLM L g u).map_tsum
    (summable_fderiv_transferSymbolCoefficient L zeta u)

/-- The separate transfer vacuum has zero bracket, while positive degrees
use exactly the physical coefficient polynomial; no vacuum operator equality
is assumed. -/
theorem q4005_transferSymbolCoefficient_firstPoissonKernel (zeta : ℂ) {p q : ℕ}
    (B : SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) q) (r : ℕ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    wickKernelPolynomial (volume : Measure (AddCircle L))
      (q4001FirstPoissonKernel (volume : Measure (AddCircle L))
        (transferCoefficientOperator L zeta r) B) u =
    q4001CanonicalRealPoisson (volume : Measure (AddCircle L))
      (transferSymbolCoefficient L zeta r)
      (wickKernelPolynomial (volume : Measure (AddCircle L)) B) u := by
  rw [q4001FirstPoissonKernel_realPoisson]
  by_cases hr : r = 0
  · subst r
    have hvac : transferSymbolCoefficient L zeta 0 =
        fun _ => transferVacuumScalar L zeta := by funext v; rfl
    rw [hvac, q4001_real_poisson_eq_wirtinger_pairings,
      q4001_input_gradient_zero, q4001_output_gradient_zero]
    simp only [inner_zero_left, inner_zero_right, sub_self, zero_div,
      q4001CanonicalRealPoisson, fderiv_const_apply, ContinuousLinearMap.zero_apply,
      mul_zero, add_zero, zero_mul]
  · have ht : transferSymbolCoefficient L zeta r =
        wickKernelPolynomial (volume : Measure (AddCircle L))
          (transferCoefficientOperator L zeta r) := by
      funext v
      simp only [transferSymbolCoefficient, if_neg hr]
    rw [ht]

/-- Actual canonical kernel symbols are absolutely summable at EVERY field,
with its squared norm as an internally chosen source mass bound. -/
theorem summable_transferPoissonKernelPolynomial (zeta : ℂ) {p q : ℕ}
    (B : SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) q)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    Summable (fun r : ℕ => ‖wickKernelPolynomial (volume : Measure (AddCircle L))
      (q4001FirstPoissonKernel (volume : Measure (AddCircle L))
        (transferCoefficientOperator L zeta r) B) u‖) := by
  have h := (transferPoissonSymbol_uniform_absolute L zeta (‖u‖ ^ 2) (sq_nonneg ‖u‖) p q B).1 u le_rfl
  simpa only [q4005_transferSymbolCoefficient_firstPoissonKernel] using h

/-- The actual canonical kernels quantized in Q4-005 have the full source
bracket as their symbol sum. This is the explicit symbol-consumption boundary
for calling the genuine operator series Wick({tau,b}). -/
theorem transferPoissonKernelSeries_symbol (zeta : ℂ) {p q : ℕ}
    (B : SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) q)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    (∑' r : ℕ, wickKernelPolynomial (volume : Measure (AddCircle L))
      (q4001FirstPoissonKernel (volume : Measure (AddCircle L))
        (transferCoefficientOperator L zeta r) B) u) =
      q4001CanonicalRealPoisson (volume : Measure (AddCircle L)) (transferSymbolSeries L zeta)
        (wickKernelPolynomial (volume : Measure (AddCircle L)) B) u := by
  let F : ℕ → ℂ := fun r => wickKernelPolynomial (volume : Measure (AddCircle L))
    (q4001FirstPoissonKernel (volume : Measure (AddCircle L))
      (transferCoefficientOperator L zeta r) B) u
  let G : ℕ → ℂ := fun r => q4001CanonicalRealPoisson (volume : Measure (AddCircle L))
    (transferSymbolCoefficient L zeta r)
    (wickKernelPolynomial (volume : Measure (AddCircle L)) B) u
  have habs : Summable (fun r => ‖F r‖) :=
    summable_transferPoissonKernelPolynomial L zeta B u
  have hpoint : ∀ r, F r = G r := fun r =>
    q4005_transferSymbolCoefficient_firstPoissonKernel L zeta B r u
  have hsum : (∑' r, F r) = ∑' r, G r := tsum_congr hpoint
  calc
    _ = ∑' r, G r := hsum
    _ = _ := (transferSymbolSeries_canonicalPoisson_eq_tsum L zeta B u).symm
end LiebLiniger.FixedPeriod.Quantum

end
