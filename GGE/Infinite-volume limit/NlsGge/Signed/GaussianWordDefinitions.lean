import NlsGge.Signed.PeriodicGaussian
import NlsGge.Hierarchy.Positive.Definitions

/-!
# DEF-GAUSSIAN-WORD-SECTORS: production definitions (preview, pending independent review)

Definitions and elementary lemmas copied verbatim from

Bridge theorems that need the Gaussian word-sector characterization live in
`NlsGge/Signed/GaussianWordBridge.lean`.
-/

open MeasureTheory
open scoped ENNReal Topology

noncomputable section
namespace NlsGge.Signed.Periodic

/-! ### DEF-GAUSSIAN-WORD-SECTORS: covariance measures on the physical lattice
`ξ_n = physicalFrequency L n = 2πn/L`.  `S` is the real reference precision function.  Weights are
`ENNReal.ofReal (1/(L S(ξ_n)))`, exact for `L > 0`, `S > 0` (the source domain); outside it the
formulas are total and carry no meaning. -/

/-- `σ_{L,N} = L⁻¹ ∑_{|n|≤N} S(ξ_n)⁻¹ δ_{ξ_n}`, a finite positive (non-normalized) Borel
measure on ℝ; the zero mode `n = 0` is included once. -/
def covarianceMeasure (S : ℝ → ℝ) (L : ℝ) (N : ℕ) : Measure ℝ :=
  ∑ n ∈ NlsGge.Pilot.symmetricModes N,
    ENNReal.ofReal (1 / (L * S (physicalFrequency L n))) • Measure.dirac (physicalFrequency L n)

/-- `b_{L,N} = |·|_# σ_{L,N}` (image of `σ_{L,N}` under `x ↦ |x|`). -/
def absoluteCovarianceMeasure (S : ℝ → ℝ) (L : ℝ) (N : ℕ) : Measure ℝ :=
  (covarianceMeasure S L N).map (fun x : ℝ => |x|)

/-- `b_L = δ_0/(L S(0)) + (2/L) ∑_{n≥1} δ_{2πn/L}/S(2πn/L)`; the zero atom occurs once and
the series is the `Measure.sum` over `n = m+1`, `m : ℕ`.  Finiteness is a theorem obligation
under the source lower bound on `S`. -/
def halfLineCovarianceMeasure (S : ℝ → ℝ) (L : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 / (L * S 0)) • Measure.dirac 0 +
    Measure.sum (fun m : ℕ =>
      ENNReal.ofReal (2 / (L * S (physicalFrequency L ((m : ℤ) + 1)))) •
        Measure.dirac (physicalFrequency L ((m : ℤ) + 1)))

/-- `M_{d,L} = ∫_0^∞ x^d db_L(x)` as an extended nonnegative integral (natural power, so
`0^0 = 1`); finiteness is a theorem obligation. -/
def covarianceMoment (S : ℝ → ℝ) (L : ℝ) (d : ℕ) : ℝ≥0∞ :=
  ∫⁻ x in Set.Ici (0 : ℝ), ENNReal.ofReal (x ^ d) ∂(halfLineCovarianceMeasure S L)

/-- The source-facing real value of `M_{d,L}`, guarded: it can be formed only from a proof
`covarianceMoment S L d < ⊤` (produced by `covarianceMoment_lt_top` under the source lower bound).
No unguarded real moment is exported. -/
def covarianceMomentRealOf {S : ℝ → ℝ} {L : ℝ} {d : ℕ} (_hfin : covarianceMoment S L d < ⊤) : ℝ :=
  (covarianceMoment S L d).toReal

/-! ### Gaussian word sectors -/

/-- The finite Gaussian field `U_{L,N} = P_N U` evaluated at coordinates `z` (the DEF-GAUSSIAN
`fourierCoordinateLaw S L` supplies the coordinate law, `z_n = g_n/√S(ξ_n)` already scaled). -/
def gaussianWordField (L : ℝ) (N : ℕ) (z : ℤ → ℂ) : ℝ → ℂ := fourierPartial L N z

/-- `ε ↦ L⁻¹ 𝔼 Q_{2n,L}(ε U_{L,N})` with `Q_{2n,L} = periodCharge n L`
(DEF-GRADED-CHARGES, `ρ_{2n} = ∑_{m=1}^{n+1}|F_{n,m}|²`), real `ε`, expectation under the
proper-complex Gaussian coordinate law. -/
def expectedScaledCharge (S : ℝ → ℝ) (L : ℝ) (N n : ℕ) (ε : ℝ) : ℝ :=
  L⁻¹ * ∫ z, NlsGge.Hierarchy.Positive.periodCharge n L
      (fun x => (ε : ℂ) * gaussianWordField L N z x) ∂(fourierCoordinateLaw S L)

/-- The `m`-th Taylor coefficient at `0` of a real function: `g^{(m)}(0)/m!`.  For a polynomial
`g(ε) = ∑ a_i ε^i` this is `a_m` (`taylorCoefficient_polynomial`). -/
def taylorCoefficient (g : ℝ → ℝ) (m : ℕ) : ℝ := iteratedDeriv m g 0 / (m.factorial : ℝ)

/-- `T_{n,k}` : the coefficient of `ε^{2k+2}` in `L⁻¹ 𝔼 Q_{2n,L}(ε U_{L,N})`.  Polynomiality in `ε`
(finiteness of the expansion) and the identities `∑_{k≤n} T_{n,k} = L⁻¹𝔼Q_{2n,L}(U_{L,N})`,
`T_{n,0} = ∫ξ^{2n}dσ_{L,N}` are theorem obligations, not definitions. -/
def wordSectorCoefficient (S : ℝ → ℝ) (L : ℝ) (N n k : ℕ) : ℝ :=
  taylorCoefficient (expectedScaledCharge S L N n) (2 * k + 2)

/-! ### Elementary checked properties -/

theorem physicalFrequency_zero (L : ℝ) : physicalFrequency L 0 = 0 := by
  simp [physicalFrequency]

instance covarianceMeasure_finite (S : ℝ → ℝ) (L : ℝ) (N : ℕ) :
    IsFiniteMeasure (covarianceMeasure S L N) := by
  refine ⟨?_⟩
  unfold covarianceMeasure
  rw [Measure.finsetSum_apply]
  refine ENNReal.sum_lt_top.2 fun n _ => ?_
  simp

instance absoluteCovarianceMeasure_finite (S : ℝ → ℝ) (L : ℝ) (N : ℕ) :
    IsFiniteMeasure (absoluteCovarianceMeasure S L N) := by
  unfold absoluteCovarianceMeasure
  infer_instance

theorem iteratedDeriv_polynomial_eval (P : Polynomial ℝ) (m : ℕ) :
    iteratedDeriv m (fun ε : ℝ => P.eval ε) =
      fun ε => ((Polynomial.derivative)^[m] P).eval ε := by
  induction m generalizing P with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply]
    have : deriv (fun ε : ℝ => P.eval ε) = fun ε => (Polynomial.derivative P).eval ε := by
      ext ε; exact Polynomial.deriv P
    rw [this, ih]

/-- Sanity check of the Taylor-coefficient reading of "coefficient of `ε^m`". -/
theorem taylorCoefficient_polynomial (P : Polynomial ℝ) (m : ℕ) :
    taylorCoefficient (fun ε => P.eval ε) m = P.coeff m := by
  unfold taylorCoefficient
  rw [iteratedDeriv_polynomial_eval]
  show Polynomial.eval 0 ((Polynomial.derivative)^[m] P) / (m.factorial : ℝ) = P.coeff m
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative]
  simp [Nat.descFactorial_self, nsmul_eq_mul]
  field_simp

end NlsGge.Signed.Periodic
