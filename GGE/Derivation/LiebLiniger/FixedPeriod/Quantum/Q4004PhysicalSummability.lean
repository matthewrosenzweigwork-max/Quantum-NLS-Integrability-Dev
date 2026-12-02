import LiebLiniger.FixedPeriod.Quantum.Q4004FirstSectorSymbolBound
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! Q4-004: actual Poisson terms, actual divided-commutator remainders and
classical canonical symbols have one epsilon/particle-independent summable
factorial majorant. Norms share the real carrier as particle sectors vary;
actual operator series are also proved absolutely summable at each fixed sector.
No topology or norm is assigned to the algebraic finite-particle direct sum.
SOURCE ONLY / UNCOMPILED. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped BigOperators Topology
namespace LiebLiniger.FixedPeriod.Quantum
variable (L : ℝ) [Fact (0 < L)]

/-- Literal source factorial envelope, including the two contraction orders
and finite higher-order count. Its coefficient is fixed before epsilon,n,r. -/
def transferCommutatorMajorant (zeta : ℂ) (M0 : ℝ) (p q : ℕ)
    (B : SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) q) (r : ℕ) : ℝ :=
  sourceCoefficientCommutatorConstant p q * ‖B‖ *
    (1 + M0 + (p : ℝ) + (q : ℝ)) ^ (((p : ℝ) + (q : ℝ)) / 2) *
    (2 * Real.exp (L * |zeta.im| / 2)) *
    factorialTransferBound (max p q) (L * (1 + M0 + (p : ℝ) + (q : ℝ))) r

theorem transferCommutatorMajorant_nonneg (zeta : ℂ) (M0 : ℝ) (hM0 : 0 ≤ M0)
    (p q : ℕ) (B : SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) q) (r : ℕ) :
    0 ≤ transferCommutatorMajorant L zeta M0 p q B r := by
  have hc := sourceCoefficientCommutatorConstant_pos p q
  have hL := (Fact.out : 0 < L).le
  unfold transferCommutatorMajorant
  exact mul_nonneg (by positivity)
    (factorialTransferBound_nonneg _ (by positivity) r)

/-- Original sqrt((2r)!) denominator, with c=L*(1+M0+p+q), not a substituted
weight or a strengthened source regularity assumption. -/
theorem summable_transferCommutatorMajorant (zeta : ℂ) (M0 : ℝ) (hM0 : 0 ≤ M0)
    (p q : ℕ) (B : SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) q) :
    Summable (transferCommutatorMajorant L zeta M0 p q B) := by
  have hL := (Fact.out : 0 < L).le
  exact (summable_factorial_transfer_bound
    (L * (1 + M0 + (p : ℝ) + (q : ℝ))) (by positivity) (max p q)).mul_left _

private theorem weighted_transferCoefficient_norm_le_majorant (zeta : ℂ)
    (M0 : ℝ) (hM0 : 0 ≤ M0) (p q r : ℕ)
    (B : SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) q) :
    sourceCoefficientCommutatorConstant p q * ‖B‖ * (1 + (r : ℝ)) ^ (max p q) *
      (1 + M0 + (p : ℝ) + (q : ℝ)) ^ ((r : ℝ) + ((p : ℝ) + (q : ℝ)) / 2) *
        ‖transferCoefficientOperator L zeta r‖ ≤ transferCommutatorMajorant L zeta M0 p q B r := by
  have hC : 0 < 1 + M0 + (p : ℝ) + (q : ℝ) := by positivity
  have hc := sourceCoefficientCommutatorConstant_pos p q
  calc
    _ ≤ sourceCoefficientCommutatorConstant p q * ‖B‖ * (1 + (r : ℝ)) ^ (max p q) *
        (1 + M0 + (p : ℝ) + (q : ℝ)) ^ ((r : ℝ) + ((p : ℝ) + (q : ℝ)) / 2) *
        (2 * Real.exp (L * |zeta.im| / 2) * L ^ r / Real.sqrt ((2 * r).factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left (norm_transferCoefficientOperator_le_factorial L zeta r) (by positivity)
    _ = _ := by
      unfold transferCommutatorMajorant factorialTransferBound
      rw [Real.rpow_add hC, Real.rpow_natCast, mul_pow]
      ring

private theorem first_constant_le (p q : ℕ) :
    2 * transferContractionConstant p q ≤ sourceCoefficientCommutatorConstant p q := by
  have hC := (transferContractionConstant_pos p q).le
  have hd : (1 : ℝ) ≤ ((max p q + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ max p q + 2 by omega)
  unfold sourceCoefficientCommutatorConstant
  calc
    _ = 2 * 1 * transferContractionConstant p q := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by norm_num)) hC

/-- Actual first Poisson sector terms are dominated for all allowed epsilon,n
by the SAME scalar sequence, including all unavailable input/output branches. -/
theorem transferPoissonSector_norm_le_majorant (zeta : ℂ)
    (epsilon M0 : ℝ) (hepsilon : 0 < epsilon) (hepsilon_one : epsilon ≤ 1)
    (p q r n ell : ℕ)
    (B : SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) q)
    (hmass : epsilon * (n : ℝ) ≤ M0) :
    ‖sourceWickSectorBlock (volume : Measure (AddCircle L)) epsilon
      (q4001FirstPoissonKernel (volume : Measure (AddCircle L))
        (transferCoefficientOperator L zeta r) B) n ell‖ ≤
      transferCommutatorMajorant L zeta M0 p q B r := by
  have hM0 : 0 ≤ M0 := (mul_nonneg hepsilon.le (Nat.cast_nonneg n)).trans hmass
  calc
    _ ≤ 2 * transferContractionConstant p q * ‖B‖ * (1 + (r : ℝ)) ^ (max p q) *
        (1 + M0 + (p : ℝ) + (q : ℝ)) ^ ((r : ℝ) + ((p : ℝ) + (q : ℝ)) / 2) *
          ‖transferCoefficientOperator L zeta r‖ :=
      transferCanonicalPoissonSector_norm_le L zeta epsilon M0 hepsilon hepsilon_one p q r n ell B hmass
    _ ≤ sourceCoefficientCommutatorConstant p q * ‖B‖ * (1 + (r : ℝ)) ^ (max p q) *
        (1 + M0 + (p : ℝ) + (q : ℝ)) ^ ((r : ℝ) + ((p : ℝ) + (q : ℝ)) / 2) *
          ‖transferCoefficientOperator L zeta r‖ := by
      gcongr
      exact first_constant_le p q
    _ ≤ _ := weighted_transferCoefficient_norm_le_majorant L zeta M0 hM0 p q r B

/-- Actual classical canonical Poisson symbols have the SAME envelope on the
source mass ball; no physical derivative moment is assumed. -/
theorem transferPoissonSymbol_norm_le_majorant (zeta : ℂ) (M0 : ℝ) (hM0 : 0 ≤ M0)
    (p q r : ℕ)
    (B : SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) q)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (hu : ‖u‖ ^ 2 ≤ M0) :
    ‖q4001CanonicalRealPoisson (volume : Measure (AddCircle L)) (transferSymbolCoefficient L zeta r)
        (wickKernelPolynomial (volume : Measure (AddCircle L)) B) u‖ ≤
      transferCommutatorMajorant L zeta M0 p q B r := by
  calc
    _ ≤ 2 * transferContractionConstant p q * ‖B‖ * (1 + (r : ℝ)) ^ (max p q) *
        (1 + M0 + (p : ℝ) + (q : ℝ)) ^ ((r : ℝ) + ((p : ℝ) + (q : ℝ)) / 2) *
          ‖transferCoefficientOperator L zeta r‖ :=
      transferCanonicalPoissonSymbol_norm_le L zeta M0 hM0 p q r B u hu
    _ ≤ sourceCoefficientCommutatorConstant p q * ‖B‖ * (1 + (r : ℝ)) ^ (max p q) *
        (1 + M0 + (p : ℝ) + (q : ℝ)) ^ ((r : ℝ) + ((p : ℝ) + (q : ℝ)) / 2) *
          ‖transferCoefficientOperator L zeta r‖ := by
      gcongr
      exact first_constant_le p q
    _ ≤ _ := weighted_transferCoefficient_norm_le_majorant L zeta M0 hM0 p q r B

/-- The actual coefficient error is bounded by epsilon TIMES the summable
majorant, uniformly in epsilon,n before any series or tail is converted. -/
theorem transferDividedCommutatorSector_norm_le_epsilon_majorant (zeta : ℂ)
    (epsilon M0 : ℝ) (hepsilon : 0 < epsilon) (hepsilon_one : epsilon ≤ 1)
    (p q r n : ℕ)
    (B : SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) q) (hB : IsCompactOperator B)
    (hmass : epsilon * (n : ℝ) ≤ M0) :
    ‖sourceCoefficientDividedCommutatorSector (volume : Measure (AddCircle L)) epsilon
      (transferCoefficientOperator L zeta r) B n (n + q - p)‖ ≤
      epsilon * transferCommutatorMajorant L zeta M0 p q B r := by
  have hM0 : 0 ≤ M0 := (mul_nonneg hepsilon.le (Nat.cast_nonneg n)).trans hmass
  calc
    _ ≤ epsilon * sourceCoefficientCommutatorConstant p q * ‖B‖ * (1 + (r : ℝ)) ^ (max p q) *
        (1 + M0 + (p : ℝ) + (q : ℝ)) ^ ((r : ℝ) + ((p : ℝ) + (q : ℝ)) / 2) *
          ‖transferCoefficientOperator L zeta r‖ :=
      transferCoefficientDividedCommutatorSector_norm_le L zeta epsilon M0 hepsilon hepsilon_one p q r n B hB hmass
    _ = epsilon * (sourceCoefficientCommutatorConstant p q * ‖B‖ * (1 + (r : ℝ)) ^ (max p q) *
        (1 + M0 + (p : ℝ) + (q : ℝ)) ^ ((r : ℝ) + ((p : ℝ) + (q : ℝ)) / 2) *
          ‖transferCoefficientOperator L zeta r‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (weighted_transferCoefficient_norm_le_majorant L zeta M0 hM0 p q r B) hepsilon.le

/-- Normalized remainders retain one epsilon-independent summable envelope.
The inverse is used only after epsilon>0, and its cancellation is explicit. -/
theorem transferNormalizedRemainder_norm_le_majorant (zeta : ℂ)
    (epsilon M0 : ℝ) (hepsilon : 0 < epsilon) (hepsilon_one : epsilon ≤ 1)
    (p q r n : ℕ)
    (B : SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) q) (hB : IsCompactOperator B)
    (hmass : epsilon * (n : ℝ) ≤ M0) :
    ‖epsilon⁻¹ • sourceCoefficientDividedCommutatorSector (volume : Measure (AddCircle L)) epsilon
      (transferCoefficientOperator L zeta r) B n (n + q - p)‖ ≤
      transferCommutatorMajorant L zeta M0 p q B r := by
  calc
    _ ≤ ‖epsilon⁻¹‖ * ‖sourceCoefficientDividedCommutatorSector
        (volume : Measure (AddCircle L)) epsilon
        (transferCoefficientOperator L zeta r) B n (n + q - p)‖ :=
      ContinuousLinearMap.opNorm_smul_le _ _
    _ = epsilon⁻¹ * ‖sourceCoefficientDividedCommutatorSector
        (volume : Measure (AddCircle L)) epsilon
        (transferCoefficientOperator L zeta r) B n (n + q - p)‖ := by
      rw [Real.norm_eq_abs, abs_inv, abs_of_pos hepsilon]
    _ ≤ epsilon⁻¹ * (epsilon * transferCommutatorMajorant L zeta M0 p q B r) :=
      mul_le_mul_of_nonneg_left
        (transferDividedCommutatorSector_norm_le_epsilon_majorant L zeta epsilon M0
          hepsilon hepsilon_one p q r n B hB hmass) (inv_nonneg.mpr hepsilon.le)
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hepsilon), one_mul]

/-- WHOLE quantum source summability and epsilon remainder estimate at each
fixed complete sector. Compact B is internally realized for the source finite
coordinate polynomial in the corollary below. All actual infinite sums are
used only after absolute summability has been established. -/
theorem transferPoisson_remainder_absolutely_summable (zeta : ℂ)
    (epsilon M0 : ℝ) (hepsilon : 0 < epsilon) (hepsilon_one : epsilon ≤ 1)
    (p q n : ℕ)
    (B : SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) q) (hB : IsCompactOperator B)
    (hmass : epsilon * (n : ℝ) ≤ M0) :
    (Summable (fun r : ℕ => ‖sourceWickSectorBlock (volume : Measure (AddCircle L)) epsilon
        (q4001FirstPoissonKernel (volume : Measure (AddCircle L))
          (transferCoefficientOperator L zeta r) B) n (n + q - p)‖)) ∧
    (Summable (fun r : ℕ => ‖epsilon⁻¹ •
      sourceCoefficientDividedCommutatorSector (volume : Measure (AddCircle L)) epsilon
        (transferCoefficientOperator L zeta r) B n (n + q - p)‖)) ∧
    (∑' r : ℕ, ‖sourceCoefficientDividedCommutatorSector (volume : Measure (AddCircle L)) epsilon
        (transferCoefficientOperator L zeta r) B n (n + q - p)‖) ≤
      epsilon * (∑' r : ℕ, transferCommutatorMajorant L zeta M0 p q B r) := by
  have hM0 : 0 ≤ M0 := (mul_nonneg hepsilon.le (Nat.cast_nonneg n)).trans hmass
  have hm := summable_transferCommutatorMajorant L zeta M0 hM0 p q B
  have hpois : Summable (fun r : ℕ => ‖sourceWickSectorBlock (volume : Measure (AddCircle L)) epsilon
      (q4001FirstPoissonKernel (volume : Measure (AddCircle L))
        (transferCoefficientOperator L zeta r) B) n (n + q - p)‖) :=
    Summable.of_nonneg_of_le
      (fun r => ContinuousLinearMap.opNorm_nonneg (sourceWickSectorBlock
        (volume : Measure (AddCircle L)) epsilon
        (q4001FirstPoissonKernel (volume : Measure (AddCircle L))
          (transferCoefficientOperator L zeta r) B) n (n + q - p)))
      (fun r => transferPoissonSector_norm_le_majorant L zeta epsilon M0
        hepsilon hepsilon_one p q r n (n + q - p) B hmass) hm
  have hrem : Summable (fun r : ℕ => ‖epsilon⁻¹ •
      sourceCoefficientDividedCommutatorSector (volume : Measure (AddCircle L)) epsilon
        (transferCoefficientOperator L zeta r) B n (n + q - p)‖) :=
    Summable.of_nonneg_of_le
      (fun r => ContinuousLinearMap.opNorm_nonneg (epsilon⁻¹ •
        sourceCoefficientDividedCommutatorSector (volume : Measure (AddCircle L)) epsilon
          (transferCoefficientOperator L zeta r) B n (n + q - p)))
      (fun r => transferNormalizedRemainder_norm_le_majorant L zeta epsilon M0
        hepsilon hepsilon_one p q r n B hB hmass) hm
  have herr : Summable (fun r : ℕ => ‖sourceCoefficientDividedCommutatorSector
      (volume : Measure (AddCircle L)) epsilon (transferCoefficientOperator L zeta r) B n (n + q - p)‖) :=
    Summable.of_nonneg_of_le
      (fun r => ContinuousLinearMap.opNorm_nonneg (sourceCoefficientDividedCommutatorSector
        (volume : Measure (AddCircle L)) epsilon (transferCoefficientOperator L zeta r) B n (n + q - p)))
      (fun r => transferDividedCommutatorSector_norm_le_epsilon_majorant L zeta epsilon M0
        hepsilon hepsilon_one p q r n B hB hmass) (hm.mul_left epsilon)
  refine ⟨hpois, hrem, ?_⟩
  calc
    _ ≤ ∑' r : ℕ, epsilon * transferCommutatorMajorant L zeta M0 p q B r :=
      herr.tsum_le_tsum (fun r => transferDividedCommutatorSector_norm_le_epsilon_majorant L zeta epsilon M0
        hepsilon hepsilon_one p q r n B hB hmass) (hm.mul_left epsilon)
    _ = _ := tsum_mul_left

/-- Norm-summability implies summability in the same complete operator
space; specialize only after the carrier is fixed. -/
private theorem q4004_clm_summable_of_norm {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (f : ℕ → (E →L[ℂ] F)) (hf : Summable (fun r => ‖f r‖)) : Summable f :=
  hf.of_norm

/-- The norm-summability already proved above yields actual operator-series
summability in the complete fixed-sector spaces, for both source terms. -/
theorem transferPoisson_remainder_operator_summable (zeta : ℂ)
    (epsilon M0 : ℝ) (hepsilon : 0 < epsilon) (hepsilon_one : epsilon ≤ 1)
    (p q n : ℕ)
    (B : SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) q) (hB : IsCompactOperator B)
    (hmass : epsilon * (n : ℝ) ≤ M0) :
    (Summable (fun r : ℕ => sourceWickSectorBlock (volume : Measure (AddCircle L)) epsilon
        (q4001FirstPoissonKernel (volume : Measure (AddCircle L))
          (transferCoefficientOperator L zeta r) B) n (n + q - p))) ∧
    (Summable (fun r : ℕ => epsilon⁻¹ •
      sourceCoefficientDividedCommutatorSector (volume : Measure (AddCircle L)) epsilon
        (transferCoefficientOperator L zeta r) B n (n + q - p))) := by
  have h := transferPoisson_remainder_absolutely_summable L zeta epsilon M0
    hepsilon hepsilon_one p q n B hB hmass
  let F : ℕ → (SymmetricSector (volume : Measure (AddCircle L)) n →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) (n + q - p)) := fun r =>
    sourceWickSectorBlock (volume : Measure (AddCircle L)) epsilon
      (q4001FirstPoissonKernel (volume : Measure (AddCircle L))
        (transferCoefficientOperator L zeta r) B) n (n + q - p)
  let G : ℕ → (SymmetricSector (volume : Measure (AddCircle L)) n →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) (n + q - p)) := fun r =>
    epsilon⁻¹ • sourceCoefficientDividedCommutatorSector
      (volume : Measure (AddCircle L)) epsilon (transferCoefficientOperator L zeta r) B n (n + q - p)
  have hF : Summable (fun r => ‖F r‖) := h.1
  have hG : Summable (fun r => ‖G r‖) := h.2.1
  change Summable F ∧ Summable G
  exact ⟨q4004_clm_summable_of_norm F hF, q4004_clm_summable_of_norm G hG⟩

/-- Uniform absolute convergence of actual Poisson terms and epsilon-normalized
actual remainders as epsilon,n vary. Only the scalar norms use one carrier;
the actual operator spaces retain their specified n-to-(n+q-p) sectors. -/
theorem transferPoisson_remainder_uniform_absolute (zeta : ℂ) (M0 : ℝ) (hM0 : 0 ≤ M0)
    (p q : ℕ)
    (B : SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) q) (hB : IsCompactOperator B) :
    TendstoUniformlyOn
      (fun R (en : ℝ × ℕ) => ∑ r ∈ Finset.range R,
        ‖sourceWickSectorBlock (volume : Measure (AddCircle L)) en.1
          (q4001FirstPoissonKernel (volume : Measure (AddCircle L))
            (transferCoefficientOperator L zeta r) B) en.2 (en.2 + q - p)‖)
      (fun en => ∑' r : ℕ, ‖sourceWickSectorBlock (volume : Measure (AddCircle L)) en.1
          (q4001FirstPoissonKernel (volume : Measure (AddCircle L))
            (transferCoefficientOperator L zeta r) B) en.2 (en.2 + q - p)‖)
      atTop {en | 0 < en.1 ∧ en.1 ≤ 1 ∧ en.1 * (en.2 : ℝ) ≤ M0} ∧
    TendstoUniformlyOn
      (fun R (en : ℝ × ℕ) => ∑ r ∈ Finset.range R,
        ‖en.1⁻¹ • sourceCoefficientDividedCommutatorSector (volume : Measure (AddCircle L)) en.1
          (transferCoefficientOperator L zeta r) B en.2 (en.2 + q - p)‖)
      (fun en => ∑' r : ℕ, ‖en.1⁻¹ •
        sourceCoefficientDividedCommutatorSector (volume : Measure (AddCircle L)) en.1
          (transferCoefficientOperator L zeta r) B en.2 (en.2 + q - p)‖)
      atTop {en | 0 < en.1 ∧ en.1 ≤ 1 ∧ en.1 * (en.2 : ℝ) ≤ M0} := by
  have hm := summable_transferCommutatorMajorant L zeta M0 hM0 p q B
  constructor
  · apply tendstoUniformlyOn_tsum_nat hm
    intro r en hen
    rw [Real.norm_eq_abs]
    rw [abs_of_nonneg (ContinuousLinearMap.opNorm_nonneg
      (sourceWickSectorBlock (volume : Measure (AddCircle L)) en.1
        (q4001FirstPoissonKernel (volume : Measure (AddCircle L))
          (transferCoefficientOperator L zeta r) B) en.2 (en.2 + q - p)))]
    exact transferPoissonSector_norm_le_majorant L zeta en.1 M0 hen.1 hen.2.1 p q r en.2
      (en.2 + q - p) B hen.2.2
  · apply tendstoUniformlyOn_tsum_nat hm
    intro r en hen
    rw [Real.norm_eq_abs]
    rw [abs_of_nonneg (ContinuousLinearMap.opNorm_nonneg
      (en.1⁻¹ • sourceCoefficientDividedCommutatorSector (volume : Measure (AddCircle L)) en.1
        (transferCoefficientOperator L zeta r) B en.2 (en.2 + q - p)))]
    exact transferNormalizedRemainder_norm_le_majorant L zeta en.1 M0 hen.1 hen.2.1
      p q r en.2 B hB hen.2.2

/-- Actual canonical classical Poisson symbol series is absolutely summable
and uniformly convergent on the ORIGINAL squared-norm mass ball. -/
theorem transferPoissonSymbol_uniform_absolute (zeta : ℂ) (M0 : ℝ) (hM0 : 0 ≤ M0)
    (p q : ℕ)
    (B : SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) q) :
    (∀ u : Lp ℂ 2 (volume : Measure (AddCircle L)), ‖u‖ ^ 2 ≤ M0 →
      Summable (fun r : ℕ => ‖q4001CanonicalRealPoisson (volume : Measure (AddCircle L)) (transferSymbolCoefficient L zeta r)
        (wickKernelPolynomial (volume : Measure (AddCircle L)) B) u‖)) ∧
    TendstoUniformlyOn
      (fun R u => ∑ r ∈ Finset.range R, q4001CanonicalRealPoisson (volume : Measure (AddCircle L)) (transferSymbolCoefficient L zeta r)
        (wickKernelPolynomial (volume : Measure (AddCircle L)) B) u)
      (fun u => ∑' r : ℕ, q4001CanonicalRealPoisson (volume : Measure (AddCircle L)) (transferSymbolCoefficient L zeta r)
        (wickKernelPolynomial (volume : Measure (AddCircle L)) B) u)
      atTop {u | ‖u‖ ^ 2 ≤ M0} := by
  have hm := summable_transferCommutatorMajorant L zeta M0 hM0 p q B
  constructor
  · intro u hu
    exact Summable.of_nonneg_of_le (fun r => norm_nonneg _)
      (fun r => transferPoissonSymbol_norm_le_majorant L zeta M0 hM0 p q r B u hu) hm
  · exact tendstoUniformlyOn_tsum_nat hm
      (fun r u hu => transferPoissonSymbol_norm_le_majorant L zeta M0 hM0 p q r B u hu)

/-- Source finite-mode realization: the actual compressed kernel supplies
compactness, so the whole quantum uniform absolute convergence statement has
no unproved compactness or target summability premise. -/
theorem finiteModeTransferPoisson_remainder_uniform_absolute (zeta : ℂ)
    (M0 : ℝ) (hM0 : 0 ≤ M0) {d : ℕ}
    (e : Fin d → Lp ℂ 2 (volume : Measure (AddCircle L))) (he : Orthonormal ℂ e)
    (p q : ℕ)
    (B0 : SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) q) :
    let B := ((finiteModeSymmetricSpace (volume : Measure (AddCircle L)) e q).starProjection.comp B0).comp
      (finiteModeSymmetricSpace (volume : Measure (AddCircle L)) e p).starProjection
    ∃ m : ℕ → ℝ, Summable m ∧ (∀ r, 0 ≤ m r) ∧
      (∀ (epsilon : ℝ) (n : ℕ), 0 < epsilon → epsilon ≤ 1 → epsilon * (n : ℝ) ≤ M0 →
        ∀ r, ‖sourceWickSectorBlock (volume : Measure (AddCircle L)) epsilon
          (q4001FirstPoissonKernel (volume : Measure (AddCircle L))
            (transferCoefficientOperator L zeta r) B) n (n + q - p)‖ ≤ m r ∧
          ‖epsilon⁻¹ • sourceCoefficientDividedCommutatorSector (volume : Measure (AddCircle L)) epsilon
            (transferCoefficientOperator L zeta r) B n (n + q - p)‖ ≤ m r) ∧
      (∀ u, ‖u‖ ^ 2 ≤ M0 → ∀ r,
        ‖q4001CanonicalRealPoisson (volume : Measure (AddCircle L)) (transferSymbolCoefficient L zeta r)
          (wickKernelPolynomial (volume : Measure (AddCircle L)) B) u‖ ≤ m r) := by
  dsimp only
  let B := ((finiteModeSymmetricSpace (volume : Measure (AddCircle L)) e q).starProjection.comp B0).comp
    (finiteModeSymmetricSpace (volume : Measure (AddCircle L)) e p).starProjection
  have hB := finiteModeKernelCompression_isCompact _ e he p q B0
  refine ⟨transferCommutatorMajorant L zeta M0 p q B,
    summable_transferCommutatorMajorant L zeta M0 hM0 p q B,
    transferCommutatorMajorant_nonneg L zeta M0 hM0 p q B, ?_, ?_⟩
  · intro epsilon n hepsilon hepsilon_one hmass r
    exact ⟨transferPoissonSector_norm_le_majorant L zeta epsilon M0 hepsilon hepsilon_one
      p q r n (n + q - p) B hmass,
      transferNormalizedRemainder_norm_le_majorant L zeta epsilon M0 hepsilon hepsilon_one
        p q r n B hB hmass⟩
  · intro u hu r
    exact transferPoissonSymbol_norm_le_majorant L zeta M0 hM0 p q r B u hu
end LiebLiniger.FixedPeriod.Quantum

end
