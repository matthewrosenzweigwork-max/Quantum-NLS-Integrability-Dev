import LiebLiniger.FixedPeriod.Quantum.Q4003CoefficientRemainder
import LiebLiniger.FixedPeriod.Quantum.WickFixedShiftSectorBound
import LiebLiniger.FixedPeriod.Quantum.TransferCoefficientTheorem
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

/-! Whole Q4-003 actual one-coefficient commutator error bound. The normed
operator is the ACTUAL divided commutator minus the ACTUAL canonical Poisson
quantization; its higher-contraction identity is earned upstream. Both actual
source contraction orders are bounded before summing, retaining epsilon from
j>=2. Compact transfer A and finite-mode B are internally realized at the final
source-facing endpoints. SOURCE ONLY / UNCOMPILED. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace LiebLiniger.FixedPeriod.Quantum
variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]

/-- Every actual bounded source block is controlled by its literal Wick sector
map; an equality-index cast preserves norm and other output blocks are zero. -/
theorem norm_sourceWickSectorBlock_le (epsilon : ℝ) {p q : ℕ}
    (A : SymmetricSector μ p →L[ℂ] SymmetricSector μ q) (n ell : ℕ) :
    ‖sourceWickSectorBlock μ epsilon A n ell‖ ≤ ‖wickSectorMap μ epsilon A n‖ := by
  by_cases h : n + q - p = ell
  · simp only [sourceWickSectorBlock, dif_pos h]
    exact le_of_eq (ContinuousLinearMap.opNorm_linearIsometryEquiv_comp
      (symmetricSectorCast μ h) (wickSectorMap μ epsilon A n))
  · simp only [sourceWickSectorBlock, dif_neg h, ContinuousLinearMap.opNorm_zero]
    exact norm_nonneg (wickSectorMap μ epsilon A n)

@[simp] theorem sourceWickSectorBlock_zero (epsilon : ℝ) (p q n ell : ℕ) :
    sourceWickSectorBlock μ epsilon (0 : SymmetricSector μ p →L[ℂ] SymmetricSector μ q) n ell = 0 := by
  have hz : wickSectorMap μ epsilon (0 : SymmetricSector μ p →L[ℂ] SymmetricSector μ q) n = 0 := by
    have hker0 : (0 : ℂ) • (0 : SymmetricSector μ p →L[ℂ] SymmetricSector μ q) = 0 := by
      apply ContinuousLinearMap.ext
      intro x
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.zero_apply, zero_smul]
    have hs := wickSectorMap_smul_sourceKernel μ epsilon
      (0 : SymmetricSector μ p →L[ℂ] SymmetricSector μ q) (0 : ℂ) n
    rw [hker0] at hs
    apply ContinuousLinearMap.ext
    intro x
    have hx := congrArg (fun T : SymmetricSector μ n →L[ℂ] SymmetricSector μ (n + q - p) => T x) hs
    simpa only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.zero_apply, zero_smul] using hx
  by_cases h : n + q - p = ell
  · simp only [sourceWickSectorBlock, dif_pos h, hz, ContinuousLinearMap.comp_zero]
  · simp only [sourceWickSectorBlock, dif_neg h]

/-- The actual divided higher coefficient retains epsilon. The true factorial
normalization is controlled only after proving j!>=1; no zero-denominator or
formal asymptotic convention is used. -/
theorem norm_divided_higher_coefficient_le (epsilon : ℝ) (hepsilon : 0 < epsilon)
    (hepsilon_one : epsilon ≤ 1) (j : ℕ) (hj : 2 ≤ j) :
    ‖(-Complex.I) * ((epsilon : ℂ) ^ (j - 1) / (j.factorial : ℂ))‖ ≤ epsilon := by
  rw [norm_mul, norm_neg, Complex.norm_I, one_mul, norm_div, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg hepsilon.le, Complex.norm_natCast]
  have hfac : 1 ≤ (j.factorial : ℝ) := by
    have hnat : 1 ≤ j.factorial := by have hh := Nat.factorial_pos j; omega
    exact_mod_cast hnat
  have hfacpos : 0 < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have hpow : epsilon ^ (j - 1) ≤ epsilon := by
    simpa only [pow_one] using pow_le_pow_of_le_one hepsilon.le hepsilon_one (show 1 ≤ j - 1 by omega)
  have hdiv : epsilon ^ (j - 1) / (j.factorial : ℝ) ≤ epsilon ^ (j - 1) := by
    apply (div_le_iff₀ hfacpos).mpr
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hfac (pow_nonneg hepsilon.le (j - 1))
  exact hdiv.trans hpow

/-- Source constant is fixed from p,q BEFORE spectral/transfer/particle/epsilon
parameters. The two orders and finite contraction count are both included. -/
def sourceCoefficientCommutatorConstant (p q : ℕ) : ℝ :=
  2 * ((max p q + 2 : ℕ) : ℝ) * transferContractionConstant p q

theorem sourceCoefficientCommutatorConstant_pos (p q : ℕ) :
    0 < sourceCoefficientCommutatorConstant p q := by
  have hc := transferContractionConstant_pos p q
  unfold sourceCoefficientCommutatorConstant
  positivity

/-- A genuine finite physical coordinate compression is compact. Its output
projection factors through the actual finite-dimensional mode tensor space;
no compactness premise or matrix-kernel representation is assumed. -/
theorem finiteModeKernelCompression_isCompact {d : ℕ}
    (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e) (p q : ℕ)
    (B : SymmetricSector μ p →L[ℂ] SymmetricSector μ q) :
    IsCompactOperator (((finiteModeSymmetricSpace μ e q).starProjection.comp B).comp
      (finiteModeSymmetricSpace μ e p).starProjection) := by
  haveI : FiniteDimensional ℂ (finiteModeSymmetricSpace μ e q) := by
    rw [finiteModeSymmetricSpace_eq_wordSpace μ e he]
    infer_instance
  have hproj : IsCompactOperator (finiteModeSymmetricSpace μ e q).starProjection :=
    (isCompactOperator_of_locallyCompactSpace_dom
      (finiteModeSymmetricSpace μ e q).orthogonalProjectionOnto).clm_comp
        (finiteModeSymmetricSpace μ e q).subtypeL
  exact hproj.comp_clm (B.comp (finiteModeSymmetricSpace μ e p).starProjection)

/-- A finite sum of norm-bounded terms, isolated over the same normed
additive carrier so dependent physical terms are not unfolded in the sum. -/
private theorem q4003_norm_sum_card_le {E : Type*} [NormedAddCommGroup E]
    (s : Finset ℕ) (F : ℕ → E) (c : ℝ) (hc : 0 ≤ c) (k : ℕ)
    (hcard : s.card ≤ k) (hterm : ∀ j ∈ s, ‖F j‖ ≤ c) :
    ‖∑ j ∈ s, F j‖ ≤ (k : ℝ) * c := by
  calc
    _ ≤ ∑ j ∈ s, ‖F j‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ s, c := Finset.sum_le_sum hterm
    _ = (s.card : ℝ) * c := by simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (k : ℝ) * c := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hc

variable (L : ℝ) [Fact (0 < L)]

/-- Actual finite higher-source remainder bound, before replacing it by the
actual divided commutator. No compactness of B is needed for this finite norm
estimate. The TRUE first-order subtraction identity is used separately below. -/
theorem transferCoefficientHigherSectorRemainder_norm_le (zeta : ℂ)
    (epsilon M0 : ℝ) (hepsilon : 0 < epsilon) (hepsilon_one : epsilon ≤ 1)
    (p q r n ell : ℕ)
    (B : SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) q)
    (hmass : epsilon * (n : ℝ) ≤ M0) :
    ‖sourceCoefficientHigherSectorRemainder (volume : Measure (AddCircle L)) epsilon
      (transferCoefficientOperator L zeta r) B n ell‖ ≤
      epsilon * sourceCoefficientCommutatorConstant p q * ‖B‖ * (1 + (r : ℝ)) ^ (max p q) *
        (1 + M0 + (p : ℝ) + (q : ℝ)) ^ ((r : ℝ) + ((p : ℝ) + (q : ℝ)) / 2) *
          ‖transferCoefficientOperator L zeta r‖ := by
  let d := max p q
  let P : ℝ := (1 + M0 + (p : ℝ) + (q : ℝ)) ^ ((r : ℝ) + ((p : ℝ) + (q : ℝ)) / 2)
  let T : ℝ := transferContractionConstant p q * (1 + (r : ℝ)) ^ d *
    ‖transferCoefficientOperator L zeta r‖ * ‖B‖
  have hM0 : 0 ≤ M0 := (mul_nonneg hepsilon.le (Nat.cast_nonneg n)).trans hmass
  have hbase : 0 ≤ 1 + M0 + (p : ℝ) + (q : ℝ) := by
    linarith [(show (0 : ℝ) ≤ (p : ℝ) from Nat.cast_nonneg p),
      (show (0 : ℝ) ≤ (q : ℝ) from Nat.cast_nonneg q)]
  have hP : 0 ≤ P := Real.rpow_nonneg hbase _
  have hC := transferContractionConstant_pos p q
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  have hcommon : 0 ≤ 2 * epsilon * P * T := by positivity
  have hterm (j : ℕ) (hj : j ∈ sourceHigherContractionOrders p q) :
      ‖((-Complex.I) * ((epsilon : ℂ) ^ (j - 1) / (j.factorial : ℂ))) •
        (sourceWickSectorBlock (volume : Measure (AddCircle L)) epsilon
            (sourceDerivativeContractionKernel (volume : Measure (AddCircle L))
              (transferCoefficientOperator L zeta r) B j) n ell -
          sourceWickSectorBlock (volume : Measure (AddCircle L)) epsilon
            (sourceDerivativeContractionKernel (volume : Measure (AddCircle L))
              B (transferCoefficientOperator L zeta r) j) n ell)‖ ≤ 2 * epsilon * P * T := by
    by_cases hjd : j ≤ d
    · have hj2 := ((mem_sourceHigherContractionOrders p q j).mp hj).1
      have hc := norm_divided_higher_coefficient_le epsilon hepsilon hepsilon_one j hj2
      have hk := transferContraction_polynomial_bound L zeta r j B hjd
      have hs := physicalTransferContraction_wickSector_uniform_bound L zeta epsilon M0
        hepsilon hepsilon_one p q r j n B hmass
      have hb : ‖sourceWickSectorBlock (volume : Measure (AddCircle L)) epsilon
          (sourceDerivativeContractionKernel (volume : Measure (AddCircle L))
            (transferCoefficientOperator L zeta r) B j) n ell‖ ≤ P * T :=
        ((norm_sourceWickSectorBlock_le _ epsilon _ n ell).trans hs.1).trans
          (mul_le_mul_of_nonneg_left hk.1 hP)
      have ha : ‖sourceWickSectorBlock (volume : Measure (AddCircle L)) epsilon
          (sourceDerivativeContractionKernel (volume : Measure (AddCircle L))
            B (transferCoefficientOperator L zeta r) j) n ell‖ ≤ P * T :=
        ((norm_sourceWickSectorBlock_le _ epsilon _ n ell).trans hs.2).trans
          (mul_le_mul_of_nonneg_left hk.2 hP)
      have hsub_nonneg : 0 ≤ ‖sourceWickSectorBlock (volume : Measure (AddCircle L)) epsilon
          (sourceDerivativeContractionKernel (volume : Measure (AddCircle L))
            (transferCoefficientOperator L zeta r) B j) n ell -
          sourceWickSectorBlock (volume : Measure (AddCircle L)) epsilon
          (sourceDerivativeContractionKernel (volume : Measure (AddCircle L))
            B (transferCoefficientOperator L zeta r) j) n ell‖ :=
        ContinuousLinearMap.opNorm_nonneg _
      have htriangle : ‖sourceWickSectorBlock (volume : Measure (AddCircle L)) epsilon
          (sourceDerivativeContractionKernel (volume : Measure (AddCircle L))
            (transferCoefficientOperator L zeta r) B j) n ell -
          sourceWickSectorBlock (volume : Measure (AddCircle L)) epsilon
          (sourceDerivativeContractionKernel (volume : Measure (AddCircle L))
            B (transferCoefficientOperator L zeta r) j) n ell‖ ≤
          ‖sourceWickSectorBlock (volume : Measure (AddCircle L)) epsilon
            (sourceDerivativeContractionKernel (volume : Measure (AddCircle L))
              (transferCoefficientOperator L zeta r) B j) n ell‖ +
          ‖sourceWickSectorBlock (volume : Measure (AddCircle L)) epsilon
            (sourceDerivativeContractionKernel (volume : Measure (AddCircle L))
              B (transferCoefficientOperator L zeta r) j) n ell‖ := by
        let U : SymmetricSector (volume : Measure (AddCircle L)) n →L[ℂ]
            SymmetricSector (volume : Measure (AddCircle L)) ell :=
          sourceWickSectorBlock (volume : Measure (AddCircle L)) epsilon
            (sourceDerivativeContractionKernel (volume : Measure (AddCircle L))
              (transferCoefficientOperator L zeta r) B j) n ell
        let V : SymmetricSector (volume : Measure (AddCircle L)) n →L[ℂ]
            SymmetricSector (volume : Measure (AddCircle L)) ell :=
          sourceWickSectorBlock (volume : Measure (AddCircle L)) epsilon
            (sourceDerivativeContractionKernel (volume : Measure (AddCircle L))
              B (transferCoefficientOperator L zeta r) j) n ell
        change ‖U - V‖ ≤ ‖U‖ + ‖V‖
        have huv : U - V = U + -V := by
          apply ContinuousLinearMap.ext
          intro x
          simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
            ContinuousLinearMap.neg_apply, sub_eq_add_neg]
        calc
          ‖U - V‖ = ‖U + -V‖ := congrArg
            (fun T : SymmetricSector (volume : Measure (AddCircle L)) n →L[ℂ]
              SymmetricSector (volume : Measure (AddCircle L)) ell => ‖T‖) huv
          _ ≤ ‖U‖ + ‖-V‖ := ContinuousLinearMap.opNorm_add_le U (-V)
          _ = ‖U‖ + ‖V‖ := by rw [ContinuousLinearMap.opNorm_neg]
      calc
        _ ≤ ‖(-Complex.I) * ((epsilon : ℂ) ^ (j - 1) / (j.factorial : ℂ))‖ *
            ‖sourceWickSectorBlock (volume : Measure (AddCircle L)) epsilon
                (sourceDerivativeContractionKernel (volume : Measure (AddCircle L))
                  (transferCoefficientOperator L zeta r) B j) n ell -
              sourceWickSectorBlock (volume : Measure (AddCircle L)) epsilon
                (sourceDerivativeContractionKernel (volume : Measure (AddCircle L))
                  B (transferCoefficientOperator L zeta r) j) n ell‖ :=
          ContinuousLinearMap.opNorm_smul_le _ _
        _ ≤ epsilon *
            (‖sourceWickSectorBlock (volume : Measure (AddCircle L)) epsilon
                (sourceDerivativeContractionKernel (volume : Measure (AddCircle L))
                  (transferCoefficientOperator L zeta r) B j) n ell‖ +
              ‖sourceWickSectorBlock (volume : Measure (AddCircle L)) epsilon
                (sourceDerivativeContractionKernel (volume : Measure (AddCircle L))
                  B (transferCoefficientOperator L zeta r) j) n ell‖) :=
          mul_le_mul hc htriangle hsub_nonneg hepsilon.le
        _ ≤ epsilon * (P * T + P * T) :=
          mul_le_mul_of_nonneg_left (add_le_add hb ha) hepsilon.le
        _ = _ := by ring
    · have hp := Nat.le_max_left p q
      have hq := Nat.le_max_right p q
      have hz1 := sourceDerivativeContractionKernel_unavailable (volume : Measure (AddCircle L))
        (transferCoefficientOperator L zeta r) B j (by dsimp only [d] at hjd; omega)
      have hz2 := sourceDerivativeContractionKernel_unavailable (volume : Measure (AddCircle L))
        B (transferCoefficientOperator L zeta r) j (by dsimp only [d] at hjd; omega)
      rw [hz1, hz2, sourceWickSectorBlock_zero, sourceWickSectorBlock_zero]
      let Z : SymmetricSector (volume : Measure (AddCircle L)) n →L[ℂ]
          SymmetricSector (volume : Measure (AddCircle L)) ell := 0
      change ‖((-Complex.I) * ((epsilon : ℂ) ^ (j - 1) / (j.factorial : ℂ))) • (Z - Z)‖ ≤ _
      have hzz : Z - Z = 0 := by
        apply ContinuousLinearMap.ext
        intro x
        simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.zero_apply, sub_self]
      rw [hzz]
      have hzero : ((-Complex.I) * ((epsilon : ℂ) ^ (j - 1) / (j.factorial : ℂ))) • Z = 0 := by
        apply ContinuousLinearMap.ext
        intro x
        simp only [Z, ContinuousLinearMap.smul_apply, ContinuousLinearMap.zero_apply, smul_zero]
      change ‖((-Complex.I) * ((epsilon : ℂ) ^ (j - 1) / (j.factorial : ℂ))) • Z‖ ≤ _
      rw [hzero, ContinuousLinearMap.opNorm_zero]
      exact hcommon
  have hcard : (sourceHigherContractionOrders p q).card ≤ d + 2 := by
    calc
      _ ≤ (Finset.range (d + 2)).card := Finset.card_le_card (by
        intro j hj
        exact (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).2)
      _ = _ := Finset.card_range _
  let F : ℕ → (SymmetricSector (volume : Measure (AddCircle L)) n →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) ell) := fun j =>
    ((-Complex.I) * ((epsilon : ℂ) ^ (j - 1) / (j.factorial : ℂ))) •
      (sourceWickSectorBlock (volume : Measure (AddCircle L)) epsilon
        (sourceDerivativeContractionKernel (volume : Measure (AddCircle L))
          (transferCoefficientOperator L zeta r) B j) n ell -
       sourceWickSectorBlock (volume : Measure (AddCircle L)) epsilon
        (sourceDerivativeContractionKernel (volume : Measure (AddCircle L))
          B (transferCoefficientOperator L zeta r) j) n ell)
  have hsum : ‖∑ j ∈ sourceHigherContractionOrders p q, F j‖ ≤
      ((d + 2 : ℕ) : ℝ) * (2 * epsilon * P * T) :=
    q4003_norm_sum_card_le (sourceHigherContractionOrders p q) F
      (2 * epsilon * P * T) hcommon (d + 2) hcard hterm
  change ‖∑ j ∈ sourceHigherContractionOrders p q, F j‖ ≤ _
  calc
    _ ≤ ((d + 2 : ℕ) : ℝ) * (2 * epsilon * P * T) := hsum
    _ = _ := by dsimp only [P, T, d, sourceCoefficientCommutatorConstant]; push_cast; ring

/-- The ACTUAL divided transfer-coefficient commutator error has the source
O(epsilon) bound. Transfer compactness is internally earned by its concrete
integral kernel; compact B is an ordinary intermediate input, realized for the
source finite-mode polynomial at the final endpoint below. -/
theorem transferCoefficientDividedCommutatorSector_norm_le (zeta : ℂ)
    (epsilon M0 : ℝ) (hepsilon : 0 < epsilon) (hepsilon_one : epsilon ≤ 1)
    (p q r n : ℕ)
    (B : SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) q) (hB : IsCompactOperator B)
    (hmass : epsilon * (n : ℝ) ≤ M0) :
    ‖sourceCoefficientDividedCommutatorSector (volume : Measure (AddCircle L)) epsilon
      (transferCoefficientOperator L zeta r) B n (n + q - p)‖ ≤
      epsilon * sourceCoefficientCommutatorConstant p q * ‖B‖ * (1 + (r : ℝ)) ^ (max p q) *
        (1 + M0 + (p : ℝ) + (q : ℝ)) ^ ((r : ℝ) + ((p : ℝ) + (q : ℝ)) / 2) *
          ‖transferCoefficientOperator L zeta r‖ := by
  rw [compactCoefficient_dividedCommutatorSector_eq_higher L epsilon hepsilon p q r n (n + q - p)
    (transferCoefficientOperator L zeta r) B (transferCoefficientOperator_isCompact L zeta r) hB]
  exact transferCoefficientHigherSectorRemainder_norm_le L zeta epsilon M0 hepsilon hepsilon_one
    p q r n (n + q - p) B hmass

/-- WHOLE source Q4-003 for every actual finite-mode homogeneous polynomial
kernel, without any compactness or remainder-bound premise. The source finite
coordinate compression and concrete transfer kernel supply those facts. Its
physical output sector is EXACTLY n+q-p, independent of r. -/
theorem finiteModeTransferCoefficient_commutator_remainder_bound (zeta : ℂ)
    (epsilon M0 : ℝ) (hepsilon : 0 < epsilon) (hepsilon_one : epsilon ≤ 1)
    {d : ℕ} (e : Fin d → Lp ℂ 2 (volume : Measure (AddCircle L))) (he : Orthonormal ℂ e)
    (p q r n : ℕ)
    (B0 : SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) q)
    (hmass : epsilon * (n : ℝ) ≤ M0) :
    let B := ((finiteModeSymmetricSpace (volume : Measure (AddCircle L)) e q).starProjection.comp B0).comp
      (finiteModeSymmetricSpace (volume : Measure (AddCircle L)) e p).starProjection
    ‖sourceCoefficientDividedCommutatorSector (volume : Measure (AddCircle L)) epsilon
      (transferCoefficientOperator L zeta r) B n (n + q - p)‖ ≤
      epsilon * sourceCoefficientCommutatorConstant p q * ‖B‖ * (1 + (r : ℝ)) ^ (max p q) *
        (1 + M0 + (p : ℝ) + (q : ℝ)) ^ ((r : ℝ) + ((p : ℝ) + (q : ℝ)) / 2) *
          ‖transferCoefficientOperator L zeta r‖ := by
  dsimp only
  exact transferCoefficientDividedCommutatorSector_norm_le L zeta epsilon M0 hepsilon hepsilon_one
    p q r n _ (finiteModeKernelCompression_isCompact _ e he p q B0) hmass
end LiebLiniger.FixedPeriod.Quantum

end
