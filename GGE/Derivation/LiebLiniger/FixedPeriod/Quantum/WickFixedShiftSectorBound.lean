import LiebLiniger.FixedPeriod.Quantum.WickTransferContractionBound
import LiebLiniger.FixedPeriod.Quantum.SectorNormalization
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Whole Q4-002 actual fixed-shift source contraction sector bound. Source
unavailable orders j>r are set to zero BEFORE count/power algebra. For every
remaining order the physical output count is bounded by n+q, independently of
r. Both product orders and all zero/vacuum cases are retained. No source kernel
norm or sector estimate is an input premise. SOURCE ONLY / UNCOMPILED. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace LiebLiniger.FixedPeriod.Quantum
variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]

private theorem half_degree_power_sq (x : ℝ) (hx : 0 ≤ x) (a b : ℕ) :
    (x ^ (((a : ℝ) + (b : ℝ)) / 2)) ^ 2 = x ^ (a + b) := by
  calc
    _ = (x ^ (((a : ℝ) + (b : ℝ)) / 2)) ^ (2 : ℝ) :=
      (Real.rpow_natCast _ 2).symm
    _ = x ^ ((((a : ℝ) + (b : ℝ)) / 2) * 2) := (Real.rpow_mul hx _ _).symm
    _ = x ^ ((a + b : ℕ) : ℝ) := by congr 1; push_cast; ring
    _ = x ^ (a + b) := Real.rpow_natCast _ _

/-- The actual Q1-010 scalar coefficient is bounded using BOTH scaled particle
counts; factorials are bounded only after their source scaling is retained. -/
private theorem scaled_coefficient_le_count_bound (epsilon C : ℝ) (a b n m : ℕ)
    (hepsilon : 0 ≤ epsilon) (hC : 0 ≤ C)
    (hn : epsilon * (n : ℝ) ≤ C) (hm : epsilon * (m : ℝ) ≤ C) :
    epsilon ^ (((a : ℝ) + (b : ℝ)) / 2) *
        Real.sqrt ((n.descFactorial a : ℝ) * (m.descFactorial b : ℝ)) ≤
      C ^ (((a : ℝ) + (b : ℝ)) / 2) := by
  have hfirst : epsilon ^ a * (n.descFactorial a : ℝ) ≤ C ^ a :=
    (LLFPSectorCandidate.scaled_falling_le_power epsilon a n hepsilon).trans
      (pow_le_pow_left₀ (mul_nonneg hepsilon (Nat.cast_nonneg n)) hn a)
  have hsecond : epsilon ^ b * (m.descFactorial b : ℝ) ≤ C ^ b :=
    (LLFPSectorCandidate.scaled_falling_le_power epsilon b m hepsilon).trans
      (pow_le_pow_left₀ (mul_nonneg hepsilon (Nat.cast_nonneg m)) hm b)
  have hprod : (epsilon ^ a * (n.descFactorial a : ℝ)) *
        (epsilon ^ b * (m.descFactorial b : ℝ)) ≤ C ^ a * C ^ b :=
    mul_le_mul hfirst hsecond
      (mul_nonneg (pow_nonneg hepsilon _) (Nat.cast_nonneg _)) (pow_nonneg hC _)
  apply (sq_le_sq₀
    (mul_nonneg (Real.rpow_nonneg hepsilon _) (Real.sqrt_nonneg _))
    (Real.rpow_nonneg hC _)).mp
  calc
    _ = (epsilon ^ a * (n.descFactorial a : ℝ)) *
        (epsilon ^ b * (m.descFactorial b : ℝ)) := by
      rw [mul_pow, half_degree_power_sq epsilon hepsilon,
        Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)), pow_add]
      ring
    _ ≤ C ^ a * C ^ b := hprod
    _ = (C ^ (((a : ℝ) + (b : ℝ)) / 2)) ^ 2 := by
      rw [half_degree_power_sq C hC, pow_add]

/-- Genuine bounded-sector Wick estimate using only the two scaled counts.
The unavailable-input branch is handled by actual source Wick zero first. -/
theorem wickSectorMap_norm_le_count_bound (epsilon C : ℝ) (hepsilon : 0 < epsilon)
    (hC : 0 ≤ C) {a b : ℕ} (K : SymmetricSector μ a →L[ℂ] SymmetricSector μ b) (n : ℕ)
    (hn : epsilon * (n : ℝ) ≤ C) (hm : epsilon * ((n + b - a : ℕ) : ℝ) ≤ C) :
    ‖wickSectorMap μ epsilon K n‖ ≤ C ^ (((a : ℝ) + (b : ℝ)) / 2) * ‖K‖ := by
  by_cases ha : a ≤ n
  · exact (wickSectorMap_norm_le μ epsilon K hepsilon ha).trans
      (mul_le_mul_of_nonneg_right
        (scaled_coefficient_le_count_bound epsilon C a b n (n + b - a)
          hepsilon.le hC hn hm) (norm_nonneg K))
  · rw [wickSectorMap_of_lt μ epsilon K (Nat.lt_of_not_ge ha), ContinuousLinearMap.opNorm_zero]
    exact mul_nonneg (Real.rpow_nonneg hC _) (norm_nonneg K)

private theorem shifted_sector_bound (epsilon M0 : ℝ) (hepsilon : 0 < epsilon)
    (hepsilon_one : epsilon ≤ 1) (p q r j n : ℕ) (hj : j ≤ r)
    {a b : ℕ} (ha : a = r + p - j) (hb : b = r + q - j)
    (K : SymmetricSector μ a →L[ℂ] SymmetricSector μ b)
    (hmass : epsilon * (n : ℝ) ≤ M0) :
    ‖wickSectorMap μ epsilon K n‖ ≤
      (1 + M0 + (p : ℝ) + (q : ℝ)) ^ ((r : ℝ) + ((p : ℝ) + (q : ℝ)) / 2) * ‖K‖ := by
  let C : ℝ := 1 + M0 + (p : ℝ) + (q : ℝ)
  have hM0 : 0 ≤ M0 := (mul_nonneg hepsilon.le (Nat.cast_nonneg n)).trans hmass
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hC1 : 1 ≤ C := by dsimp only [C]; linarith only [hM0, hp0, hq0]
  have hC : 0 ≤ C := zero_le_one.trans hC1
  have hn : epsilon * (n : ℝ) ≤ C := hmass.trans (by
    dsimp only [C]; linarith only [hp0, hq0])
  have hout : n + b - a ≤ n + q := by omega
  have hm : epsilon * ((n + b - a : ℕ) : ℝ) ≤ C := by
    calc
      _ ≤ epsilon * ((n + q : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hout) hepsilon.le
      _ = epsilon * (n : ℝ) + epsilon * (q : ℝ) := by push_cast; ring
      _ ≤ M0 + (q : ℝ) := add_le_add hmass
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hepsilon_one (Nat.cast_nonneg q))
      _ ≤ C := by dsimp only [C]; linarith only [hp0]
  have hexp : ((a : ℝ) + (b : ℝ)) / 2 ≤ (r : ℝ) + ((p : ℝ) + (q : ℝ)) / 2 := by
    have hA : (a : ℝ) ≤ (r : ℝ) + (p : ℝ) := by exact_mod_cast (show a ≤ r + p by omega)
    have hB : (b : ℝ) ≤ (r : ℝ) + (q : ℝ) := by exact_mod_cast (show b ≤ r + q by omega)
    linarith
  exact (wickSectorMap_norm_le_count_bound μ epsilon C hepsilon hC K n hn hm).trans
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hC1 hexp) (norm_nonneg K))

/-- WHOLE actual source contraction sector bound, BOTH operator orders. The
constant base and target exponent have no growing output shift in r. All j are
retained: if j>r the actual source guarded kernels are zero, so no new j≤r
restriction is imposed. This includes all source degrees/vacuum/zero cases. -/
theorem transferContraction_wickSector_uniform_bound (epsilon M0 : ℝ)
    (hepsilon : 0 < epsilon) (hepsilon_one : epsilon ≤ 1) (p q r j n : ℕ)
    (A : SymmetricSector μ r →L[ℂ] SymmetricSector μ r)
    (B : SymmetricSector μ p →L[ℂ] SymmetricSector μ q)
    (hmass : epsilon * (n : ℝ) ≤ M0) :
    (‖wickSectorMap μ epsilon (sourceDerivativeContractionKernel μ A B j) n‖ ≤
      (1 + M0 + (p : ℝ) + (q : ℝ)) ^ ((r : ℝ) + ((p : ℝ) + (q : ℝ)) / 2) *
        ‖sourceDerivativeContractionKernel μ A B j‖) ∧
    (‖wickSectorMap μ epsilon (sourceDerivativeContractionKernel μ B A j) n‖ ≤
      (1 + M0 + (p : ℝ) + (q : ℝ)) ^ ((r : ℝ) + ((p : ℝ) + (q : ℝ)) / 2) *
        ‖sourceDerivativeContractionKernel μ B A j‖) := by
  by_cases hj : j ≤ r
  · exact ⟨shifted_sector_bound μ epsilon M0 hepsilon hepsilon_one p q r j n hj rfl rfl _ hmass,
      shifted_sector_bound μ epsilon M0 hepsilon hepsilon_one p q r j n hj
        (by omega) (by omega) _ hmass⟩
  · have hbefore : sourceDerivativeContractionKernel μ A B j = 0 :=
      sourceDerivativeContractionKernel_unavailable μ A B j (by omega)
    have hafter : sourceDerivativeContractionKernel μ B A j = 0 :=
      sourceDerivativeContractionKernel_unavailable μ B A j (by omega)
    rw [hbefore, hafter]
    constructor <;> simpa only [ContinuousLinearMap.opNorm_zero, mul_zero] using
      wickSectorMap_norm_le_coefficient μ epsilon (0 : SymmetricSector μ _ →L[ℂ] SymmetricSector μ _) n hepsilon.le

variable (L : ℝ) [Fact (0 < L)]

/-- Physical transfer consumer for the SAME actual coefficient operators and
original source contraction order. Full period/volume/r=0 conventions remain. -/
theorem physicalTransferContraction_wickSector_uniform_bound (zeta : ℂ)
    (epsilon M0 : ℝ) (hepsilon : 0 < epsilon) (hepsilon_one : epsilon ≤ 1)
    (p q r j n : ℕ)
    (B : SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) q)
    (hmass : epsilon * (n : ℝ) ≤ M0) :
    (‖wickSectorMap (volume : Measure (AddCircle L)) epsilon (transferContractionBefore L zeta r B j) n‖ ≤
      (1 + M0 + (p : ℝ) + (q : ℝ)) ^ ((r : ℝ) + ((p : ℝ) + (q : ℝ)) / 2) *
        ‖transferContractionBefore L zeta r B j‖) ∧
    (‖wickSectorMap (volume : Measure (AddCircle L)) epsilon (transferContractionAfter L zeta r B j) n‖ ≤
      (1 + M0 + (p : ℝ) + (q : ℝ)) ^ ((r : ℝ) + ((p : ℝ) + (q : ℝ)) / 2) *
        ‖transferContractionAfter L zeta r B j‖) :=
  transferContraction_wickSector_uniform_bound (volume : Measure (AddCircle L)) epsilon M0
    hepsilon hepsilon_one p q r j n (transferCoefficientOperator L zeta r) B hmass
end LiebLiniger.FixedPeriod.Quantum
