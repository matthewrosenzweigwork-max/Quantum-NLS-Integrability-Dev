import LiebLiniger.FixedPeriod.Quantum.Q4003CoefficientBound
import LiebLiniger.FixedPeriod.Quantum.TransferSymbolSeries

/-! Actual first Poisson contraction bounds in the two source carriers used by
Q4-004: bounded physical sector maps and classical symbols on the mass ball.
Every operator/symbol is bound to the SAME actual canonical Poisson kernel.
SOURCE ONLY / UNCOMPILED. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped BigOperators InnerProductSpace
namespace LiebLiniger.FixedPeriod.Quantum
variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]

local instance q4004FiniteParticleAddCommGroup : AddCommGroup (SourceFiniteParticleSpace μ) := by
  unfold SourceFiniteParticleSpace DirectSum
  infer_instance

/-- The actual canonical bracket quantization identity also holds as an
identity of the bounded complete-sector blocks, including absent sectors. -/
theorem q4001FirstPoissonKernel_sectorBlock (epsilon : ℝ) {p q r s : ℕ}
    (A : SymmetricSector μ p →L[ℂ] SymmetricSector μ q)
    (B : SymmetricSector μ r →L[ℂ] SymmetricSector μ s) (n ell : ℕ) :
    sourceWickSectorBlock μ epsilon (q4001FirstPoissonKernel μ A B) n ell =
      (-Complex.I) •
        (sourceWickSectorBlock μ epsilon (sourceDerivativeContractionKernel μ A B 1) n ell -
          sourceWickSectorBlock μ epsilon (sourceDerivativeContractionKernel μ B A 1) n ell) := by
  let K := sourceDerivativeContractionKernel μ A B 1
  let K' := (symmetricSectorCast μ (show s + q - 1 = q + s - 1 by omega)).toLinearIsometry.toContinuousLinearMap ∘L
    sourceDerivativeContractionKernel μ B A 1 ∘L
    (symmetricSectorCast μ (show p + r - 1 = r + p - 1 by omega)).toLinearIsometry.toContinuousLinearMap
  have hsub : sourceFiniteParticleWick μ epsilon (K - K') =
      sourceFiniteParticleWick μ epsilon K - sourceFiniteParticleWick μ epsilon K' :=
    map_sub (sourceFiniteParticleWickKernelLinearMap μ epsilon (p + r - 1) (q + s - 1)) K K'
  have hcast : sourceFiniteParticleWick μ epsilon K' =
      sourceFiniteParticleWick μ epsilon (sourceDerivativeContractionKernel μ B A 1) :=
    sourceFiniteParticleWick_indexCast μ epsilon _ _ _
  have hquant : sourceFiniteParticleWick μ epsilon (q4001FirstPoissonKernel μ A B) =
      (-Complex.I) • (sourceFiniteParticleWick μ epsilon K -
        sourceFiniteParticleWick μ epsilon (sourceDerivativeContractionKernel μ B A 1)) := by
    change sourceFiniteParticleWick μ epsilon ((1 / Complex.I) • (K - K')) = _
    rw [sourceFiniteParticleWick_smul_kernel, hsub, hcast]
    simp only [one_div, Complex.inv_I]
  apply ContinuousLinearMap.ext
  intro v
  rw [sourceWickSectorBlock_apply_component, hquant]
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, map_smul, map_sub,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    sourceWickSectorBlock_apply_component]
  rfl

/-- The true source polynomial satisfies the homogeneous norm bound on its
actual completed symmetric tensor carrier. All zero degrees are retained. -/
theorem norm_wickKernelPolynomial_le_norm_mul_power {a b : ℕ}
    (K : SymmetricSector μ a →L[ℂ] SymmetricSector μ b) (u : Lp ℂ 2 μ) :
    ‖wickKernelPolynomial μ K u‖ ≤ ‖K‖ * ‖u‖ ^ (a + b) := by
  have ht (k : ℕ) : ‖pureSymmetricTensor μ k u‖ ≤ ‖u‖ ^ k := by
    simpa only [symmetricTensorContinuousMultilinear_diagonal, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin] using
        norm_symmetricTensorContinuousMultilinear_apply_le μ k (fun _ => u)
  calc
    _ ≤ ‖pureSymmetricTensor μ b u‖ * ‖K (pureSymmetricTensor μ a u)‖ := norm_inner_le_norm _ _
    _ ≤ ‖u‖ ^ b * (‖K‖ * ‖u‖ ^ a) :=
      mul_le_mul (ht b) ((K.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (ht a) (norm_nonneg K))) (norm_nonneg _) (pow_nonneg (norm_nonneg u) b)
    _ = _ := by rw [pow_add]; ring

/-- A squared-norm mass constraint controls the actual homogeneous polynomial
without assuming a moment or a derivative bound. -/
theorem norm_wickKernelPolynomial_le_mass_power {a b : ℕ}
    (K : SymmetricSector μ a →L[ℂ] SymmetricSector μ b) (C : ℝ) (hC : 0 < C)
    (u : Lp ℂ 2 μ) (hu : ‖u‖ ^ 2 ≤ C) :
    ‖wickKernelPolynomial μ K u‖ ≤ ‖K‖ * C ^ (((a : ℝ) + (b : ℝ)) / 2) := by
  have hnorm : ‖u‖ ≤ Real.sqrt C := Real.le_sqrt_of_sq_le hu
  have hpower : (Real.sqrt C) ^ (a + b) = C ^ (((a : ℝ) + (b : ℝ)) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hC.le]
    congr 1
    push_cast
    ring
  exact (norm_wickKernelPolynomial_le_norm_mul_power μ K u).trans
    (mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (norm_nonneg u) hnorm (a + b)).trans_eq hpower) (norm_nonneg K))

variable (L : ℝ) [Fact (0 < L)]

/-- First-contraction source bound in actual bounded fixed-output sectors.
The d=0 branch is earned from unavailable source derivative slots. -/
theorem transferCanonicalPoissonSector_norm_le (zeta : ℂ)
    (epsilon M0 : ℝ) (hepsilon : 0 < epsilon) (hepsilon_one : epsilon ≤ 1)
    (p q r n ell : ℕ)
    (B : SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) q)
    (hmass : epsilon * (n : ℝ) ≤ M0) :
    ‖sourceWickSectorBlock (volume : Measure (AddCircle L)) epsilon
      (q4001FirstPoissonKernel (volume : Measure (AddCircle L))
        (transferCoefficientOperator L zeta r) B) n ell‖ ≤
      2 * transferContractionConstant p q * ‖B‖ * (1 + (r : ℝ)) ^ (max p q) *
        (1 + M0 + (p : ℝ) + (q : ℝ)) ^ ((r : ℝ) + ((p : ℝ) + (q : ℝ)) / 2) *
          ‖transferCoefficientOperator L zeta r‖ := by
  let P : ℝ := (1 + M0 + (p : ℝ) + (q : ℝ)) ^ ((r : ℝ) + ((p : ℝ) + (q : ℝ)) / 2)
  let T : ℝ := transferContractionConstant p q * (1 + (r : ℝ)) ^ (max p q) *
    ‖transferCoefficientOperator L zeta r‖ * ‖B‖
  have hM0 : 0 ≤ M0 := (mul_nonneg hepsilon.le (Nat.cast_nonneg n)).trans hmass
  have hP : 0 ≤ P := Real.rpow_nonneg (by positivity) _
  have hC := transferContractionConstant_pos p q
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  rw [q4001FirstPoissonKernel_sectorBlock]
  let U : SymmetricSector (volume : Measure (AddCircle L)) n →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) ell :=
    sourceWickSectorBlock (volume : Measure (AddCircle L)) epsilon
      (transferContractionBefore L zeta r B 1) n ell
  let V : SymmetricSector (volume : Measure (AddCircle L)) n →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) ell :=
    sourceWickSectorBlock (volume : Measure (AddCircle L)) epsilon
      (transferContractionAfter L zeta r B 1) n ell
  change ‖(-Complex.I) • (U - V)‖ ≤ _
  have hsmul : ‖(-Complex.I) • (U - V)‖ ≤ ‖U - V‖ := by
    calc
      _ ≤ ‖-Complex.I‖ * ‖U - V‖ := ContinuousLinearMap.opNorm_smul_le _ _
      _ = _ := by rw [norm_neg, Complex.norm_I, one_mul]
  by_cases hd : 1 ≤ max p q
  · have hk := transferContraction_polynomial_bound L zeta r 1 B hd
    have hs := physicalTransferContraction_wickSector_uniform_bound L zeta epsilon M0
      hepsilon hepsilon_one p q r 1 n B hmass
    have hb : ‖sourceWickSectorBlock (volume : Measure (AddCircle L)) epsilon
        (transferContractionBefore L zeta r B 1) n ell‖ ≤ P * T :=
      ((norm_sourceWickSectorBlock_le _ epsilon _ n ell).trans hs.1).trans
        (mul_le_mul_of_nonneg_left hk.1 hP)
    have ha : ‖sourceWickSectorBlock (volume : Measure (AddCircle L)) epsilon
        (transferContractionAfter L zeta r B 1) n ell‖ ≤ P * T :=
      ((norm_sourceWickSectorBlock_le _ epsilon _ n ell).trans hs.2).trans
        (mul_le_mul_of_nonneg_left hk.2 hP)
    have huv : U - V = U + -V := by
      apply ContinuousLinearMap.ext
      intro x
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.neg_apply, sub_eq_add_neg]
    calc
      _ ≤ ‖U - V‖ := hsmul
      _ = ‖U + -V‖ := congrArg (fun T : SymmetricSector (volume : Measure (AddCircle L)) n →L[ℂ]
          SymmetricSector (volume : Measure (AddCircle L)) ell => ‖T‖) huv
      _ ≤ ‖U‖ + ‖-V‖ := ContinuousLinearMap.opNorm_add_le U (-V)
      _ = ‖U‖ + ‖V‖ := by rw [ContinuousLinearMap.opNorm_neg]
      _ ≤ P * T + P * T := add_le_add hb ha
      _ = _ := by dsimp only [P, T]; ring
  · have hz1 := sourceDerivativeContractionKernel_unavailable (volume : Measure (AddCircle L))
      (transferCoefficientOperator L zeta r) B 1 (by omega)
    have hz2 := sourceDerivativeContractionKernel_unavailable (volume : Measure (AddCircle L))
      B (transferCoefficientOperator L zeta r) 1 (by omega)
    have hU : U = 0 := by dsimp only [U, transferContractionBefore]; rw [hz1, sourceWickSectorBlock_zero]
    have hV : V = 0 := by dsimp only [V, transferContractionAfter]; rw [hz2, sourceWickSectorBlock_zero]
    have hzero : U - V = 0 := by
      apply ContinuousLinearMap.ext
      intro x
      rw [hU, hV]
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.zero_apply, sub_self]
    rw [hzero]
    have hscalarzero : (-Complex.I) • (0 : SymmetricSector (volume : Measure (AddCircle L)) n →L[ℂ]
        SymmetricSector (volume : Measure (AddCircle L)) ell) = 0 := by
      apply ContinuousLinearMap.ext
      intro x
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.zero_apply, smul_zero]
    rw [hscalarzero, ContinuousLinearMap.opNorm_zero]
    positivity

/-- Classical Poisson symbols obey the SAME fixed-mass factorial envelope as
the quantum first contractions. This is the actual canonical real bracket,
not an algebraic placeholder or an assumed derivative estimate. -/
theorem transferCanonicalPoissonSymbol_norm_le (zeta : ℂ) (M0 : ℝ) (hM0 : 0 ≤ M0)
    (p q r : ℕ)
    (B : SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) q)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (hu : ‖u‖ ^ 2 ≤ M0) :
    ‖q4001CanonicalRealPoisson (volume : Measure (AddCircle L)) (transferSymbolCoefficient L zeta r)
        (wickKernelPolynomial (volume : Measure (AddCircle L)) B) u‖ ≤
      2 * transferContractionConstant p q * ‖B‖ * (1 + (r : ℝ)) ^ (max p q) *
        (1 + M0 + (p : ℝ) + (q : ℝ)) ^ ((r : ℝ) + ((p : ℝ) + (q : ℝ)) / 2) *
          ‖transferCoefficientOperator L zeta r‖ := by
  let C : ℝ := 1 + M0 + (p : ℝ) + (q : ℝ)
  let P : ℝ := C ^ ((r : ℝ) + ((p : ℝ) + (q : ℝ)) / 2)
  let T : ℝ := transferContractionConstant p q * (1 + (r : ℝ)) ^ (max p q) *
    ‖transferCoefficientOperator L zeta r‖ * ‖B‖
  have hC1 : 1 ≤ C := by dsimp only [C]; linarith [(show (0 : ℝ) ≤ (p : ℝ) from Nat.cast_nonneg p),
      (show (0 : ℝ) ≤ (q : ℝ) from Nat.cast_nonneg q)]
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  have hP : 0 ≤ P := Real.rpow_nonneg hCpos.le _
  have hnorm : ‖u‖ ^ 2 ≤ C := hu.trans (by dsimp only [C]; linarith [(show (0 : ℝ) ≤ (p : ℝ) from Nat.cast_nonneg p),
      (show (0 : ℝ) ≤ (q : ℝ) from Nat.cast_nonneg q)])
  have hpoly {a b : ℕ} (K : SymmetricSector (volume : Measure (AddCircle L)) a →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) b)
      (ha : a ≤ r + p) (hb : b ≤ r + q) :
      ‖wickKernelPolynomial (volume : Measure (AddCircle L)) K u‖ ≤ P * ‖K‖ := by
    have hexp : ((a : ℝ) + (b : ℝ)) / 2 ≤ (r : ℝ) + ((p : ℝ) + (q : ℝ)) / 2 := by
      have hA : (a : ℝ) ≤ (r : ℝ) + (p : ℝ) := by exact_mod_cast ha
      have hB : (b : ℝ) ≤ (r : ℝ) + (q : ℝ) := by exact_mod_cast hb
      linarith
    calc
      _ ≤ ‖K‖ * C ^ (((a : ℝ) + (b : ℝ)) / 2) :=
        norm_wickKernelPolynomial_le_mass_power _ K C hCpos u hnorm
      _ ≤ ‖K‖ * P := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hC1 hexp) (norm_nonneg K)
      _ = _ := mul_comm _ _
  have hsymbol : q4001CanonicalRealPoisson (volume : Measure (AddCircle L))
      (transferSymbolCoefficient L zeta r)
      (wickKernelPolynomial (volume : Measure (AddCircle L)) B) u =
      (wickKernelPolynomial (volume : Measure (AddCircle L))
          (transferContractionBefore L zeta r B 1) u -
        wickKernelPolynomial (volume : Measure (AddCircle L))
          (transferContractionAfter L zeta r B 1) u) / Complex.I := by
    by_cases hr : r = 0
    · subst r
      have hbefore := sourceDerivativeContractionKernel_unavailable
        (volume : Measure (AddCircle L)) (transferCoefficientOperator L zeta 0) B 1 (by simp)
      have hafter := sourceDerivativeContractionKernel_unavailable
        (volume : Measure (AddCircle L)) B (transferCoefficientOperator L zeta 0) 1 (by simp)
      have hvac : transferSymbolCoefficient L zeta 0 =
          fun _ => transferVacuumScalar L zeta := by funext v; rfl
      rw [hvac]
      simp only [q4001CanonicalRealPoisson, fderiv_const_apply, ContinuousLinearMap.zero_apply,
        mul_zero, add_zero, zero_mul, transferContractionBefore, transferContractionAfter,
        hbefore, hafter, wickKernelPolynomial, inner_zero_right, sub_self, zero_div]
    · have ht : transferSymbolCoefficient L zeta r =
          wickKernelPolynomial (volume : Measure (AddCircle L))
            (transferCoefficientOperator L zeta r) := by
        funext v
        simp only [transferSymbolCoefficient, if_neg hr]
      rw [ht]
      exact (q4001_first_source_contraction_eq_real_poisson
        (volume : Measure (AddCircle L)) (transferCoefficientOperator L zeta r) B u).symm
  rw [hsymbol, div_eq_mul_inv, Complex.inv_I, norm_mul, norm_neg, Complex.norm_I, mul_one]
  by_cases hd : 1 ≤ max p q
  · have hk := transferContraction_polynomial_bound L zeta r 1 B hd
    have hbefore := (hpoly (transferContractionBefore L zeta r B 1) (by omega) (by omega)).trans
      (mul_le_mul_of_nonneg_left hk.1 hP)
    have hafter := (hpoly (transferContractionAfter L zeta r B 1) (by omega) (by omega)).trans
      (mul_le_mul_of_nonneg_left hk.2 hP)
    calc
      _ ≤ ‖wickKernelPolynomial (volume : Measure (AddCircle L)) (transferContractionBefore L zeta r B 1) u‖ +
          ‖wickKernelPolynomial (volume : Measure (AddCircle L)) (transferContractionAfter L zeta r B 1) u‖ := norm_sub_le _ _
      _ ≤ P * T + P * T := add_le_add hbefore hafter
      _ = _ := by dsimp only [P, T, C]; ring
  · have hz1 := sourceDerivativeContractionKernel_unavailable (volume : Measure (AddCircle L))
      (transferCoefficientOperator L zeta r) B 1 (by omega)
    have hz2 := sourceDerivativeContractionKernel_unavailable (volume : Measure (AddCircle L))
      B (transferCoefficientOperator L zeta r) 1 (by omega)
    simp only [transferContractionBefore, transferContractionAfter, hz1, hz2,
      wickKernelPolynomial, ContinuousLinearMap.zero_apply, inner_zero_right,
      sub_self, norm_zero]
    have hC := transferContractionConstant_pos p q
    positivity
end LiebLiniger.FixedPeriod.Quantum

end
