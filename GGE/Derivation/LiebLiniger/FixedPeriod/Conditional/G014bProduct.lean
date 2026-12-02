import LiebLiniger.FixedPeriod.Conditional.G014bDomain
import LiebLiniger.FixedPeriod.Conditional.G014Nuclear

/-! The complex joint polynomial on its maximal domain, and identification of
its product with the accepted GGE. The Weyl operator is always on the right. -/
set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional
open MeasureTheory NlsGge
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Spectral
  LiebLiniger.FixedPeriod.EXT LiebLiniger.FixedPeriod.S5003
  LiebLiniger.FixedPeriod.S5005 LiebLiniger.FixedPeriod.G001
open scoped ENNReal InnerProductSpace

section Generic
variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Coefficients of the nuclear diagonal sum, with absolute summability proved first. -/
theorem G014bSeries_coeff (w : ι → ℂ) (v : ι → H)
    (hw : Summable (fun n => ‖w n‖)) (hv : Orthonormal ℂ v) (u : H) (i : ι) :
    inner ℂ (v i) (LLFPB6_toOperator (G014nuclearSeries w v 1) u) =
      w i * inner ℂ (v i) u := by
  classical
  have hs := LLFPB6_toOperator.summable
    (G014nuclearSeries_summable w v 1 hw hv.norm_eq_one)
  have he := hasSum_apply hs.hasSum u
  have hi := (innerSL ℂ (v i)).hasSum he
  rw [← LLFPB6_toOperator.map_tsum
    (G014nuclearSeries_summable w v 1 hw hv.norm_eq_one)] at hi
  change HasSum _ (inner ℂ (v i)
    (LLFPB6_toOperator (G014nuclearSeries w v 1) u)) at hi
  rw [← hi.tsum_eq]
  simp only [innerSL_apply_apply]
  simp only [map_smul, LLFPB6_tcRankOne_toOperator, smul_apply,
    InnerProductSpace.rankOne_apply, ContinuousLinearMap.adjoint_inner_left,
    one_apply_eq_self, inner_smul_right, orthonormal_iff_ite.mp hv]
  simp

end Generic

variable (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε)
  {c : ℕ → ℝ} (hc : CoefficientBounds c) (F : Finset ℕ) (P : MvPolynomial F ℂ)

/-- Literal joint spectral polynomial of the accepted even charges. -/
def G014bPolynomialSymbol (i : FockIdx) : ℂ :=
  MvPolynomial.eval (fun j : F =>
    ((ε * LLFPExtChargeEigenvalue L ε hε j i.2 : ℝ) : ℂ)) P

/-- `P(ε Qhat)` on its full maximal complex spectral domain, with no cutoff. -/
def G014bPolynomialOp :
    FockSpace (volume : Measure (AddCircle L)) →ₗ.[ℂ]
      FockSpace (volume : Measure (AddCircle L)) :=
  G014bDiag (LLFPExtChargeFockBasis L ε hε) (G014bPolynomialSymbol L ε hε F P)

theorem G014bPolynomialSymbol_config (n : ℤ →₀ ℕ) :
    G014configPolynomial L ε hε F P n =
      G014bPolynomialSymbol L ε hε F P (configLabel n) := rfl

theorem G014bPolynomialOp_coeff
    (u : (G014bPolynomialOp L ε hε F P).domain) (i : FockIdx) :
    inner ℂ (LLFPExtChargeFockBasis L ε hε i) (G014bPolynomialOp L ε hε F P u) =
      G014bPolynomialSymbol L ε hε F P i *
        inner ℂ (LLFPExtChargeFockBasis L ε hε i)
          (u : FockSpace (volume : Measure (AddCircle L))) :=
  G014bDiag_coeff (LLFPExtChargeFockBasis L ε hε)
    (G014bPolynomialSymbol L ε hε F P) u i

theorem G014b_gge_coeff (u : FockSpace (volume : Measure (AddCircle L))) (i : FockIdx) :
    inner ℂ (LLFPExtChargeFockBasis L ε hε i) (gge L ε hε c hc u) =
      (ggeSymbol L ε hε c i : ℂ) * inner ℂ (LLFPExtChargeFockBasis L ε hε i) u := by
  rw [gge_eq]
  exact coeff_boundedDiag (LLFPExtChargeFockBasis L ε hε) (ggeSymbol L ε hε c)
    (abs_ggeSymbol_le L ε hε hc) u i

/-- The domain contains exactly vectors whose multiplied Bethe coefficients are square summable. -/
theorem G014bPolynomialOp_domain (u : FockSpace (volume : Measure (AddCircle L))) :
    u ∈ (G014bPolynomialOp L ε hε F P).domain ↔
      Summable (fun i => ‖G014bPolynomialSymbol L ε hε F P i *
        inner ℂ (LLFPExtChargeFockBasis L ε hε i) u‖ ^ 2) :=
  G014bDiag_mem_iff _ _ u

include hc in
/-- The nuclear operator has precisely the GGE-weighted polynomial coefficients. -/
theorem G014bProduct_coeff (u : FockSpace (volume : Measure (AddCircle L))) (i : FockIdx) :
    inner ℂ (LLFPExtChargeFockBasis L ε hε i)
      (LLFPB6_toOperator (G014mixedNuclear L ε hε (c := c) F P 1) u) =
    (ggeSymbol L ε hε c i : ℂ) * G014bPolynomialSymbol L ε hε F P i *
      inner ℂ (LLFPExtChargeFockBasis L ε hε i) u := by
  have hv : Orthonormal ℂ (G014vector L ε hε) :=
    (LLFPExtChargeFockBasis L ε hε).orthonormal.comp
      labelConfigEquiv.symm labelConfigEquiv.symm.injective
  have h := G014bSeries_coeff (G014weight L ε hε (c := c) F P)
    (G014vector L ε hε) (G014spectral_norm_summable L ε hε hc F P) hv u
    (labelConfigEquiv i)
  have heq : configLabel (labelConfigEquiv i) = i := labelConfigEquiv.symm_apply_apply i
  simpa only [G014mixedNuclear, G014vector, G014weight, G014bPolynomialSymbol_config, heq] using h

/-- The actual GGE sends every Hilbert vector into the maximal polynomial domain. -/
theorem G014b_gge_mem_polynomial_domain
    (u : FockSpace (volume : Measure (AddCircle L))) :
    gge L ε hε c hc u ∈ (G014bPolynomialOp L ε hε F P).domain := by
  refine ⟨LLFPB6_toOperator (G014mixedNuclear L ε hε (c := c) F P 1) u, ?_⟩
  intro i
  rw [G014bProduct_coeff L ε hε hc F P, G014b_gge_coeff L ε hε hc]
  ring

/-- Reverse-order product, with its domain membership proved rather than assumed. -/
theorem G014b_polynomial_gge
    (u : FockSpace (volume : Measure (AddCircle L))) :
    G014bPolynomialOp L ε hε F P
      ⟨gge L ε hε c hc u, G014b_gge_mem_polynomial_domain L ε hε hc F P u⟩ =
    LLFPB6_toOperator (G014mixedNuclear L ε hε (c := c) F P 1) u := by
  apply G014b_basis_ext (LLFPExtChargeFockBasis L ε hε)
  intro i
  rw [G014bProduct_coeff L ε hε hc F P]
  rw [G014bPolynomialOp_coeff L ε hε F P, G014b_gge_coeff L ε hε hc]
  ring

/-- Agreement on the ENTIRE maximal domain of the unbounded polynomial. -/
theorem G014bProduct_eq_gge_polynomial
    (u : (G014bPolynomialOp L ε hε F P).domain) :
    LLFPB6_toOperator (G014mixedNuclear L ε hε (c := c) F P 1)
      (u : FockSpace (volume : Measure (AddCircle L))) =
    gge L ε hε c hc (G014bPolynomialOp L ε hε F P u) := by
  apply G014b_basis_ext (LLFPExtChargeFockBasis L ε hε)
  intro i
  rw [G014bProduct_coeff L ε hε hc F P, G014b_gge_coeff L ε hε hc]
  rw [G014bPolynomialOp_coeff L ε hε F P, mul_assoc]

/-- Uniqueness of the bounded extension follows from the dense maximal domain. -/
theorem G014bProduct_unique
    (T : FockSpace (volume : Measure (AddCircle L)) →L[ℂ]
      FockSpace (volume : Measure (AddCircle L)))
    (hT : ∀ u : (G014bPolynomialOp L ε hε F P).domain,
      T (u : FockSpace (volume : Measure (AddCircle L))) =
        gge L ε hε c hc (G014bPolynomialOp L ε hε F P u)) :
    T = LLFPB6_toOperator (G014mixedNuclear L ε hε (c := c) F P 1) := by
  apply DFunLike.coe_injective
  apply Continuous.ext_on (G014bDiag_dense_domain (LLFPExtChargeFockBasis L ε hε)
    (G014bPolynomialSymbol L ε hε F P)) T.continuous
      (LLFPB6_toOperator (G014mixedNuclear L ε hε (c := c) F P 1)).continuous
  intro u hu
  exact (hT ⟨u, hu⟩).trans (G014bProduct_eq_gge_polynomial L ε hε hc F P ⟨u, hu⟩).symm

end LiebLiniger.FixedPeriod.Conditional
