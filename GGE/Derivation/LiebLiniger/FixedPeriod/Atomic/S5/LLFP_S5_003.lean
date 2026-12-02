import LiebLiniger.FixedPeriod.Atomic.S5.LLFP_S5_003Diag
import LiebLiniger.FixedPeriod.Atomic.S5.LLFP_S5_003Bethe

/-!
LLFP-S5-003 (exact candidate). *The exact diagonal GGE is trace class and normalized.*

Source (frozen consolidated TeX, Corollary `sp:cor:partition`, lines 718-723): for every `ε > 0` the diagonal
spectral closure `K` has nonnegative eigenvalues `ε ∑ₐ W(k_a)`, `exp(-K)` is positive trace class, and
`1 ≤ Z^q ≤ Z^0 < ∞`; `Γ = exp(-K)/Z^q` is a positive trace-one operator.

Reading (no provider or contract hypotheses; inputs: `L > 0`, `ε > 0`, the frozen coefficient class
`CoefficientBounds c`, i.e. `0 < c₋ ≤ c j ≤ c₊`, and `W = NlsGge.weight c`, `W(r) = ∑ⱼ (c j/(j!)^4) r^(2j)`):

* The Hilbert space is the Fock space `FockSpace (volume : Measure (AddCircle L))` and `K = A008.fockK`, the
  accepted diagonal self-adjoint operator of the common Bethe Hilbert basis `LLFPExtChargeFockBasis`
  (`LLFP_EXT_BETHE`, `LLFP_EXT_CHARGES`, `LLFP_F0_004`), eigenvalue `λ(N,I) = ε ∑ₐ W(k_a(I))` with the
  unique ordered Bethe roots `k(I)`, and `0` on the vacuum.
* `exp(-K)` is the bounded diagonal operator `expNegK` of the same basis with eigenvalue `exp(-λ(N,I))`,
  i.e. the spectral-calculus value of `K`; `boundedDiag` is the unique bounded operator with these
  eigenvectors/eigenvalues (stated as a conjunct).
* `Z^q` is the nonnegative extended sum `∑_{(N,I)} exp(-λ(N,I))` over the complete Bethe basis (= the diagonal
  trace norm of `exp(-K)`); `Z^0 = ∏_m (1 - e^{-ε a_m})^{-1}` with `a_m = W(2π m/L)` is the infinite product in
  `ℝ≥0∞` of `LLFP_S5_002`. Both are formed in `ℝ≥0∞` before any finiteness is concluded.
* "positive trace class": `IsPositive`, and `TraceCompression.IsTraceClass` (`Tr |A|` of the concrete absolute
  value `CFC.abs A` is finite, basis independent); "positive trace-one": `LLFP_A_014RelEntropy.IsDensity`
  (positive and `Tr (sqrt Γ)^2`-energy `1`), together with the diagonal trace `= 1` and trace norm `= 1`.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace
namespace LiebLiniger.FixedPeriod.S5003
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Spectral LiebLiniger.FixedPeriod.A008
  LiebLiniger.FixedPeriod.EXT NlsGge NlsGge.Weights

section Defs
variable (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε) (c : ℕ → ℝ)

/-- The index set of the Fock Bethe basis: particle number and admissible Bethe label (the vacuum is `N = 0`). -/
abbrev FockIdx := Σ N : ℕ, LLFPB4_B5_AdmissibleLabels N

/-- The eigenvalue `λ(N, I) = ε ∑ₐ W(k_a(I))` of the quantum exponent `K` (`= 0` on the vacuum). -/
def lam (i : FockIdx) : ℝ := ε * ∑ a, weight c (LLFPB5_G_canonicalRoots L ε hε i.2 a)

theorem lam_eq_kEigenvalue (i : FockIdx) : lam L ε hε c i = kEigenvalue L ε hε c i.2 := rfl

variable {c}

theorem lam_nonneg (hc : CoefficientBounds c) (i : FockIdx) : 0 ≤ lam L ε hε c i :=
  LiebLiniger.FixedPeriod.F0004.kEigenvalue_nonneg L ε hε hc i.2

theorem abs_exp_neg_lam_le (hc : CoefficientBounds c) (i : FockIdx) :
    |Real.exp (-lam L ε hε c i)| ≤ 1 := by
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (lam_nonneg L ε hε hc i))

variable (c)

/-- The quantum partition function `Z^q = ∑_{(N,I)} exp(-λ(N,I))` over the complete Bethe basis, as a
nonnegative extended sum. -/
def quantumPartition : ℝ≥0∞ := ∑' i : FockIdx, ENNReal.ofReal (Real.exp (-lam L ε hε c i))

/-- `exp(-K)`: the bounded diagonal operator of the common Fock Bethe basis with eigenvalue `exp(-λ(N,I))`. -/
def expNegK (hc : CoefficientBounds c) :
    FockSpace (volume : Measure (AddCircle L)) →L[ℂ] FockSpace (volume : Measure (AddCircle L)) :=
  boundedDiag (LLFPExtChargeFockBasis L ε hε) (fun i => Real.exp (-lam L ε hε c i))
    (abs_exp_neg_lam_le L ε hε hc)

/-- The diagonal GGE `Γ = exp(-K) / Z^q` (with `Z^q` converted to a real number; it is finite and `≥ 1`). -/
def gge (hc : CoefficientBounds c) :
    FockSpace (volume : Measure (AddCircle L)) →L[ℂ] FockSpace (volume : Measure (AddCircle L)) :=
  (((quantumPartition L ε hε c).toReal : ℝ) : ℂ)⁻¹ • expNegK L ε hε c hc

end Defs

section Proof
variable (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε) {c : ℕ → ℝ}

theorem quantumPartition_le_free (hc : CoefficientBounds c) :
    quantumPartition L ε hε c ≤ freePartition c L ε := by
  have hL : 0 < L := Fact.out
  unfold quantumPartition
  rw [tsum_labels_eq (fun i : FockIdx => ENNReal.ofReal (Real.exp (-lam L ε hε c i))),
    (free_partition_finite hc L ε hL hε).2]
  exact ENNReal.tsum_le_tsum fun n => boltzmann_le_free L ε hε hc n

theorem one_le_quantumPartition : 1 ≤ quantumPartition L ε hε c := by
  have hI : LLFPB4_B5_AdmissibleLabels 0 := betheQuantumVacuum
  have h := ENNReal.le_tsum (f := fun i : FockIdx => ENNReal.ofReal (Real.exp (-lam L ε hε c i)))
    ⟨0, hI⟩
  have h0 : lam L ε hε c ⟨0, hI⟩ = 0 := kEigenvalue_vacuum L ε hε c hI
  rw [h0, neg_zero, Real.exp_zero, ENNReal.ofReal_one] at h
  exact h

theorem quantumPartition_lt_top (hc : CoefficientBounds c) : quantumPartition L ε hε c < ⊤ :=
  (quantumPartition_le_free L ε hε hc).trans_lt (free_partition_finite hc L ε Fact.out hε).1

theorem tsum_eq_toReal_tsum_ofReal {ι : Type*} (g : ι → ℝ) (hg : ∀ i, 0 ≤ g i) :
    ∑' i, g i = (∑' i, ENNReal.ofReal (g i)).toReal := by
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
  exact tsum_congr fun i => (ENNReal.toReal_ofReal (hg i)).symm

/-- The real value of `Z^q` (finite, `≥ 1`). -/
theorem one_le_toReal (hc : CoefficientBounds c) : 1 ≤ (quantumPartition L ε hε c).toReal := by
  have h := ENNReal.toReal_mono (quantumPartition_lt_top L ε hε hc).ne (one_le_quantumPartition L ε hε)
  simpa using h

theorem exp_neg_lam_le_toReal (hc : CoefficientBounds c) (i : FockIdx) :
    Real.exp (-lam L ε hε c i) ≤ (quantumPartition L ε hε c).toReal := by
  have h := ENNReal.toReal_mono (quantumPartition_lt_top L ε hε hc).ne
    (ENNReal.le_tsum (f := fun i : FockIdx => ENNReal.ofReal (Real.exp (-lam L ε hε c i))) i)
  rwa [ENNReal.toReal_ofReal (Real.exp_pos _).le] at h

/-- The symbol of the GGE: `exp(-λ(N,I)) / Z^q`. -/
def ggeSymbol (c : ℕ → ℝ) (i : FockIdx) : ℝ :=
  Real.exp (-lam L ε hε c i) / (quantumPartition L ε hε c).toReal

theorem ggeSymbol_nonneg (i : FockIdx) : 0 ≤ ggeSymbol L ε hε c i :=
  div_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg

theorem abs_ggeSymbol_le (hc : CoefficientBounds c) (i : FockIdx) : |ggeSymbol L ε hε c i| ≤ 1 := by
  rw [abs_of_nonneg (ggeSymbol_nonneg L ε hε i)]
  exact (div_le_one (lt_of_lt_of_le one_pos (one_le_toReal L ε hε hc))).mpr
    (exp_neg_lam_le_toReal L ε hε hc i)

theorem tsum_ofReal_ggeSymbol (hc : CoefficientBounds c) :
    ∑' i, ENNReal.ofReal (ggeSymbol L ε hε c i) = 1 := by
  have hZ := quantumPartition_lt_top L ε hε hc
  have hpos : 0 < (quantumPartition L ε hε c).toReal :=
    lt_of_lt_of_le one_pos (one_le_toReal L ε hε hc)
  have h1 : ∀ i, ENNReal.ofReal (ggeSymbol L ε hε c i) =
      ENNReal.ofReal (Real.exp (-lam L ε hε c i)) *
        ENNReal.ofReal ((quantumPartition L ε hε c).toReal)⁻¹ := fun i => by
    unfold ggeSymbol
    rw [div_eq_mul_inv, ENNReal.ofReal_mul (Real.exp_pos _).le]
  rw [tsum_congr h1, ENNReal.tsum_mul_right]
  change quantumPartition L ε hε c * _ = 1
  have hq : quantumPartition L ε hε c = ENNReal.ofReal (quantumPartition L ε hε c).toReal :=
    (ENNReal.ofReal_toReal hZ.ne).symm
  calc quantumPartition L ε hε c * ENNReal.ofReal (quantumPartition L ε hε c).toReal⁻¹
      = ENNReal.ofReal (quantumPartition L ε hε c).toReal *
        ENNReal.ofReal (quantumPartition L ε hε c).toReal⁻¹ := by rw [← hq]
    _ = 1 := by
      rw [← ENNReal.ofReal_mul hpos.le, mul_inv_cancel₀ hpos.ne', ENNReal.ofReal_one]

theorem expNegK_basis (hc : CoefficientBounds c) (i : FockIdx) :
    expNegK L ε hε c hc (LLFPExtChargeFockBasis L ε hε i) =
      ((Real.exp (-lam L ε hε c i) : ℝ) : ℂ) • LLFPExtChargeFockBasis L ε hε i :=
  boundedDiag_basis _ _ _ i

theorem expNegK_unique (hc : CoefficientBounds c)
    (T : FockSpace (volume : Measure (AddCircle L)) →L[ℂ] FockSpace (volume : Measure (AddCircle L)))
    (hT : ∀ i : FockIdx, T (LLFPExtChargeFockBasis L ε hε i) =
      ((Real.exp (-lam L ε hε c i) : ℝ) : ℂ) • LLFPExtChargeFockBasis L ε hε i) :
    T = expNegK L ε hε c hc :=
  boundedDiag_unique _ _ _ T hT

theorem expNegK_isPositive (hc : CoefficientBounds c) : (expNegK L ε hε c hc).IsPositive :=
  boundedDiag_isPositive _ _ _ fun _ => (Real.exp_pos _).le

theorem expNegK_injective (hc : CoefficientBounds c) : Function.Injective (expNegK L ε hε c hc) :=
  boundedDiag_injective _ _ _ fun _ => (Real.exp_pos _).ne'

theorem traceNormENN_expNegK (hc : CoefficientBounds c) :
    TraceCompression.traceNormENN (LLFPExtChargeFockBasis L ε hε) (expNegK L ε hε c hc) =
      quantumPartition L ε hε c :=
  traceNormENN_boundedDiag _ _ _ fun _ => (Real.exp_pos _).le

theorem diagonalTrace_expNegK (hc : CoefficientBounds c) :
    TraceCompression.diagonalTrace (LLFPExtChargeFockBasis L ε hε) (expNegK L ε hε c hc) =
      (((quantumPartition L ε hε c).toReal : ℝ) : ℂ) := by
  rw [expNegK, diagonalTrace_boundedDiag, ← Complex.ofReal_tsum,
    tsum_eq_toReal_tsum_ofReal _ fun _ => (Real.exp_pos _).le]
  rfl

/-- `Γ = exp(-K)/Z^q` is the bounded diagonal operator of the symbol `exp(-λ)/Z^q`. -/
theorem gge_eq (hc : CoefficientBounds c) :
    gge L ε hε c hc = boundedDiag (LLFPExtChargeFockBasis L ε hε) (ggeSymbol L ε hε c)
      (abs_ggeSymbol_le L ε hε hc) := by
  have hpos : (quantumPartition L ε hε c).toReal ≠ 0 :=
    (lt_of_lt_of_le one_pos (one_le_toReal L ε hε hc)).ne'
  refine boundedDiag_unique _ _ _ _ fun i => ?_
  rw [gge, smul_apply, expNegK_basis, smul_smul]
  congr 1
  unfold ggeSymbol
  push_cast
  field_simp

theorem gge_isDensity (hc : CoefficientBounds c) :
    LLFP_A_014RelEntropy.IsDensity (gge L ε hε c hc) := by
  rw [gge_eq]
  exact isDensity_boundedDiag _ _ _ (ggeSymbol_nonneg L ε hε) (tsum_ofReal_ggeSymbol L ε hε hc)

theorem traceNormENN_gge (hc : CoefficientBounds c) :
    TraceCompression.traceNormENN (LLFPExtChargeFockBasis L ε hε) (gge L ε hε c hc) = 1 := by
  rw [gge_eq, traceNormENN_boundedDiag _ _ _ (ggeSymbol_nonneg L ε hε), tsum_ofReal_ggeSymbol L ε hε hc]

theorem diagonalTrace_gge (hc : CoefficientBounds c) :
    TraceCompression.diagonalTrace (LLFPExtChargeFockBasis L ε hε) (gge L ε hε c hc) = 1 := by
  rw [gge_eq, diagonalTrace_boundedDiag, ← Complex.ofReal_tsum,
    tsum_eq_toReal_tsum_ofReal _ (ggeSymbol_nonneg L ε hε), tsum_ofReal_ggeSymbol L ε hε hc]
  simp

end Proof

end LiebLiniger.FixedPeriod.S5003

namespace LiebLiniger.FixedPeriod.Quantum
open LiebLiniger.FixedPeriod.S5003 LiebLiniger.FixedPeriod.Spectral LiebLiniger.FixedPeriod.A008
  LiebLiniger.FixedPeriod.EXT NlsGge NlsGge.Weights MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace

/-- **LLFP-S5-003.**  Fix `L > 0`, `ε > 0` and a frozen-class coefficient sequence `c` (`0 < c₋ ≤ c j ≤ c₊`),
`W = weight c`.  On the Fock space with its common Bethe Hilbert basis `b = LLFPExtChargeFockBasis`
(index `(N, I)`, vacuum `N = 0`), let `λ(N,I) = ε ∑ₐ W(k_a(I))`, `K = fockK` the diagonal self-adjoint operator
with eigenvalues `λ`, `exp(-K) = expNegK` the bounded diagonal operator with eigenvalues `exp(-λ)`,
`Z^q = ∑_{(N,I)} exp(-λ(N,I))` (in `ℝ≥0∞`), `Z^0 = ∏_m (1 - exp(-ε W(2π m/L)))⁻¹` (in `ℝ≥0∞`).

1. `λ(N,I) ≥ 0` for every label and `λ = 0` on the vacuum.
2. Every `b(N,I)` is an eigenvector of `K` (eigenvalue `λ`) and of `exp(-K)` (eigenvalue `exp(-λ)`); `exp(-K)`
   is the only bounded operator with these eigen-relations.
3. `exp(-K)` is positive, injective, trace class (`Tr |exp(-K)| < ∞`), with trace norm `= Z^q` and diagonal
   trace `= Z^q` (as a real number).
4. `1 ≤ Z^q ≤ Z^0 < ∞`, and `Z^0` is the sum over all finitely supported occupation configurations of the free
   Boltzmann weights `exp(-ε ∑_m W(2π m/L) n_m)`.
5. `Γ = exp(-K)/Z^q` (`Z^q` the real number) is a positive trace-one operator: `IsDensity Γ`, trace norm `1`,
   diagonal trace `1`; it is injective. -/
theorem llfp_s5_003 (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε) {c : ℕ → ℝ} (hc : CoefficientBounds c) :
    ((∀ (N : ℕ) (I : LLFPB4_B5_AdmissibleLabels N),
        0 ≤ ε * ∑ a, weight c (LLFPB5_G_canonicalRoots L ε hε I a)) ∧
      (∀ I : LLFPB4_B5_AdmissibleLabels 0, ε * ∑ a, weight c (LLFPB5_G_canonicalRoots L ε hε I a) = 0)) ∧
    ((∀ i : Σ N : ℕ, LLFPB4_B5_AdmissibleLabels N,
        (∃ h : LLFPExtChargeFockBasis L ε hε i ∈ (fockK L ε hε c).domain,
          fockK L ε hε c ⟨LLFPExtChargeFockBasis L ε hε i, h⟩ =
            ((ε * ∑ a, weight c (LLFPB5_G_canonicalRoots L ε hε i.2 a) : ℝ) : ℂ) •
              LLFPExtChargeFockBasis L ε hε i) ∧
        expNegK L ε hε c hc (LLFPExtChargeFockBasis L ε hε i) =
          ((Real.exp (-(ε * ∑ a, weight c (LLFPB5_G_canonicalRoots L ε hε i.2 a))) : ℝ) : ℂ) •
            LLFPExtChargeFockBasis L ε hε i) ∧
      (∀ T : FockSpace (volume : Measure (AddCircle L)) →L[ℂ] FockSpace (volume : Measure (AddCircle L)),
        (∀ i : Σ N : ℕ, LLFPB4_B5_AdmissibleLabels N,
          T (LLFPExtChargeFockBasis L ε hε i) =
            ((Real.exp (-(ε * ∑ a, weight c (LLFPB5_G_canonicalRoots L ε hε i.2 a))) : ℝ) : ℂ) •
              LLFPExtChargeFockBasis L ε hε i) →
        T = expNegK L ε hε c hc)) ∧
    ((expNegK L ε hε c hc).IsPositive ∧ Function.Injective (expNegK L ε hε c hc) ∧
      TraceCompression.IsTraceClass (LLFPExtChargeFockBasis L ε hε) (expNegK L ε hε c hc) ∧
      TraceCompression.traceNormENN (LLFPExtChargeFockBasis L ε hε) (expNegK L ε hε c hc) =
        quantumPartition L ε hε c ∧
      TraceCompression.diagonalTrace (LLFPExtChargeFockBasis L ε hε) (expNegK L ε hε c hc) =
        (((quantumPartition L ε hε c).toReal : ℝ) : ℂ)) ∧
    ((1 ≤ quantumPartition L ε hε c ∧
      quantumPartition L ε hε c ≤
        ∏' m : ℤ, ENNReal.ofReal
          ((1 - Real.exp (-ε * weight c (2 * Real.pi * (m : ℝ) / L)))⁻¹) ∧
      (∏' m : ℤ, ENNReal.ofReal
          ((1 - Real.exp (-ε * weight c (2 * Real.pi * (m : ℝ) / L)))⁻¹)) < ⊤) ∧
      (∏' m : ℤ, ENNReal.ofReal
          ((1 - Real.exp (-ε * weight c (2 * Real.pi * (m : ℝ) / L)))⁻¹) =
        ∑' n : ℤ →₀ ℕ, ENNReal.ofReal (Real.exp (-ε * ∑ m ∈ n.support,
          weight c (2 * Real.pi * (m : ℝ) / L) * (n m : ℝ))))) ∧
    (LLFP_A_014RelEntropy.IsDensity (gge L ε hε c hc) ∧
      gge L ε hε c hc = (((quantumPartition L ε hε c).toReal : ℝ) : ℂ)⁻¹ • expNegK L ε hε c hc ∧
      TraceCompression.traceNormENN (LLFPExtChargeFockBasis L ε hε) (gge L ε hε c hc) = 1 ∧
      TraceCompression.diagonalTrace (LLFPExtChargeFockBasis L ε hε) (gge L ε hε c hc) = 1 ∧
      Function.Injective (gge L ε hε c hc)) := by
  have hL : 0 < L := Fact.out
  have hfree := free_partition_finite hc L ε hL hε
  refine ⟨⟨fun N I => lam_nonneg L ε hε hc ⟨N, I⟩,
      fun I => kEigenvalue_vacuum L ε hε c I⟩, ⟨fun i => ⟨?_, ?_⟩, ?_⟩, ?_, ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · exact LLFPExtDiag_eigen (LLFPExtChargeFockBasis L ε hε)
      (fun i : FockIdx => kEigenvalue L ε hε c i.2) i
  · exact expNegK_basis L ε hε hc i
  · exact fun T hT => expNegK_unique L ε hε hc T hT
  · refine ⟨expNegK_isPositive L ε hε hc, expNegK_injective L ε hε hc, ?_, traceNormENN_expNegK L ε hε hc,
      diagonalTrace_expNegK L ε hε hc⟩
    unfold TraceCompression.IsTraceClass
    rw [traceNormENN_expNegK]
    exact (quantumPartition_lt_top L ε hε hc).ne
  · exact one_le_quantumPartition L ε hε
  · exact quantumPartition_le_free L ε hε hc
  · exact hfree.1
  · exact hfree.2
  · refine ⟨gge_isDensity L ε hε hc, rfl, traceNormENN_gge L ε hε hc, diagonalTrace_gge L ε hε hc, ?_⟩
    rw [gge_eq]
    exact boundedDiag_injective _ _ _ fun i => (div_pos (Real.exp_pos _)
      (lt_of_lt_of_le one_pos (one_le_toReal L ε hε hc))).ne'

end LiebLiniger.FixedPeriod.Quantum
