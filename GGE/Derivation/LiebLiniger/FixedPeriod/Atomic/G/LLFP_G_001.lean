import LiebLiniger.FixedPeriod.Atomic.S5.LLFP_S5_005
import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_010Sector
import LiebLiniger.FixedPeriod.Quantum.Q2003PositiveTraceBasisIndependence

/-!
LLFP-G-001 (exact candidate). *Countable Bethe-label trace formula for bounded observables.*

Source (frozen consolidated TeX, equation `fld:eq:traceidentity`, lines 1218-1224): for every `ε > 0` and every
bounded observable `A`,
`Tr Γ_{ε,W,L} A = E_{P_W}[ D_ε(E) ⟨Ψ_{ε,E}, A Ψ_{ε,E}⟩ ]`.

Reading (no provider or contract hypotheses; inputs `L > 0`, `ε > 0`, the frozen coefficient class
`CoefficientBounds c`, `W = NlsGge.weight c`, and an arbitrary bounded `A` on the Fock space):

* `Γ = S5003.gge`, the accepted diagonal GGE `exp(-K)/Z^q` of the common Bethe Hilbert basis
  `b = LLFPExtChargeFockBasis` (`LLFP_S5_003`).
* `P_W = fullWeightActionLaw hc L` (`LLFP_S5_004`), the countable product of exponential laws of rates
  `a_m = W(2π m / L)`.
* `D_ε(E) = exp(-R_ε(E)) / C_ε` with `R_ε = S5005.remainder` and `C_ε = S5005.relativePartition`
  (`LLFP_S4_017`, `LLFP_S5_005`).
* `Ψ_{ε,E}` is the normalized Bethe eigenvector of the basis `b` whose label is the occupation configuration
  `n^ε(E) = S5005.occupationConfig` (`n^ε(E)_m = ⌊E_m/ε⌋₊` a.e.; vacuum off the admissible set),
  transported along the `LLFP_S5_003` bijection `configLabel` between occupation configurations and Bethe labels.
  The diagonal value `⟨Ψ, AΨ⟩` does not depend on the eigenvector phase (`betheDiagonal_phase`).
* "Tr Γ A" is read three ways, all proved equal to the right side: the literal diagonal sum
  `∑ᵢ ⟨bᵢ, Γ A bᵢ⟩` in the Bethe basis (absolutely convergent as part of the proof), and, for every Hilbert basis `d`,
  the basis-independent pairing `∑ₐ ⟨√Γ dₐ, A √Γ dₐ⟩ = Tr(√Γ A √Γ) = Tr(Γ A)` of the accepted
  `positiveOperatorTracePair`.
* The right side is the Bochner integral of the complex-valued function; its `P_W`-integrability is a conjunct.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace
namespace LiebLiniger.FixedPeriod.G001
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Spectral LiebLiniger.FixedPeriod.A008
  LiebLiniger.FixedPeriod.EXT LiebLiniger.FixedPeriod.S5003 LiebLiniger.FixedPeriod.S5005 NlsGge NlsGge.Weights

attribute [local instance] cfgMeasurableSpace cfgDiscreteMeasurableSpace

section Defs
variable (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε) {c : ℕ → ℝ} (hc : CoefficientBounds c)

/-- The Bethe eigenvector `Ψ_{ε,E}` of the common basis with label the occupation configuration `n^ε(E)`. -/
def betheEigenstate (E : ℤ → ℝ) : FockSpace (volume : Measure (AddCircle L)) :=
  LLFPExtChargeFockBasis L ε hε (configLabel (occupationConfig L ε hc E))

/-- The normalized label density `D_ε(E) = exp(-R_ε(E)) / C_ε`. -/
def labelDensity (E : ℤ → ℝ) : ℝ :=
  Real.exp (-remainder L ε hε hc E) / relativePartition L ε hε c

/-- The diagonal value `⟨Ψ_{ε,E}, A Ψ_{ε,E}⟩`. -/
def betheDiagonal (A : FockSpace (volume : Measure (AddCircle L)) →L[ℂ] FockSpace (volume : Measure (AddCircle L)))
    (E : ℤ → ℝ) : ℂ :=
  ⟪betheEigenstate L ε hε hc E, A (betheEigenstate L ε hε hc E)⟫_ℂ

end Defs

section Generic
variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (b : HilbertBasis ι ℂ H) (g : ι → ℝ) (hg : ∀ i, |g i| ≤ 1) (A : H →L[ℂ] H)

/-- Literal diagonal sum of `D A` for a diagonal `D` in the basis `b`. -/
theorem diagonalTrace_boundedDiag_mul :
    TraceCompression.diagonalTrace b (boundedDiag b g hg * A) = ∑' i, (g i : ℂ) * ⟪b i, A (b i)⟫_ℂ := by
  unfold TraceCompression.diagonalTrace
  refine tsum_congr fun i => ?_
  exact coeff_boundedDiag b g hg (A (b i)) i

/-- `Tr(√D A √D)` for a positive diagonal `D` in the basis `b`. -/
theorem positiveOperatorTracePair_boundedDiag (hg0 : ∀ i, 0 ≤ g i) :
    positiveOperatorTracePair b (boundedDiag b g hg) A = ∑' i, (g i : ℂ) * ⟪b i, A (b i)⟫_ℂ := by
  unfold positiveOperatorTracePair
  refine tsum_congr fun i => ?_
  rw [LiebLiniger.FixedPeriod.A010.sqrt_boundedDiag b g hg hg0 i, map_smul, inner_smul_left,
    inner_smul_right, ← mul_assoc, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (hg0 i)]

/-- Basis independence of the pairing for a diagonal density operator. -/
theorem positiveOperatorTracePair_boundedDiag_any {κ : Type*} (d : HilbertBasis κ ℂ H)
    (hg0 : ∀ i, 0 ≤ g i) (h1 : ∑' i, ENNReal.ofReal (g i) = 1) :
    positiveOperatorTracePair d (boundedDiag b g hg) A = ∑' i, (g i : ℂ) * ⟪b i, A (b i)⟫_ℂ := by
  rw [← positiveOperatorTracePair_boundedDiag b g hg A hg0]
  refine positiveOperatorTracePair_basis_independent d b _ A (boundedDiag_isPositive b g hg hg0) ?_
  have hd := isDensity_boundedDiag b g hg hg0 h1
  unfold NlsGge.Pilot.IsComplexHilbertSchmidt
  rw [hd.2]
  exact ENNReal.one_ne_top

end Generic

section Proof
variable (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε) {c : ℕ → ℝ} (hc : CoefficientBounds c)
variable (A : FockSpace (volume : Measure (AddCircle L)) →L[ℂ] FockSpace (volume : Measure (AddCircle L)))

/-- The diagonal value as a function of the occupation configuration. -/
def configDiagonal (n : ℤ →₀ ℕ) : ℂ :=
  ⟪LLFPExtChargeFockBasis L ε hε (configLabel n), A (LLFPExtChargeFockBasis L ε hε (configLabel n))⟫_ℂ

omit hc in
theorem norm_configDiagonal_le (n : ℤ →₀ ℕ) : ‖configDiagonal L ε hε A n‖ ≤ ‖A‖ := by
  have h1 : ‖LLFPExtChargeFockBasis L ε hε (configLabel n)‖ = 1 :=
    (LLFPExtChargeFockBasis L ε hε).orthonormal.norm_eq_one _
  have h2 := ContinuousLinearMap.le_opNorm A (LLFPExtChargeFockBasis L ε hε (configLabel n))
  have h3 := norm_inner_le_norm (𝕜 := ℂ) (LLFPExtChargeFockBasis L ε hε (configLabel n))
    (A (LLFPExtChargeFockBasis L ε hε (configLabel n)))
  rw [h1] at h2 h3
  unfold configDiagonal
  linarith

theorem betheDiagonal_eq (E : ℤ → ℝ) :
    betheDiagonal L ε hε hc A E = configDiagonal L ε hε A (occupationConfig L ε hc E) := rfl

theorem labelDensity_nonneg (E : ℤ → ℝ) : 0 ≤ labelDensity L ε hε hc E :=
  div_nonneg (Real.exp_pos _).le (relativePartition_pos L ε hε hc).le

theorem tiltedDensity_toReal (E : ℤ → ℝ) :
    (tiltedDensity L ε hε hc E).toReal = labelDensity L ε hε hc E := by
  unfold tiltedDensity labelDensity
  exact ENNReal.toReal_ofReal (labelDensity_nonneg L ε hε hc E)

theorem labelDensity_measurable : Measurable (labelDensity L ε hε hc) :=
  (Real.measurable_exp.comp (remainder_measurable L ε hε hc).neg).div_const _

theorem integrable_labelDensity :
    Integrable (labelDensity L ε hε hc) (fullWeightActionLaw hc L) :=
  (integrable_exp_neg_remainder L ε hε hc).div_const _

theorem measurable_configDiagonal : Measurable (configDiagonal L ε hε A) :=
  measurable_of_countable _

theorem integrable_labelDensity_mul :
    Integrable (fun E => (labelDensity L ε hε hc E : ℂ) * betheDiagonal L ε hε hc A E)
      (fullWeightActionLaw hc L) := by
  refine Integrable.mono' ((integrable_labelDensity L ε hε hc).mul_const ‖A‖)
    (((Complex.measurable_ofReal.comp (labelDensity_measurable L ε hε hc)).mul
      ((measurable_configDiagonal L ε hε A).comp
        (occupationConfig_measurable L ε hε hc))).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun E => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (labelDensity_nonneg L ε hε hc E)]
  exact mul_le_mul_of_nonneg_left (norm_configDiagonal_le L ε hε A _) (labelDensity_nonneg L ε hε hc E)

/-- The diagonal value does not depend on the phase of the eigenvector: for any unimodular `z`, the vector
`z • Ψ` has the same diagonal value as `Ψ`. -/
theorem betheDiagonal_phase (E : ℤ → ℝ) (z : ℂ) (hz : ‖z‖ = 1) :
    ⟪z • betheEigenstate L ε hε hc E, A (z • betheEigenstate L ε hε hc E)⟫_ℂ =
      betheDiagonal L ε hε hc A E := by
  rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul', hz]
  simp [betheDiagonal]

/-- Integration against the label density is the countable sum over occupation configurations. -/
theorem integral_labelDensity_eq_tsum :
    ∫ E, (labelDensity L ε hε hc E : ℂ) * betheDiagonal L ε hε hc A E ∂fullWeightActionLaw hc L =
      ∑' n : ℤ →₀ ℕ, (ggeSymbol L ε hε c (configLabel n) : ℂ) * configDiagonal L ε hε A n := by
  have hmeas := occupationConfig_measurable L ε hε hc
  have hg : Measurable (configDiagonal L ε hε A) := measurable_configDiagonal L ε hε A
  have : IsProbabilityMeasure ((fullWeightActionLaw hc L).withDensity (tiltedDensity L ε hε hc)) :=
    isProbabilityMeasure_tilted L ε hε hc
  have h1 : ∫ E, (labelDensity L ε hε hc E : ℂ) * betheDiagonal L ε hε hc A E ∂fullWeightActionLaw hc L =
      ∫ E, configDiagonal L ε hε A (occupationConfig L ε hc E)
        ∂((fullWeightActionLaw hc L).withDensity (tiltedDensity L ε hε hc)) := by
    rw [integral_withDensity_eq_integral_toReal_smul (tiltedDensity_measurable L ε hε hc)
      (Filter.Eventually.of_forall fun E => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun E => ?_)
    simp only [tiltedDensity_toReal L ε hε hc, Complex.real_smul, betheDiagonal_eq]
  rw [h1, ← integral_map hmeas.aemeasurable hg.aestronglyMeasurable,
    map_tilted_eq_quantumOccupationLaw L ε hε hc]
  have hint : Integrable (configDiagonal L ε hε A) (quantumOccupationLaw L ε hε c) := by
    rw [← map_tilted_eq_quantumOccupationLaw L ε hε hc]
    have : IsProbabilityMeasure (((fullWeightActionLaw hc L).withDensity (tiltedDensity L ε hε hc)).map
        (occupationConfig L ε hc)) :=
      ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ]; exact measure_univ⟩
    exact Integrable.of_bound hg.aestronglyMeasurable ‖A‖
      (Filter.Eventually.of_forall fun n => norm_configDiagonal_le L ε hε A n)
  unfold quantumOccupationLaw at hint ⊢
  rw [integral_sum_measure hint]
  refine tsum_congr fun n => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (ggeSymbol_nonneg L ε hε _),
    labelConfigEquiv_symm, Complex.real_smul]

/-- The literal Bethe-basis diagonal sum of `Γ A`. -/
theorem diagonalTrace_gge_mul_eq_tsum :
    TraceCompression.diagonalTrace (LLFPExtChargeFockBasis L ε hε) (gge L ε hε c hc * A) =
      ∑' n : ℤ →₀ ℕ, (ggeSymbol L ε hε c (configLabel n) : ℂ) * configDiagonal L ε hε A n := by
  rw [gge_eq, diagonalTrace_boundedDiag_mul, ← labelConfigEquiv.symm.tsum_eq]
  rfl

end Proof

end LiebLiniger.FixedPeriod.G001

namespace LiebLiniger.FixedPeriod.Quantum
open LiebLiniger.FixedPeriod.G001 LiebLiniger.FixedPeriod.S5003 LiebLiniger.FixedPeriod.S5005
  LiebLiniger.FixedPeriod.Spectral LiebLiniger.FixedPeriod.A008 LiebLiniger.FixedPeriod.EXT NlsGge MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace

/-- **LLFP-G-001.**  Fix `L > 0`, `ε > 0`, a frozen-class coefficient sequence `c` (`0 < c₋ ≤ c j ≤ c₊`),
`W = weight c`, and any bounded operator `A` on the bosonic Fock space `FockSpace (volume : Measure (AddCircle L))`.
With `Γ = gge` the diagonal GGE `exp(-K)/Z^q` of the Bethe basis `b = LLFPExtChargeFockBasis`, `P_W` the countable
product of exponential laws `fullWeightActionLaw`, `D_ε(E) = exp(-R_ε(E))/C_ε` (`labelDensity`) and
`Ψ_{ε,E} = b(label of n^ε(E))` (`betheEigenstate`):

1. `E ↦ D_ε(E) ⟨Ψ_{ε,E}, A Ψ_{ε,E}⟩` is `P_W`-integrable;
2. `Tr Γ A = ∑ᵢ ⟨bᵢ, Γ A bᵢ⟩ = E_{P_W}[D_ε(E) ⟨Ψ_{ε,E}, A Ψ_{ε,E}⟩]`;
3. for every Hilbert basis `d`, the basis-independent trace pairing `∑ₐ ⟨√Γ dₐ, A √Γ dₐ⟩ = Tr(√Γ A √Γ)` of `Γ`
   against `A` equals the same expectation. -/
theorem llfp_g_001 (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε) {c : ℕ → ℝ} (hc : CoefficientBounds c)
    (A : FockSpace (volume : Measure (AddCircle L)) →L[ℂ] FockSpace (volume : Measure (AddCircle L))) :
    Integrable (fun E => (labelDensity L ε hε hc E : ℂ) * betheDiagonal L ε hε hc A E)
        (fullWeightActionLaw hc L) ∧
      TraceCompression.diagonalTrace (LLFPExtChargeFockBasis L ε hε) (gge L ε hε c hc * A) =
        ∫ E, (labelDensity L ε hε hc E : ℂ) * betheDiagonal L ε hε hc A E ∂fullWeightActionLaw hc L ∧
      ∀ (ι : Type) (d : HilbertBasis ι ℂ (FockSpace (volume : Measure (AddCircle L)))),
        positiveOperatorTracePair d (gge L ε hε c hc) A =
          ∫ E, (labelDensity L ε hε hc E : ℂ) * betheDiagonal L ε hε hc A E ∂fullWeightActionLaw hc L := by
  refine ⟨integrable_labelDensity_mul L ε hε hc A, ?_, fun ι d => ?_⟩
  · rw [integral_labelDensity_eq_tsum L ε hε hc A, diagonalTrace_gge_mul_eq_tsum L ε hε hc A]
  · rw [integral_labelDensity_eq_tsum L ε hε hc A, gge_eq,
      positiveOperatorTracePair_boundedDiag_any (LLFPExtChargeFockBasis L ε hε) _ _ A d
        (ggeSymbol_nonneg L ε hε) (tsum_ofReal_ggeSymbol L ε hε hc),
      ← labelConfigEquiv.symm.tsum_eq]
    rfl

end LiebLiniger.FixedPeriod.Quantum
