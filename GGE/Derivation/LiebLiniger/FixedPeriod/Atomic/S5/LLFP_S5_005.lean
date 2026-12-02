import LiebLiniger.FixedPeriod.Atomic.S5.LLFP_S5_005Core

/-!
LLFP-S5-005 (exact candidate). *Exact relative partition and tilted-label representation.*

Source (frozen consolidated TeX, equation `sp:eq:partitionrepresentation`, Corollary `sp:cor:partition`,
lines 727-733): `C_ε = Z^q / Z^0 = E_{P_W} exp(-R_ε)`, and the exact quantum occupation law is the pushforward by
`E ↦ n^ε(E)` of the normalized density `exp(-R_ε)/C_ε` against `P_W`.

Reading (no provider or contract hypotheses; inputs `L > 0`, `ε > 0`, frozen coefficient class
`CoefficientBounds c`, `W = NlsGge.weight c`):

* `P_W = fullWeightActionLaw` (`LLFP_S5_004`'s actual countable product of exponential laws of rates
  `a_m = W(2π m/L)`), a probability measure on `ℤ → ℝ`.
* `R_ε = quantumRemainderExtended` (`LLFP_S4_017`): for the admissible floor configuration `n^ε(E)` (zero off the
  admissible set) it is `ε ∑ₐ (W(k_a) - W(p_a))`, `k_a` the canonical Bethe roots of the sorted labels
  `p_a = 2π m_a / L`, `n^ε = admissibleOccupationConfiguration`; a.e. `n^ε(E)_m = ⌊E_m/ε⌋₊`.
* `Z^q = quantumPartition` (`LLFP_S5_003`: `∑` over the complete Bethe basis of `exp(-ε ∑ W(k_a))`),
  `Z^0 = freePartition` (`LLFP_S5_002`: `∏_m (1 - e^{-ε a_m})⁻¹`); `C_ε = Z^q / Z^0` as a real ratio of finite values.
* The exact quantum occupation law is the law of the occupation configuration of the Bethe eigenvector `b_i`
  chosen with probability `⟨b_i, Γ b_i⟩ = exp(-λ_i)/Z^q` (`Γ = gge`, `LLFP_S5_003`), transported along the
  `LLFP_F0_002` bijection `labelConfigEquiv` between Bethe labels and finitely supported occupation
  configurations: `quantumOccupationLaw = ∑ₙ ⟨b, Γ b⟩ δₙ` on `ℤ →₀ ℕ` (discrete sigma algebra).
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace
namespace LiebLiniger.FixedPeriod.S5005
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Spectral LiebLiniger.FixedPeriod.A008
  LiebLiniger.FixedPeriod.EXT LiebLiniger.FixedPeriod.S5003 NlsGge NlsGge.Weights

attribute [local instance] cfgMeasurableSpace cfgDiscreteMeasurableSpace

section Defs
variable (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε) {c : ℕ → ℝ} (hc : CoefficientBounds c)

/-- The exact quantum remainder `R_ε(E)` (zero off the admissible actions). -/
abbrev remainder : (ℤ → ℝ) → ℝ := quantumRemainderExtended hc L ε (Fact.out : 0 < L) hε

/-- The occupation configuration `n^ε(E)` (vacuum off the admissible actions). -/
abbrev occupationConfig : (ℤ → ℝ) → (ℤ →₀ ℕ) :=
  admissibleOccupationConfiguration hc L (Fact.out : 0 < L) ε

variable (c)

/-- The relative partition `C_ε = Z^q / Z^0` (real ratio of the two finite values). -/
def relativePartition : ℝ := (quantumPartition L ε hε c).toReal / (freePartition c L ε).toReal

/-- The exact quantum occupation law on finite configurations: the Bethe eigenvector with label `configLabel n`
(= `labelConfigEquiv.symm n`) carries weight `⟨b, Γ b⟩ = exp(-λ)/Z^q`. -/
def quantumOccupationLaw : Measure (ℤ →₀ ℕ) :=
  Measure.sum fun n => ENNReal.ofReal (ggeSymbol L ε hε c (labelConfigEquiv.symm n)) • Measure.dirac n

variable {c}

/-- The normalized tilted density `exp(-R_ε)/C_ε` against `P_W`, as an extended-real density. -/
def tiltedDensity (E : ℤ → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-remainder L ε hε hc E) / relativePartition L ε hε c)

end Defs

section Proof
variable (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε) {c : ℕ → ℝ} (hc : CoefficientBounds c)
include hε hc

theorem remainder_eq (E : ℤ → ℝ) :
    remainder L ε hε hc E =
      configurationRemainder c L ε (Fact.out : 0 < L) hε (occupationConfig L ε hc E) := rfl

theorem quantumPartition_ne_top : quantumPartition L ε hε c ≠ ⊤ := (quantumPartition_lt_top L ε hε hc).ne

theorem quantumPartition_ne_zero : quantumPartition L ε hε c ≠ 0 :=
  (lt_of_lt_of_le one_pos (one_le_quantumPartition L ε hε)).ne'

theorem freePartition_ne_top : freePartition c L ε ≠ ⊤ :=
  (free_partition_finite hc L ε (Fact.out : 0 < L) hε).1.ne

theorem freePartition_ne_zero : freePartition c L ε ≠ 0 :=
  (lt_of_lt_of_le (lt_of_lt_of_le one_pos (one_le_quantumPartition L ε hε))
    (quantumPartition_le_free L ε hε hc)).ne'

theorem relativePartition_pos : 0 < relativePartition L ε hε c :=
  div_pos (lt_of_lt_of_le one_pos (one_le_toReal L ε hε hc))
    (ENNReal.toReal_pos (freePartition_ne_zero L ε hε hc) (freePartition_ne_top L ε hε hc))

theorem relativePartition_le_one : relativePartition L ε hε c ≤ 1 :=
  (div_le_one (ENNReal.toReal_pos (freePartition_ne_zero L ε hε hc) (freePartition_ne_top L ε hε hc))).mpr
    (ENNReal.toReal_mono (freePartition_ne_top L ε hε hc) (quantumPartition_le_free L ε hε hc))

theorem ofReal_relativePartition :
    ENNReal.ofReal (relativePartition L ε hε c) =
      quantumPartition L ε hε c / freePartition c L ε := by
  unfold relativePartition
  rw [ENNReal.ofReal_div_of_pos
    (ENNReal.toReal_pos (freePartition_ne_zero L ε hε hc) (freePartition_ne_top L ε hε hc)),
    ENNReal.ofReal_toReal (quantumPartition_ne_top L ε hε hc),
    ENNReal.ofReal_toReal (freePartition_ne_top L ε hε hc)]

theorem inv_ofReal_relativePartition :
    (ENNReal.ofReal (relativePartition L ε hε c))⁻¹ =
      (quantumPartition L ε hε c)⁻¹ * freePartition c L ε := by
  rw [ofReal_relativePartition L ε hε hc, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inr (ENNReal.inv_ne_top.mpr (freePartition_ne_zero L ε hε hc)))
      (Or.inr (ENNReal.inv_ne_zero.mpr (freePartition_ne_top L ε hε hc))), inv_inv]

theorem quantumPartition_eq_tsum_config :
    quantumPartition L ε hε c =
      ∑' n : ℤ →₀ ℕ, ENNReal.ofReal (Real.exp (-lam L ε hε c (configLabel n))) :=
  tsum_labels_eq (fun i : FockIdx => ENNReal.ofReal (Real.exp (-lam L ε hε c i)))

theorem lintegral_remainder_formula (f : (ℤ →₀ ℕ) → ℝ≥0∞) :
    ∫⁻ E, f (occupationConfig L ε hc E) * ENNReal.ofReal (Real.exp (-remainder L ε hε hc E))
        ∂fullWeightActionLaw hc L =
      (∑' n : ℤ →₀ ℕ, f n * ENNReal.ofReal (Real.exp (-lam L ε hε c (configLabel n)))) *
        (freePartition c L ε)⁻¹ := by
  have h := lintegral_comp_config hc L ε (Fact.out : 0 < L) hε (fun n =>
    f n * ENNReal.ofReal (Real.exp (-configurationRemainder c L ε (Fact.out : 0 < L) hε n)))
  refine h.trans ?_
  rw [← ENNReal.tsum_mul_right]
  refine tsum_congr fun n => ?_
  rw [boltzmann_configLabel L ε hε n]
  ring

theorem ofReal_ggeSymbol_config (n : ℤ →₀ ℕ) :
    ENNReal.ofReal (ggeSymbol L ε hε c (configLabel n)) =
      ENNReal.ofReal (Real.exp (-lam L ε hε c (configLabel n))) * (quantumPartition L ε hε c)⁻¹ := by
  have hpos : 0 < (quantumPartition L ε hε c).toReal :=
    lt_of_lt_of_le one_pos (one_le_toReal L ε hε hc)
  unfold ggeSymbol
  rw [div_eq_mul_inv, ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_inv_of_pos hpos,
    ENNReal.ofReal_toReal (quantumPartition_ne_top L ε hε hc)]

theorem tiltedDensity_eq (E : ℤ → ℝ) :
    tiltedDensity L ε hε hc E =
      ENNReal.ofReal (Real.exp (-remainder L ε hε hc E)) *
        ((quantumPartition L ε hε c)⁻¹ * freePartition c L ε) := by
  unfold tiltedDensity
  rw [div_eq_mul_inv, ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_inv_of_pos (relativePartition_pos L ε hε hc), inv_ofReal_relativePartition L ε hε hc]

theorem lintegral_comp_tilted (f : (ℤ →₀ ℕ) → ℝ≥0∞) :
    ∫⁻ E, f (occupationConfig L ε hc E) * tiltedDensity L ε hε hc E ∂fullWeightActionLaw hc L =
      ∑' n : ℤ →₀ ℕ, f n * ENNReal.ofReal (ggeSymbol L ε hε c (configLabel n)) := by
  have hne : (quantumPartition L ε hε c)⁻¹ * freePartition c L ε ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (quantumPartition_ne_zero L ε hε hc))
      (freePartition_ne_top L ε hε hc)
  have h1 : ∀ E : ℤ → ℝ, f (occupationConfig L ε hc E) * tiltedDensity L ε hε hc E =
      (f (occupationConfig L ε hc E) * ENNReal.ofReal (Real.exp (-remainder L ε hε hc E))) *
        ((quantumPartition L ε hε c)⁻¹ * freePartition c L ε) := fun E => by
    rw [tiltedDensity_eq L ε hε hc]
    ring
  simp_rw [h1]
  have hm : Measurable (fun E : ℤ → ℝ => f (occupationConfig L ε hc E) *
      ENNReal.ofReal (Real.exp (-remainder L ε hε hc E))) :=
    ((measurable_of_countable f).comp (admissibleOccupationConfiguration_measurable hc L _ ε)).mul
      (ENNReal.measurable_ofReal.comp
        (Real.measurable_exp.comp (quantumRemainderExtended_measurable hc L ε _ hε).neg))
  rw [lintegral_mul_const _ hm, lintegral_remainder_formula L ε hε hc f]
  have hZ : (freePartition c L ε)⁻¹ * freePartition c L ε = 1 :=
    ENNReal.inv_mul_cancel (freePartition_ne_zero L ε hε hc) (freePartition_ne_top L ε hε hc)
  calc (∑' n, f n * ENNReal.ofReal (Real.exp (-lam L ε hε c (configLabel n)))) *
        (freePartition c L ε)⁻¹ * ((quantumPartition L ε hε c)⁻¹ * freePartition c L ε)
      = (∑' n, f n * ENNReal.ofReal (Real.exp (-lam L ε hε c (configLabel n)))) *
        (quantumPartition L ε hε c)⁻¹ * ((freePartition c L ε)⁻¹ * freePartition c L ε) := by ring
    _ = _ := by
      rw [hZ, mul_one, ← ENNReal.tsum_mul_right]
      refine tsum_congr fun n => ?_
      rw [ofReal_ggeSymbol_config L ε hε hc n, mul_assoc]

theorem lintegral_exp_neg_remainder :
    ∫⁻ E, ENNReal.ofReal (Real.exp (-remainder L ε hε hc E)) ∂fullWeightActionLaw hc L =
      ENNReal.ofReal (relativePartition L ε hε c) := by
  have h := lintegral_remainder_formula L ε hε hc (fun _ => 1)
  simp only [one_mul] at h
  rw [h, ← quantumPartition_eq_tsum_config L ε hε hc, ofReal_relativePartition L ε hε hc, div_eq_mul_inv]

theorem remainder_nonneg (E : ℤ → ℝ) : 0 ≤ remainder L ε hε hc E :=
  configurationRemainder_nonneg L ε hε hc _

theorem remainder_measurable : Measurable (remainder L ε hε hc) :=
  quantumRemainderExtended_measurable hc L ε (Fact.out : 0 < L) hε

theorem tiltedDensity_measurable : Measurable (tiltedDensity L ε hε hc) :=
  ENNReal.measurable_ofReal.comp
    (((Real.measurable_exp.comp (remainder_measurable L ε hε hc).neg)).div_const _)

theorem occupationConfig_measurable : Measurable (occupationConfig L ε hc) :=
  admissibleOccupationConfiguration_measurable hc L (Fact.out : 0 < L) ε

theorem occupationConfig_ae_floor :
    ∀ᵐ E ∂fullWeightActionLaw hc L, ∀ m : ℤ, occupationConfig L ε hc E m = ⌊E m / ε⌋₊ := by
  filter_upwards [admissibleActionSet_ae hc L] with E hE m
  exact admissibleOccupationConfiguration_apply hc L (Fact.out : 0 < L) ε E hE m

theorem lintegral_tilted_univ :
    ∫⁻ E, tiltedDensity L ε hε hc E ∂fullWeightActionLaw hc L = 1 := by
  have h := lintegral_comp_tilted L ε hε hc (fun _ => 1)
  simp only [one_mul] at h
  rw [h, ← tsum_labels_eq (fun i : FockIdx => ENNReal.ofReal (ggeSymbol L ε hε c i))]
  exact tsum_ofReal_ggeSymbol L ε hε hc

theorem isProbabilityMeasure_tilted :
    IsProbabilityMeasure ((fullWeightActionLaw hc L).withDensity (tiltedDensity L ε hε hc)) :=
  ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact lintegral_tilted_univ L ε hε hc⟩

theorem map_tilted_eq_quantumOccupationLaw :
    ((fullWeightActionLaw hc L).withDensity (tiltedDensity L ε hε hc)).map (occupationConfig L ε hc) =
      quantumOccupationLaw L ε hε c := by
  apply Measure.ext_of_singleton
  intro n
  have hmeas := occupationConfig_measurable L ε hε hc
  have hS : MeasurableSet (occupationConfig L ε hc ⁻¹' {n}) := hmeas (measurableSet_singleton n)
  rw [Measure.map_apply hmeas (measurableSet_singleton n), withDensity_apply _ hS,
    ← lintegral_indicator hS]
  have h := lintegral_comp_tilted L ε hε hc (({n} : Set (ℤ →₀ ℕ)).indicator (fun _ => (1 : ℝ≥0∞)))
  have h2 : ∀ E : ℤ → ℝ, (occupationConfig L ε hc ⁻¹' {n}).indicator (tiltedDensity L ε hε hc) E =
      ({n} : Set (ℤ →₀ ℕ)).indicator (fun _ => (1 : ℝ≥0∞)) (occupationConfig L ε hc E) *
        tiltedDensity L ε hε hc E := fun E => by
    by_cases hE : occupationConfig L ε hc E = n
    · simp [Set.indicator, hE]
    · simp [Set.indicator, hE]
  simp_rw [h2]
  rw [h, tsum_eq_single n (fun n' hn' => by simp [Set.indicator, hn'])]
  unfold quantumOccupationLaw
  rw [Measure.sum_apply _ (measurableSet_singleton n), tsum_eq_single n]
  · simp [Set.indicator, labelConfigEquiv_symm]
  · intro n' hn'
    simp [Measure.dirac_apply' _ (measurableSet_singleton n), Set.indicator, hn']

theorem integrable_exp_neg_remainder :
    Integrable (fun E => Real.exp (-remainder L ε hε hc E)) (fullWeightActionLaw hc L) := by
  refine Integrable.mono' (integrable_const (1 : ℝ))
    (Real.measurable_exp.comp (remainder_measurable L ε hε hc).neg).aestronglyMeasurable
    (Filter.Eventually.of_forall fun E => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (remainder_nonneg L ε hε hc E))

theorem integral_exp_neg_remainder :
    ∫ E, Real.exp (-remainder L ε hε hc E) ∂fullWeightActionLaw hc L =
      relativePartition L ε hε c := by
  have h := integral_eq_lintegral_of_nonneg_ae (μ := fullWeightActionLaw hc L)
    (f := fun E => Real.exp (-remainder L ε hε hc E))
    (Filter.Eventually.of_forall fun E => (Real.exp_pos _).le)
    (Real.measurable_exp.comp (remainder_measurable L ε hε hc).neg).aestronglyMeasurable
  rw [h, lintegral_exp_neg_remainder L ε hε hc, ENNReal.toReal_ofReal (relativePartition_pos L ε hε hc).le]

theorem gge_diagonal (i : FockIdx) :
    ⟪LLFPExtChargeFockBasis L ε hε i, gge L ε hε c hc (LLFPExtChargeFockBasis L ε hε i)⟫_ℂ =
      ((ggeSymbol L ε hε c i : ℝ) : ℂ) := by
  classical
  rw [gge_eq, boundedDiag_basis, inner_smul_right]
  have h : ⟪LLFPExtChargeFockBasis L ε hε i, LLFPExtChargeFockBasis L ε hε i⟫_ℂ = 1 := by
    simpa using orthonormal_iff_ite.mp (LLFPExtChargeFockBasis L ε hε).orthonormal i i
  rw [h, mul_one]

end Proof

/-- **LLFP-S5-005.**  Fix `L > 0`, `ε > 0` and a frozen-class coefficient sequence `c` (`0 < c₋ ≤ c j ≤ c₊`),
`W = weight c`.  Let `P_W = fullWeightActionLaw` be the product of the exponential laws of rates `W(2π m/L)`,
`R_ε = remainder` the exact quantum remainder (`ε ∑ₐ (W(k_a) - W(p_a))` on the admissible floor configuration
`n^ε = occupationConfig`, `0` elsewhere), `Z^q = quantumPartition` and `Z^0 = freePartition`.

1. `C_ε = Z^q/Z^0` (real ratio of finite values) satisfies `0 < C_ε ≤ 1`, and `ofReal C_ε = Z^q/Z^0` in `ℝ≥0∞`.
2. `R_ε ≥ 0`, `exp(-R_ε)` is `P_W`-integrable, and `C_ε = E_{P_W} exp(-R_ε)`, also as an extended
   nonnegative lower integral `ofReal C_ε = ∫⁻ ofReal(exp(-R_ε)) dP_W`.
3. `n^ε(E)_m = ⌊E_m/ε⌋₊` for every `m`, `P_W`-a.e.
4. For every Bethe label `i`, the diagonal entry of `Γ = exp(-K)/Z^q` is `⟨b_i, Γ b_i⟩ = exp(-λ_i)/Z^q`.
5. `Q = (exp(-R_ε)/C_ε) P_W` is a probability measure, and its pushforward by `n^ε` is the exact quantum
   occupation law `quantumOccupationLaw` (weights `⟨b, Γ b⟩` along the Bethe-label/configuration bijection);
   equivalently, for every occupation observable `f : (ℤ →₀ ℕ) → ℝ≥0∞`,
   `E_{Q}[f(n^ε)] = ∑ₙ f(n) ⟨b_{label n}, Γ b_{label n}⟩`. -/
theorem llfp_s5_005 (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε) {c : ℕ → ℝ} (hc : CoefficientBounds c) :
    (0 < relativePartition L ε hε c ∧ relativePartition L ε hε c ≤ 1 ∧
      ENNReal.ofReal (relativePartition L ε hε c) = quantumPartition L ε hε c / freePartition c L ε) ∧
    ((∀ E : ℤ → ℝ, 0 ≤ remainder L ε hε hc E) ∧
      Integrable (fun E => Real.exp (-remainder L ε hε hc E)) (fullWeightActionLaw hc L) ∧
      relativePartition L ε hε c = ∫ E, Real.exp (-remainder L ε hε hc E) ∂fullWeightActionLaw hc L ∧
      ENNReal.ofReal (relativePartition L ε hε c) =
        ∫⁻ E, ENNReal.ofReal (Real.exp (-remainder L ε hε hc E)) ∂fullWeightActionLaw hc L) ∧
    (∀ᵐ E ∂fullWeightActionLaw hc L, ∀ m : ℤ, occupationConfig L ε hc E m = ⌊E m / ε⌋₊) ∧
    (∀ i : FockIdx,
      ⟪LLFPExtChargeFockBasis L ε hε i, gge L ε hε c hc (LLFPExtChargeFockBasis L ε hε i)⟫_ℂ =
        ((Real.exp (-lam L ε hε c i) / (quantumPartition L ε hε c).toReal : ℝ) : ℂ)) ∧
    (IsProbabilityMeasure ((fullWeightActionLaw hc L).withDensity (tiltedDensity L ε hε hc)) ∧
      ((fullWeightActionLaw hc L).withDensity (tiltedDensity L ε hε hc)).map (occupationConfig L ε hc) =
        quantumOccupationLaw L ε hε c ∧
      ∀ f : (ℤ →₀ ℕ) → ℝ≥0∞,
        ∫⁻ E, f (occupationConfig L ε hc E) ∂((fullWeightActionLaw hc L).withDensity
            (tiltedDensity L ε hε hc)) =
          ∑' n : ℤ →₀ ℕ, f n * ENNReal.ofReal (ggeSymbol L ε hε c (labelConfigEquiv.symm n))) := by
  refine ⟨⟨relativePartition_pos L ε hε hc, relativePartition_le_one L ε hε hc,
      ofReal_relativePartition L ε hε hc⟩,
    ⟨remainder_nonneg L ε hε hc, integrable_exp_neg_remainder L ε hε hc,
      (integral_exp_neg_remainder L ε hε hc).symm,
      (lintegral_exp_neg_remainder L ε hε hc).symm⟩,
    occupationConfig_ae_floor L ε hε hc, gge_diagonal L ε hε hc, isProbabilityMeasure_tilted L ε hε hc,
    map_tilted_eq_quantumOccupationLaw L ε hε hc, fun f => ?_⟩
  rw [← lintegral_map (measurable_of_countable f) (occupationConfig_measurable L ε hε hc),
    map_tilted_eq_quantumOccupationLaw L ε hε hc]
  unfold quantumOccupationLaw
  rw [lintegral_sum_measure]
  refine tsum_congr fun n => ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, mul_comm]

end LiebLiniger.FixedPeriod.S5005
