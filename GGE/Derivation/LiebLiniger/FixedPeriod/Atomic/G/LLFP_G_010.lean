import LiebLiniger.FixedPeriod.Atomic.G.G010Kernels
import LiebLiniger.FixedPeriod.Atomic.S5.LLFP_S5_008

/-! LLFP-G-010, support-only: weighted quantum and classical RDMs are
Bochner integrable in trace norm under the unchanged full-weight action law.
Frozen source SHA-256 25a483881c26ee04fa800ee5334abf5af5accd89bdc1f84459e09cafd36fd561,
lines 1232-1238. This does not assert G-011 or G-012 or node acceptance. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open LiebLiniger.FixedPeriod.Conditional LiebLiniger.FixedPeriod.Spectral
open LiebLiniger.FixedPeriod.S5Density LiebLiniger.FixedPeriod.Quantum
namespace LiebLiniger.FixedPeriod.G010

/-- The literal product D_epsilon(E) T_epsilon(E), with real scalar action. -/
def weightedQuantumRDM (L : ℝ) [Fact (0 < L)] {c : ℕ → ℝ}
    (hc : NlsGge.CoefficientBounds c) (k : ℕ) (ε : ℝ) : (ℤ → ℝ) →
    LLFPB6_TraceClass (SymmetricSector (volume : Measure (AddCircle L)) k) :=
  fun E => quantumDensity L hc ε E • LLFPQ6_scaledRDM hc L k ε E

/-- The literal product D(E) T(E), with the prescribed classical zero extension. -/
def weightedClassicalRDM (L : ℝ) [Fact (0 < L)] {c : ℕ → ℝ}
    (hc : NlsGge.CoefficientBounds c) (k : ℕ) : (ℤ → ℝ) →
    LLFPB6_TraceClass (SymmetricSector (volume : Measure (AddCircle L)) k) :=
  fun E => classicalDensity L (c := c) E • classicalRDM L hc k E

/-- The weighted classical zero extension is Bochner integrable in trace norm. -/
theorem weighted_classical_integrable (L : ℝ) [Fact (0 < L)]
    {c : ℕ → ℝ} (hc : NlsGge.CoefficientBounds c) (k : ℕ) :
    Integrable (weightedClassicalRDM L hc k)
      (fullWeightActionLaw hc L) := by
  have hM := mass_pow_integrable L hc k
  apply (hM.const_mul (1 / Nls004.g30TargetNormalizer L c)).mono'
    (((classicalDensity_measurable L hc).stronglyMeasurable.smul
      (classicalRDM_stronglyMeasurable L hc k)).aestronglyMeasurable)
  filter_upwards [admissibleActionSet_ae hc L] with E hE
  have hd := classicalDensity_bounds L hc E
  change ‖classicalDensity L (c := c) E • classicalRDM L hc k E‖ ≤
    1 / Nls004.g30TargetNormalizer L c * (∑' m, E m) ^ k
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hd.1, classicalRDM_norm L hc k E hE]
  exact mul_le_mul_of_nonneg_right hd.2 (pow_nonneg (tsum_nonneg hE.1) k)

/-- Quantitative domination step. The bound argument is supplied by S5-008
in the final theorem; it is not an additional source hypothesis. -/
theorem weighted_quantum_integrable_of_bound (L : ℝ) [Fact (0 < L)]
    {c : ℕ → ℝ} (hc : NlsGge.CoefficientBounds c) (k : ℕ) (ε : ℝ) (hε : 0 < ε)
    (hdensity : ∀ E : ℤ → ℝ, 0 ≤ quantumDensity L hc ε E ∧
      quantumDensity L hc ε E ≤ 2 / Nls004.g30TargetNormalizer L c) :
    Integrable (weightedQuantumRDM L hc k ε)
      (fullWeightActionLaw hc L) := by
  have hM := mass_pow_integrable L hc k
  have hZ := classicalNormalizer_pos L hc
  apply (hM.const_mul (2 / Nls004.g30TargetNormalizer L c)).mono'
    (((quantumDensity_measurable L hc ε).stronglyMeasurable.smul
      (quantumRDM_stronglyMeasurable L hc k ε hε)).aestronglyMeasurable)
  filter_upwards [admissibleActionSet_ae hc L] with E hE
  have hd := hdensity E
  change ‖quantumDensity L hc ε E • LLFPQ6_scaledRDM hc L k ε E‖ ≤
    2 / Nls004.g30TargetNormalizer L c * (∑' m, E m) ^ k
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hd.1]
  exact mul_le_mul hd.2 (quantumRDM_norm_le L hc k ε hε E hE)
    (norm_nonneg _) (div_nonneg (by norm_num) hZ.le)

/-- The packet's two integrals exist for every fixed k ≥ 1 and all sufficiently
small positive epsilon. The scalar densities and quantum RDM are the existing
providers; `classicalRDM` is their classical angle kernel with the prescribed
zero extension. The source spelling `bocher` is retained from the work packet. -/
theorem weighted_rdm_bocher_integrable (L : ℝ) [Fact (0 < L)]
    {c : ℕ → ℝ} (hc : NlsGge.CoefficientBounds c) (k : ℕ) (_hk : 1 ≤ k) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioc (0 : ℝ) ε₀,
      Integrable (weightedQuantumRDM L hc k ε)
        (fullWeightActionLaw hc L) ∧
      Integrable (weightedClassicalRDM L hc k)
        (fullWeightActionLaw hc L) := by
  obtain ⟨ε₀, hε₀, hdensity⟩ := quantumDensity_eventual_bound L hc
  exact ⟨ε₀, hε₀, fun ε hε =>
    ⟨weighted_quantum_integrable_of_bound L hc k ε hε.1 (hdensity ε hε),
      weighted_classical_integrable L hc k⟩⟩

end LiebLiniger.FixedPeriod.G010
