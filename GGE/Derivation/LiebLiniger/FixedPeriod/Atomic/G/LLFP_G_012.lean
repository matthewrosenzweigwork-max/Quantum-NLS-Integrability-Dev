import LiebLiniger.FixedPeriod.Atomic.G.G012Kernels
import LiebLiniger.FixedPeriod.Atomic.G.G012Estimates

/-! Support-only LLFP-G-012: scalar dominated convergence with the unchanged
full-weight law, followed by the Bochner trace-norm estimate. Source 1232-1245.
Q6-015 is conditional-closed and S5-008 is support, so this is not node acceptance. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
open LiebLiniger.FixedPeriod.Conditional LiebLiniger.FixedPeriod.Spectral
open LiebLiniger.FixedPeriod.S5Density LiebLiniger.FixedPeriod.Quantum
open LiebLiniger.FixedPeriod.G010
namespace LiebLiniger.FixedPeriod.G012

variable (L : ℝ) [Fact (0 < L)] {c : ℕ → ℝ} (hc : NlsGge.CoefficientBounds c)

/-- Both dominating functions are integrable before dominated convergence. -/
theorem error_dominators_integrable (k : ℕ) :
    Integrable (fun E : ℤ → ℝ => (4 / Nls004.g30TargetNormalizer L c) * (∑' m, E m) ^ k)
      (fullWeightActionLaw hc L) ∧
    Integrable (fun E : ℤ → ℝ => (3 / Nls004.g30TargetNormalizer L c) * (∑' m, E m) ^ k)
      (fullWeightActionLaw hc L) :=
  ⟨(mass_pow_integrable L hc k).const_mul _, (mass_pow_integrable L hc k).const_mul _⟩

/-- Both scalar error integrals exist throughout a common positive interval. -/
theorem errors_eventually_integrable (k : ℕ) (hk : 1 ≤ k) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioc (0 : ℝ) ε₀,
      Integrable (kernelError L hc k ε) (fullWeightActionLaw hc L) ∧
      Integrable (densityError L hc k ε) (fullWeightActionLaw hc L) := by
  obtain ⟨ε₀, hε₀, hq⟩ := quantumDensity_eventual_bound L hc
  refine ⟨ε₀, hε₀, fun ε hε => ?_⟩
  have hm := errors_aestronglyMeasurable L hc k ε hε.1
  have hb := errors_bound L hc k hk ε hε.1 (hq ε hε)
  have hi := error_dominators_integrable L hc k
  exact ⟨hi.1.mono' hm.1 (hb.mono fun _ h => h.1),
    hi.2.mono' hm.2 (hb.mono fun _ h => h.2)⟩

/-- The two scalar dominated-convergence applications along the full epsilon family. -/
theorem scalar_errors_tendsto (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun ε : ℝ => ∫ E, kernelError L hc k ε E ∂fullWeightActionLaw hc L)
      (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun ε : ℝ => ∫ E, densityError L hc k ε E ∂fullWeightActionLaw hc L)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨ε₀, hε₀, hq⟩ := quantumDensity_eventual_bound L hc
  have hI : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioc (0 : ℝ) ε₀ :=
    mem_nhdsGT_iff_exists_Ioc_subset.mpr ⟨ε₀, hε₀, Subset.rfl⟩
  have hm := hI.mono fun ε hε => errors_aestronglyMeasurable L hc k ε hε.1
  have hb := hI.mono fun ε hε => errors_bound L hc k hk ε hε.1 (hq ε hε)
  have hi := error_dominators_integrable L hc k
  have ht := errors_tendsto_ae L hc k hk
  constructor
  · have h := tendsto_integral_filter_of_dominated_convergence
      (fun E : ℤ → ℝ => (4 / Nls004.g30TargetNormalizer L c) * (∑' m, E m) ^ k)
      (hm.mono fun _ h => h.1)
      (hb.mono fun _ h => h.mono fun _ hE => hE.1) hi.1
      (ht.mono fun _ h => h.1)
    simpa only [integral_zero] using h
  · have h := tendsto_integral_filter_of_dominated_convergence
      (fun E : ℤ → ℝ => (3 / Nls004.g30TargetNormalizer L c) * (∑' m, E m) ^ k)
      (hm.mono fun _ h => h.2)
      (hb.mono fun _ h => h.mono fun _ hE => hE.2) hi.2
      (ht.mono fun _ h => h.2)
    simpa only [integral_zero] using h

/-- The explicit sum of scalar errors required in the frozen obligation. -/
theorem scalar_error_sum_tendsto (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun ε : ℝ =>
      (∫ E, kernelError L hc k ε E ∂fullWeightActionLaw hc L) +
      (∫ E, densityError L hc k ε E ∂fullWeightActionLaw hc L))
      (𝓝[>] 0) (𝓝 0) := by
  have h := scalar_errors_tendsto L hc k hk
  simpa only [zero_add] using h.1.add h.2

/-- Algebraic decomposition uses the existing products without changing representatives. -/
theorem weighted_difference_eq (k : ℕ) (ε : ℝ) (E : ℤ → ℝ) :
    weightedQuantumRDM L hc k ε E - weightedClassicalRDM L hc k E =
      quantumDensity L hc ε E • (LLFPQ6_scaledRDM hc L k ε E - classicalRDM L hc k E) +
      (quantumDensity L hc ε E - classicalDensity L (c := c) E) • classicalRDM L hc k E :=
  smul_sub_decomposition (quantumDensity L hc ε E) (classicalDensity L (c := c) E)
    (LLFPQ6_scaledRDM hc L k ε E) (classicalRDM L hc k E)

/-- Pointwise trace norm is bounded by precisely the two scalar errors. -/
theorem weighted_difference_norm_le (k : ℕ) (ε : ℝ)
    (hq : ∀ E : ℤ → ℝ, 0 ≤ quantumDensity L hc ε E)
    (E : ℤ → ℝ) (hE : E ∈ admissibleActionSet c L) :
    ‖weightedQuantumRDM L hc k ε E - weightedClassicalRDM L hc k E‖ ≤
      kernelError L hc k ε E + densityError L hc k ε E := by
  have h := smul_sub_norm_le (quantumDensity L hc ε E) (classicalDensity L (c := c) E)
    (hq E) (LLFPQ6_scaledRDM hc L k ε E) (classicalRDM L hc k E)
  exact h.trans_eq (congrArg (fun r : ℝ =>
    quantumDensity L hc ε E * ‖LLFPQ6_scaledRDM hc L k ε E - classicalRDM L hc k E‖ +
      |quantumDensity L hc ε E - classicalDensity L (c := c) E| * r)
    (classicalRDM_norm L hc k E hE))

/-- The quantum Bochner expectation of the original weighted product. -/
def quantumRDMIntegral (k : ℕ) (ε : ℝ) :
    LLFPB6_TraceClass (SymmetricSector (volume : Measure (AddCircle L)) k) :=
  ∫ E, weightedQuantumRDM L hc k ε E ∂fullWeightActionLaw hc L

/-- The classical Bochner expectation of the original weighted product. -/
def classicalRDMIntegral (k : ℕ) :
    LLFPB6_TraceClass (SymmetricSector (volume : Measure (AddCircle L)) k) :=
  ∫ E, weightedClassicalRDM L hc k E ∂fullWeightActionLaw hc L

/-- Linearity is applied only after both original Bochner integrals exist. -/
theorem integral_difference_eq (k : ℕ) (ε : ℝ)
    (hq : Integrable (weightedQuantumRDM L hc k ε) (fullWeightActionLaw hc L))
    (hd : Integrable (weightedClassicalRDM L hc k) (fullWeightActionLaw hc L)) :
    (∫ E, weightedQuantumRDM L hc k ε E - weightedClassicalRDM L hc k E
      ∂fullWeightActionLaw hc L) = quantumRDMIntegral L hc k ε - classicalRDMIntegral L hc k :=
  integral_sub hq hd

/-- G-010 and the scalar domination give the source Bochner norm estimate. -/
theorem integral_error_eventually_le (k : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ‖quantumRDMIntegral L hc k ε - classicalRDMIntegral L hc k‖ ≤
        (∫ E, kernelError L hc k ε E ∂fullWeightActionLaw hc L) +
        (∫ E, densityError L hc k ε E ∂fullWeightActionLaw hc L) := by
  obtain ⟨a, ha, hi⟩ := weighted_rdm_bocher_integrable L hc k hk
  obtain ⟨b, hb, he⟩ := errors_eventually_integrable L hc k hk
  obtain ⟨d, hd, hq⟩ := quantumDensity_eventual_bound L hc
  have hI (r : ℝ) (hr : 0 < r) : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioc (0 : ℝ) r :=
    mem_nhdsGT_iff_exists_Ioc_subset.mpr ⟨r, hr, Subset.rfl⟩
  filter_upwards [hI a ha, hI b hb, hI d hd] with ε hεa hεb hεd
  have hw := hi ε hεa
  have herr := he ε hεb
  exact integral_sub_norm_le (fullWeightActionLaw hc L)
    (weightedQuantumRDM L hc k ε) (weightedClassicalRDM L hc k)
    (kernelError L hc k ε) (densityError L hc k ε) hw.1 hw.2 herr.1 herr.2
    ((admissibleActionSet_ae hc L).mono fun E hE =>
      weighted_difference_norm_le L hc k ε (fun E => (hq ε hεd E).1) E hE)

/-- Support-only full-family trace-norm convergence, with no extra hypotheses.
The trace-class carrier norm is the source trace norm, as in Q6-015. -/
theorem changing_density_rdm_tendsto (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun ε : ℝ => ‖quantumRDMIntegral L hc k ε - classicalRDMIntegral L hc k‖)
      (𝓝[>] 0) (𝓝 0) := by
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (integral_error_eventually_le L hc k hk) (scalar_error_sum_tendsto L hc k hk)

end LiebLiniger.FixedPeriod.G012
