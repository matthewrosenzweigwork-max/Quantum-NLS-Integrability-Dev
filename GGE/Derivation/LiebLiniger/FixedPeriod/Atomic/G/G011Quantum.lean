import LiebLiniger.FixedPeriod.Atomic.G.LLFP_G_010
import LiebLiniger.FixedPeriod.Atomic.G.LLFP_G_001

/-! LLFP-G-011: the factorial reduced density of the actual diagonal GGE.
The occupation-law pushforward proves the countable partial-trace formula
directly in trace class. Integrability and absolute summability precede all
uses of the infinite spectral expansion. No unbounded Fock observable is
inserted into the bounded-observable trace formula. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal InnerProductSpace
namespace LiebLiniger.FixedPeriod.G011
open Quantum Spectral Conditional S5003 S5005 G001 S5Density G010 EXT A008

attribute [local instance] cfgMeasurableSpace cfgDiscreteMeasurableSpace

/-- Factorial partial trace of the normalized, concrete Bethe vector at `n`.
The fixed spectator bases are the existing Q6 bases. -/
abbrev configurationRDM (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε)
    (k : ℕ) (n : ℤ →₀ ℕ) :
    LLFPB6_TraceClass (SymmetricSector (volume : Measure (AddCircle L)) k) :=
  LLFPGBind_configurationRDM L ε hε
    (LLFPGBind_chosenIndex (volume : Measure (AddCircle L)))
    (LLFPGBind_chosenBasis (volume : Measure (AddCircle L))) k n

/-- The vector whose factorial partial trace defines `configurationRDM` is
exactly the corresponding eigenvector in the accepted GGE Fock basis. -/
theorem configurationEigenstate_eq (L : ℝ) [Fact (0 < L)]
    (ε : ℝ) (hε : 0 < ε) (n : ℤ →₀ ℕ) :
    LLFPExtChargeFockBasis L ε hε (configLabel n) =
      lp.single (E := fun N : ℕ => SymmetricSector (volume : Measure (AddCircle L)) N) 2
        (configurationSize n) (LLFPGBind_configurationVec L ε hε n) := by
  exact congrFun (LLFPExtChargeFockBasis_coe L ε hε) (configLabel n)

/-- The factorial partial trace of the actual GGE in its accepted Bethe
spectral decomposition. The coefficient is a matrix element of `S5003.gge`,
not a new ensemble or an action-space definition. -/
def quantumEnsembleRDM (L : ℝ) [Fact (0 < L)] {c : ℕ → ℝ}
    (hc : NlsGge.CoefficientBounds c) (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    LLFPB6_TraceClass (SymmetricSector (volume : Measure (AddCircle L)) k) :=
  ∑' n : ℤ →₀ ℕ,
    (inner ℂ (LLFPExtChargeFockBasis L ε hε (configLabel n))
      (gge L ε hε c hc (LLFPExtChargeFockBasis L ε hε (configLabel n)))).re •
        configurationRDM L ε hε k n

private theorem gge_coefficient (L : ℝ) [Fact (0 < L)] {c : ℕ → ℝ}
    (hc : NlsGge.CoefficientBounds c) (ε : ℝ) (hε : 0 < ε) (n : ℤ →₀ ℕ) :
    (inner ℂ (LLFPExtChargeFockBasis L ε hε (configLabel n))
      (gge L ε hε c hc (LLFPExtChargeFockBasis L ε hε (configLabel n)))).re =
      ggeSymbol L ε hε c (configLabel n) := by
  rw [gge_eq, boundedDiag_basis, inner_smul_right,
    inner_self_eq_norm_sq_to_K,
    (LLFPExtChargeFockBasis L ε hε).orthonormal.norm_eq_one]
  norm_num

private theorem configuration_integrable {K : Type*} [NormedAddCommGroup K]
    [NormedSpace ℝ K] (L : ℝ) [Fact (0 < L)] {c : ℕ → ℝ}
    (hc : NlsGge.CoefficientBounds c) (ε : ℝ) (hε : 0 < ε)
    (g : (ℤ →₀ ℕ) → K)
    (hg : Integrable (fun E => labelDensity L ε hε hc E •
      g (occupationConfig L ε hc E)) (fullWeightActionLaw hc L)) :
    Integrable g (quantumOccupationLaw L ε hε c) := by
  have hm : StronglyMeasurable g :=
    LLFPB6_stronglyMeasurable_countable_factor id measurable_id g
  rw [← map_tilted_eq_quantumOccupationLaw L ε hε hc]
  apply (integrable_map_measure hm.aestronglyMeasurable
    (occupationConfig_measurable L ε hε hc).aemeasurable).mpr
  apply (integrable_withDensity_iff_integrable_smul'
    (tiltedDensity_measurable L ε hε hc)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mpr
  simpa only [Function.comp_def, tiltedDensity_toReal L ε hε hc] using hg

private theorem configuration_integral {K : Type*} [NormedAddCommGroup K]
    [NormedSpace ℝ K] [CompleteSpace K] (L : ℝ) [Fact (0 < L)] {c : ℕ → ℝ}
    (hc : NlsGge.CoefficientBounds c) (ε : ℝ) (hε : 0 < ε)
    (g : (ℤ →₀ ℕ) → K)
    (hg : Integrable (fun E => labelDensity L ε hε hc E •
      g (occupationConfig L ε hc E)) (fullWeightActionLaw hc L)) :
    (∫ E, labelDensity L ε hε hc E • g (occupationConfig L ε hc E)
      ∂fullWeightActionLaw hc L) =
      ∑' n : ℤ →₀ ℕ, ggeSymbol L ε hε c (configLabel n) • g n := by
  have hi := configuration_integrable L hc ε hε g hg
  have hm : StronglyMeasurable g :=
    LLFPB6_stronglyMeasurable_countable_factor id measurable_id g
  have he : (∫ E, labelDensity L ε hε hc E • g (occupationConfig L ε hc E)
      ∂fullWeightActionLaw hc L) =
      ∫ E, g (occupationConfig L ε hc E)
        ∂(fullWeightActionLaw hc L).withDensity (tiltedDensity L ε hε hc) := by
    rw [integral_withDensity_eq_integral_toReal_smul
      (tiltedDensity_measurable L ε hε hc)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [tiltedDensity_toReal L ε hε hc]
  rw [he, ← integral_map (occupationConfig_measurable L ε hε hc).aemeasurable
    hm.aestronglyMeasurable, map_tilted_eq_quantumOccupationLaw L ε hε hc]
  unfold quantumOccupationLaw at hi ⊢
  rw [integral_sum_measure hi]
  apply tsum_congr
  intro n
  rw [integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (ggeSymbol_nonneg L ε hε _), labelConfigEquiv_symm]

/-- Absolute trace-norm summability of the factorial GGE partial trace is
proved before its totalized series is used. -/
theorem quantumEnsembleRDM_summable (L : ℝ) [Fact (0 < L)]
    {c : ℕ → ℝ} (hc : NlsGge.CoefficientBounds c) (k : ℕ)
    (ε : ℝ) (hε : 0 < ε)
    (hi : Integrable (weightedQuantumRDM L hc k ε) (fullWeightActionLaw hc L)) :
    Summable (fun n : ℤ →₀ ℕ =>
      ‖ggeSymbol L ε hε c (configLabel n) • configurationRDM L ε hε k n‖) := by
  have he : (fun E => labelDensity L ε hε hc E •
      ((ε ^ k) • configurationRDM L ε hε k (occupationConfig L ε hc E))) =
      weightedQuantumRDM L hc k ε := by
    funext E
    simp only [weightedQuantumRDM, quantumDensity_eq_labelDensity L hc ε hε,
      LLFPQ6_scaledRDM, dite_eq_left hε, LLFPGBind_scaledRDM]
  have hgi : Integrable (fun E => labelDensity L ε hε hc E •
      ((ε ^ k) • configurationRDM L ε hε k (occupationConfig L ε hc E)))
      (fullWeightActionLaw hc L) := by
    exact hi.congr (Filter.Eventually.of_forall fun E => (congrFun he E).symm)
  have hg := configuration_integrable L hc ε hε
    (fun n => (ε ^ k) • configurationRDM L ε hε k n) hgi
  have hs := hg.summable_of_dirac
  have hs' : Summable (fun n : ℤ →₀ ℕ =>
      ε ^ k * ‖ggeSymbol L ε hε c (configLabel n) • configurationRDM L ε hε k n‖) := by
    apply hs.congr
    intro n
    simp only [ENNReal.toReal_ofReal (ggeSymbol_nonneg L ε hε _),
      labelConfigEquiv_symm, norm_smul, Real.norm_of_nonneg (ggeSymbol_nonneg L ε hε _),
      Real.norm_of_nonneg (pow_nonneg hε.le k)]
    exact mul_left_comm _ _ _
  exact (summable_mul_left_iff (pow_ne_zero k hε.ne')).mp hs'

set_option maxHeartbeats 800000 in
/-- The actual factorial GGE RDM equals its weighted action-space Bochner
mixture. The premise is discharged by G-010 in the node export. -/
theorem quantumEnsembleRDM_eq_integral (L : ℝ) [Fact (0 < L)]
    {c : ℕ → ℝ} (hc : NlsGge.CoefficientBounds c) (k : ℕ)
    (ε : ℝ) (hε : 0 < ε)
    (hi : Integrable (weightedQuantumRDM L hc k ε) (fullWeightActionLaw hc L)) :
    (ε ^ k) • quantumEnsembleRDM L hc k ε hε =
      ∫ E, weightedQuantumRDM L hc k ε E ∂fullWeightActionLaw hc L := by
  have hs := (quantumEnsembleRDM_summable L hc k ε hε hi).of_norm
  have he : (fun E => labelDensity L ε hε hc E •
      ((ε ^ k) • configurationRDM L ε hε k (occupationConfig L ε hc E))) =
      weightedQuantumRDM L hc k ε := by
    funext E
    simp only [weightedQuantumRDM, quantumDensity_eq_labelDensity L hc ε hε,
      LLFPQ6_scaledRDM, dite_eq_left hε, LLFPGBind_scaledRDM]
  have hgi : Integrable (fun E => labelDensity L ε hε hc E •
      ((ε ^ k) • configurationRDM L ε hε k (occupationConfig L ε hc E)))
      (fullWeightActionLaw hc L) := by
    exact hi.congr (Filter.Eventually.of_forall fun E => (congrFun he E).symm)
  have heint := integral_congr_ae (μ := fullWeightActionLaw hc L)
    (Filter.Eventually.of_forall fun E => congrFun he E)
  refine Eq.trans ?_ heint
  rw [configuration_integral L hc ε hε
    (fun n => (ε ^ k) • configurationRDM L ε hε k n) hgi]
  unfold quantumEnsembleRDM
  simp_rw [gge_coefficient L hc ε hε]
  rw [← hs.tsum_const_smul]
  apply tsum_congr
  intro n
  exact smul_comm _ _ _

end LiebLiniger.FixedPeriod.G011
