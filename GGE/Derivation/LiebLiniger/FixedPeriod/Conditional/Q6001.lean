import LiebLiniger.FixedPeriod.Conditional.GBind
import LiebLiniger.FixedPeriod.Conditional.F0006Conditional
import LiebLiniger.FixedPeriod.Conditional.TraceBActionAngle
import LiebLiniger.FixedPeriod.Quantum.CountableTorusHaar
import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_013
import LiebLiniger.FixedPeriod.Quantum.WeylUnitary
import LiebLiniger.FixedPeriod.Quantum.SymmetricTensorBridges

/-!
# LLFP-Q6-001, CONDITIONAL on `LLFP-EXT-BIRKHOFF` (support-only, no ledger credit, no node credit)

Frozen source `handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex` (SHA-256
`25a48388...fd561`), proof of `fld:thm:eigenstate`, branch `M = 0` (l.1188-1189): *if `E_m ≥ 0` and `∑ E_m = 0`
then all occupations and particles vanish; the Bethe vector is the vacuum, its Weyl expectation is
`exp(-ε‖f‖²/2) → 1`, every `k ≥ 1` reduced density matrix is zero and `λ_E` is the point mass at zero.*

The atomic record only PROPOSES the predicates `EigenstateWeylLimit L E` and `EigenstateRDMTraceNormLimit L E`;
neither exists in the repository.  They are defined here from existing repository objects:

* `Ψ_{ε,E}` = the Fock vector `lp.single N (LLFPGBind_eigenstate ..)`, `N = |n^ε(E)|`, the explicit EXT-BETHE
  Bethe vector at the floor-occupation label (`GBind`), in `FockSpace (volume : Measure (AddCircle L))`;
* `B_ε(f)` = the accepted `Quantum.exponentialWeyl` (`weylOperator (√ε) f`), same form as accepted Q2-022;
* `γ^(k)_{ε,E}` and `ε^k γ^(k)` = `LLFPGBind_scaledRDM` with the fixed chosen spectator bases, valued in the
  trace-class space `LLFPB6_TraceClass (Sym^k)` of TRACEB (quotient norm = the trace norm of the nuclear
  realization);
* `λ_E` = the image of the countable-product Haar probability of the phase torus `ℤ → Circle` under
  `θ ↦ Φ_L⁻¹ ((√E_{-n} θ_n)_n)`; `Φ_L⁻¹ = LLFPCond_aux_F6_inv L Φ` is the inverse of the period-`L`
  transport `LLFPBirkhoffPeriodMap L Φ` of the unit-period Birkhoff map `Φ` (F0-006).  Phases at zero
  action coordinates are irrelevant (amplitude `0`), which is the source's "independent uniform phases on
  the positive coordinates".  `λ_E := 0` off the finite-mass carrier (junk, never used for admissible `E`).

Provider contract: `LLFPExtBirkhoffContract Φ` (`BirkhoffContract`).  Field used: `toCanonicalMap.mass` (BK2) ONLY,
to obtain `Φ.symm 0 = 0` (source: "the Birkhoff mass identity sends zero actions to `u = 0`").
-/

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Filter Topology NlsGge NlsGge.Pilot
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Spectral
open scoped InnerProductSpace

section Defs

variable {c : ℕ → ℝ} (cb : CoefficientBounds c) (L : ℝ) [Fact (0 < L)]

/-- The count `N_ε = |n^ε(E)|` and sector vector `Ψ_{ε,E}` of the explicit Bethe eigenstate, as a Fock vector. -/
def LLFPQ6_fockEigenstate (ε : ℝ) (hε : 0 < ε) (E : ℤ → ℝ) : FockSpace (volume : Measure (AddCircle L)) :=
  lp.single (E := fun n : ℕ => SymmetricSector (volume : Measure (AddCircle L)) n) 2
    (configurationSize (admissibleOccupationConfiguration cb L (Fact.out : 0 < L) ε E))
    (LLFPGBind_eigenstate cb L ε hε E)

/-- `⟨Ψ_{ε,E}, B_ε(f) Ψ_{ε,E}⟩` (value `0` for `ε ≤ 0`, never used). -/
def LLFPQ6_weylExpectation (ε : ℝ) (E : ℤ → ℝ) (f : Lp ℂ 2 (volume : Measure (AddCircle L))) : ℂ :=
  if hε : 0 < ε then
    inner ℂ (LLFPQ6_fockEigenstate cb L ε hε E)
      (exponentialWeyl (volume : Measure (AddCircle L)) ε f (LLFPQ6_fockEigenstate cb L ε hε E))
  else 0

/-- `ε^k γ^(k)_{ε,E}` with the fixed chosen spectator bases (basis independence: `LLFPGBind_scaledRDM_basis_independent`). -/
def LLFPQ6_scaledRDM (k : ℕ) (ε : ℝ) (E : ℤ → ℝ) :
    LLFPB6_TraceClass (SymmetricSector (volume : Measure (AddCircle L)) k) :=
  if hε : 0 < ε then
    LLFPGBind_scaledRDM cb L ε hε
      (fun r => LLFPGBind_chosenIndex (volume : Measure (AddCircle L)) r)
      (fun r => LLFPGBind_chosenBasis (volume : Measure (AddCircle L)) r) k E
  else 0

/-- The countable product Haar probability of the phase torus `ℤ → Circle` (phase `θ_n` at Birkhoff index `n`). -/
abbrev LLFPQ6_torusHaar : Measure (ℤ → Circle) :=
  ((LLFPUnitTorusCandidate.countableCircleHaar ℤ : ProbabilityMeasure (ℤ → Circle)) : Measure (ℤ → Circle))

open Classical in
/-- `λ_E`: the inverse-Birkhoff image of independent uniform phases, `I_n^E = E_{-n}`,
`z_n = √(E_{-n}) θ_n`, `u = Φ_L⁻¹(z)` (`σ = Equiv.neg ℤ`).  `0` off the finite-mass carrier. -/
def LLFPQ6_angleLaw (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates) (E : ℤ → ℝ) :
    Measure (Lp ℂ 2 (volume : Measure (AddCircle L))) :=
  if hE : E ∈ LLFPB6_FiniteMass then
    LLFPQ6_torusHaar.map
      (fun θ => LLFPCond_aux_F6_inv L Φ (LLFPB6_actionAngleCoord (Equiv.neg ℤ) E θ hE))
  else 0

/-- **`EigenstateWeylLimit L E`**: for every `f ∈ L²(T_L)`, `⟨Ψ_{ε,E}, B_ε(f) Ψ_{ε,E}⟩ → ∫ e^{2i Re⟨f,u⟩} dλ_E`
as `ε ↓ 0` (full family). -/
def LLFPQ6_EigenstateWeylLimit (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates) (E : ℤ → ℝ) : Prop :=
  ∀ f : Lp ℂ 2 (volume : Measure (AddCircle L)),
    Tendsto (fun ε : ℝ => LLFPQ6_weylExpectation cb L ε E f) (𝓝[>] 0)
      (𝓝 (∫ u, Complex.exp (2 * Complex.I * (((inner ℂ f u).re : ℝ) : ℂ))
        ∂(LLFPQ6_angleLaw L Φ E)))

/-- **`EigenstateRDMTraceNormLimit L E`**: for every `k ≥ 1`, `ε^k γ^(k)_{ε,E} → ∫ |u^{⊗k}⟩⟨u^{⊗k}| dλ_E`
in trace norm (norm of `LLFPB6_TraceClass (Sym^k)`) as `ε ↓ 0`; the integral is a Bochner integral in that space. -/
def LLFPQ6_EigenstateRDMTraceNormLimit (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates) (E : ℤ → ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    Tendsto (fun ε : ℝ => LLFPQ6_scaledRDM cb L k ε E) (𝓝[>] 0)
      (𝓝 (∫ u, LLFPB6_physicalTC (volume : Measure (AddCircle L)) k u ∂(LLFPQ6_angleLaw L Φ E)))

end Defs

/-! ### The mass relation sends zero to zero -/

theorem LLFPQ6_symm_zero {Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates} (hmass : ∀ u : PhysicalL2, ‖Φ u‖ = ‖u‖) :
    Φ.symm 0 = 0 := by
  have h0 : Φ 0 = 0 := by
    have := hmass 0
    rw [norm_zero] at this
    exact norm_eq_zero.mp this
  exact (Equiv.symm_apply_eq Φ).2 h0.symm

theorem LLFPQ6_real_smul_eq_zero {V : Type*} [AddCommGroup V] [Module ℝ V] (a : ℝ) (x : V)
    (h : x = 0) : a • x = 0 := by
  rw [h, smul_zero]

/-! ### Vacuum branch: action vanishes -/

theorem LLFPQ6_E_eq_zero {E : ℤ → ℝ} (hE0 : ∀ m, 0 ≤ E m) (hs : Summable E) (hM : ∑' m, E m = 0) :
    E = 0 := by
  have h : HasSum E 0 := by
    have := hs.hasSum
    rwa [hM] at this
  exact (hasSum_zero_iff_of_nonneg hE0).1 h

section Vacuum

variable {c : ℕ → ℝ} (cb : CoefficientBounds c) (L : ℝ) [Fact (0 < L)]

/-- All occupations vanish: `n^ε(0) = 0`. -/
theorem LLFPQ6_config_zero (ε : ℝ) (hε : 0 < ε) :
    admissibleOccupationConfiguration cb L (Fact.out : 0 < L) ε (0 : ℤ → ℝ) = 0 := by
  by_cases hadm : (0 : ℤ → ℝ) ∈ admissibleActionSet c L
  · ext m
    rw [admissibleOccupationConfiguration_apply cb L (Fact.out : 0 < L) ε 0 hadm m]
    simp [occupation]
  · exact admissibleOccupationConfiguration_eq_zero cb L (Fact.out : 0 < L) ε 0 hadm

/-- A unit vector of the zero-particle sector, as a Fock vector, is a unimodular multiple of the vacuum. -/
theorem LLFPQ6_zero_sector_single {N : ℕ} (hN : N = 0)
    (ψ : SymmetricSector (volume : Measure (AddCircle L)) N) (hψ : ‖ψ‖ = 1) :
    ∃ α : ℂ, ‖α‖ = 1 ∧
      lp.single (E := fun n : ℕ => SymmetricSector (volume : Measure (AddCircle L)) n) 2 N ψ =
        α • vacuum (volume : Measure (AddCircle L)) := by
  subst hN
  set μ : Measure (AddCircle L) := volume with hμ
  set e := zeroSymmetricSectorEquiv μ
  have hp : ‖pureSymmetricTensor μ 0 (0 : Lp ℂ 2 μ)‖ = 1 := by
    have h := inner_pureSymmetricTensor μ 0 (0 : Lp ℂ 2 μ) 0
    rw [pow_zero, inner_self_eq_norm_sq_to_K] at h
    have h2 : ‖pureSymmetricTensor μ 0 (0 : Lp ℂ 2 μ)‖ ^ 2 = 1 := by
      apply Complex.ofReal_injective
      push_cast
      exact h
    nlinarith [norm_nonneg (pureSymmetricTensor μ 0 (0 : Lp ℂ 2 μ))]
  have hep : e (pureSymmetricTensor μ 0 (0 : Lp ℂ 2 μ)) ≠ 0 := by
    intro h0
    have : ‖e (pureSymmetricTensor μ 0 (0 : Lp ℂ 2 μ))‖ = 1 := by rw [LinearIsometryEquiv.norm_map, hp]
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  obtain ⟨α, hαdef⟩ : ∃ α : ℂ, α = e ψ / e (pureSymmetricTensor μ 0 (0 : Lp ℂ 2 μ)) := ⟨_, rfl⟩
  have hψeq : ψ = α • pureSymmetricTensor μ 0 (0 : Lp ℂ 2 μ) := by
    apply e.injective
    rw [map_smul, smul_eq_mul, hαdef, div_mul_cancel₀ _ hep]
  refine ⟨α, ?_, ?_⟩
  · rw [hαdef, norm_div, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, hψ, hp, div_one]
  · rw [hψeq, lp.single_smul]
    rfl

/-- The Weyl expectation in the vacuum branch is exactly `exp(-ε‖f‖²/2)` (not normalized by anything). -/
theorem LLFPQ6_weylExpectation_zero (ε : ℝ) (hε : 0 < ε)
    (f : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    LLFPQ6_weylExpectation cb L ε (0 : ℤ → ℝ) f = ((Real.exp (-ε * ‖f‖ ^ 2 / 2) : ℝ) : ℂ) := by
  unfold LLFPQ6_weylExpectation
  rw [dif_pos hε]
  have hN : configurationSize
      (admissibleOccupationConfiguration cb L (Fact.out : 0 < L) ε (0 : ℤ → ℝ)) = 0 := by
    rw [LLFPQ6_config_zero cb L ε hε]; exact configurationSize_zero
  obtain ⟨α, hα, hΨ⟩ := LLFPQ6_zero_sector_single L hN
    (LLFPGBind_eigenstate cb L ε hε (0 : ℤ → ℝ))
    (LLFPGBind_configurationVec_norm L ε hε _)
  have hΨ' : LLFPQ6_fockEigenstate cb L ε hε (0 : ℤ → ℝ) =
      α • vacuum (volume : Measure (AddCircle L)) := hΨ
  rw [hΨ', map_smul, inner_smul_right, inner_smul_left,
    exponentialWeyl_vacuum (volume : Measure (AddCircle L)) ε hε.le f]
  have h1 : α * (starRingEnd ℂ) α = 1 := by
    rw [Complex.mul_conj', hα]; simp
  rw [← mul_assoc, h1, one_mul]

/-- Every `k ≥ 1` scaled reduced density matrix vanishes in the vacuum branch. -/
theorem LLFPQ6_scaledRDM_zero (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    LLFPQ6_scaledRDM cb L k ε (0 : ℤ → ℝ) = 0 := by
  unfold LLFPQ6_scaledRDM
  rw [dif_pos hε]
  have h0 := LLFPGBind_configurationRDM_zero L ε hε
    (fun r => LLFPGBind_chosenIndex (volume : Measure (AddCircle L)) r)
    (fun r => LLFPGBind_chosenBasis (volume : Measure (AddCircle L)) r) k hk
  unfold LLFPGBind_scaledRDM
  exact LLFPQ6_real_smul_eq_zero (ε ^ k) _
    ((congrArg (fun n => LLFPGBind_configurationRDM L ε hε
      (fun r => LLFPGBind_chosenIndex (volume : Measure (AddCircle L)) r)
      (fun r => LLFPGBind_chosenBasis (volume : Measure (AddCircle L)) r) k n)
      (LLFPQ6_config_zero cb L ε hε)).trans h0)

end Vacuum

section AngleLaw

variable (L : ℝ) [Fact (0 < L)] {Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates}

theorem LLFPQ6_finiteMass_zero : (0 : ℤ → ℝ) ∈ LLFPB6_FiniteMass :=
  ⟨fun _ => le_rfl, summable_zero⟩

theorem LLFPQ6_actionAngleCoord_zero (θ : ℤ → Circle) :
    LLFPB6_actionAngleCoord (Equiv.neg ℤ) (0 : ℤ → ℝ) θ (LLFPQ6_finiteMass_zero) = 0 := by
  apply lp.ext
  funext n
  rw [LLFPB6_actionAngleCoord_apply]
  simp

/-- `λ_0` is the point mass at zero (uses the Birkhoff mass identity: `Φ⁻¹ 0 = 0`). -/
theorem LLFPQ6_angleLaw_zero (hmass : ∀ u : PhysicalL2, ‖Φ u‖ = ‖u‖) :
    LLFPQ6_angleLaw L Φ (0 : ℤ → ℝ) = Measure.dirac 0 := by
  unfold LLFPQ6_angleLaw
  rw [dif_pos LLFPQ6_finiteMass_zero]
  have hfun : (fun θ : ℤ → Circle => LLFPCond_aux_F6_inv L Φ
      (LLFPB6_actionAngleCoord (Equiv.neg ℤ) (0 : ℤ → ℝ) θ LLFPQ6_finiteMass_zero)) =
        fun _ => (0 : Lp ℂ 2 (volume : Measure (AddCircle L))) := by
    funext θ
    rw [LLFPQ6_actionAngleCoord_zero]
    unfold LLFPCond_aux_F6_inv
    rw [smul_zero, LLFPQ6_symm_zero hmass, smul_zero, map_zero]
  rw [hfun, Measure.map_const, measure_univ, one_smul]

end AngleLaw

section Main

variable {c : ℕ → ℝ} (cb : CoefficientBounds c) (L : ℝ) [Fact (0 < L)]
  {Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates}

/-- Vacuum branch of the eigenstate theorem on a vanishing action vector, from the mass identity of the
Birkhoff map (field BK2 of the contract) alone.  Both limits hold for `E = 0`. -/
theorem LLFPQ6001_zero_of_mass (hmass : ∀ u : PhysicalL2, ‖Φ u‖ = ‖u‖) :
    LLFPQ6_EigenstateWeylLimit cb L Φ (0 : ℤ → ℝ) ∧
      LLFPQ6_EigenstateRDMTraceNormLimit cb L Φ (0 : ℤ → ℝ) := by
  refine ⟨fun f => ?_, fun k hk => ?_⟩
  · rw [LLFPQ6_angleLaw_zero L hmass, integral_dirac]
    have hrhs : Complex.exp (2 * Complex.I * (((inner ℂ f (0 : Lp ℂ 2 (volume : Measure (AddCircle L)))).re : ℝ) : ℂ)) = 1 := by
      simp
    rw [hrhs]
    have hlim : Tendsto (fun ε : ℝ => ((Real.exp (-ε * ‖f‖ ^ 2 / 2) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous (fun ε : ℝ => ((Real.exp (-ε * ‖f‖ ^ 2 / 2) : ℝ) : ℂ)) := by fun_prop
      have := hc.tendsto 0
      simp only [neg_zero, zero_mul, zero_div, Real.exp_zero, Complex.ofReal_one] at this
      exact tendsto_nhdsWithin_of_tendsto_nhds this
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (LLFPQ6_weylExpectation_zero cb L ε hε f).symm
  · rw [LLFPQ6_angleLaw_zero L hmass, integral_dirac]
    have hz : LLFPB6_physicalTC (volume : Measure (AddCircle L)) k
        (0 : Lp ℂ 2 (volume : Measure (AddCircle L))) = 0 := by
      have hp : pureSymmetricTensor (volume : Measure (AddCircle L)) k
          (0 : Lp ℂ 2 (volume : Measure (AddCircle L))) = 0 := by
        have h := pureSymmetricTensor_smul (volume : Measure (AddCircle L)) k (0 : ℂ)
          (0 : Lp ℂ 2 (volume : Measure (AddCircle L)))
        simpa [zero_pow (show k ≠ 0 by omega)] using h
      apply norm_eq_zero.mp
      unfold LLFPB6_physicalTC
      rw [LLFPB6_tcRankOne_norm, hp, norm_zero, zero_mul]
    rw [hz]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (LLFPQ6_scaledRDM_zero cb L k hk ε hε).symm

/-- **LLFP-Q6-001, conditional on EXT-BIRKHOFF (headline).**  For the weight data `cb`, `L > 0`, every action
vector `E` admissible in the source sense (`E_m ≥ 0` and finite full weight sum) with `∑ E_m = 0`, and every
unit-period Birkhoff map `Φ` satisfying the open provider contract `LLFPExtBirkhoffContract Φ`:
the Weyl limit and the trace-norm RDM limit hold, with `λ_E` the inverse-Birkhoff image (period `L`) of the
uniform phases.  Contract field used: `toCanonicalMap.mass` (BK2) only. -/
theorem LLFPQ6001_conditional (hB : LLFPExtBirkhoffContract Φ) (E : ℤ → ℝ)
    (hE : E ∈ admissibleActionSet c L) (hM : ∑' m, E m = 0) :
    LLFPQ6_EigenstateWeylLimit cb L Φ E ∧ LLFPQ6_EigenstateRDMTraceNormLimit cb L Φ E := by
  have h0 : E = 0 := LLFPQ6_E_eq_zero hE.1
    (admissibleActionSet_mass_energy_summable cb L (Fact.out : 0 < L) E hE).1 hM
  subst h0
  exact LLFPQ6001_zero_of_mass cb L hB.toCanonicalMap.mass

/-- The same with the source hypotheses read literally as `E_m ≥ 0`, `E` summable, `∑ E_m = 0`
(admissibility of `E` is then automatic, `E = 0`). -/
theorem LLFPQ6001_conditional_of_summable (hB : LLFPExtBirkhoffContract Φ) (E : ℤ → ℝ)
    (hE0 : ∀ m, 0 ≤ E m) (hs : Summable E) (hM : ∑' m, E m = 0) :
    LLFPQ6_EigenstateWeylLimit cb L Φ E ∧ LLFPQ6_EigenstateRDMTraceNormLimit cb L Φ E := by
  have h0 : E = 0 := LLFPQ6_E_eq_zero hE0 hs hM
  subst h0
  exact LLFPQ6001_zero_of_mass cb L hB.toCanonicalMap.mass

/-- The full vacuum branch of the source proof, in one statement, for `E` with `E_m ≥ 0`, `∑ E_m = 0`:
all occupations vanish for every `ε > 0`; the Bethe vector is a unimodular multiple of the Fock vacuum; its
Weyl expectation is exactly `exp(-ε‖f‖²/2)`; every `k ≥ 1` scaled reduced density matrix is `0`; and `λ_E`
is the point mass at zero. -/
theorem LLFPQ6001_vacuum_branch (hB : LLFPExtBirkhoffContract Φ) (E : ℤ → ℝ)
    (hE0 : ∀ m, 0 ≤ E m) (hs : Summable E) (hM : ∑' m, E m = 0) :
    (∀ ε : ℝ, 0 < ε →
      admissibleOccupationConfiguration cb L (Fact.out : 0 < L) ε E = 0 ∧
      (∃ α : ℂ, ‖α‖ = 1 ∧ ∀ hε : 0 < ε,
        LLFPQ6_fockEigenstate cb L ε hε E = α • vacuum (volume : Measure (AddCircle L))) ∧
      (∀ f : Lp ℂ 2 (volume : Measure (AddCircle L)),
        LLFPQ6_weylExpectation cb L ε E f = ((Real.exp (-ε * ‖f‖ ^ 2 / 2) : ℝ) : ℂ)) ∧
      (∀ k : ℕ, 1 ≤ k → LLFPQ6_scaledRDM cb L k ε E = 0)) ∧
    LLFPQ6_angleLaw L Φ E = Measure.dirac 0 := by
  have h0 : E = 0 := LLFPQ6_E_eq_zero hE0 hs hM
  subst h0
  refine ⟨fun ε hε => ⟨LLFPQ6_config_zero cb L ε hε, ?_, fun f => LLFPQ6_weylExpectation_zero cb L ε hε f,
    fun k hk => LLFPQ6_scaledRDM_zero cb L k hk ε hε⟩,
    LLFPQ6_angleLaw_zero L hB.toCanonicalMap.mass⟩
  have hN : configurationSize
      (admissibleOccupationConfiguration cb L (Fact.out : 0 < L) ε (0 : ℤ → ℝ)) = 0 := by
    rw [LLFPQ6_config_zero cb L ε hε]; exact configurationSize_zero
  obtain ⟨α, hα, hΨ⟩ := LLFPQ6_zero_sector_single L hN
    (LLFPGBind_eigenstate cb L ε hε (0 : ℤ → ℝ)) (LLFPGBind_configurationVec_norm L ε hε _)
  exact ⟨α, hα, fun _ => hΨ⟩

end Main

end LiebLiniger.FixedPeriod.Conditional
