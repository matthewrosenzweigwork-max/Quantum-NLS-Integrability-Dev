import LiebLiniger.FixedPeriod.Conditional.GBindRDM
import LiebLiniger.FixedPeriod.Atomic.EXT.LLFP_EXT_BETHE
import LiebLiniger.FixedPeriod.Spectral.RemainderBounds
import LiebLiniger.FixedPeriod.Quantum.BetheOccupationConfigurations

/-!
# G-007 on the explicit Bethe family (SUPPORT-ONLY, no node credit until reviewed)

Binds the atomic node LLFP-G-007 (frozen source SHA-256 25a48388…d561, measurability paragraph
~l.1232): *for each fixed `ε > 0` and integer `k ≥ 1`, `E ↦ T_ε(E) = ε^k γ^(k)_{ε,E}` is strongly
measurable as a trace-class-valued map on the admissible set, after a measurable zero extension.*

Objects (all over repository declarations):

* `n^ε(E) = Spectral.admissibleOccupationConfiguration cb L _ ε E` (accepted S4-017; the vacuum off
  the admissible set);
* `Ψ_{ε,E}` = the explicit normalized Bethe vector `Quantum.LLFPB5_G_psi` of EXT-BETHE at the label
  `I = occupationBetheIndexEquiv N ⟨n^ε(E), rfl⟩`, `N = configurationSize n^ε(E)`,
  `I_a = m_a + (a+1) − (N+1)/2`;
* `γ^(k)` = `LLFPGBind_particleRDM` (GBindRDM), `(N)_k Tr_{N-k}|Ψ⟩⟨Ψ|` as an element of
  `LLFPB6_TraceClass (Sym^k)`, zero for `k > N`;
* `T_ε(E) = ε^k • γ^(k)`.
-/

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory
open LiebLiniger.FixedPeriod.Quantum
open LiebLiniger.FixedPeriod.Spectral LiebLiniger.FixedPeriod.EXT NlsGge

/-- The EXT-BETHE label of an occupation configuration (`I_a = m_a + (a+1) − (N+1)/2`). -/
def LLFPGBind_label (n : ℤ →₀ ℕ) : LLFPB4_B5_AdmissibleLabels (configurationSize n) :=
  occupationBetheIndexEquiv (configurationSize n) ⟨n, rfl⟩

/-- The fixed-label eigenvector: the EXT-BETHE explicit Bethe vector at the occupation label. -/
def LLFPGBind_configurationVec (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε) (n : ℤ →₀ ℕ) :
    SymmetricSector (volume : Measure (AddCircle L)) (configurationSize n) :=
  LLFPB5_G_psi L ε hε (LLFPGBind_label n)

/-- The fixed-label `k`-particle reduced density matrix of the Bethe eigenvector. -/
def LLFPGBind_configurationRDM (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε)
    (ι : ℕ → Type*)
    (b : ∀ r : ℕ, HilbertBasis (ι r) ℂ (ProductL2 (volume : Measure (AddCircle L)) (Fin r)))
    (k : ℕ) (n : ℤ →₀ ℕ) :
    LLFPB6_TraceClass (SymmetricSector (volume : Measure (AddCircle L)) k) :=
  LLFPGBind_particleRDM (volume : Measure (AddCircle L)) ι b (configurationSize n) k
    (LLFPGBind_configurationVec L ε hε n)

/-- `Ψ_{ε,E}`: the eigenstate attached to an action vector `E` by the occupation map. -/
def LLFPGBind_eigenstate {c : ℕ → ℝ} (cb : CoefficientBounds c) (L : ℝ) [Fact (0 < L)]
    (ε : ℝ) (hε : 0 < ε) (E : ℤ → ℝ) :
    SymmetricSector (volume : Measure (AddCircle L))
      (configurationSize (admissibleOccupationConfiguration cb L (Fact.out : 0 < L) ε E)) :=
  LLFPGBind_configurationVec L ε hε (admissibleOccupationConfiguration cb L (Fact.out : 0 < L) ε E)

/-- The source object `T_ε(E) = ε^k γ^(k)_{ε,E}` on all of `ℤ → ℝ` (the vacuum RDM off the
admissible set; that value is `0` for `k ≥ 1`, see `LLFPGBind_scaledRDM_eq_zero`). -/
def LLFPGBind_scaledRDM {c : ℕ → ℝ} (cb : CoefficientBounds c) (L : ℝ) [Fact (0 < L)]
    (ε : ℝ) (hε : 0 < ε) (ι : ℕ → Type*)
    (b : ∀ r : ℕ, HilbertBasis (ι r) ℂ (ProductL2 (volume : Measure (AddCircle L)) (Fin r)))
    (k : ℕ) (E : ℤ → ℝ) :
    LLFPB6_TraceClass (SymmetricSector (volume : Measure (AddCircle L)) k) :=
  (ε ^ k) • LLFPGBind_configurationRDM L ε hε ι b k
    (admissibleOccupationConfiguration cb L (Fact.out : 0 < L) ε E)

section Binding

variable {c : ℕ → ℝ} (cb : CoefficientBounds c) (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε)
  (ι : ℕ → Type*)
  (b : ∀ r : ℕ, HilbertBasis (ι r) ℂ (ProductL2 (volume : Measure (AddCircle L)) (Fin r)))

/-- The eigenvector is normalized (EXT-BETHE orthonormality at the occupation label). -/
theorem LLFPGBind_configurationVec_norm (n : ℤ →₀ ℕ) :
    ‖LLFPGBind_configurationVec L ε hε n‖ = 1 :=
  ((llfp_ext_bethe L ε hε (configurationSize n)).1.norm_eq_one (LLFPGBind_label n))

/-- The eigenvector is a Hamiltonian eigenvector with the Bethe energy `∑ k_a²` (EXT-BETHE). -/
theorem LLFPGBind_configurationVec_eigen (n : ℤ →₀ ℕ) :
    ∃ hdom : LLFPGBind_configurationVec L ε hε n ∈
        (HamN.hamOpN L (configurationSize n) ε hε.le).domain,
      HamN.hamOpN L (configurationSize n) ε hε.le ⟨LLFPGBind_configurationVec L ε hε n, hdom⟩ =
        ((∑ a, (LLFPB5_G_canonicalRoots L ε hε (LLFPGBind_label n) a) ^ 2 : ℝ) : ℂ) •
          LLFPGBind_configurationVec L ε hε n :=
  ((llfp_ext_bethe L ε hε (configurationSize n)).2.2.1 (LLFPGBind_label n)).2.2.2.2.2

/-- The countable configuration carrier has the discrete sigma algebra (same convention as the
accepted S4-017 module and `G007G009Conditional`). -/
local instance LLFPGBind_configMeasurableSpace : MeasurableSpace (ℤ →₀ ℕ) := ⊤

local instance LLFPGBind_configSingleton : MeasurableSingletonClass (ℤ →₀ ℕ) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- Strong measurability on all of `ℤ → ℝ`, for every `k` (no zero-extension claim). -/
theorem LLFPGBind_scaledRDM_stronglyMeasurable (k : ℕ) :
    MeasureTheory.StronglyMeasurable (LLFPGBind_scaledRDM cb L ε hε ι b k) :=
  LLFPB6_stronglyMeasurable_countable_factor
    (admissibleOccupationConfiguration cb L (Fact.out : 0 < L) ε)
    (admissibleOccupationConfiguration_measurable cb L (Fact.out : 0 < L) ε)
    (fun n => (ε ^ k) • LLFPGBind_configurationRDM L ε hε ι b k n)

/-- The RDM of the vacuum configuration vanishes for `k ≥ 1` (`0 = N < k`). -/
theorem LLFPGBind_configurationRDM_zero (k : ℕ) (hk : 1 ≤ k) :
    LLFPGBind_configurationRDM L ε hε ι b k 0 = 0 := by
  have h0 : ¬ k ≤ configurationSize (0 : ℤ →₀ ℕ) := by
    rw [configurationSize_zero]; omega
  exact dite_eq_right_iff.mpr (fun h => absurd h h0)

/-- Off the admissible set the occupation configuration is the vacuum, whose RDM is `0` for
`k ≥ 1`. -/
theorem LLFPGBind_scaledRDM_eq_zero (k : ℕ) (hk : 1 ≤ k) (E : ℤ → ℝ)
    (hE : E ∉ admissibleActionSet c L) : LLFPGBind_scaledRDM cb L ε hε ι b k E = 0 := by
  unfold LLFPGBind_scaledRDM
  rw [admissibleOccupationConfiguration_eq_zero cb L (Fact.out : 0 < L) ε E hE,
    LLFPGBind_configurationRDM_zero L ε hε ι b k hk, smul_zero]

/-- G-007, original meaning: for fixed `ε > 0` and `k ≥ 1`, `E ↦ T_ε(E) = ε^k γ^(k)_{ε,E}`
(the `k`-particle RDM of the explicit Bethe eigenvector at the floor-occupation label) is strongly
measurable as a map into the trace-class space `LLFPB6_TraceClass (Sym^k)`; it vanishes off the
admissible set (measurable zero extension, equal to the indicator of the admissible set times the
admissible-set map), and its restriction to the admissible set is strongly measurable. -/
theorem LLFPG007_original (k : ℕ) (hk : 1 ≤ k) :
    MeasureTheory.StronglyMeasurable (LLFPGBind_scaledRDM cb L ε hε ι b k) ∧
    (∀ E : ℤ → ℝ, E ∉ admissibleActionSet c L → LLFPGBind_scaledRDM cb L ε hε ι b k E = 0) ∧
    LLFPGBind_scaledRDM cb L ε hε ι b k =
      (admissibleActionSet c L).indicator (LLFPGBind_scaledRDM cb L ε hε ι b k) ∧
    MeasureTheory.StronglyMeasurable (fun E : admissibleActionSet c L =>
      LLFPGBind_scaledRDM cb L ε hε ι b k E.1) := by
  have hm := LLFPGBind_scaledRDM_stronglyMeasurable cb L ε hε ι b k
  refine ⟨hm, fun E hE => LLFPGBind_scaledRDM_eq_zero cb L ε hε ι b k hk E hE, ?_, ?_⟩
  · funext E
    by_cases hE : E ∈ admissibleActionSet c L
    · rw [Set.indicator_of_mem hE]
    · rw [Set.indicator_of_notMem hE, LLFPGBind_scaledRDM_eq_zero cb L ε hε ι b k hk E hE]
  · exact hm.comp_measurable measurable_subtype_coe

/-- Trace of the fixed-label RDM: `Tr γ^(k)_n = N!/(N-k)!` (source normalization), `N = |n|`. -/
theorem LLFPGBind_configurationRDM_trace (k : ℕ) (n : ℤ →₀ ℕ) (h : k ≤ configurationSize n) :
    LLFPB6_trace (LLFPGBind_configurationRDM L ε hε ι b k n) =
      ((((configurationSize n).descFactorial k : ℕ) : ℝ) : ℂ) := by
  have h1 := LLFPGBind_particleRDM_trace (volume : Measure (AddCircle L)) ι b h
    (LLFPGBind_configurationVec L ε hε n)
  have hn : ‖LLFPGBind_configurationVec L ε hε n‖ = 1 := LLFPGBind_configurationVec_norm L ε hε n
  refine h1.trans ?_
  rw [hn]
  simp

theorem LLFPGBind_configurationRDM_isPositive (k : ℕ) (n : ℤ →₀ ℕ) :
    (LLFPB6_toOperator (LLFPGBind_configurationRDM L ε hε ι b k n)).IsPositive :=
  LLFPGBind_particleRDM_isPositive (volume : Measure (AddCircle L)) ι b
    (LLFPGBind_configurationVec L ε hε n)

/-- The scaled map does not depend on the chosen spectator bases. -/
theorem LLFPGBind_scaledRDM_basis_independent (ι' : ℕ → Type*)
    (b' : ∀ r : ℕ, HilbertBasis (ι' r) ℂ (ProductL2 (volume : Measure (AddCircle L)) (Fin r)))
    (k : ℕ) :
    LLFPGBind_scaledRDM cb L ε hε ι b k = LLFPGBind_scaledRDM cb L ε hε ι' b' k := by
  funext E
  unfold LLFPGBind_scaledRDM LLFPGBind_configurationRDM
  rw [LLFPGBind_particleRDM_basis_independent (volume : Measure (AddCircle L)) ι b ι' b']

/-- Trace and positivity of `T_ε(E)` on the admissible set (`ε^k (N)_k`). -/
theorem LLFPGBind_scaledRDM_trace (k : ℕ) (E : ℤ → ℝ)
    (h : k ≤ configurationSize (admissibleOccupationConfiguration cb L (Fact.out : 0 < L) ε E)) :
    LLFPB6_trace (LLFPGBind_scaledRDM cb L ε hε ι b k E) =
      ((ε ^ k * (((configurationSize (admissibleOccupationConfiguration cb L
        (Fact.out : 0 < L) ε E)).descFactorial k : ℕ) : ℝ) : ℝ) : ℂ) :=
  (LLFPGBind_trace_real_smul (ε ^ k) _).trans (by
    rw [LLFPGBind_configurationRDM_trace L ε hε ι b k _ h]
    push_cast
    rfl)

theorem LLFPGBind_scaledRDM_isPositive (k : ℕ) (E : ℤ → ℝ) :
    (LLFPB6_toOperator (LLFPGBind_scaledRDM cb L ε hε ι b k E)).IsPositive :=
  LLFPGBind_isPositive_real_smul (ε ^ k) (by have := hε.le; positivity) _
    (LLFPGBind_configurationRDM_isPositive L ε hε ι b k _)

/-- G-007 with the fixed (chosen) spectator bases: no basis parameter. -/
theorem LLFPG007_original_chosen (k : ℕ) (hk : 1 ≤ k) :
    MeasureTheory.StronglyMeasurable (LLFPGBind_scaledRDM cb L ε hε
      (fun r => LLFPGBind_chosenIndex (volume : Measure (AddCircle L)) r)
      (fun r => LLFPGBind_chosenBasis (volume : Measure (AddCircle L)) r) k) ∧
    (∀ E : ℤ → ℝ, E ∉ admissibleActionSet c L →
      LLFPGBind_scaledRDM cb L ε hε
        (fun r => LLFPGBind_chosenIndex (volume : Measure (AddCircle L)) r)
        (fun r => LLFPGBind_chosenBasis (volume : Measure (AddCircle L)) r) k E = 0) :=
  ⟨(LLFPG007_original cb L ε hε _ _ k hk).1, (LLFPG007_original cb L ε hε _ _ k hk).2.1⟩

end Binding

end LiebLiniger.FixedPeriod.Conditional
