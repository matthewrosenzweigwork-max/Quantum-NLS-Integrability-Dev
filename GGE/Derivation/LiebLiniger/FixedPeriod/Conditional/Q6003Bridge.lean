/-
CONDITIONAL-tree support module for `LLFP-Q6-003` (contract-free bridge, no `hB`): the Bethe vector `Psi_{eps,E}` of the Q6-001 carrier
(`LLFPQ6_fockEigenstate`, the G-chain vector `LLFPGBind_eigenstate`) is, for `D : Actions` and `eps > 0`, a unit vector of the sector
`Sym^{D.count eps}` that is a Bethe vector with the roots `D.roots eps` (`LLFPIsBetheVector`, the hypothesis form of Q3-003..Q5-014).
The sector index `configurationSize (admissibleOccupationConfiguration ..)` and `D.count eps = configurationSize (D.configuration eps)`
agree because `D.E` is admissible; the roots agree by `S5005.canonicalRoots_configLabel` (accepted S5-005).
-/
import LiebLiniger.FixedPeriod.Conditional.Q6001
import LiebLiniger.FixedPeriod.Conditional.Q1024Conditional
import LiebLiniger.FixedPeriod.Conditional.ProviderContracts
import LiebLiniger.FixedPeriod.Atomic.S5.LLFP_S5_005Core

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set Filter
open NlsGge NlsGge.Pilot
open LiebLiniger.FixedPeriod LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Spectral
open LiebLiniger.FixedPeriod.PhysicalQuantiles
open scoped Topology

/-- The Bethe vector at the floor-occupation label of `D.configuration eps`, as a vector of the sector `Sym^{D.count eps}`. -/
def LLFPQ6003_vec (D : Actions) (ε : ℝ) (hε : 0 < ε) :
    SymmetricSector (volume : Measure (AddCircle D.L)) (D.count ε) :=
  LLFPGBind_configurationVec D.L ε hε (D.configuration ε)

theorem LLFPQ6003_vec_norm (D : Actions) (ε : ℝ) (hε : 0 < ε) : ‖LLFPQ6003_vec D ε hε‖ = 1 :=
  LLFPGBind_configurationVec_norm D.L ε hε (D.configuration ε)

/-- The occupation configuration of the Q6-001 carrier is the `Actions` configuration (`D.E` admissible). -/
theorem LLFPQ6003_config_eq (D : Actions) (ε : ℝ) :
    admissibleOccupationConfiguration D.bounds D.L D.period_pos ε D.E = D.configuration ε := by
  ext m
  rw [admissibleOccupationConfiguration_apply D.bounds D.L D.period_pos ε D.E
    (LLFPQ1024_mem_admissibleActionSet D) m]
  rfl

/-- The vector is a Bethe vector with the canonical roots `D.roots eps` (unimodular constant `1`). -/
theorem LLFPQ6003_vec_isBethe (D : Actions) (ε : ℝ) (hε : 0 < ε) :
    LLFPIsBetheVector D.L ε (D.roots ε hε) (LLFPQ6003_vec D ε hε) := by
  refine ⟨1, by simp, ?_⟩
  rw [one_smul]
  have hroots : LLFPB5_G_canonicalRoots D.L ε hε (S5003.configLabel (D.configuration ε)).2 =
      D.roots ε hε :=
    S5005.canonicalRoots_configLabel D.L ε hε (D.configuration ε)
  unfold LLFPQ6003_vec LLFPGBind_configurationVec LLFPB5_G_psi
  have h2 : LLFPB5_G_canonicalRoots D.L ε hε (LLFPGBind_label (D.configuration ε)) = D.roots ε hε := hroots
  rw [h2]
  rfl

/-- The Fock vector of the Q6-001 carrier is the single-sector vector `LLFPQ6003_vec`. -/
theorem LLFPQ6003_fock_eq (D : Actions) (ε : ℝ) (hε : 0 < ε) :
    LLFPQ6_fockEigenstate D.bounds D.L ε hε D.E =
      lp.single (E := fun n : ℕ => SymmetricSector (volume : Measure (AddCircle D.L)) n) 2
        (D.count ε) (LLFPQ6003_vec D ε hε) := by
  have key : ∀ n : ℤ →₀ ℕ, n = D.configuration ε →
      lp.single (E := fun n : ℕ => SymmetricSector (volume : Measure (AddCircle D.L)) n) 2
        (configurationSize n) (LLFPGBind_configurationVec D.L ε hε n) =
      lp.single (E := fun n : ℕ => SymmetricSector (volume : Measure (AddCircle D.L)) n) 2
        (D.count ε) (LLFPQ6003_vec D ε hε) := by
    intro n hn
    subst hn
    rfl
  exact key _ (LLFPQ6003_config_eq D ε)

/-- The Q6-001 Weyl expectation is the sector expectation of `LLFPQ6003_vec`. -/
theorem LLFPQ6003_weylExpectation_eq (D : Actions) (ε : ℝ) (hε : 0 < ε)
    (f : Lp ℂ 2 (volume : Measure (AddCircle D.L))) :
    LLFPQ6_weylExpectation D.bounds D.L ε D.E f =
      inner ℂ
        (lp.single (E := fun n : ℕ => SymmetricSector (volume : Measure (AddCircle D.L)) n) 2
          (D.count ε) (LLFPQ6003_vec D ε hε))
        (exponentialWeyl (volume : Measure (AddCircle D.L)) ε f
          (lp.single (E := fun n : ℕ => SymmetricSector (volume : Measure (AddCircle D.L)) n) 2
            (D.count ε) (LLFPQ6003_vec D ε hε))) := by
  unfold LLFPQ6_weylExpectation
  rw [dif_pos hε, LLFPQ6003_fock_eq D ε hε]

end LiebLiniger.FixedPeriod.Conditional
