/-
Batch005 E2/E3/E4 statement skeleton, Part 2 of 4 (support-only, not rooted, no node credit).
Pieces: 0013-206, 0012-201, 0012-202.
`E234Statements.lean` (monolithic reference) is NOT imported: it declares the same `LLFPB4_B5_*` names as the parts.
Auxiliary lemmas must be named `LLFPB5_aux_P2_*`.
-/
import Mathlib
import LiebLiniger.FixedPeriod.Quantum.BetheOccupationLabels
import LiebLiniger.FixedPeriod.Quantum.FockSpace
import LiebLiniger.FixedPeriod.Spectral.LocalizationTheorem
import LiebLiniger.FixedPeriod.Consultations.Batch004b.P1Part08
import LiebLiniger.FixedPeriod.Consultations.Batch004b.P1Part09
import LiebLiniger.FixedPeriod.Consultations.Batch005.E234Part1

noncomputable section
open scoped BigOperators ComplexConjugate InnerProductSpace
open MeasureTheory Filter
namespace LiebLiniger.FixedPeriod.Quantum

-- B4-0013-206
-- NEW (names proposed)
def LLFPB4_B5_AdmissibleLabels (N : ℕ) :=
  {I : Fin N → ℝ // BetheQuantumParity I ∧ StrictMono I}

def LLFPB4_B5_OrderedRealBetheRoots (L ε : ℝ) (N : ℕ) :=
  {k : Fin N → ℝ //
    StrictMono k ∧ LLFPB4_B5_MultiplicativeBethe L ε k}

noncomputable def LLFPB4_B5_chosenRoots {N : ℕ}
    (L ε : ℝ) (hL : 0 < L) (hε : 0 < ε)
    (I : LLFPB4_B5_AdmissibleLabels N) : Fin N → ℝ :=
  Classical.choose
    (LLFPB4_B5_admissible_unique_roots L ε hL hε
      I.val I.property.1 I.property.2).exists

-- NEW (name proposed)
theorem LLFPB4_B5_chosenRoots_spec {N : ℕ}
    (L ε : ℝ) (hL : 0 < L) (hε : 0 < ε)
    (I : LLFPB4_B5_AdmissibleLabels N) :
    StrictMono (LLFPB4_B5_chosenRoots L ε hL hε I) ∧
      LogBethe L ε I.val (LLFPB4_B5_chosenRoots L ε hL hε I) := by
  exact Classical.choose_spec
    (LLFPB4_B5_admissible_unique_roots L ε hL hε I.val I.property.1 I.property.2).exists

-- NEW (names proposed); full map bodies, including membership witnesses
noncomputable def LLFPB4_B5_labelToRoot {N : ℕ}
    (L ε : ℝ) (hL : 0 < L) (hε : 0 < ε)
    (I : LLFPB4_B5_AdmissibleLabels N) :
    LLFPB4_B5_OrderedRealBetheRoots L ε N :=
  let k := LLFPB4_B5_chosenRoots L ε hL hε I
  let hs := LLFPB4_B5_chosenRoots_spec L ε hL hε I
  ⟨k, ⟨hs.1,
    LLFPB4_source_arctan_to_multiplicative L ε hL hε I.val k
      I.property.1 hs.1
      ((logarithmic_bethe_iff_existing_residual hL hε I.val hs.1).mp hs.2)⟩⟩

noncomputable def LLFPB4_B5_rootToLabel {N : ℕ}
    (L ε : ℝ) (hL : 0 < L) (hε : 0 < ε)
    (k : LLFPB4_B5_OrderedRealBetheRoots L ε N) :
    LLFPB4_B5_AdmissibleLabels N :=
  ⟨LLFPB4_B5_recoveredLabels L ε k.val,
    ⟨LLFPB4_B5_multiplicative_recovered_parity L ε hL hε
        k.val k.property.1 k.property.2,
      LLFPB4_B5_recoveredLabels_strictMono L ε hL hε
        k.val k.property.1⟩⟩

-- NEW (names proposed)
theorem LLFPB4_B5_rootToLabel_labelToRoot {N : ℕ}
    (L ε : ℝ) (hL : 0 < L) (hε : 0 < ε)
    (I : LLFPB4_B5_AdmissibleLabels N) :
    LLFPB4_B5_rootToLabel L ε hL hε
      (LLFPB4_B5_labelToRoot L ε hL hε I) = I := by
  have hs := LLFPB4_B5_chosenRoots_spec L ε hL hε I
  apply Subtype.ext
  exact ((LLFPB4_B5_logBethe_iff_recovered L ε I.val _).mp hs.2).symm

theorem LLFPB4_B5_labelToRoot_rootToLabel {N : ℕ}
    (L ε : ℝ) (hL : 0 < L) (hε : 0 < ε)
    (k : LLFPB4_B5_OrderedRealBetheRoots L ε N) :
    LLFPB4_B5_labelToRoot L ε hL hε
      (LLFPB4_B5_rootToLabel L ε hL hε k) = k := by
  apply Subtype.ext
  have hs := LLFPB4_B5_chosenRoots_spec L ε hL hε (LLFPB4_B5_rootToLabel L ε hL hε k)
  have hk' : StrictMono k.val ∧
      LogBethe L ε (LLFPB4_B5_rootToLabel L ε hL hε k).val k.val :=
    ⟨k.property.1, (LLFPB4_B5_logBethe_iff_recovered L ε _ _).mpr rfl⟩
  exact (LLFPB4_B5_admissible_unique_roots L ε hL hε _
    (LLFPB4_B5_rootToLabel L ε hL hε k).property.1
    (LLFPB4_B5_rootToLabel L ε hL hε k).property.2).unique hs hk'

-- NEW (name proposed); transparent assembly after the two inverse lemmas
noncomputable def LLFPB4_B5_betheLabelRootEquiv {N : ℕ}
    (L ε : ℝ) (hL : 0 < L) (hε : 0 < ε) :
    LLFPB4_B5_AdmissibleLabels N ≃
      LLFPB4_B5_OrderedRealBetheRoots L ε N where
  toFun := LLFPB4_B5_labelToRoot L ε hL hε
  invFun := LLFPB4_B5_rootToLabel L ε hL hε
  left_inv := LLFPB4_B5_rootToLabel_labelToRoot L ε hL hε
  right_inv := LLFPB4_B5_labelToRoot_rootToLabel L ε hL hε

-- B4-0012-201
-- NEW (names proposed)
theorem LLFPB4_B5_betheVec_unit_norm {N : ℕ}
    (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε)
    (k : Fin N → ℝ) (hk : Function.Injective k) :
    ‖LLFPB4_betheVec L ε (fun a => (k a : ℂ))‖ = 1 := by
  exact LLFPB4_betheVec_norm L ε hε k hk

theorem LLFPB4_B5_betheVec_ne_zero {N : ℕ}
    (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε)
    (k : Fin N → ℝ) (hk : Function.Injective k) :
    LLFPB4_betheVec L ε (fun a => (k a : ℂ)) ≠ 0 := by
  intro h
  have h1 := LLFPB4_B5_betheVec_unit_norm L ε hε k hk
  rw [h, norm_zero] at h1
  exact zero_ne_one h1

-- B4-0012-202
-- NEW (name proposed)
theorem LLFPB4_B5_logBethe_betheVec_transfer {N : ℕ}
    (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε)
    (I k : Fin N → ℝ) (hpar : BetheQuantumParity I)
    (hk : StrictMono k) (hlog : LogBethe L ε I k)
    (z : ℂ) (hz : z.im ≠ 0) :
    quantumTransferSector L ε z N
      (LLFPB4_betheVec L ε (fun a => (k a : ℂ))) =
        LLFPB4_eigenvalue L ε (fun a => (k a : ℂ)) z •
          LLFPB4_betheVec L ε (fun a => (k a : ℂ)) := by
  have hL : 0 < L := Fact.out
  obtain ⟨m, hm⟩ := LLFPB4_parity_lattice_dictionary L hL I hpar
  have hres := (logarithmic_bethe_iff_existing_residual hL hε I hk).mp hlog
  have hfreq : betheOccupationFrequency L I = fun a => 2 * Real.pi * (m a : ℝ) / L :=
    funext fun a => (hm a).2
  rw [hfreq] at hres
  exact (LLFPB4_betheVec_transfer L ε hε k hk m hres z hz).2.2

end LiebLiniger.FixedPeriod.Quantum
