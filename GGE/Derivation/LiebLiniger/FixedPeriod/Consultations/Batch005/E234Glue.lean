/-
Batch005 E2a / E3 glue in admissible-label form (support-only, not rooted, no node credit).

Source of the statements: GPT-6 Pro `COMPLETION_MAP.md` §3, rows E2a (discrete dictionary) and E3 (orthogonality),
with the single vector family Psi(I) = `LLFPB4_betheVec L eps (k(I))`, `k(I) = Spectral.auxiliaryRoots` (§2).
The independent reviewer of the E234 block noted that no E234 head states these assembled forms.
Aux lemmas are named `LLFPB5_aux_G_*`.
-/
import Mathlib
import LiebLiniger.FixedPeriod.Consultations.Batch005.E234All

noncomputable section
open scoped BigOperators ComplexConjugate InnerProductSpace
open MeasureTheory Filter
namespace LiebLiniger.FixedPeriod.Quantum

/-- Admissible labels have a monotone physical frequency tuple (needed by the accepted root solver). -/
theorem LLFPB5_aux_G_freq_monotone {N : ℕ} (L : ℝ) (hL : 0 < L) (I : Fin N → ℝ)
    (hpar : BetheQuantumParity I) (hI : StrictMono I) :
    Monotone (betheOccupationFrequency L I) := by
  have hidx := (betheOccupationIndex_monotone_iff I).mpr (betheAdjacentGaps_of_strictMono hpar hI)
  intro a b hab
  rw [betheOccupationFrequency_eq_mul_index, betheOccupationFrequency_eq_mul_index]
  exact mul_le_mul_of_nonneg_left (hidx hab) (by positivity)

/-- E2b root tuple `k(I)` of an admissible label: the accepted `Spectral.auxiliaryRoots`
at the frequencies `p_a = (2 pi / L)(I_a - a + (N+1)/2)` (zero-based `a.val + 1`). -/
noncomputable def LLFPB5_G_canonicalRoots {N : ℕ} (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε)
    (I : LLFPB4_B5_AdmissibleLabels N) : Fin N → ℝ :=
  LiebLiniger.FixedPeriod.Spectral.auxiliaryRoots L ε (Fact.out : 0 < L) hε
    (betheOccupationFrequency L I.val)
    (LLFPB5_aux_G_freq_monotone L (Fact.out : 0 < L) I.val I.property.1 I.property.2)

/-- The single explicit Bethe family `Psi(I) = LLFPB4_betheVec L eps (k(I))` on the circle sector. -/
noncomputable def LLFPB5_G_psi {N : ℕ} (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε)
    (I : LLFPB4_B5_AdmissibleLabels N) :
    SymmetricSector (volume : MeasureTheory.Measure (AddCircle L)) N :=
  LLFPB4_betheVec L ε (fun a => (LLFPB5_G_canonicalRoots L ε hε I a : ℂ))

/-- `k(I)` is strictly increasing and solves the logarithmic Bethe equations for `I`, and it is the
unique such tuple. -/
theorem LLFPB5_G_canonicalRoots_spec {N : ℕ} (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε)
    (I : LLFPB4_B5_AdmissibleLabels N) :
    StrictMono (LLFPB5_G_canonicalRoots L ε hε I) ∧
      LogBethe L ε I.val (LLFPB5_G_canonicalRoots L ε hε I) ∧
      ∀ x : Fin N → ℝ, StrictMono x → LogBethe L ε I.val x →
        x = LLFPB5_G_canonicalRoots L ε hε I := by
  have hL : 0 < L := Fact.out
  have hs := LiebLiniger.FixedPeriod.Spectral.auxiliaryRoots_spec L ε hL hε
    (betheOccupationFrequency L I.val)
    (LLFPB5_aux_G_freq_monotone L hL I.val I.property.1 I.property.2)
  refine ⟨hs.1, (logarithmic_bethe_iff_existing_residual hL hε I.val hs.1).mpr hs.2, ?_⟩
  intro x hx hlog
  exact LiebLiniger.FixedPeriod.Spectral.auxiliaryRoots_unique L ε hL hε
    (betheOccupationFrequency L I.val)
    (LLFPB5_aux_G_freq_monotone L hL I.val I.property.1 I.property.2) hx
    ((logarithmic_bethe_iff_existing_residual hL hε I.val hx).mp hlog)

/-- The solver-based root tuple agrees with the root tuple chosen in the E234 label/root bijection. -/
theorem LLFPB5_G_canonicalRoots_eq_chosen {N : ℕ} (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε)
    (I : LLFPB4_B5_AdmissibleLabels N) :
    LLFPB5_G_canonicalRoots L ε hε I =
      LLFPB4_B5_chosenRoots L ε (Fact.out : 0 < L) hε I :=
  ((LLFPB5_G_canonicalRoots_spec L ε hε I).2.2 _
    (LLFPB4_B5_chosenRoots_spec L ε (Fact.out : 0 < L) hε I).1
    (LLFPB4_B5_chosenRoots_spec L ε (Fact.out : 0 < L) hε I).2).symm

/-- E2a, exists-unique form: a real tuple is an admissible label (quantum parity and strictly
increasing) iff there is a unique nondecreasing integer tuple `m` with
`I a = m a + (a.val + 1) - (N + 1)/2`. -/
theorem LLFPB5_G_admissible_iff_exists_unique_modes {N : ℕ} (I : Fin N → ℝ) :
    (BetheQuantumParity I ∧ StrictMono I) ↔
      ∃! m : Fin N → ℤ, Monotone m ∧
        ∀ a : Fin N, I a = (m a : ℝ) + ((a.val : ℝ) + 1) - ((N : ℝ) + 1) / 2 := by
  constructor
  · intro h
    obtain ⟨m, hm, hI⟩ := (bethe_strict_quantum_labels_iff_integer_occupations I).mp h
    refine ⟨m, ⟨hm, fun a => ?_⟩, ?_⟩
    · rw [hI]
      unfold betheQuantumOfIntegerLabels
      ring
    · rintro n ⟨_, hn⟩
      funext a
      have h1 := hn a
      rw [hI] at h1
      unfold betheQuantumOfIntegerLabels at h1
      have h2 : (n a : ℝ) = (m a : ℝ) := by linarith only [h1]
      exact_mod_cast h2
  · rintro ⟨m, ⟨hm, hI⟩, -⟩
    refine (bethe_strict_quantum_labels_iff_integer_occupations I).mpr ⟨m, hm, ?_⟩
    funext a
    rw [hI a]
    unfold betheQuantumOfIntegerLabels
    ring

/-- E3 in admissible-label form with explicit root hypotheses: distinct admissible labels
(quantum parity and adjacent gaps) with ordered real roots of their logarithmic Bethe equations
have orthogonal normalized Bethe vectors.  No energy nondegeneracy is assumed. -/
theorem LLFPB5_G_orthogonal_of_roots {N : ℕ}
    (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε)
    (I J : Fin N → ℝ)
    (hIp : BetheQuantumParity I) (hIg : BetheAdjacentGaps I)
    (hJp : BetheQuantumParity J) (hJg : BetheAdjacentGaps J) (hne : I ≠ J)
    (k l : Fin N → ℝ) (hk : StrictMono k) (hkI : LogBethe L ε I k)
    (hl : StrictMono l) (hlJ : LogBethe L ε J l) :
    inner ℂ (LLFPB4_betheVec L ε (fun a => (l a : ℂ)))
      (LLFPB4_betheVec L ε (fun a => (k a : ℂ))) = 0 := by
  have hL : 0 < L := Fact.out
  obtain ⟨m, hm, hmI, hmr⟩ :=
    (bethe_log_occupation_equiv hL hε I hk).mp ⟨hIp, betheAdjacentGaps_strictMono hIg, hkI⟩
  obtain ⟨n, hn, hnJ, hnr⟩ :=
    (bethe_log_occupation_equiv hL hε J hl).mp ⟨hJp, betheAdjacentGaps_strictMono hJg, hlJ⟩
  have hmn : m ≠ n := by
    rintro rfl
    exact hne (hmI.trans hnJ.symm)
  exact LLFPB4_B5_betheVec_orthogonal_labels L ε hε m n hmn k l hk hl hmr hnr

/-- E3 for the single family `Psi`: distinct admissible labels give orthogonal vectors. -/
theorem LLFPB5_G_psi_orthogonal {N : ℕ} (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε)
    (I J : LLFPB4_B5_AdmissibleLabels N) (hne : I ≠ J) :
    inner ℂ (LLFPB5_G_psi L ε hε J) (LLFPB5_G_psi L ε hε I) = 0 := by
  have hs := LLFPB5_G_canonicalRoots_spec L ε hε I
  have ht := LLFPB5_G_canonicalRoots_spec L ε hε J
  exact LLFPB5_G_orthogonal_of_roots L ε hε I.val J.val
    I.property.1 (betheAdjacentGaps_of_strictMono I.property.1 I.property.2)
    J.property.1 (betheAdjacentGaps_of_strictMono J.property.1 J.property.2)
    (fun h => hne (Subtype.ext h)) _ _ hs.1 hs.2.1 ht.1 ht.2.1

/-- Converse direction: the Bethe vector at the root tuple of an admissible label is a unit vector. -/
theorem LLFPB5_G_psi_unit_norm {N : ℕ} (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε)
    (I : LLFPB4_B5_AdmissibleLabels N) :
    ‖LLFPB5_G_psi L ε hε I‖ = 1 :=
  LLFPB4_B5_betheVec_unit_norm L ε hε _ (LLFPB5_G_canonicalRoots_spec L ε hε I).1.injective

/-- The same unit-norm statement for any strictly ordered root tuple of an admissible label,
and such a tuple gives exactly `Psi I`. -/
theorem LLFPB5_G_betheVec_of_roots {N : ℕ} (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε)
    (I : LLFPB4_B5_AdmissibleLabels N) (k : Fin N → ℝ)
    (hk : StrictMono k) (hlog : LogBethe L ε I.val k) :
    LLFPB4_betheVec L ε (fun a => (k a : ℂ)) = LLFPB5_G_psi L ε hε I ∧
      ‖LLFPB4_betheVec L ε (fun a => (k a : ℂ))‖ = 1 := by
  have hkeq := (LLFPB5_G_canonicalRoots_spec L ε hε I).2.2 k hk hlog
  refine ⟨?_, LLFPB4_B5_betheVec_unit_norm L ε hε k hk.injective⟩
  unfold LLFPB5_G_psi
  rw [hkeq]

/-- E3 orthonormal family: `Psi` is an orthonormal family indexed by the admissible labels, for every
`N` (including `N = 0`), `L > 0`, `eps > 0`. -/
theorem LLFPB5_G_psi_orthonormal {N : ℕ} (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε) :
    Orthonormal ℂ (fun I : LLFPB4_B5_AdmissibleLabels N => LLFPB5_G_psi L ε hε I) := by
  refine ⟨fun I => LLFPB5_G_psi_unit_norm L ε hε I, fun I J hIJ => ?_⟩
  exact LLFPB5_G_psi_orthogonal L ε hε J I (Ne.symm hIJ)

open scoped Classical in
/-- Orthonormality in Kronecker form: `⟪Psi I, Psi J⟫ = if I = J then 1 else 0` for admissible `I, J`. -/
theorem LLFPB5_G_psi_inner_eq_ite {N : ℕ} (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε)
    (I J : LLFPB4_B5_AdmissibleLabels N) :
    inner ℂ (LLFPB5_G_psi L ε hε I) (LLFPB5_G_psi L ε hε J) = if I = J then 1 else 0 :=
  orthonormal_iff_ite.mp (LLFPB5_G_psi_orthonormal L ε hε) I J

end LiebLiniger.FixedPeriod.Quantum
