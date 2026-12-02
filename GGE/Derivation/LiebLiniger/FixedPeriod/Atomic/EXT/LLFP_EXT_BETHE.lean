/-
Candidate provider for LLFP-EXT-BETHE; not accepted or rooted.
No proof holes: E1 heads 328/335/340 and the E5 density head 353 are proved on this tree,
so the transitive axioms are propext, Classical.choice, Quot.sound only.
Frozen source 85-100, SHA256 25a483881c26ee04fa800ee5334abf5af5accd89bdc1f84459e09cafd36fd561.
-/
import LiebLiniger.FixedPeriod.Atomic.EXT.LLFP_EXT_TRANSFER_EIGENVALUE
import LiebLiniger.FixedPeriod.Consultations.Batch005.E1Part5
import LiebLiniger.FixedPeriod.Consultations.Batch005.E5Part16

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace LiebLiniger.FixedPeriod.Quantum
open LiebLiniger.FixedPeriod.EXT LiebLiniger.FixedPeriod.Spectral

/-- The common explicit normalized periodic Bethe family is an orthonormal basis of
 the physical sector, with unique ordered real roots, both periodic equations, and
 the concrete form Hamiltonian eigenvalue. The zero-particle family is exactly the
 single vacuum, which spans its sector. No free Hamiltonian or provider premise. -/
theorem llfp_ext_bethe (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε) (N : ℕ) :
    Orthonormal ℂ (fun I : LLFPB4_B5_AdmissibleLabels N => LLFPB5_G_psi L ε hε I) ∧
    (Submodule.span ℂ (Set.range (fun I : LLFPB4_B5_AdmissibleLabels N =>
      LLFPB5_G_psi L ε hε I))).topologicalClosure = ⊤ ∧
    (∀ I : LLFPB4_B5_AdmissibleLabels N,
      StrictMono (LLFPB5_G_canonicalRoots L ε hε I) ∧
      LogBethe L ε I.val (LLFPB5_G_canonicalRoots L ε hε I) ∧
      (∀ a, betheResidual L ε (betheOccupationFrequency L I.val)
        (LLFPB5_G_canonicalRoots L ε hε I) a = 0) ∧
      (∀ k : Fin N → ℝ, StrictMono k → LogBethe L ε I.val k →
        k = LLFPB5_G_canonicalRoots L ε hε I) ∧
      (∀ j : Fin N, Complex.exp (Complex.I * (LLFPB5_G_canonicalRoots L ε hε I j : ℂ) * (L : ℂ)) =
        ∏ a ∈ Finset.univ.erase j,
          (((LLFPB5_G_canonicalRoots L ε hε I j : ℂ) -
              (LLFPB5_G_canonicalRoots L ε hε I a : ℂ) + Complex.I * (ε : ℂ)) /
            ((LLFPB5_G_canonicalRoots L ε hε I j : ℂ) -
              (LLFPB5_G_canonicalRoots L ε hε I a : ℂ) - Complex.I * (ε : ℂ)))) ∧
      ∃ hdom : LLFPB5_G_psi L ε hε I ∈ (HamN.hamOpN L N ε hε.le).domain,
        HamN.hamOpN L N ε hε.le ⟨LLFPB5_G_psi L ε hε I, hdom⟩ =
          ((∑ a, (LLFPB5_G_canonicalRoots L ε hε I a) ^ 2 : ℝ) : ℂ) •
            LLFPB5_G_psi L ε hε I) ∧
    (∀ I : LLFPB4_B5_AdmissibleLabels 0,
      LLFPB5_G_psi L ε hε I =
        (zeroSymmetricSectorEquiv (volume : Measure (AddCircle L))).symm 1) ∧
    (∀ I J : LLFPB4_B5_AdmissibleLabels 0, I = J) := by
  have hdense : (Submodule.span ℂ (Set.range (fun I : LLFPB4_B5_AdmissibleLabels N =>
      LLFPB5_G_psi L ε hε I))).topologicalClosure = ⊤ := by
    have hsub : Set.range (LLFPB4_B5_sectorBetheVector (N := N) L ε) ⊆
        Set.range (fun I : LLFPB4_B5_AdmissibleLabels N => LLFPB5_G_psi L ε hε I) := by
      rintro _ ⟨m, rfl⟩
      have hi : BetheQuantumParity (betheQuantumOfIntegerLabels m.val) ∧
          StrictMono (betheQuantumOfIntegerLabels m.val) :=
        (bethe_strict_quantum_labels_iff_integer_occupations _).mpr ⟨m.val, m.property, rfl⟩
      let I : LLFPB4_B5_AdmissibleLabels N := ⟨betheQuantumOfIntegerLabels m.val, hi⟩
      refine ⟨I, ?_⟩
      have hs := LLFPB4_B5_modeRoots_spec L (Fact.out : 0 < L) m.val m.property ε hε
      have heq := (LLFPB5_G_canonicalRoots_spec L ε hε I).2.2 _ hs.1 hs.2
      unfold LLFPB4_B5_sectorBetheVector LLFPB5_G_psi
      rw [heq]
    exact eq_top_iff.mpr ((LLFPB4_B5_sectorBetheVector_dense (N := N) L ε hε).ge.trans
      (Submodule.topologicalClosure_mono (Submodule.span_mono hsub)))
  refine ⟨LLFPB5_G_psi_orthonormal L ε hε, hdense, ?_, ?_, ?_⟩
  · intro I
    have hs := LLFPB5_G_canonicalRoots_spec L ε hε I
    have hmult := (llfp_ext_transfer_eigenvalue L ε hε N I).2.1
    have hh := LLFPB4_B5_betheVec_hamiltonian L ε hε
      (LLFPB5_G_canonicalRoots L ε hε I) hmult
    exact ⟨hs.1, hs.2.1,
      (logarithmic_bethe_iff_existing_residual (Fact.out : 0 < L) hε I.val hs.1).mp hs.2.1,
      hs.2.2, hmult, hh.1, hh.2 hh.1⟩
  · intro I
    exact (LLFPB4_vacuum L ε 0 _).1
  · intro I J
    exact Subtype.ext (funext fun a => a.elim0)

end LiebLiniger.FixedPeriod.Quantum
