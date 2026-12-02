/-
Unaccepted Q1-017 assembly. Original parents: EXT-BETHE, EXT-TRANSFER-EIGENVALUE,
Q1-016. Concrete hamOpN and the same coordinate Bethe vector are used throughout.
The E1/E5 heads it consumes are proved on this tree (transitive axioms: propext,
Classical.choice, Quot.sound only); see acceptance-prep/final/.
-/
import LiebLiniger.FixedPeriod.Atomic.EXT.LLFP_EXT_BETHE
import LiebLiniger.FixedPeriod.Conditional.Q1017Conditional

noncomputable section
open MeasureTheory
open scoped LinearPMap
namespace LiebLiniger.FixedPeriod.Quantum
open LiebLiniger.FixedPeriod.Conditional LiebLiniger.FixedPeriod.Spectral
open LiebLiniger.FixedPeriod.EXT

/-- Every normalized coordinate Bethe vector with admissible labels and their real
ordered roots is a concrete Hamiltonian eigenvector and has the source transfer
 eigenvalue, for every nonreal parameter, including the vacuum. -/
theorem llfp_q1_017 (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε) {N : ℕ}
    (I roots : Fin N → ℝ) (hI : LLFPBetheLabels I)
    (hroots : LLFPBetheRoots L ε I roots)
    (ψ : LLFPCondSector L N) (hψ : LLFPIsBetheVector L ε roots ψ)
    (ζ : ℂ) (hz : ζ.im ≠ 0) :
    LLFPIsExactBetheVector L ε (HamN.hamOpN L N ε hε.le) roots ψ ∧ ‖ψ‖ = 1 ∧
      quantumTransferSector L ε ζ N ψ = LLFPTransferEigenvalue L ε roots ζ • ψ := by
  let J : LLFPB4_B5_AdmissibleLabels N :=
    ⟨I, hI.1, betheAdjacentGaps_strictMono hI.2⟩
  have hlog : LogBethe L ε I roots :=
    (logarithmic_bethe_iff_existing_residual (Fact.out : 0 < L) hε I hroots.1).mpr hroots.2
  have hb := (llfp_ext_bethe L ε hε N).2.2.1 J
  have heq : roots = LLFPB5_G_canonicalRoots L ε hε J :=
    hb.2.2.2.1 roots hroots.1 hlog
  obtain ⟨hdom, hham⟩ := hb.2.2.2.2.2
  have ht := llfp_ext_transfer_eigenvalue L ε hε N J
  obtain ⟨c, hc, hψeq⟩ := hψ
  have hψeq' : ψ = c • LLFPB5_G_psi L ε hε J := by
    simpa only [heq, LLFPB5_G_psi] using hψeq
  rw [hψeq']
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact ⟨c, hc, by rw [heq]; rfl⟩
  · refine ⟨(HamN.hamOpN L N ε hε.le).domain.smul_mem c hdom, ?_⟩
    have hsub : (⟨c • LLFPB5_G_psi L ε hε J,
        (HamN.hamOpN L N ε hε.le).domain.smul_mem c hdom⟩ :
        (HamN.hamOpN L N ε hε.le).domain) =
        c • ⟨LLFPB5_G_psi L ε hε J, hdom⟩ := rfl
    rw [hsub, LinearPMap.map_smul, hham, smul_comm]
    simp only [LLFPBetheEnergy, heq]
  · rw [norm_smul, hc, ht.1, mul_one]
  · rw [map_smul, ht.2.2 ζ hz, smul_comm, heq]

end LiebLiniger.FixedPeriod.Quantum
