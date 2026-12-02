/-
Candidate provider for LLFP-EXT-TRANSFER-EIGENVALUE; no acceptance or root import.
Frozen source 944-957, SHA256 25a483881c26ee04fa800ee5334abf5af5accd89bdc1f84459e09cafd36fd561.
The family is literally E234Glue's canonical normalized coordinate Bethe family,
shared with LLFP_EXT_BETHE; no spectral operator is assigned eigenvalues here.
-/
import LiebLiniger.FixedPeriod.Consultations.Batch005.E234Glue
import LiebLiniger.FixedPeriod.Conditional.ProviderContractsNonVacuity

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace LiebLiniger.FixedPeriod.Quantum
open LiebLiniger.FixedPeriod.Conditional LiebLiniger.FixedPeriod.Spectral

/-- The periodic Bethe equations and the exact transfer formula for the common explicit
normalized family, for every particle number including zero and every nonreal parameter.
The gauges and scalar are the literal source formula in `LLFPTransferEigenvalue`. -/
theorem llfp_ext_transfer_eigenvalue (L : ℝ) [Fact (0 < L)]
    (ε : ℝ) (hε : 0 < ε) (N : ℕ) (I : LLFPB4_B5_AdmissibleLabels N) :
    ‖LLFPB5_G_psi L ε hε I‖ = 1 ∧
    (∀ j : Fin N, Complex.exp (Complex.I * (LLFPB5_G_canonicalRoots L ε hε I j : ℂ) * (L : ℂ)) =
      ∏ a ∈ Finset.univ.erase j,
        (((LLFPB5_G_canonicalRoots L ε hε I j : ℂ) -
            (LLFPB5_G_canonicalRoots L ε hε I a : ℂ) + Complex.I * (ε : ℂ)) /
          ((LLFPB5_G_canonicalRoots L ε hε I j : ℂ) -
            (LLFPB5_G_canonicalRoots L ε hε I a : ℂ) - Complex.I * (ε : ℂ)))) ∧
    ∀ ζ : ℂ, ζ.im ≠ 0 →
      quantumTransferSector L ε ζ N (LLFPB5_G_psi L ε hε I) =
        LLFPTransferEigenvalue L ε (LLFPB5_G_canonicalRoots L ε hε I) ζ •
          LLFPB5_G_psi L ε hε I := by
  have hs := LLFPB5_G_canonicalRoots_spec L ε hε I
  have hlabels : LLFPBetheLabels I.val :=
    ⟨I.property.1, betheAdjacentGaps_of_strictMono I.property.1 I.property.2⟩
  have hroots : LLFPBetheRoots L ε I.val (LLFPB5_G_canonicalRoots L ε hε I) :=
    ⟨hs.1, (logarithmic_bethe_iff_existing_residual (Fact.out : 0 < L) hε I.val hs.1).mp hs.2.1⟩
  have ht := LLFPExtTransferEigenvalue_theorem L ε hε N
  refine ⟨LLFPB5_G_psi_unit_norm L ε hε I, ht.bethe_equation _ _ hlabels hroots, ?_⟩
  intro ζ hζ
  exact (LLFPExt_transfer_explicit L ε hε I.val _ hlabels hroots ζ hζ).2.2

end LiebLiniger.FixedPeriod.Quantum
