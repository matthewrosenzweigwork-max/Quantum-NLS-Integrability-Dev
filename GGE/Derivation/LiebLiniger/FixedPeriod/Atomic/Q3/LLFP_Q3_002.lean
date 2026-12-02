/-
LLFP-Q3-002 (frozen source line 1082, proof of `fld:prop:support`; source SHA-256
25a483881c26ee04fa800ee5334abf5af5accd89bdc1f84459e09cafd36fd561):
"Let A = tauhat - t Id and A_R = tauhat_(<=R) - t Id on sectors epsilon*N <= M.  If ||tauhat - tauhat_(<=R)|| <= eta_R
 and ||tauhat||, |t| <= C, then |<psi,A_R^* A_R psi> - <psi,A^* A psi>| <= eta_R*(4C + eta_R) for unit psi;
 eta_R -> 0 uniformly in epsilon."
Parents (all accepted): Q1-012 (module `TransferSectorSeries`: tail bound `norm_quantumTransferSector_tail_le_fixed`,
`tendsto_transferSector_tail_bound`, `quantumTransfer_uniform_bound`), Q1-017 (`llfp_q1_017`: Bethe vector is a unit
eigenvector of `tauhat`, used for `|t| <= ||tauhat||`), Q3-001 (accepted, not needed by the proof).

Readings (as in Q3-001 / Q1-017): `tauhat(zeta)` on the `n`-particle sector is `quantumTransferSector L eps zeta n`,
`tauhat_(<=R)(zeta)` there is `quantumTransferSectorTruncation L eps zeta n R`; the inner product is Mathlib's
(conjugate-linear in the first slot, as in the source); `A^*` is `ContinuousLinearMap.adjoint`; `t(zeta)` is
`LLFPTransferEigenvalue`.  There is NO provider / contract hypothesis anywhere in this module.

Headline `llfp_q3_002` has three conjuncts:
 (1) the displayed implication for bounded operators `tau, tauR` on an arbitrary complex Hilbert space `E` and an
     arbitrary scalar `t` (hypotheses `||tau - tauR|| <= eta`, `||tau|| <= C`, `|t| <= C`, `||psi|| = 1`);
 (2) the same on the sectors `eps * N <= M`, with the node's quantifiers: `C >= 0` and `eta : N -> R` with
     `eta R -> 0` are chosen BEFORE `eps`, `N`, `R`, `t`, `psi` ("uniformly in epsilon"), and the three hypotheses of
     (1) are shown to hold (`||tauhat - tauhat_(<=R)|| <= eta R`, `||tauhat|| <= C`) for every scalar `|t| <= C`;
 (3) for nonreal `zeta`, the hypothesis `|t| <= C` is discharged for `t = t_{eps,E}(zeta)` of any normalized coordinate
     Bethe vector (`|t| <= ||tauhat||` by `llfp_q1_017`, proof-skeleton item 3), so the inequality holds for the Bethe
     expectation `<psi, (A_R^* A_R - A^* A) psi>` itself.
-/
import LiebLiniger.FixedPeriod.Atomic.Q1.LLFP_Q1_017
import LiebLiniger.FixedPeriod.Quantum.TransferSectorSeries

noncomputable section
open MeasureTheory Filter
open scoped LinearPMap Topology
namespace LiebLiniger.FixedPeriod.Quantum
open LiebLiniger.FixedPeriod.Conditional LiebLiniger.FixedPeriod.Spectral

/-- Abstract inequality of the node: `A = τ - t • id`, `A_R = τR - t • id`, `‖τ - τR‖ ≤ η`, `‖τ‖ ≤ C`, `‖t‖ ≤ C`,
`‖ψ‖ = 1` give `‖⟨ψ, A_R^* A_R ψ⟩ - ⟨ψ, A^* A ψ⟩‖ ≤ η (4 C + η)`. -/
theorem llfp_q3_002_abstract {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (τ τR : E →L[ℂ] E) (t : ℂ) (η C : ℝ) (hη : ‖τ - τR‖ ≤ η) (hτ : ‖τ‖ ≤ C) (ht : ‖t‖ ≤ C)
    (ψ : E) (hψ : ‖ψ‖ = 1) :
    ‖inner ℂ ψ (ContinuousLinearMap.adjoint (τR - t • ContinuousLinearMap.id ℂ E)
          ((τR - t • ContinuousLinearMap.id ℂ E) ψ)) -
        inner ℂ ψ (ContinuousLinearMap.adjoint (τ - t • ContinuousLinearMap.id ℂ E)
          ((τ - t • ContinuousLinearMap.id ℂ E) ψ))‖ ≤ η * (4 * C + η) := by
  set A : E →L[ℂ] E := τ - t • ContinuousLinearMap.id ℂ E with hA
  set AR : E →L[ℂ] E := τR - t • ContinuousLinearMap.id ℂ E with hAR
  have hq : ∀ B : E →L[ℂ] E,
      inner ℂ ψ (ContinuousLinearMap.adjoint B (B ψ)) = ((‖B ψ‖ ^ 2 : ℝ) : ℂ) := by
    intro B
    rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  have hid : ‖t • ContinuousLinearMap.id ℂ E‖ ≤ C :=
    (ContinuousLinearMap.opNorm_smul_le t _).trans
      ((mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_id_le) (norm_nonneg t)).trans (by simpa using ht))
  have hAn : ‖A‖ ≤ 2 * C := by
    calc ‖A‖ ≤ ‖τ‖ + ‖t • ContinuousLinearMap.id ℂ E‖ := norm_sub_le _ _
      _ ≤ 2 * C := by linarith
  have hdiff : AR - A = τR - τ := by
    rw [hA, hAR]; abel
  have hdn : ‖AR - A‖ ≤ η := by
    rw [hdiff, norm_sub_rev]; exact hη
  have hARn : ‖AR‖ ≤ 2 * C + η := by
    calc ‖AR‖ = ‖A + (AR - A)‖ := by rw [add_sub_cancel]
      _ ≤ ‖A‖ + ‖AR - A‖ := norm_add_le _ _
      _ ≤ 2 * C + η := by linarith
  have h1 : ‖AR ψ‖ ≤ 2 * C + η := by
    calc ‖AR ψ‖ ≤ ‖AR‖ * ‖ψ‖ := AR.le_opNorm ψ
      _ ≤ 2 * C + η := by rw [hψ, mul_one]; exact hARn
  have h2 : ‖A ψ‖ ≤ 2 * C := by
    calc ‖A ψ‖ ≤ ‖A‖ * ‖ψ‖ := A.le_opNorm ψ
      _ ≤ 2 * C := by rw [hψ, mul_one]; exact hAn
  have h3 : |‖AR ψ‖ - ‖A ψ‖| ≤ η := by
    calc |‖AR ψ‖ - ‖A ψ‖| ≤ ‖AR ψ - A ψ‖ := abs_norm_sub_norm_le _ _
      _ = ‖(AR - A) ψ‖ := rfl
      _ ≤ ‖AR - A‖ * ‖ψ‖ := (AR - A).le_opNorm ψ
      _ ≤ η := by rw [hψ, mul_one]; exact hdn
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hη
  rw [hq AR, hq A, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hsq : ‖AR ψ‖ ^ 2 - ‖A ψ‖ ^ 2 = (‖AR ψ‖ - ‖A ψ‖) * (‖AR ψ‖ + ‖A ψ‖) := by ring
  rw [hsq, abs_mul]
  have hs : |‖AR ψ‖ + ‖A ψ‖| ≤ 4 * C + η := by
    rw [abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    linarith
  calc |‖AR ψ‖ - ‖A ψ‖| * |‖AR ψ‖ + ‖A ψ‖| ≤ η * (4 * C + η) :=
      mul_le_mul h3 hs (abs_nonneg _) hη0

/-- The Q1-012 tail bound `η_R` in closed form, a function of `R` alone once `L, ζ, M` are fixed. -/
def llfp_q3_002_eta (L : ℝ) (ζ : ℂ) (M : ℝ) (R : ℕ) : ℝ :=
  (2 * Real.exp (L * |ζ.im| / 2)) * factorialTransferTail 0 (L * M) (R + 1)

/-- Sector form with the node's quantifiers, built from the accepted Q1-012 bounds and `llfp_q3_002_abstract`. -/
theorem llfp_q3_002_uniform (L : ℝ) [Fact (0 < L)] (ζ : ℂ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ (C : ℝ) (η : ℕ → ℝ), 0 ≤ C ∧ Tendsto η atTop (𝓝 0) ∧
      ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ε * (N : ℝ) ≤ M → ∀ R : ℕ,
        ‖quantumTransferSector L ε ζ N - quantumTransferSectorTruncation L ε ζ N R‖ ≤ η R ∧
        ‖quantumTransferSector L ε ζ N‖ ≤ C ∧
        ∀ t : ℂ, ‖t‖ ≤ C → ∀ ψ : LLFPCondSector L N, ‖ψ‖ = 1 →
          ‖inner ℂ ψ (ContinuousLinearMap.adjoint (quantumTransferSectorTruncation L ε ζ N R -
                t • ContinuousLinearMap.id ℂ (LLFPCondSector L N))
              ((quantumTransferSectorTruncation L ε ζ N R -
                t • ContinuousLinearMap.id ℂ (LLFPCondSector L N)) ψ)) -
            inner ℂ ψ (ContinuousLinearMap.adjoint (quantumTransferSector L ε ζ N -
                t • ContinuousLinearMap.id ℂ (LLFPCondSector L N))
              ((quantumTransferSector L ε ζ N -
                t • ContinuousLinearMap.id ℂ (LLFPCondSector L N)) ψ))‖ ≤ η R * (4 * C + η R) := by
  obtain ⟨C, hC0, hC⟩ := quantumTransfer_uniform_bound L ζ hM
  refine ⟨C, llfp_q3_002_eta L ζ M, hC0, tendsto_transferSector_tail_bound L |ζ.im| hM, ?_⟩
  intro ε hε N hm R
  have h1 : ‖quantumTransferSector L ε ζ N - quantumTransferSectorTruncation L ε ζ N R‖ ≤
      llfp_q3_002_eta L ζ M R := norm_quantumTransferSector_tail_le_fixed L ε hε ζ N R hM hm
  have h2 := hC ε hε N hm
  exact ⟨h1, h2, fun t ht ψ hψ => llfp_q3_002_abstract _ _ t _ C h1 h2 ht ψ hψ⟩

/-- Bethe-vector part of the node: the hypothesis `‖t‖ ≤ C` is discharged for the transfer eigenvalue. -/
theorem llfp_q3_002_bethe (L : ℝ) [Fact (0 < L)] (ζ : ℂ) {M : ℝ} (hM : 0 ≤ M) :
    ζ.im ≠ 0 →
      ∃ (C : ℝ) (η : ℕ → ℝ), 0 ≤ C ∧ Tendsto η atTop (𝓝 0) ∧
        ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ε * (N : ℝ) ≤ M → ∀ R : ℕ,
          ∀ (I roots : Fin N → ℝ), LLFPBetheLabels I → LLFPBetheRoots L ε I roots →
          ∀ ψ : LLFPCondSector L N, LLFPIsBetheVector L ε roots ψ →
            ‖quantumTransferSector L ε ζ N - quantumTransferSectorTruncation L ε ζ N R‖ ≤ η R ∧
            ‖quantumTransferSector L ε ζ N‖ ≤ C ∧ ‖LLFPTransferEigenvalue L ε roots ζ‖ ≤ C ∧
            ‖inner ℂ ψ (ContinuousLinearMap.adjoint (quantumTransferSectorTruncation L ε ζ N R -
                  LLFPTransferEigenvalue L ε roots ζ • ContinuousLinearMap.id ℂ (LLFPCondSector L N))
                ((quantumTransferSectorTruncation L ε ζ N R -
                  LLFPTransferEigenvalue L ε roots ζ • ContinuousLinearMap.id ℂ (LLFPCondSector L N)) ψ)) -
              inner ℂ ψ (ContinuousLinearMap.adjoint (quantumTransferSector L ε ζ N -
                  LLFPTransferEigenvalue L ε roots ζ • ContinuousLinearMap.id ℂ (LLFPCondSector L N))
                ((quantumTransferSector L ε ζ N -
                  LLFPTransferEigenvalue L ε roots ζ • ContinuousLinearMap.id ℂ (LLFPCondSector L N)) ψ))‖ ≤
              η R * (4 * C + η R) := by
  intro hz
  obtain ⟨C, η, hC0, hη, hu⟩ := llfp_q3_002_uniform L ζ hM
  refine ⟨C, η, hC0, hη, ?_⟩
  intro ε hε N hm R I roots hI hroots ψ hψ
  have hh := hu ε hε N hm R
  have h17 := llfp_q1_017 L ε hε I roots hI hroots ψ hψ ζ hz
  have hn : ‖ψ‖ = 1 := h17.2.1
  have he := h17.2.2
  have ht : ‖LLFPTransferEigenvalue L ε roots ζ‖ ≤ C := by
    have h5 : ‖LLFPTransferEigenvalue L ε roots ζ‖ = ‖quantumTransferSector L ε ζ N ψ‖ := by
      rw [he, norm_smul, hn, mul_one]
    have h6 : ‖quantumTransferSector L ε ζ N ψ‖ ≤ ‖quantumTransferSector L ε ζ N‖ := by
      have := (quantumTransferSector L ε ζ N).le_opNorm ψ
      rwa [hn, mul_one] at this
    exact h5.le.trans (h6.trans hh.2.1)
  exact ⟨hh.1, hh.2.1, ht, hh.2.2 _ ht ψ hn⟩

/-- **LLFP-Q3-002.**  Fix `L > 0`, `ζ ∈ ℂ`, `M ≥ 0`.  No provider or contract hypothesis.

(1) For every complex Hilbert space `E`, bounded `τ τR : E → E`, scalar `t` and `η C` with `‖τ - τR‖ ≤ η`, `‖τ‖ ≤ C`,
`‖t‖ ≤ C`, every unit `ψ` satisfies, for `A = τ - t id`, `A_R = τR - t id`,
`‖⟨ψ, A_R^* A_R ψ⟩ - ⟨ψ, A^* A ψ⟩‖ ≤ η (4 C + η)`.

(2) There are `C ≥ 0` and `η : ℕ → ℝ` with `η R → 0`, fixed before `ε`, `N`, `R`, `t`, `ψ` ("uniformly in `ε`"), such
that for all `ε > 0`, all `N` with `ε N ≤ M`, all `R`: `‖tauhat - tauhat_(<=R)‖ ≤ η R`, `‖tauhat‖ ≤ C`, and for every
scalar `‖t‖ ≤ C` and unit `ψ` of the `N`-particle sector the displayed inequality holds with `τ = tauhat`,
`τR = tauhat_(<=R)`, bound `η R (4 C + η R)`.

(3) If `ζ.im ≠ 0`, the same `C, η` (existentially) serve all normalized coordinate Bethe vectors `ψ` with admissible
labels and label-derived real roots, with `t = LLFPTransferEigenvalue L ε roots ζ`: the hypothesis `‖t‖ ≤ C` holds and
the inequality holds for `t` (`|t| ≤ ‖tauhat‖` from the accepted `llfp_q1_017`). -/
theorem llfp_q3_002 (L : ℝ) [Fact (0 < L)] (ζ : ℂ) {M : ℝ} (hM : 0 ≤ M) :
    (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
        (τ τR : E →L[ℂ] E) (t : ℂ) (η C : ℝ), ‖τ - τR‖ ≤ η → ‖τ‖ ≤ C → ‖t‖ ≤ C →
        ∀ ψ : E, ‖ψ‖ = 1 →
          ‖inner ℂ ψ (ContinuousLinearMap.adjoint (τR - t • ContinuousLinearMap.id ℂ E)
                ((τR - t • ContinuousLinearMap.id ℂ E) ψ)) -
              inner ℂ ψ (ContinuousLinearMap.adjoint (τ - t • ContinuousLinearMap.id ℂ E)
                ((τ - t • ContinuousLinearMap.id ℂ E) ψ))‖ ≤ η * (4 * C + η)) ∧
    (∃ (C : ℝ) (η : ℕ → ℝ), 0 ≤ C ∧ Tendsto η atTop (𝓝 0) ∧
      ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ε * (N : ℝ) ≤ M → ∀ R : ℕ,
        ‖quantumTransferSector L ε ζ N - quantumTransferSectorTruncation L ε ζ N R‖ ≤ η R ∧
        ‖quantumTransferSector L ε ζ N‖ ≤ C ∧
        ∀ t : ℂ, ‖t‖ ≤ C → ∀ ψ : LLFPCondSector L N, ‖ψ‖ = 1 →
          ‖inner ℂ ψ (ContinuousLinearMap.adjoint (quantumTransferSectorTruncation L ε ζ N R -
                t • ContinuousLinearMap.id ℂ (LLFPCondSector L N))
              ((quantumTransferSectorTruncation L ε ζ N R -
                t • ContinuousLinearMap.id ℂ (LLFPCondSector L N)) ψ)) -
            inner ℂ ψ (ContinuousLinearMap.adjoint (quantumTransferSector L ε ζ N -
                t • ContinuousLinearMap.id ℂ (LLFPCondSector L N))
              ((quantumTransferSector L ε ζ N -
                t • ContinuousLinearMap.id ℂ (LLFPCondSector L N)) ψ))‖ ≤ η R * (4 * C + η R)) ∧
    (ζ.im ≠ 0 →
      ∃ (C : ℝ) (η : ℕ → ℝ), 0 ≤ C ∧ Tendsto η atTop (𝓝 0) ∧
        ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ε * (N : ℝ) ≤ M → ∀ R : ℕ,
          ∀ (I roots : Fin N → ℝ), LLFPBetheLabels I → LLFPBetheRoots L ε I roots →
          ∀ ψ : LLFPCondSector L N, LLFPIsBetheVector L ε roots ψ →
            ‖quantumTransferSector L ε ζ N - quantumTransferSectorTruncation L ε ζ N R‖ ≤ η R ∧
            ‖quantumTransferSector L ε ζ N‖ ≤ C ∧ ‖LLFPTransferEigenvalue L ε roots ζ‖ ≤ C ∧
            ‖inner ℂ ψ (ContinuousLinearMap.adjoint (quantumTransferSectorTruncation L ε ζ N R -
                  LLFPTransferEigenvalue L ε roots ζ • ContinuousLinearMap.id ℂ (LLFPCondSector L N))
                ((quantumTransferSectorTruncation L ε ζ N R -
                  LLFPTransferEigenvalue L ε roots ζ • ContinuousLinearMap.id ℂ (LLFPCondSector L N)) ψ)) -
              inner ℂ ψ (ContinuousLinearMap.adjoint (quantumTransferSector L ε ζ N -
                  LLFPTransferEigenvalue L ε roots ζ • ContinuousLinearMap.id ℂ (LLFPCondSector L N))
                ((quantumTransferSector L ε ζ N -
                  LLFPTransferEigenvalue L ε roots ζ • ContinuousLinearMap.id ℂ (LLFPCondSector L N)) ψ))‖ ≤
              η R * (4 * C + η R)) :=
  ⟨fun _ _ _ _ τ τR t η C hη hτ ht ψ hψ => llfp_q3_002_abstract τ τR t η C hη hτ ht ψ hψ,
    llfp_q3_002_uniform L ζ hM, llfp_q3_002_bethe L ζ hM⟩

end LiebLiniger.FixedPeriod.Quantum
