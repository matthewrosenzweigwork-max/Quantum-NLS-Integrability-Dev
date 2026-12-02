/-
LLFP-Q1-018, adjoint relation for the quantum transfer (source `fld:eq:adjoint`, lines 953-957 of the frozen
source, SHA-256 25a483881c26ee04fa800ee5334abf5af5accd89bdc1f84459e09cafd36fd561).

Statement: "On each n-particle sector, quantumTransfer(zeta)^* = quantumTransfer(conj zeta).  Consequently a
Bethe vector is an eigenvector of both transfer and adjoint, with the conjugate eigenvalue for the adjoint."

Parents: LLFP-Q1-010 and the accepted LLFP-Q1-017 (`llfp_q1_017`).  No provider hypothesis, no contract
hypothesis, no Hamiltonian parameter: the Hamiltonian in the exactness conclusion is the concrete Kato operator
`EXT.HamN.hamOpN`.

* `quantumTransferSector L ε ζ n` is the finite Wick sum on the physical circle sector
  `LLFPCondSector L n = SymmetricSector volume n` (a closed subspace of `L²(T_L^n)`); the adjoint is Mathlib's
  `ContinuousLinearMap.adjoint` on that complete space (inner product conjugate-linear in the first slot).
* The operator clause holds for every `n` (including `0`), every `ζ : ℂ` (no nonreality restriction) and every
  real `ε`.
* The Bethe clause is stated for exactly the hypotheses of the accepted `llfp_q1_017`: `0 < ε`, admissible labels
  `I`, their strictly ordered real roots, the normalized coordinate Bethe vector `ψ` (a unimodular multiple of
  `LLFPB4_betheVec`), nonreal `ζ`.  It concludes the exactness of `ψ` (domain of `hamOpN`, eigenvalue `∑ k²`),
  `‖ψ‖ = 1`, `τ ψ = t(ζ) ψ`, `τ* ψ = conj t(ζ) ψ` and `conj t(ζ) = t(conj ζ)`.
-/
import LiebLiniger.FixedPeriod.Atomic.Q1.LLFP_Q1_017
import LiebLiniger.FixedPeriod.Atomic.Q1.LLFP_Q1_018SupportAdjoint

noncomputable section
open MeasureTheory
open scoped LinearPMap ComplexConjugate
namespace LiebLiniger.FixedPeriod.Quantum
open LiebLiniger.FixedPeriod.Conditional LiebLiniger.FixedPeriod.Spectral
open LiebLiniger.FixedPeriod.EXT

/-- For real roots, conjugating the source eigenvalue `t_{ε,E}(ζ)` gives `t_{ε,E}(conj ζ)`: the `A`-gauge and
`D`-gauge summands interchange. -/
theorem llfp_q1_018_transferEigenvalue_conj (L ε : ℝ) {N : ℕ} (k : Fin N → ℝ) (ζ : ℂ) :
    conj (LLFPTransferEigenvalue L ε k ζ) = LLFPTransferEigenvalue L ε k (conj ζ) := by
  have h1 : conj (Complex.exp (-(Complex.I * ζ * (L : ℂ) / 2))) =
      Complex.exp (Complex.I * conj ζ * (L : ℂ) / 2) := by
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_neg, map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
    ring
  have h2 : conj (Complex.exp (Complex.I * ζ * (L : ℂ) / 2)) =
      Complex.exp (-(Complex.I * conj ζ * (L : ℂ) / 2)) := by
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
    ring
  have h3 : conj (∏ a, (1 + Complex.I * (ε : ℂ) / (ζ - (k a : ℂ)))) =
      ∏ a, (1 - Complex.I * (ε : ℂ) / (conj ζ - (k a : ℂ))) := by
    rw [map_prod]
    refine Finset.prod_congr rfl (fun a _ => ?_)
    simp only [map_add, map_sub, map_div₀, map_mul, map_one, Complex.conj_I, Complex.conj_ofReal]
    ring
  have h4 : conj (∏ a, (1 - Complex.I * (ε : ℂ) / (ζ - (k a : ℂ)))) =
      ∏ a, (1 + Complex.I * (ε : ℂ) / (conj ζ - (k a : ℂ))) := by
    rw [map_prod]
    refine Finset.prod_congr rfl (fun a _ => ?_)
    simp only [map_sub, map_div₀, map_mul, map_one, Complex.conj_I, Complex.conj_ofReal]
    ring
  unfold LLFPTransferEigenvalue
  rw [map_add, map_mul, map_mul, h1, h2, h3, h4]
  exact add_comm _ _

/-- **LLFP-Q1-018, operator clause.**  On each `n`-particle sector (every `n`, including `0`), for every complex
`ζ` and every real `ε`, the Hilbert adjoint of `quantumTransferSector L ε ζ n` is
`quantumTransferSector L ε (conj ζ) n`. -/
theorem llfp_q1_018_adjoint (L : ℝ) [Fact (0 < L)] (ε : ℝ) (ζ : ℂ) (n : ℕ) :
    ContinuousLinearMap.adjoint (quantumTransferSector L ε ζ n) =
      quantumTransferSector L ε (conj ζ) n :=
  quantumTransferSector_adjoint L ε ζ n

/-- **LLFP-Q1-018, eigenvector clause.**  For `0 < ε`, admissible labels `I` with their strictly ordered real
roots, a normalized coordinate Bethe vector `ψ` (the hypothesis of the accepted `llfp_q1_017`) and nonreal `ζ`:
`ψ` is an exact Bethe vector for the concrete Hamiltonian `hamOpN`, `‖ψ‖ = 1`, `ψ` is an eigenvector of the
transfer operator with eigenvalue `t(ζ)`, an eigenvector of its adjoint with the conjugate eigenvalue
`conj t(ζ)`, and `conj t(ζ) = t(conj ζ)`. -/
theorem llfp_q1_018_eigen (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε) {N : ℕ}
    (I roots : Fin N → ℝ) (hI : LLFPBetheLabels I)
    (hroots : LLFPBetheRoots L ε I roots)
    (ψ : LLFPCondSector L N) (hψ : LLFPIsBetheVector L ε roots ψ)
    (ζ : ℂ) (hz : ζ.im ≠ 0) :
    LLFPIsExactBetheVector L ε (HamN.hamOpN L N ε hε.le) roots ψ ∧ ‖ψ‖ = 1 ∧
      quantumTransferSector L ε ζ N ψ = LLFPTransferEigenvalue L ε roots ζ • ψ ∧
      ContinuousLinearMap.adjoint (quantumTransferSector L ε ζ N) ψ =
        conj (LLFPTransferEigenvalue L ε roots ζ) • ψ ∧
      conj (LLFPTransferEigenvalue L ε roots ζ) = LLFPTransferEigenvalue L ε roots (conj ζ) := by
  have hz' : (conj ζ).im ≠ 0 := by rw [Complex.conj_im]; exact neg_ne_zero.mpr hz
  obtain ⟨hex, hn, he⟩ := llfp_q1_017 L ε hε I roots hI hroots ψ hψ ζ hz
  have he' := (llfp_q1_017 L ε hε I roots hI hroots ψ hψ (conj ζ) hz').2.2
  refine ⟨hex, hn, he, ?_, llfp_q1_018_transferEigenvalue_conj L ε roots ζ⟩
  exact (congrArg (fun T => T ψ) (llfp_q1_018_adjoint L ε ζ N)).trans
    (he'.trans (congrArg (fun c : ℂ => c • ψ)
      (llfp_q1_018_transferEigenvalue_conj L ε roots ζ).symm))

/-- **LLFP-Q1-018, whole node.**  For fixed `L > 0` and real `ε`: the operator clause for every `n` and every
`ζ`; and, for `0 < ε`, the eigenvector clause for every sector `N` (including `0`), admissible labels and roots,
Bethe vector `ψ` and nonreal `ζ`. -/
theorem llfp_q1_018 (L : ℝ) [Fact (0 < L)] (ε : ℝ) :
    (∀ (ζ : ℂ) (n : ℕ), ContinuousLinearMap.adjoint (quantumTransferSector L ε ζ n) =
      quantumTransferSector L ε (conj ζ) n) ∧
    (∀ hε : 0 < ε, ∀ (N : ℕ) (I roots : Fin N → ℝ), LLFPBetheLabels I →
      LLFPBetheRoots L ε I roots → ∀ (ψ : LLFPCondSector L N), LLFPIsBetheVector L ε roots ψ →
      ∀ ζ : ℂ, ζ.im ≠ 0 →
        LLFPIsExactBetheVector L ε (HamN.hamOpN L N ε hε.le) roots ψ ∧ ‖ψ‖ = 1 ∧
          quantumTransferSector L ε ζ N ψ = LLFPTransferEigenvalue L ε roots ζ • ψ ∧
          ContinuousLinearMap.adjoint (quantumTransferSector L ε ζ N) ψ =
            conj (LLFPTransferEigenvalue L ε roots ζ) • ψ ∧
          conj (LLFPTransferEigenvalue L ε roots ζ) =
            LLFPTransferEigenvalue L ε roots (conj ζ)) :=
  ⟨fun ζ n => llfp_q1_018_adjoint L ε ζ n,
    fun hε _ I roots hI hroots ψ hψ ζ hz => llfp_q1_018_eigen L ε hε I roots hI hroots ψ hψ ζ hz⟩

end LiebLiniger.FixedPeriod.Quantum
