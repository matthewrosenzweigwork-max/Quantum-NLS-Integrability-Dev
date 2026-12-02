/-
LLFP-Q4-008 (frozen source lines 1125-1138, `fld:prop:stationarity`, first display `fld:eq:stationarity`; source
SHA-256 25a483881c26ee04fa800ee5334abf5af5accd89bdc1f84459e09cafd36fd561):
"For every nonreal zeta and every finite-mode polynomial b, int {tau_zeta, b}(u) nu(du) = 0."
Parents: LLFP-Q4-005 (summable transfer commutator estimate: `finiteModeCoordinatePolynomial_transfer_commutator_bound`),
LLFP-Q4-006 (`llfp_q4_006`: the Bethe commutator expectation vanishes), LLFP-Q4-007 (`LLFPQ4007.llfpQ4007_of_wickLimit`:
the Wick expectation of the Poisson-bracket series converges to `int {tau_zeta, b} dnu`), and for the existence of the
Wigner law, LLFP-Q2-022 (`llfpQ2022_physical_wigner_measure`).  There is NO provider / contract hypothesis.

Readings.
* `nu` is a subsequential Wigner law of normalized exact Bethe vectors `psi_l in Sym^{N_l} L^2(T_L)` (source
  `fld:sec:support`: "take an arbitrary sequence eps -> 0, apply Lemma `fld:lem:Wigner` to its Bethe vectors; write nu for
  any resulting subsequential law").  The data are `eps_l > 0`, `eps_l -> 0`, `eps_l N_l -> M`, admissible Bethe labels
  `I_l`, ordered real roots `roots_l` of the Bethe equations for `I_l` and a normalized coordinate Bethe vector `psi_l`
  with these roots (hypotheses exactly those of the accepted `llfp_q1_017`/`llfp_q4_006`).  This is the Bethe vector of
  any occupation configuration (the E-dependence enters only through the sequence `(eps_l, N_l)`); the proof uses nothing
  more than the Bethe property and `eps_l N_l -> M`.
* "Wigner law along `phi`" = Borel probability `nu` on `H = L^2(T_L)` with `nu{|u|^2 <= M} = 1` and (eq:compactWick) for
  every compact kernel `A` the function `b_A` is `nu`-integrable and the Fock expectation of `Wick_eps(A)` in `psi_{phi l}`
  converges to `int b_A dnu` (the Weyl characteristic convergence eq:Wignerchar is not needed by the proof, so it is not
  assumed in the universal part; it is part of the existence part).
* Finite-mode polynomial: `b(u) = P(<e_1,u>,..,<e_d,u>, conj <e_1,u>,..)` for an orthonormal family `e` and
  `P : FiniteModeTestPolynomial d` of arbitrary bidegrees (so terms change the particle number).
* `{tau_zeta, b}` is `q4001CanonicalRealPoisson` of the full transfer symbol series `transferSymbolSeries L zeta`
  with `b`, exactly the object of Q4-005/Q4-007.

Headline `llfp_q4_008`: (1) such a Wigner law exists (Q2-022 with the Weyl and Wick limits) and satisfies the conclusion;
(2) EVERY (strictly increasing `phi`, Wigner law `nu`) satisfies the conclusion: the bracket is `nu`-integrable and
its `nu`-integral is zero, for every nonreal `zeta`, every orthonormal `e` and every `P`.
-/
import LiebLiniger.FixedPeriod.Atomic.Q4.LLFP_Q4_006
import LiebLiniger.FixedPeriod.Atomic.Q4.LLFP_Q4_007Physical
import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_022
import LiebLiniger.FixedPeriod.Quantum.Q4005CoordinateJointConsumer

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped LinearPMap ComplexConjugate DirectSum
namespace LiebLiniger.FixedPeriod.Quantum
open LiebLiniger.FixedPeriod.Conditional LiebLiniger.FixedPeriod.Spectral
open LiebLiniger.FixedPeriod.EXT

namespace LLFPQ4008

variable (L : ℝ) [Fact (0 < L)]

/-- Bridge between the divided commutator of Q4-005 and the Fock commutator expectation of Q4-006: for the
`N`-particle vector `ψ`, `(i ε) ⟨ψ, [τ̂, Wick_ε(B)]/(iε) ψ⟩ = ⟨Ψ, [τ̂, Wick_ε(B)] Ψ⟩` with `Ψ = lof N ψ`. -/
theorem bridge (ε : ℝ) (hε : 0 < ε) (ζ : ℂ) {p q : ℕ}
    (B : SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) q) (N : ℕ)
    (ψ : SymmetricSector (volume : Measure (AddCircle L)) N) :
    (Complex.I * (ε : ℂ)) * LLFPQ4007.fockSectorPairing L
        (quantumTransferDividedCommutatorSector L ε ζ B N) ψ =
      llfp_q4_006_commExpect (volume : Measure (AddCircle L)) (llfp_q4_006_tauHat L ε ζ)
        (sourceFiniteParticleWick (volume : Measure (AddCircle L)) ε B)
        (DirectSum.lof ℂ ℕ (fun n : ℕ => ↥(SymmetricSector (volume : Measure (AddCircle L)) n)) N ψ) := by
  have hne : Complex.I * (ε : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hε.ne')
  have hblk : ∀ y : SymmetricSector (volume : Measure (AddCircle L)) N,
      sourceWickSectorBlock (volume : Measure (AddCircle L)) ε B N (N + q - p) y =
        wickSectorMap (volume : Measure (AddCircle L)) ε B N y := by
    intro y
    simp only [sourceWickSectorBlock]
    rfl
  have hW := sourceFiniteParticleWick_lof (volume : Measure (AddCircle L)) ε B N ψ
  have hT := llfp_q4_006_tauHat_lof L ε ζ (N + q - p)
    (wickSectorMap (volume : Measure (AddCircle L)) ε B N ψ)
  have hT' := llfp_q4_006_tauHat_lof L ε ζ N ψ
  have hW' := sourceFiniteParticleWick_lof (volume : Measure (AddCircle L)) ε B N
    (quantumTransferSector L ε ζ N ψ)
  unfold llfp_q4_006_commExpect LLFPQ4007.fockSectorPairing quantumTransferDividedCommutatorSector
  simp only [hW, hT, hT', hW', sourceFiniteParticleFockEmbedding_lof, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply, hblk, lp.single_smul, lp.single_sub,
    inner_smul_right, inner_sub_right]
  rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- The Fock pairing is additive (subtractive) in the sector map. -/
theorem fockSectorPairing_sub {N ℓ : ℕ}
    (T S : SymmetricSector (volume : Measure (AddCircle L)) N →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) ℓ)
    (ψ : SymmetricSector (volume : Measure (AddCircle L)) N) :
    LLFPQ4007.fockSectorPairing L (T - S) ψ =
      LLFPQ4007.fockSectorPairing L T ψ - LLFPQ4007.fockSectorPairing L S ψ := by
  exact map_sub (LLFPQ4007.fockSectorPairingCLM L ψ) T S

/-- **The quantum step at one `ℓ`.**  For a normalized `N`-particle eigenvector `ψ` of `τ_N` and of its adjoint
(a Bethe vector) and the coordinate kernel family of a finite-mode polynomial `P`: the Fock expectation of the
Poisson-bracket Wick series `Σ_i Wick_ε({τ_ζ, b_{B_i}})` in `ψ` is bounded by the Q4-005 commutator remainder
`Σ_i ‖[τ̂, Wick(B_i)]/(iε) - Wick({τ_ζ, b_{B_i}})‖` (the commutator expectation vanishes, Q4-006). -/
theorem expectation_sum_bound (ε : ℝ) (hε : 0 < ε) (ζ : ℂ) (N : ℕ)
    (ψ : LLFPCondSector L N) (t : ℂ) (hn : ‖ψ‖ = 1)
    (hτ : quantumTransferSector L ε ζ N ψ = t • ψ)
    (hadj : ContinuousLinearMap.adjoint (quantumTransferSector L ε ζ N) ψ = conj t • ψ) {d : ℕ}
    (e : Fin d → Lp ℂ 2 (volume : Measure (AddCircle L))) (P : FiniteModeTestPolynomial d) :
    ‖∑ i : Fin P.support.card, LLFPQ4007.transferPoissonWickExpectation L ε ζ
        (coordinateFamilyKernel (volume : Measure (AddCircle L)) e P i) N ψ‖ ≤
      ∑ i : Fin P.support.card,
        ‖quantumTransferDividedCommutatorSector L ε ζ
            (coordinateFamilyKernel (volume : Measure (AddCircle L)) e P i) N -
          transferPoissonWickSectorSeries L ε ζ
            (coordinateFamilyKernel (volume : Measure (AddCircle L)) e P i) N‖ := by
  have hne : Complex.I * (ε : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hε.ne')
  have hcomm := llfp_q4_006_comm_poly L ε ζ N ψ t hτ hadj e P
  unfold llfp_q4_006_wickPoly at hcomm
  rw [llfp_q4_006_commExpect_sum] at hcomm
  have hsum : ∑ i : Fin P.support.card, llfp_q4_006_commExpect (volume : Measure (AddCircle L))
      (llfp_q4_006_tauHat L ε ζ)
      (sourceFiniteParticleWick (volume : Measure (AddCircle L)) ε
        (coordinateFamilyKernel (volume : Measure (AddCircle L)) e P i))
      (DirectSum.lof ℂ ℕ (fun n : ℕ => ↥(SymmetricSector (volume : Measure (AddCircle L)) n)) N ψ) =
      (Complex.I * (ε : ℂ)) * ∑ i : Fin P.support.card, LLFPQ4007.fockSectorPairing L
        (quantumTransferDividedCommutatorSector L ε ζ
          (coordinateFamilyKernel (volume : Measure (AddCircle L)) e P i) N) ψ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => (bridge L ε hε ζ _ N ψ).symm)
  rw [hsum] at hcomm
  have hD : ∑ i : Fin P.support.card, LLFPQ4007.fockSectorPairing L
      (quantumTransferDividedCommutatorSector L ε ζ
        (coordinateFamilyKernel (volume : Measure (AddCircle L)) e P i) N) ψ = 0 :=
    (mul_eq_zero.mp hcomm).resolve_left hne
  have hrw : ∑ i : Fin P.support.card, LLFPQ4007.transferPoissonWickExpectation L ε ζ
        (coordinateFamilyKernel (volume : Measure (AddCircle L)) e P i) N ψ =
      ∑ i : Fin P.support.card, LLFPQ4007.fockSectorPairing L
        (transferPoissonWickSectorSeries L ε ζ
            (coordinateFamilyKernel (volume : Measure (AddCircle L)) e P i) N -
          quantumTransferDividedCommutatorSector L ε ζ
            (coordinateFamilyKernel (volume : Measure (AddCircle L)) e P i) N) ψ := by
    have h := Finset.sum_sub_distrib (s := Finset.univ)
      (f := fun i : Fin P.support.card => LLFPQ4007.fockSectorPairing L
        (transferPoissonWickSectorSeries L ε ζ
          (coordinateFamilyKernel (volume : Measure (AddCircle L)) e P i) N) ψ)
      (g := fun i : Fin P.support.card => LLFPQ4007.fockSectorPairing L
        (quantumTransferDividedCommutatorSector L ε ζ
          (coordinateFamilyKernel (volume : Measure (AddCircle L)) e P i) N) ψ)
    simp only [fockSectorPairing_sub, h, hD, sub_zero]
    rfl
  rw [hrw]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
  have hsw := norm_sub_rev
    (quantumTransferDividedCommutatorSector L ε ζ
      (coordinateFamilyKernel (volume : Measure (AddCircle L)) e P i) N)
    (transferPoissonWickSectorSeries L ε ζ
      (coordinateFamilyKernel (volume : Measure (AddCircle L)) e P i) N)
  exact (LLFPQ4007.norm_fockSectorPairing_le L _ ψ hn).trans (le_of_eq hsw.symm)

/-- The stationarity conclusion of `fld:prop:stationarity` for a Borel measure `ν` on `H = L²(T_L)`: for every
nonreal `ζ`, every orthonormal finite family of modes `e` and every finite-mode polynomial
`b(u) = P(⟨e_j,u⟩, conj ⟨e_j,u⟩)` (arbitrary bidegrees), the Poisson bracket `{τ_ζ, b}` is `ν`-integrable and
`∫ {τ_ζ, b} dν = 0`. -/
def StationaryLaw (ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))) : Prop :=
  ∀ ζ : ℂ, ζ.im ≠ 0 → ∀ {d : ℕ} (e : Fin d → Lp ℂ 2 (volume : Measure (AddCircle L))),
    Orthonormal ℂ e → ∀ P : FiniteModeTestPolynomial d,
      Integrable (fun u => q4001CanonicalRealPoisson (volume : Measure (AddCircle L))
        (transferSymbolSeries L ζ)
        (fun v => finiteModeTestFunction P (fun j => inner ℂ (e j) v)) u) ν ∧
      ∫ u, q4001CanonicalRealPoisson (volume : Measure (AddCircle L)) (transferSymbolSeries L ζ)
        (fun v => finiteModeTestFunction P (fun j => inner ℂ (e j) v)) u ∂ν = 0

/-- The compact-kernel Wick limit (eq:compactWick of Lemma `fld:lem:Wigner`) along `φ` for the sequence `ψ`. -/
def CompactWickLimit (ε : ℕ → ℝ) (N : ℕ → ℕ)
    (ψ : ∀ l, SymmetricSector (volume : Measure (AddCircle L)) (N l)) (φ : ℕ → ℕ)
    (ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))) : Prop :=
  ∀ (p q : ℕ) (A : SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) q), IsCompactOperator A →
    Integrable (wickKernelPolynomial (volume : Measure (AddCircle L)) A) ν ∧
      Tendsto (fun l => fixedNSectorWickExpectation (volume : Measure (AddCircle L))
          (ε (φ l)) A (N (φ l)) (ψ (φ l))) atTop
        (𝓝 (∫ u, wickKernelPolynomial (volume : Measure (AddCircle L)) A u ∂ν))

/-- Universal part: stationarity of every Wigner law along every strictly increasing `φ`. -/
theorem stationary_of_wigner (ε : ℕ → ℝ) (hε : ∀ l, 0 < ε l) (hε0 : Tendsto ε atTop (𝓝 0))
    (N : ℕ → ℕ) (M : ℝ) (hM : Tendsto (fun l => ε l * (N l : ℝ)) atTop (𝓝 M))
    (I roots : ∀ l, Fin (N l) → ℝ) (hI : ∀ l, LLFPBetheLabels (I l))
    (hroots : ∀ l, LLFPBetheRoots L (ε l) (I l) (roots l))
    (ψ : ∀ l, LLFPCondSector L (N l)) (hψ : ∀ l, LLFPIsBetheVector L (ε l) (roots l) (ψ l))
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (ν : ProbabilityMeasure (Lp ℂ 2 (volume : Measure (AddCircle L))))
    (hsupp : (ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))) {u | ‖u‖ ^ 2 ≤ M} = 1)
    (hcompact : CompactWickLimit L ε N ψ φ (ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle L))))) :
    StationaryLaw L (ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))) := by
  intro ζ hz d e he P
  have heig := fun l => llfp_q1_018_eigen L (ε l) (hε l) (I l) (roots l) (hI l) (hroots l) (ψ l) (hψ l)
    ζ hz
  have hnorm : ∀ l, ‖ψ l‖ = 1 := fun l => (heig l).2.1
  set B := coordinateFamilyKernel (volume : Measure (AddCircle L)) e P with hB
  -- Q4-007 for each kernel of the family
  have h7 : ∀ i : Fin P.support.card,
      Integrable (fun u => q4001CanonicalRealPoisson (volume : Measure (AddCircle L))
        (transferSymbolSeries L ζ)
        (wickKernelPolynomial (volume : Measure (AddCircle L)) (B i)) u)
        (ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))) ∧
      Tendsto (fun l => LLFPQ4007.transferPoissonWickExpectation L (ε (φ l)) ζ (B i) (N (φ l))
          (ψ (φ l))) atTop
        (𝓝 (∫ u, q4001CanonicalRealPoisson (volume : Measure (AddCircle L))
          (transferSymbolSeries L ζ)
          (wickKernelPolynomial (volume : Measure (AddCircle L)) (B i)) u
          ∂(ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))))) := by
    intro i
    have h := LLFPQ4007.llfpQ4007_of_wickLimit L ε hε hε0 N M hM ψ hnorm φ hφ ν hsupp hcompact ζ e he
      _ _ (B i)
    have hc := coordinateFamilyKernel_compression (volume : Measure (AddCircle L)) e P i
    simp only [LLFPQ4007.finiteModeKernel, hB, hc] at h
    exact h
  have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin P.support.card)) (fun i _ => (h7 i).2)
  -- Q4-005: the commutator remainder is `O(ε)`
  have hC := finiteModeCoordinatePolynomial_transfer_commutator_bound L e he P ζ (M + 1)
  dsimp only at hC
  obtain ⟨hpoly, -, C, -, hCb⟩ := hC
  have hε1 : ∀ᶠ l in atTop, ε (φ l) ≤ 1 :=
    ((hε0.comp hφ.tendsto_atTop).eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))).mono
      (fun l h => h.le)
  have hmass : ∀ᶠ l in atTop, ε (φ l) * (N (φ l) : ℝ) ≤ M + 1 :=
    ((hM.comp hφ.tendsto_atTop).eventually (gt_mem_nhds (lt_add_one M))).mono (fun l h => h.le)
  have hbound : ∀ᶠ l in atTop, ‖∑ i : Fin P.support.card, LLFPQ4007.transferPoissonWickExpectation L
      (ε (φ l)) ζ (B i) (N (φ l)) (ψ (φ l))‖ ≤ C * ε (φ l) := by
    filter_upwards [hε1, hmass] with l h1 h2
    have h := expectation_sum_bound L (ε (φ l)) (hε (φ l)) ζ (N (φ l)) (ψ (φ l))
      (LLFPTransferEigenvalue L (ε (φ l)) (roots (φ l)) ζ) (hnorm (φ l)) (heig (φ l)).2.2.1
      (heig (φ l)).2.2.2.1 e P
    exact h.trans (hCb (ε (φ l)) (hε (φ l)) h1 (N (φ l)) h2)
  have hzero : Tendsto (fun l => ∑ i : Fin P.support.card, LLFPQ4007.transferPoissonWickExpectation L
      (ε (φ l)) ζ (B i) (N (φ l)) (ψ (φ l))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' hbound ?_
    simpa using (hε0.comp hφ.tendsto_atTop).const_mul C
  have hlim0 := tendsto_nhds_unique hsum hzero
  -- the classical bracket of `b` is the sum of the brackets of the family
  have hfun : (fun u => q4001CanonicalRealPoisson (volume : Measure (AddCircle L))
      (transferSymbolSeries L ζ)
      (fun v => finiteModeTestFunction P (fun j => inner ℂ (e j) v)) u) =
      fun u => ∑ i : Fin P.support.card, q4001CanonicalRealPoisson (volume : Measure (AddCircle L))
        (transferSymbolSeries L ζ)
        (wickKernelPolynomial (volume : Measure (AddCircle L)) (B i)) u := by
    funext u
    rw [(hpoly u).2]
    exact Finset.sum_congr rfl (fun i _ => transferPoissonKernelSeries_symbol L ζ (B i) u)
  rw [hfun]
  refine ⟨integrable_finsetSum _ (fun i _ => (h7 i).1), ?_⟩
  rw [integral_finsetSum _ (fun i _ => (h7 i).1)]
  exact hlim0

end LLFPQ4008

open LLFPQ4008 in
/-- **LLFP-Q4-008 (headline).**  Let `L > 0`, `ε_l > 0` with `ε_l → 0`, `N_l` with `ε_l N_l → M`, admissible Bethe
labels `I_l`, strictly ordered real roots `roots_l` of the Bethe equations for `I_l`, and normalized coordinate Bethe
vectors `ψ_l ∈ Sym^{N_l} L²(T_L)` with these roots (so `ψ_l` is an exact Bethe vector of the concrete Hamiltonian,
`llfp_q1_017`).

(1) (a Wigner law exists and is stationary) there are a strictly increasing `φ` and a Borel probability `ν` on
`H = L²(T_L)` carried by `{‖u‖² ≤ M}`, such that every Weyl characteristic `⟨ψ_{φ l}, B_{ε_{φ l}}(f) ψ_{φ l}⟩` converges
to `∫ e^{2i Re⟨f,u⟩} dν` (eq:Wignerchar), every compact-kernel Wick expectation converges to `∫ b_A dν`
(eq:compactWick), and `ν` is stationary: for every nonreal `ζ`, every orthonormal family of modes `e` and every
finite-mode polynomial `b = P(⟨e_j,u⟩, conj ⟨e_j,u⟩)` (arbitrary bidegrees) the bracket `{τ_ζ, b}` is `ν`-integrable with
`∫ {τ_ζ, b} dν = 0`.

(2) (every subsequential law) for EVERY strictly increasing `φ` and EVERY Borel probability `ν` carried by `{‖u‖² ≤ M}`
satisfying the compact-kernel Wick limit along `φ`, `ν` is stationary in this sense. -/
theorem llfp_q4_008 (L : ℝ) [Fact (0 < L)] (ε : ℕ → ℝ) (hε : ∀ l, 0 < ε l)
    (hε0 : Tendsto ε atTop (𝓝 0)) (N : ℕ → ℕ) (M : ℝ)
    (hM : Tendsto (fun l => ε l * (N l : ℝ)) atTop (𝓝 M))
    (I roots : ∀ l, Fin (N l) → ℝ) (hI : ∀ l, LLFPBetheLabels (I l))
    (hroots : ∀ l, LLFPBetheRoots L (ε l) (I l) (roots l))
    (ψ : ∀ l, LLFPCondSector L (N l)) (hψ : ∀ l, LLFPIsBetheVector L (ε l) (roots l) (ψ l)) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ ν : ProbabilityMeasure (Lp ℂ 2 (volume : Measure (AddCircle L))),
        (ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))) {u | ‖u‖ ^ 2 ≤ M} = 1 ∧
        (∀ f : Lp ℂ 2 (volume : Measure (AddCircle L)),
          Tendsto (fun l => inner ℂ
              (lp.single (E := fun n : ℕ => SymmetricSector (volume : Measure (AddCircle L)) n) 2
                (N (φ l)) (ψ (φ l)))
              (exponentialWeyl (volume : Measure (AddCircle L)) (ε (φ l)) f
                (lp.single (E := fun n : ℕ => SymmetricSector (volume : Measure (AddCircle L)) n) 2
                  (N (φ l)) (ψ (φ l))))) atTop
            (𝓝 (∫ u, Complex.exp (2 * Complex.I * (((inner ℂ f u).re : ℝ) : ℂ))
              ∂(ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle L))))))) ∧
        CompactWickLimit L ε N ψ φ (ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))) ∧
        StationaryLaw L (ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle L))))) ∧
    ∀ φ : ℕ → ℕ, StrictMono φ →
      ∀ ν : ProbabilityMeasure (Lp ℂ 2 (volume : Measure (AddCircle L))),
        (ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))) {u | ‖u‖ ^ 2 ≤ M} = 1 →
        CompactWickLimit L ε N ψ φ (ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))) →
        StationaryLaw L (ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))) := by
  have hnorm : ∀ l, ‖ψ l‖ = 1 := fun l =>
    (llfp_q1_018_eigen L (ε l) (hε l) (I l) (roots l) (hI l) (hroots l) (ψ l) (hψ l) Complex.I
      (by simp)).2.1
  have huniv := stationary_of_wigner L ε hε hε0 N M hM I roots hI hroots ψ hψ
  refine ⟨?_, huniv⟩
  obtain ⟨φ, hφ, ν, hsupp, hweyl, hwick, -⟩ := llfpQ2022_physical_wigner_measure L ε hε hε0 N M hM ψ hnorm
  exact ⟨φ, hφ, ν, hsupp, hweyl, fun p q A hA => hwick p q A hA, huniv φ hφ ν hsupp
    (fun p q A hA => hwick p q A hA)⟩

end LiebLiniger.FixedPeriod.Quantum
end
