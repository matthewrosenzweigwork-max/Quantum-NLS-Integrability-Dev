/-
LLFP-Q4-006 (frozen source lines 1133-1138, proof of `fld:prop:stationarity`; source SHA-256
25a483881c26ee04fa800ee5334abf5af5accd89bdc1f84459e09cafd36fd561):
"For each fixed-number Bethe vector psi, <psi,[tauhat(zeta),Wick_epsilon(b)]psi> = 0 for every finite-mode
polynomial b, including terms changing particle number."
Parents: LLFP-Q1-010, LLFP-Q1-017, LLFP-Q1-018 (all accepted).  Exact node: no provider hypothesis, no contract
hypothesis, no Hamiltonian parameter (the Hamiltonian in the exactness conjunct is the concrete Kato operator
`EXT.HamN.hamOpN`, exactly as in `llfp_q1_017`, `llfp_q1_018`, `llfp_q3_001`).

Fock-level reading (the source `tauhat(zeta)` and `Wick_epsilon(b)` are Fock-space operators).
* `llfp_q4_006_tauHat L ε ζ` is `tauhat_ε(ζ)` on the finite-particle domain `SourceFiniteParticleSpace =
  ⨁ₙ Sym^n L²(T_L)` (the SAME domain on which the accepted source Wick operators `sourceFiniteParticleWick` act): the
  direct sum of the accepted sector operators `quantumTransferSector L ε ζ n`.
* `llfp_q4_006_wickPoly L ε e P` is `Wick_ε(b)` for the finite-mode polynomial `b = P(⟨e_j,u⟩, conj ⟨e_j,u⟩)`: the sum of
  `sourceFiniteParticleWick` over `coordinateFamilyKernel`, the family representing `b` in the accepted Q4-005 consumer.
  Arbitrary bidegrees, so terms change the particle number by `q - p`.
* The expectation is taken in the Hilbert direct sum `FockSpace` via the accepted inclusion
  `sourceFiniteParticleFockEmbedding`; the Bethe vector is the Fock vector `lof N ψ` concentrated in sector `N`.
  The commutator is `⟨Φ v, Φ(T(W v))⟩ - ⟨Φ v, Φ(W(T v))⟩` (= `⟨Φ v, Φ([T,W] v)⟩`; a difference of two numbers because
  `Module.End` of the direct sum has no `Sub` at reducible transparency).  No closure of any operator is claimed.
* Bethe-vector hypotheses are exactly those of the accepted `llfp_q1_017`/`llfp_q1_018`; exactness of `ψ` for the
  concrete `hamOpN`, `‖ψ‖ = 1`, `τ ψ = t ψ` and `τ* ψ = conj t ψ` come from `llfp_q1_018_eigen`.
  Mechanism: number-preserving terms use `τ ψ = t ψ`, `τ* ψ = conj t ψ`; shifted terms use sector orthogonality
  (`llfp_q4_006_shifted_vanish`: both products vanish separately).
-/
import LiebLiniger.FixedPeriod.Atomic.Q1.LLFP_Q1_018
import LiebLiniger.FixedPeriod.Quantum.TransferSectorSeries
import LiebLiniger.FixedPeriod.Quantum.FockFiniteParticleEmbedding
import LiebLiniger.FixedPeriod.Quantum.FiniteModeWickProduct
import LiebLiniger.FixedPeriod.Quantum.Q4005CoordinatePolynomialFamily

noncomputable section
open MeasureTheory
open scoped LinearPMap ComplexConjugate DirectSum
namespace LiebLiniger.FixedPeriod.Quantum
open LiebLiniger.FixedPeriod.Conditional LiebLiniger.FixedPeriod.Spectral
open LiebLiniger.FixedPeriod.EXT

/-- `tauhat_ε(ζ)` on the finite-particle domain `⨁ₙ Sym^n L²(T_L)` of the Fock space (the SAME common invariant domain
`SourceFiniteParticleSpace` on which the accepted source Wick operators `sourceFiniteParticleWick` act): it acts on the
`n`-particle sector by the accepted sector operator `quantumTransferSector L ε ζ n`.  It preserves the particle number. -/
def llfp_q4_006_tauHat (L : ℝ) [Fact (0 < L)] (ε : ℝ) (ζ : ℂ) :
    Module.End ℂ (SourceFiniteParticleSpace (volume : Measure (AddCircle L))) :=
  DirectSum.toModule ℂ ℕ _ (fun n =>
    (DirectSum.lof ℂ ℕ (fun n : ℕ => ↥(SymmetricSector (volume : Measure (AddCircle L)) n)) n).comp
      (quantumTransferSector L ε ζ n).toLinearMap)

theorem llfp_q4_006_tauHat_lof (L : ℝ) [Fact (0 < L)] (ε : ℝ) (ζ : ℂ) (n : ℕ)
    (v : SymmetricSector (volume : Measure (AddCircle L)) n) :
    llfp_q4_006_tauHat L ε ζ
        (DirectSum.lof ℂ ℕ (fun n : ℕ => ↥(SymmetricSector (volume : Measure (AddCircle L)) n)) n v) =
      DirectSum.lof ℂ ℕ (fun n : ℕ => ↥(SymmetricSector (volume : Measure (AddCircle L)) n)) n
        (quantumTransferSector L ε ζ n v) := by
  rw [llfp_q4_006_tauHat, DirectSum.toModule_lof]
  rfl

/-- The Fock-space expectation `⟨v, [T, W] v⟩ = ⟨Φ v, Φ (T (W v))⟩ - ⟨Φ v, Φ (W (T v))⟩` of the commutator of two
operators `T W` of the finite-particle domain, where `Φ` is the canonical inclusion `sourceFiniteParticleFockEmbedding`
of the finite-particle domain into the Hilbert direct sum `FockSpace` (inner product of `FockSpace`, conjugate-linear in
the first slot; the second argument is linear, so this is the inner product of `Φ v` with `Φ ((T W - W T) v)`).  The
difference is written as a difference of two complex numbers because `Module.End` of the direct sum has no `Sub`
instance at reducible transparency. -/
def llfp_q4_006_commExpect {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] [IsFiniteMeasure μ]
    (T W : Module.End ℂ (SourceFiniteParticleSpace μ)) (v : SourceFiniteParticleSpace μ) : ℂ :=
  inner ℂ (sourceFiniteParticleFockEmbedding μ v) (sourceFiniteParticleFockEmbedding μ (T (W v))) -
    inner ℂ (sourceFiniteParticleFockEmbedding μ v) (sourceFiniteParticleFockEmbedding μ (W (T v)))

/-- `Wick_ε(b)` for a finite family of bounded kernels `B_i : Sym^{p_i} → Sym^{q_i}` (a polynomial `b = Σ_i b_{B_i}`
with arbitrary bidegrees): the sum of the accepted source Wick operators `sourceFiniteParticleWick`, which change the
particle number by `q_i - p_i`. -/
def llfp_q4_006_wickFamily (L : ℝ) [Fact (0 < L)] (ε : ℝ) {k : ℕ} {p q : Fin k → ℕ}
    (B : ∀ i : Fin k, SymmetricSector (volume : Measure (AddCircle L)) (p i) →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) (q i)) :
    Module.End ℂ (SourceFiniteParticleSpace (volume : Measure (AddCircle L))) :=
  ∑ i, sourceFiniteParticleWick (volume : Measure (AddCircle L)) ε (B i)

/-- `Wick_ε(b)` for the finite-mode polynomial `b = P(⟨e_1,u⟩,…,⟨e_d,u⟩, conj ⟨e_1,u⟩,…)` (`P : FiniteModeTestPolynomial
d`, `e : Fin d → L²(T_L)`): the sum of the source Wick operators of the coefficient-weighted kernels
`coordinateFamilyKernel` of the support, exactly the family that represents `b` in the accepted Q4-005 consumer
(`finiteModeTestFunction_exists_kernel_family`, `finiteModeCoordinatePolynomial_transfer_commutator_bound`). -/
def llfp_q4_006_wickPoly (L : ℝ) [Fact (0 < L)] (ε : ℝ) {d : ℕ}
    (e : Fin d → Lp ℂ 2 (volume : Measure (AddCircle L))) (P : FiniteModeTestPolynomial d) :
    Module.End ℂ (SourceFiniteParticleSpace (volume : Measure (AddCircle L))) :=
  ∑ i : Fin P.support.card, sourceFiniteParticleWick (volume : Measure (AddCircle L)) ε
    (coordinateFamilyKernel (volume : Measure (AddCircle L)) e P i)

theorem llfp_q4_006_commExpect_sum {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    [IsFiniteMeasure μ] (T : Module.End ℂ (SourceFiniteParticleSpace μ)) {ι : Type*} (s : Finset ι)
    (W : ι → Module.End ℂ (SourceFiniteParticleSpace μ)) (v : SourceFiniteParticleSpace μ) :
    llfp_q4_006_commExpect μ T (∑ i ∈ s, W i) v = ∑ i ∈ s, llfp_q4_006_commExpect μ T (W i) v := by
  unfold llfp_q4_006_commExpect
  simp only [LinearMap.sum_apply, map_sum, inner_sum, Finset.sum_sub_distrib]

/-- Key identity (number-preserving mechanism): for the Fock embedding of an `m`-particle vector `y` and an
`N`-particle vector `ψ` with `τ_N ψ = t ψ`, `τ_N^* ψ = conj t ψ`: `⟨ψ, τ_m y⟩ = t ⟨ψ, y⟩` in the Fock space.  For
`m ≠ N` both sides vanish (sector orthogonality); for `m = N` this is the adjoint argument. -/
theorem llfp_q4_006_key (L : ℝ) [Fact (0 < L)] (ε : ℝ) (ζ : ℂ) (N : ℕ) (ψ : LLFPCondSector L N) (t : ℂ)
    (hadj : ContinuousLinearMap.adjoint (quantumTransferSector L ε ζ N) ψ = conj t • ψ)
    (m : ℕ) (y : SymmetricSector (volume : Measure (AddCircle L)) m) :
    inner ℂ (lp.single (E := fun n : ℕ => SymmetricSector (volume : Measure (AddCircle L)) n) 2 N ψ)
        (lp.single (E := fun n : ℕ => SymmetricSector (volume : Measure (AddCircle L)) n) 2 m
          (quantumTransferSector L ε ζ m y)) =
      t * inner ℂ (lp.single (E := fun n : ℕ => SymmetricSector (volume : Measure (AddCircle L)) n) 2 N ψ)
        (lp.single (E := fun n : ℕ => SymmetricSector (volume : Measure (AddCircle L)) n) 2 m y) := by
  rw [lp.inner_single_left, lp.inner_single_left]
  by_cases h : m = N
  · subst h
    rw [lp.single_apply_self, lp.single_apply_self, ← ContinuousLinearMap.adjoint_inner_left, hadj]
    exact (inner_smul_left ψ y ((starRingEnd ℂ) t)).trans (by rw [Complex.conj_conj])
  · rw [lp.single_apply_ne _ _ _ (Ne.symm h), lp.single_apply_ne _ _ _ (Ne.symm h), inner_zero_right,
      mul_zero]

/-- **One homogeneous Wick term of any bidegree `(p, q)`** (so the particle number changes by `q - p` when `q ≠ p`):
if `ψ` is an `N`-particle eigenvector of `τ_N = quantumTransferSector L ε ζ N` with eigenvalue `t`, and of its adjoint
with eigenvalue `conj t`, then `⟨ψ, [tauhat(ζ), Wick_ε(B)] ψ⟩ = 0` in the Fock space, for every bounded kernel
`B : Sym^p → Sym^q`.  Number-preserving terms use the adjoint (`τ^* ψ = conj t ψ`); shifted terms are handled by sector
orthogonality inside `llfp_q4_006_key`.  No Bethe contract field. -/
theorem llfp_q4_006_comm_homog (L : ℝ) [Fact (0 < L)] (ε : ℝ) (ζ : ℂ) (N : ℕ) (ψ : LLFPCondSector L N) (t : ℂ)
    (hτ : quantumTransferSector L ε ζ N ψ = t • ψ)
    (hadj : ContinuousLinearMap.adjoint (quantumTransferSector L ε ζ N) ψ = conj t • ψ) {p q : ℕ}
    (B : SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) q) :
    llfp_q4_006_commExpect (volume : Measure (AddCircle L)) (llfp_q4_006_tauHat L ε ζ)
      (sourceFiniteParticleWick (volume : Measure (AddCircle L)) ε B)
      (DirectSum.lof ℂ ℕ (fun n : ℕ => ↥(SymmetricSector (volume : Measure (AddCircle L)) n)) N ψ) = 0 := by
  have hW := sourceFiniteParticleWick_lof (volume : Measure (AddCircle L)) ε B N ψ
  have hT := llfp_q4_006_tauHat_lof L ε ζ (N + q - p)
    (wickSectorMap (volume : Measure (AddCircle L)) ε B N ψ)
  have hT' : llfp_q4_006_tauHat L ε ζ
      (DirectSum.lof ℂ ℕ (fun n : ℕ => ↥(SymmetricSector (volume : Measure (AddCircle L)) n)) N ψ) =
      t • DirectSum.lof ℂ ℕ (fun n : ℕ => ↥(SymmetricSector (volume : Measure (AddCircle L)) n)) N ψ := by
    rw [llfp_q4_006_tauHat_lof, hτ, map_smul]
  unfold llfp_q4_006_commExpect
  simp only [hT', map_smul, hW, hT, sourceFiniteParticleFockEmbedding_lof, inner_smul_right]
  rw [llfp_q4_006_key L ε ζ N ψ t hadj (N + q - p) _, sub_self]

/-- A finite family of homogeneous kernels of arbitrary bidegrees (a polynomial with terms changing the particle number
by different amounts): the Wick sum has vanishing commutator expectation. -/
theorem llfp_q4_006_comm_family (L : ℝ) [Fact (0 < L)] (ε : ℝ) (ζ : ℂ) (N : ℕ) (ψ : LLFPCondSector L N) (t : ℂ)
    (hτ : quantumTransferSector L ε ζ N ψ = t • ψ)
    (hadj : ContinuousLinearMap.adjoint (quantumTransferSector L ε ζ N) ψ = conj t • ψ) {k : ℕ}
    {p q : Fin k → ℕ}
    (B : ∀ i : Fin k, SymmetricSector (volume : Measure (AddCircle L)) (p i) →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) (q i)) :
    llfp_q4_006_commExpect (volume : Measure (AddCircle L)) (llfp_q4_006_tauHat L ε ζ)
      (llfp_q4_006_wickFamily L ε B)
      (DirectSum.lof ℂ ℕ (fun n : ℕ => ↥(SymmetricSector (volume : Measure (AddCircle L)) n)) N ψ) = 0 := by
  unfold llfp_q4_006_wickFamily
  rw [llfp_q4_006_commExpect_sum]
  exact Finset.sum_eq_zero (fun i _ => llfp_q4_006_comm_homog L ε ζ N ψ t hτ hadj (B i))

/-- The finite-mode polynomial case (`Wick_ε(b) = llfp_q4_006_wickPoly`). -/
theorem llfp_q4_006_comm_poly (L : ℝ) [Fact (0 < L)] (ε : ℝ) (ζ : ℂ) (N : ℕ) (ψ : LLFPCondSector L N) (t : ℂ)
    (hτ : quantumTransferSector L ε ζ N ψ = t • ψ)
    (hadj : ContinuousLinearMap.adjoint (quantumTransferSector L ε ζ N) ψ = conj t • ψ) {d : ℕ}
    (e : Fin d → Lp ℂ 2 (volume : Measure (AddCircle L))) (P : FiniteModeTestPolynomial d) :
    llfp_q4_006_commExpect (volume : Measure (AddCircle L)) (llfp_q4_006_tauHat L ε ζ)
      (llfp_q4_006_wickPoly L ε e P)
      (DirectSum.lof ℂ ℕ (fun n : ℕ => ↥(SymmetricSector (volume : Measure (AddCircle L)) n)) N ψ) = 0 := by
  unfold llfp_q4_006_wickPoly
  rw [llfp_q4_006_commExpect_sum]
  exact Finset.sum_eq_zero (fun i _ => llfp_q4_006_comm_homog L ε ζ N ψ t hτ hadj _)

/-- Sector orthogonality for particle-number-changing terms, for ANY `N`-particle vector `ψ` (no eigenvector
hypothesis): if `N + q - p ≠ N` each of the two products `τ̂ Wick(B)` and `Wick(B) τ̂` maps `ψ` into a sector orthogonal
to `ψ`, so both Fock expectations vanish separately (second step of the source proof sketch). -/
theorem llfp_q4_006_shifted_vanish (L : ℝ) [Fact (0 < L)] (ε : ℝ) (ζ : ℂ) (N : ℕ) (ψ : LLFPCondSector L N)
    {p q : ℕ} (B : SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) q) (hshift : N + q - p ≠ N) :
    inner ℂ (sourceFiniteParticleFockEmbedding (volume : Measure (AddCircle L))
        (DirectSum.lof ℂ ℕ (fun n : ℕ => ↥(SymmetricSector (volume : Measure (AddCircle L)) n)) N ψ))
      (sourceFiniteParticleFockEmbedding (volume : Measure (AddCircle L))
        (llfp_q4_006_tauHat L ε ζ (sourceFiniteParticleWick (volume : Measure (AddCircle L)) ε B
          (DirectSum.lof ℂ ℕ (fun n : ℕ => ↥(SymmetricSector (volume : Measure (AddCircle L)) n)) N ψ)))) = 0 ∧
    inner ℂ (sourceFiniteParticleFockEmbedding (volume : Measure (AddCircle L))
        (DirectSum.lof ℂ ℕ (fun n : ℕ => ↥(SymmetricSector (volume : Measure (AddCircle L)) n)) N ψ))
      (sourceFiniteParticleFockEmbedding (volume : Measure (AddCircle L))
        (sourceFiniteParticleWick (volume : Measure (AddCircle L)) ε B
          (llfp_q4_006_tauHat L ε ζ
            (DirectSum.lof ℂ ℕ (fun n : ℕ => ↥(SymmetricSector (volume : Measure (AddCircle L)) n)) N ψ)))) = 0 := by
  have hm : ∀ (m : ℕ) (y : SymmetricSector (volume : Measure (AddCircle L)) m), m ≠ N →
      inner ℂ (lp.single (E := fun n : ℕ => SymmetricSector (volume : Measure (AddCircle L)) n) 2 N ψ)
        (lp.single (E := fun n : ℕ => SymmetricSector (volume : Measure (AddCircle L)) n) 2 m y) = 0 := by
    intro m y hmN
    rw [lp.inner_single_left, lp.single_apply_ne _ _ _ (Ne.symm hmN), inner_zero_right]
  have hW := sourceFiniteParticleWick_lof (volume : Measure (AddCircle L)) ε B N ψ
  have hW' := sourceFiniteParticleWick_lof (volume : Measure (AddCircle L)) ε B N
    (quantumTransferSector L ε ζ N ψ)
  have hT := llfp_q4_006_tauHat_lof L ε ζ (N + q - p)
    (wickSectorMap (volume : Measure (AddCircle L)) ε B N ψ)
  have hT' := llfp_q4_006_tauHat_lof L ε ζ N ψ
  constructor
  · rw [hW, hT, sourceFiniteParticleFockEmbedding_lof, sourceFiniteParticleFockEmbedding_lof]
    exact hm _ _ hshift
  · simp only [hT', hW', sourceFiniteParticleFockEmbedding_lof]
    exact hm _ _ hshift


/-- **LLFP-Q4-006 (whole node).**  For every `N` (including the vacuum `N = 0`), `L > 0`, `ε > 0`, admissible Bethe
labels `I`, the strictly ordered real roots `roots` of the Bethe equations for `I`, every normalized coordinate Bethe
vector `ψ` with these roots (a unimodular multiple of `LLFPB4_betheVec`; by `llfp_q1_017` an exact Bethe vector of the
concrete Hamiltonian `hamOpN` with `‖ψ‖ = 1`), every nonreal `ζ`, every finite family of modes `e : Fin d → L²(T_L)`
and EVERY finite-mode polynomial `P : FiniteModeTestPolynomial d` (arbitrary bidegrees, so including terms that change
the particle number): `⟨Ψ, [tauhat_ε(ζ), Wick_ε(b)] Ψ⟩ = 0` in the Fock space, where `Ψ = lof N ψ`. -/
theorem llfp_q4_006 (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε) {N : ℕ}
    (I roots : Fin N → ℝ) (hI : LLFPBetheLabels I) (hroots : LLFPBetheRoots L ε I roots)
    (ψ : LLFPCondSector L N) (hψ : LLFPIsBetheVector L ε roots ψ) (ζ : ℂ) (hz : ζ.im ≠ 0) {d : ℕ}
    (e : Fin d → Lp ℂ 2 (volume : Measure (AddCircle L))) (P : FiniteModeTestPolynomial d) :
    LLFPIsExactBetheVector L ε (HamN.hamOpN L N ε hε.le) roots ψ ∧ ‖ψ‖ = 1 ∧
      llfp_q4_006_commExpect (volume : Measure (AddCircle L)) (llfp_q4_006_tauHat L ε ζ)
        (llfp_q4_006_wickPoly L ε e P)
        (DirectSum.lof ℂ ℕ (fun n : ℕ => ↥(SymmetricSector (volume : Measure (AddCircle L)) n)) N ψ) = 0 := by
  obtain ⟨hex, hn, he, hadj, -⟩ := llfp_q1_018_eigen L ε hε I roots hI hroots ψ hψ ζ hz
  exact ⟨hex, hn, llfp_q4_006_comm_poly L ε ζ N ψ _ he hadj e P⟩

/-- **LLFP-Q4-006, arbitrary bidegrees** (same hypotheses): the conclusion for every finite family of bounded kernels
`B_i : Sym^{p_i} → Sym^{q_i}`, i.e. every polynomial `Σ_i b_{B_i}` of arbitrary bidegrees (not necessarily
finite-mode). -/
theorem llfp_q4_006_family (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε) {N : ℕ}
    (I roots : Fin N → ℝ) (hI : LLFPBetheLabels I) (hroots : LLFPBetheRoots L ε I roots)
    (ψ : LLFPCondSector L N) (hψ : LLFPIsBetheVector L ε roots ψ) (ζ : ℂ) (hz : ζ.im ≠ 0) {k : ℕ}
    {p q : Fin k → ℕ}
    (B : ∀ i : Fin k, SymmetricSector (volume : Measure (AddCircle L)) (p i) →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) (q i)) :
    llfp_q4_006_commExpect (volume : Measure (AddCircle L)) (llfp_q4_006_tauHat L ε ζ)
      (llfp_q4_006_wickFamily L ε B)
      (DirectSum.lof ℂ ℕ (fun n : ℕ => ↥(SymmetricSector (volume : Measure (AddCircle L)) n)) N ψ) = 0 := by
  obtain ⟨-, -, he, hadj, -⟩ := llfp_q1_018_eigen L ε hε I roots hI hroots ψ hψ ζ hz
  exact llfp_q4_006_comm_family L ε ζ N ψ _ he hadj B

end LiebLiniger.FixedPeriod.Quantum
