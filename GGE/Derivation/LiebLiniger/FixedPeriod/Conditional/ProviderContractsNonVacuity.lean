/-
Theorems and non-vacuity evidence for the provider contracts of `ProviderContracts.lean` (support-only, no node
credit).  Nothing here discharges EXT-BETHE: the OPEN contract `LLFPExtBetheOpenContract` (`complete`,
`hamiltonian`) is NOT proved for `N >= 1`.

Proved here:
* the four non-open fields of the EXT-BETHE source statement, for every `N` and `eps > 0`:
  `LLFPExtBethe_roots_exist_unique` (from `Spectral.auxiliary_bethe_exists_unique`), `LLFPExtBethe_normalized`,
  `LLFPExtBethe_orthonormal_self`, `LLFPExtBethe_orthogonal` (E234 `LLFPB4_B5_betheVec_orthogonal_labels`); and `LLFPExtBetheContract_of_open`, which recovers the full source-level
  statement from the open contract;
* `LLFPExt_transfer_explicit`: the bethe-equation and eigenvalue clauses for the explicit vector follow from
  pieces 79, 99 of the CONSULT-0014 chain; hence the transfer statement holds for every `L > 0`, `eps > 0`, `N`
  UNDER THE FILE'S IDENTIFICATION of Bethe vectors with the explicit coordinate vector;
* the `N = 0` instances of the open contract (the Hamiltonian clause for the zero-particle Hamiltonian being the
  zero operator, assumed as the hypothesis `hH0`), and the `N = 1` root uniqueness.
-/
import Mathlib
import LiebLiniger.FixedPeriod.Conditional.ProviderContracts
import LiebLiniger.FixedPeriod.Consultations.Batch005.E234Part4

noncomputable section
open MeasureTheory
open scoped LinearPMap
namespace LiebLiniger.FixedPeriod.Conditional

open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Spectral

/-- Admissible label data and roots give integer lattice labels with the residual equation in the lattice
frequencies (piece 79 applied to the labels). -/
theorem LLFPCond_aux_lattice_residual (L : ℝ) [Fact (0 < L)] (ε : ℝ) {N : ℕ} (I k : Fin N → ℝ)
    (hI : LLFPBetheLabels I) (hk : LLFPBetheRoots L ε I k) :
    ∃ m : Fin N → ℤ, ∀ a, betheResidual L ε (fun a => 2 * Real.pi * (m a : ℝ) / L) k a = 0 := by
  have hL : 0 < L := Fact.out
  obtain ⟨m, hm⟩ := LLFPB4_parity_lattice_dictionary L hL I hI.1
  have hfun : betheOccupationFrequency L I = fun a => 2 * Real.pi * (m a : ℝ) / L :=
    funext fun a => (hm a).2
  refine ⟨m, fun a => ?_⟩
  have h := hk.2 a
  rw [hfun] at h
  exact h

/-- The source eigenvalue `LLFPTransferEigenvalue` is the CONSULT-0014 scalar `LLFPB4_eigenvalue`. -/
theorem LLFPCond_aux_eigenvalue_eq (L ε : ℝ) {N : ℕ} (k : Fin N → ℝ) (ζ : ℂ) :
    LLFPTransferEigenvalue L ε k ζ = LLFPB4_eigenvalue L ε (fun a => (k a : ℂ)) ζ := by
  have h : -(Complex.I * ζ * (L : ℂ) / 2) = -Complex.I * ζ * (L : ℂ) / 2 := by ring
  unfold LLFPTransferEigenvalue LLFPB4_eigenvalue
  rw [h]

/-- **(c)** The transfer clauses of the contract for the explicit vector `LLFPB4_betheVec`: implied by the
chain (piece 79 for the lattice labels, piece 99 for the operator identity and the multiplicative Bethe
equation). -/
theorem LLFPExt_transfer_explicit (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε) {N : ℕ}
    (I k : Fin N → ℝ) (hI : LLFPBetheLabels I) (hk : LLFPBetheRoots L ε I k)
    (ζ : ℂ) (hζ : ζ.im ≠ 0) :
    (∀ j : Fin N, Complex.exp (Complex.I * (k j : ℂ) * (L : ℂ)) =
        ∏ a ∈ Finset.univ.erase j,
          (((k j : ℂ) - (k a : ℂ) + Complex.I * (ε : ℂ)) /
            ((k j : ℂ) - (k a : ℂ) - Complex.I * (ε : ℂ)))) ∧
    ‖LLFPB4_betheVec L ε (fun a => (k a : ℂ))‖ = 1 ∧
      quantumTransferSector L ε ζ N (LLFPB4_betheVec L ε (fun a => (k a : ℂ))) =
        LLFPTransferEigenvalue L ε k ζ • LLFPB4_betheVec L ε (fun a => (k a : ℂ)) := by
  obtain ⟨m, hm⟩ := LLFPCond_aux_lattice_residual L ε I k hI hk
  obtain ⟨h1, h2, h3⟩ := LLFPB4_betheVec_transfer L ε hε k hk.1 m hm ζ hζ
  exact ⟨h1, h2, by rw [LLFPCond_aux_eigenvalue_eq]; exact h3⟩

/-- **EXT-TRANSFER-EIGENVALUE is a theorem**: under the file's identification of Bethe vectors with
`c • LLFPB4_betheVec`, the transfer statement holds for every `L > 0`, `eps > 0` and `N`.  It is not a provider
assumption (the independent review rejected it as a contract). -/
theorem LLFPExtTransferEigenvalue_theorem (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε) (N : ℕ) :
    LLFPExtTransferEigenvalueStatement L ε N := by
  refine ⟨fun I k hI hk => ?_, fun I k ψ hI hk hψ ζ hζ => ?_⟩
  · obtain ⟨m, hm⟩ := LLFPCond_aux_lattice_residual L ε I k hI hk
    exact LLFPB4_aux_P_mult_bethe L ε Fact.out k hk.1.injective m hm
  · obtain ⟨c, -, rfl⟩ := hψ
    rw [map_smul, (LLFPExt_transfer_explicit L ε hε I k hI hk ζ hζ).2.2, smul_comm]

/-- The existence half of `roots_exist_unique`, for every `N` (piece 83). -/
theorem LLFPExtBethe_roots_exist (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε) {N : ℕ}
    (I : Fin N → ℝ) (hI : LLFPBetheLabels I) : ∃ k : Fin N → ℝ, LLFPBetheRoots L ε I k := by
  obtain ⟨k, hk, hres⟩ := LLFPB4_bethe_roots_exist L ε Fact.out hε I hI.2
  exact ⟨k, hk, hres⟩

/-- The `normalized` field, for every `N` (piece 97). -/
theorem LLFPExtBethe_normalized (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε) {N : ℕ}
    (I k : Fin N → ℝ) (_hI : LLFPBetheLabels I) (hk : LLFPBetheRoots L ε I k) :
    ‖LLFPB4_betheVec L ε (fun a => (k a : ℂ))‖ = 1 :=
  LLFPB4_betheVec_norm L ε hε k hk.1.injective

/-- Admissible labels give monotone occupation frequencies (`betheOccupationIndex_monotone_iff` and `0 < 2π/L`). -/
theorem LLFPCond_aux_frequency_monotone (L : ℝ) [Fact (0 < L)] {N : ℕ} (I : Fin N → ℝ)
    (hI : LLFPBetheLabels I) : Monotone (betheOccupationFrequency L I) := by
  have hL : 0 < L := Fact.out
  have hm := (betheOccupationIndex_monotone_iff I).2 hI.2
  intro a b hab
  rw [betheOccupationFrequency_eq_mul_index, betheOccupationFrequency_eq_mul_index]
  exact mul_le_mul_of_nonneg_left (hm hab) (by positivity)

/-- The `roots_exist_unique` field, for every `N` and `eps > 0`: each admissible label set has exactly one
strictly ordered real solution of the arctangent Bethe equations.  From
`Spectral.auxiliary_bethe_exists_unique` (source line 303, Yang-Yang minimizer). -/
theorem LLFPExtBethe_roots_exist_unique (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε) {N : ℕ}
    (I : Fin N → ℝ) (hI : LLFPBetheLabels I) : ∃! k : Fin N → ℝ, LLFPBetheRoots L ε I k :=
  auxiliary_bethe_exists_unique Fact.out hε (betheOccupationFrequency L I)
    (LLFPCond_aux_frequency_monotone L I hI)

/-- The `orthonormal_self` field, for every `N` and `eps > 0`: it follows from uniqueness of the roots and
normalization. -/
theorem LLFPExtBethe_orthonormal_self (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε) {N : ℕ}
    (I k l : Fin N → ℝ) (hI : LLFPBetheLabels I) (hk : LLFPBetheRoots L ε I k)
    (hl : LLFPBetheRoots L ε I l) :
    inner ℂ (LLFPB4_betheVec L ε (fun a => (k a : ℂ))) (LLFPB4_betheVec L ε (fun a => (l a : ℂ))) = 1 := by
  have hkl : k = l := (LLFPExtBethe_roots_exist_unique L ε hε I hI).unique hk hl
  subst hkl
  have h1 := LLFPExtBethe_normalized L ε hε I k hI hk
  set x := LLFPB4_betheVec L ε (fun a => (k a : ℂ)) with hx
  have h2 : (inner ℂ x x : ℂ) = ((‖x‖ : ℝ) : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K x
  rw [h2, h1]
  simp

/-- The `orthogonal` field, for every `N` and `eps > 0`: Bethe vectors of distinct admissible label sets are
orthogonal.  From E234 `LLFPB4_B5_betheVec_orthogonal_labels` (B4-0015-216, support-only dependency
`quantumTransferSector_adjoint`) through the label/lattice dictionary. -/
theorem LLFPExtBethe_orthogonal (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε) {N : ℕ}
    (I J k l : Fin N → ℝ) (hI : LLFPBetheLabels I) (hJ : LLFPBetheLabels J) (hIJ : I ≠ J)
    (hk : LLFPBetheRoots L ε I k) (hl : LLFPBetheRoots L ε J l) :
    inner ℂ (LLFPB4_betheVec L ε (fun a => (k a : ℂ))) (LLFPB4_betheVec L ε (fun a => (l a : ℂ))) = 0 := by
  have hL : 0 < L := Fact.out
  obtain ⟨m, hm⟩ := LLFPB4_parity_lattice_dictionary L hL I hI.1
  obtain ⟨n, hn⟩ := LLFPB4_parity_lattice_dictionary L hL J hJ.1
  have hmn : m ≠ n := by
    intro h; apply hIJ; funext a; rw [(hm a).1, (hn a).1, h]
  have hkres : ∀ a, betheResidual L ε (fun a => 2 * Real.pi * (m a : ℝ) / L) k a = 0 := by
    intro a
    have h := hk.2 a
    have hfun : betheOccupationFrequency L I = fun a => 2 * Real.pi * (m a : ℝ) / L :=
      funext fun a => (hm a).2
    rw [hfun] at h; exact h
  have hlres : ∀ a, betheResidual L ε (fun a => 2 * Real.pi * (n a : ℝ) / L) l a = 0 := by
    intro a
    have h := hl.2 a
    have hfun : betheOccupationFrequency L J = fun a => 2 * Real.pi * (n a : ℝ) / L :=
      funext fun a => (hn a).2
    rw [hfun] at h; exact h
  have h := LLFPB4_B5_betheVec_orthogonal_labels L ε hε m n hmn k l hk.1 hl.1 hkres hlres
  have h2 := inner_conj_symm (𝕜 := ℂ) (LLFPB4_betheVec L ε (fun a => (k a : ℂ)))
    (LLFPB4_betheVec L ε (fun a => (l a : ℂ)))
  rw [← h2, h]
  simp

/-- The full source-level EXT-BETHE statement from the OPEN contract: `roots_exist_unique`, `normalized`,
`orthonormal_self` and `orthogonal` are theorems for `eps > 0`, so only `complete` and `hamiltonian` are assumed. -/
theorem LLFPExtBetheContract_of_open (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε) {N : ℕ}
    (Hop : LLFPCondSector L N →ₗ.[ℂ] LLFPCondSector L N)
    (hO : LLFPExtBetheOpenContract L ε N Hop) : LLFPExtBetheContract L ε N Hop :=
  ⟨⟨fun I hI => LLFPExtBethe_roots_exist_unique L ε hε I hI,
    fun I k hI hk => LLFPExtBethe_normalized L ε hε I k hI hk,
    fun I k l hI hk hl => LLFPExtBethe_orthonormal_self L ε hε I k l hI hk hl,
    fun I J k l hI hJ hIJ hk hl => LLFPExtBethe_orthogonal L ε hε I J k l hI hJ hIJ hk hl,
    hO.complete⟩, hO.hamiltonian⟩

/-! ### `N = 0` -/

/-- For `N = 0` the unique label set is the empty tuple; it is admissible and has the empty root tuple. -/
theorem LLFPCond_aux_zero_roots (L ε : ℝ) (I k : Fin 0 → ℝ) : LLFPBetheLabels I ∧ LLFPBetheRoots L ε I k :=
  ⟨⟨fun a => a.elim0, fun a => a.elim0⟩, fun a _ _ => a.elim0, fun a => a.elim0⟩

/-- **(a)** The `N = 0` instance of the `complete` field: the vacuum is the unique `N = 0` Bethe vector and
spans `Sym^0 = ℂ` (through `zeroSymmetricSectorEquiv`). -/
theorem LLFPCond_aux_zero_complete (L : ℝ) [Fact (0 < L)] (ε : ℝ) :
    (Submodule.span ℂ {v : LLFPCondSector L 0 | ∃ I k : Fin 0 → ℝ, LLFPBetheLabels I ∧
      LLFPBetheRoots L ε I k ∧ v = LLFPB4_betheVec L ε (fun a => (k a : ℂ))}).topologicalClosure = ⊤ := by
  refine eq_top_iff.mpr fun v _ => Submodule.le_topologicalClosure _ ?_
  let e := zeroSymmetricSectorEquiv (volume : Measure (AddCircle L))
  have hvac : ∀ k : Fin 0 → ℂ, LLFPB4_betheVec L ε k = e.symm 1 := fun k => (LLFPB4_vacuum L ε 0 k).1
  have hmem : e.symm 1 ∈ {v : LLFPCondSector L 0 | ∃ I k : Fin 0 → ℝ, LLFPBetheLabels I ∧
      LLFPBetheRoots L ε I k ∧ v = LLFPB4_betheVec L ε (fun a => (k a : ℂ))} :=
    ⟨fun a => a.elim0, fun a => a.elim0,
      (LLFPCond_aux_zero_roots L ε (fun a => a.elim0) (fun a => a.elim0)).1,
      (LLFPCond_aux_zero_roots L ε (fun a => a.elim0) (fun a => a.elim0)).2, (hvac _).symm⟩
  have hv : v = e v • e.symm 1 := by
    rw [← map_smul, smul_eq_mul, mul_one, e.symm_apply_apply]
  rw [hv]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hmem)

/-- **(a)** The `N = 0` instance of the Hamiltonian clause: assuming the zero-particle Hamiltonian is the zero
operator on the whole (one-dimensional) sector -- which is what the form `sum ‖∂_a u‖^2 + 2 eps sum_{a<b} ...`
reduces to for `N = 0`; a reviewer probe checked it for the concrete `EXT.HamN.hamOpN`, but it is NOT checked
here since that module is not in this base -- the eigenvalue `sum_a k_a^2 = 0` (empty sum) holds. -/
theorem LLFPExtBetheHamiltonianContract_zero (L : ℝ) [Fact (0 < L)] (ε : ℝ)
    (Hop : LLFPCondSector L 0 →ₗ.[ℂ] LLFPCondSector L 0)
    (hH0 : ∀ v : LLFPCondSector L 0, ∃ h : v ∈ Hop.domain, Hop ⟨v, h⟩ = 0) :
    LLFPExtBetheHamiltonianContract L ε 0 Hop := by
  refine ⟨fun I k _ _ => ?_⟩
  obtain ⟨h, h0⟩ := hH0 (LLFPB4_betheVec L ε (fun a => (k a : ℂ)))
  refine ⟨h, ?_⟩
  rw [h0]
  simp [LLFPBetheEnergy]

/-- **(a)** The `N = 0` instance of the OPEN contract (given the zero-operator hypothesis): `complete` is
`LLFPCond_aux_zero_complete`, `hamiltonian` is `LLFPExtBetheHamiltonianContract_zero`. -/
theorem LLFPExtBetheOpenContract_zero (L : ℝ) [Fact (0 < L)] (ε : ℝ)
    (Hop : LLFPCondSector L 0 →ₗ.[ℂ] LLFPCondSector L 0)
    (hH0 : ∀ v : LLFPCondSector L 0, ∃ h : v ∈ Hop.domain, Hop ⟨v, h⟩ = 0) :
    LLFPExtBetheOpenContract L ε 0 Hop :=
  ⟨LLFPCond_aux_zero_complete L ε, LLFPExtBetheHamiltonianContract_zero L ε Hop hH0⟩

/-- **(a)** The `N = 0` instance of the Hamiltonian-free Bethe statement (all five fields). -/
theorem LLFPExtBetheBasisContract_zero (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε) :
    LLFPExtBetheBasisContract L ε 0 :=
  ⟨fun I hI => LLFPExtBethe_roots_exist_unique L ε hε I hI,
    fun I k hI hk => LLFPExtBethe_normalized L ε hε I k hI hk,
    fun I k l hI hk hl => LLFPExtBethe_orthonormal_self L ε hε I k l hI hk hl,
    fun _ _ _ _ _ _ hne => (hne (funext fun a => a.elim0)).elim, LLFPCond_aux_zero_complete L ε⟩

/-- **(a)** `N = 0` instance of the full EXT-BETHE statement (given the zero-operator hypothesis); it is
`LLFPExtBetheContract_of_open` applied to `LLFPExtBetheOpenContract_zero`. -/
theorem LLFPExtBetheContract_zero (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε)
    (Hop : LLFPCondSector L 0 →ₗ.[ℂ] LLFPCondSector L 0)
    (hH0 : ∀ v : LLFPCondSector L 0, ∃ h : v ∈ Hop.domain, Hop ⟨v, h⟩ = 0) :
    LLFPExtBetheContract L ε 0 Hop :=
  LLFPExtBetheContract_of_open L ε hε Hop (LLFPExtBetheOpenContract_zero L ε Hop hH0)

/-- `N = 0` instance of the transfer theorem. -/
theorem LLFPExtTransferEigenvalueStatement_zero (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε) :
    LLFPExtTransferEigenvalueStatement L ε 0 :=
  LLFPExtTransferEigenvalue_theorem L ε hε 0

/-! ### `N = 1`, the clauses provable cheaply -/

/-- **(b)** For `N = 1` the Bethe equation reads `L (k - p) = 0`: the root of the label `I` is the single
lattice frequency `p = 2 pi I / L`, unique. -/
theorem LLFPExtBethe_roots_exist_unique_one (L ε : ℝ) [Fact (0 < L)] (I : Fin 1 → ℝ) :
    ∃! k : Fin 1 → ℝ, LLFPBetheRoots L ε I k := by
  have hL : 0 < L := Fact.out
  have key : ∀ k : Fin 1 → ℝ, LLFPBetheRoots L ε I k ↔ k = betheOccupationFrequency L I := by
    intro k
    constructor
    · rintro ⟨-, h⟩
      funext a
      have h0 := h a
      have : a = 0 := Subsingleton.elim _ _
      subst this
      unfold betheResidual at h0
      simp at h0
      rcases h0 with h0 | h0
      · exact absurd h0 hL.ne'
      · linarith
    · rintro rfl
      refine ⟨fun a b hab => absurd hab (by rw [Subsingleton.elim a b]; exact lt_irrefl _), fun a => ?_⟩
      have : a = 0 := Subsingleton.elim _ _
      subst this
      unfold betheResidual
      simp
  exact ⟨betheOccupationFrequency L I, (key _).2 rfl, fun k hk => (key k).1 hk⟩

end LiebLiniger.FixedPeriod.Conditional
