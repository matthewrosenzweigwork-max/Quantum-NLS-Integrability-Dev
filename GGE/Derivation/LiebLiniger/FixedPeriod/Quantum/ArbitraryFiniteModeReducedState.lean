import LiebLiniger.FixedPeriod.Quantum.IntrinsicModeReducedState

/-! Whole Q2-001 presentation for an ARBITRARY actual finite-dimensional spatial
one-particle subspace P. The frame is chosen by Mathlib's actual orthonormal
basis, its span is proved equal to P, and the intrinsic Fock carrier is proved
literally equal to lp of the actual spatial symmetric subspaces over P.
No caller supplies an ON frame, reduced-state/trace/observable realization,
projection structure asserting the target, or a global Fock unitary.
UNCOMPILED author candidate; root owns every compiler and acceptance gate. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace LiebLiniger.FixedPeriod.Quantum
variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]

/-- Actual canonical spatial frame of arbitrary finite-dimensional P. -/
def finiteSubspaceModeFrame (P : Submodule ℂ (Lp ℂ 2 μ)) [FiniteDimensional ℂ P] :
    Fin (Module.finrank ℂ P) → Lp ℂ 2 μ :=
  fun j => (stdOrthonormalBasis ℂ P j : Lp ℂ 2 μ)

private theorem finiteSubspaceModeFrame_orthonormal
    (P : Submodule ℂ (Lp ℂ 2 μ)) [FiniteDimensional ℂ P] :
    Orthonormal ℂ (finiteSubspaceModeFrame μ P) := by
  exact (P.subtypeₗᵢ.orthonormal_comp_iff).mpr (stdOrthonormalBasis ℂ P).orthonormal

private theorem finiteSubspaceModeFrame_span
    (P : Submodule ℂ (Lp ℂ 2 μ)) [FiniteDimensional ℂ P] :
    oneParticleModeSpace μ (finiteSubspaceModeFrame μ P) = P := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro u ⟨j, rfl⟩
    exact (stdOrthonormalBasis ℂ P j).property
  · intro u hu
    have hexp : u = ∑ j : Fin (Module.finrank ℂ P),
        inner ℂ (stdOrthonormalBasis ℂ P j) (⟨u, hu⟩ : P) • finiteSubspaceModeFrame μ P j := by
      have h := congrArg (fun v : P => (v : Lp ℂ 2 μ))
        ((stdOrthonormalBasis ℂ P).sum_repr' (⟨u, hu⟩ : P)).symm
      simpa only [Submodule.coe_sum, Submodule.coe_smul, finiteSubspaceModeFrame] using h
    rw [hexp]
    apply Submodule.sum_mem
    intro j hj
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))

/-- Canonical presentation of Fock(P); endpoint 1 proves this carrier is
LITERALLY the all-sector spatial Fock space over the caller's actual P. -/
abbrev FiniteSubspaceFock (P : Submodule ℂ (Lp ℂ 2 μ)) [FiniteDimensional ℂ P] :=
  IntrinsicFiniteModeFock μ (finiteSubspaceModeFrame μ P)

abbrev FiniteSubspaceOccupationSupport (P : Submodule ℂ (Lp ℂ 2 μ)) [FiniteDimensional ℂ P]
    (N : ℕ) :=
  intrinsicFixedNOccupationSupport μ (finiteSubspaceModeFrame μ P)
    (finiteSubspaceModeFrame_orthonormal μ P) N

/-- SAME physical psi-derived intrinsic reduced operator, with no frame or
representation hypothesis imposed on the caller. -/
def finiteSubspaceReducedOperator (P : Submodule ℂ (Lp ℂ 2 μ)) [FiniteDimensional ℂ P]
    (N : ℕ) (ψ : SymmetricSector μ N) : FiniteSubspaceFock μ P →L[ℂ] FiniteSubspaceFock μ P :=
  intrinsicFixedNReducedOperator μ (finiteSubspaceModeFrame μ P)
    (finiteSubspaceModeFrame_orthonormal μ P) N ψ

def finiteSubspaceReducedOnSupport (P : Submodule ℂ (Lp ℂ 2 μ)) [FiniteDimensional ℂ P]
    (N : ℕ) (ψ : SymmetricSector μ N) :
    FiniteSubspaceOccupationSupport μ P N →L[ℂ] FiniteSubspaceOccupationSupport μ P N :=
  intrinsicFixedNReducedOnSupport μ (finiteSubspaceModeFrame μ P)
    (finiteSubspaceModeFrame_orthonormal μ P) N ψ

/-- Source physical mode observable on ORIGINAL Sym^N H, independently defined
by the established spatial count/tensor construction; no new tensor transport. -/
def finiteSubspacePhysicalObservable (P : Submodule ℂ (Lp ℂ 2 μ)) [FiniteDimensional ℂ P]
    (N : ℕ) (A : FiniteSubspaceFock μ P →L[ℂ] FiniteSubspaceFock μ P) :
    SymmetricSector μ N →L[ℂ] SymmetricSector μ N :=
  physicalFixedNModeObservable μ (finiteSubspaceModeFrame μ P) N A

def finiteSubspaceSupportedObservable (P : Submodule ℂ (Lp ℂ 2 μ)) [FiniteDimensional ℂ P]
    (N : ℕ) (A : FiniteSubspaceFock μ P →L[ℂ] FiniteSubspaceFock μ P) :
    FiniteSubspaceOccupationSupport μ P N →L[ℂ] FiniteSubspaceOccupationSupport μ P N :=
  intrinsicFixedNSupportedObservable μ (finiteSubspaceModeFrame μ P)
    (finiteSubspaceModeFrame_orthonormal μ P) N A

/-- WHOLE endpoint 1: arbitrary P is closed, its actual chosen frame is ON and
spans P, and the Fock presentation is the ACTUAL all-sector spatial Fock(P).
The equality of carriers is proved rather than an extra realization premise. -/
theorem finiteSubspaceModePresentation
    (P : Submodule ℂ (Lp ℂ 2 μ)) [FiniteDimensional ℂ P] :
    IsClosed (P : Set (Lp ℂ 2 μ)) ∧
    Orthonormal ℂ (finiteSubspaceModeFrame μ P) ∧
    oneParticleModeSpace μ (finiteSubspaceModeFrame μ P) = P ∧
    ↥(FiniteSubspaceFock μ P) = ↥(lp (fun n : ℕ => symmetricSubspace μ P n) 2) := by
  refine ⟨P.closed_of_finiteDimensional, finiteSubspaceModeFrame_orthonormal μ P,
    finiteSubspaceModeFrame_span μ P, ?_⟩
  change ↥(lp (fun n : ℕ => symmetricSubspace μ
    (oneParticleModeSpace μ (finiteSubspaceModeFrame μ P)) n) 2) = _
  rw [finiteSubspaceModeFrame_span μ P]

/-- WHOLE endpoint 2: actual operator positivity on Fock(P) and on its actual
finite spatial support, for every original spatial psi. -/
theorem finiteSubspaceReducedPositive
    (P : Submodule ℂ (Lp ℂ 2 μ)) [FiniteDimensional ℂ P] (N : ℕ) (ψ : SymmetricSector μ N) :
    (finiteSubspaceReducedOperator μ P N ψ).IsPositive ∧
      (finiteSubspaceReducedOnSupport μ P N ψ).IsPositive := by
  exact ⟨intrinsicFixedNReducedOperator_isPositive μ _ _ N ψ,
    intrinsicFixedNReducedOnSupport_isPositive μ _ _ N ψ⟩

/-- WHOLE endpoint 3: normalized original psi gives TRUE operator trace one
on the earned finite-dimensional spatial support, not an assumed matrix trace. -/
theorem finiteSubspaceReducedTraceOne
    (P : Submodule ℂ (Lp ℂ 2 μ)) [FiniteDimensional ℂ P] (N : ℕ)
    (ψ : SymmetricSector μ N) (hψ : ‖ψ‖ = 1) :
    (finiteSubspaceReducedOnSupport μ P N ψ).toLinearMap.trace ℂ
      (FiniteSubspaceOccupationSupport μ P N) = 1 := by
  have ht := intrinsicFixedNReducedOnSupport_trace μ (finiteSubspaceModeFrame μ P)
    (finiteSubspaceModeFrame_orthonormal μ P) N ψ
  simpa only [finiteSubspaceReducedOnSupport, FiniteSubspaceOccupationSupport, hψ, one_pow, Complex.ofReal_one] using ht

/-- WHOLE endpoint 4: actual particle-number support in sectors 0..N. Every
output's higher coordinates vanish; the entire subspace supported above N is
annihilated. No finite-support assumption is imposed on a test vector or psi. -/
theorem finiteSubspaceReducedNumberSupport
    (P : Submodule ℂ (Lp ℂ 2 μ)) [FiniteDimensional ℂ P] (N : ℕ) (ψ : SymmetricSector μ N) :
    (∀ (v : FiniteSubspaceFock μ P) (n : ℕ), N < n →
      finiteSubspaceReducedOperator μ P N ψ v n = 0) ∧
    (∀ v : FiniteSubspaceFock μ P, (∀ n : ℕ, n ≤ N → v n = 0) →
      finiteSubspaceReducedOperator μ P N ψ v = 0) := by
  classical
  let e := finiteSubspaceModeFrame μ P
  let he := finiteSubspaceModeFrame_orthonormal μ P
  constructor
  · intro v n hn
    have hzero (a : FixedNModeOccupationIndex N (Module.finrank ℂ P)) :
        intrinsicFixedNOccupationVector μ e he N a n = 0 := by
      have hna : n ≠ a.1.val := by
        have ha := a.1.isLt
        omega
      exact lp.single_apply_ne 2 a.1.val _ hna
    change intrinsicFixedNReducedOperator μ e he N ψ v n = 0
    unfold intrinsicFixedNReducedOperator
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
      InnerProductSpace.rankOne_apply, lp.coeFn_sum, lp.coeFn_smul,
      Finset.sum_apply, Pi.smul_apply, hzero, smul_zero, Finset.sum_const_zero]
  · intro v hv
    have hinner (a : FixedNModeOccupationIndex N (Module.finrank ℂ P)) :
        inner ℂ (intrinsicFixedNOccupationVector μ e he N a) v = 0 := by
      change inner ℂ
        (lp.single (E := fun n : ℕ => symmetricSubspace μ (oneParticleModeSpace μ e) n)
          2 a.1.val (modeFactorOccupationBasis (n := a.1.val) μ e he a.2)) v = 0
      have hzero : v a.1.val = 0 := hv a.1.val (Nat.le_of_lt_succ a.1.isLt)
      calc
        _ = inner ℂ (modeFactorOccupationBasis (n := a.1.val) μ e he a.2) (v a.1.val) :=
          lp.inner_single_left (𝕜 := ℂ)
            (G := fun n : ℕ => symmetricSubspace μ (oneParticleModeSpace μ e) n)
            a.1.val _ v
        _ = inner ℂ (modeFactorOccupationBasis (n := a.1.val) μ e he a.2) 0 :=
          congrArg (fun w : symmetricSubspace μ (oneParticleModeSpace μ e) a.1.val =>
            inner ℂ (modeFactorOccupationBasis (n := a.1.val) μ e he a.2) w) hzero
        _ = 0 := inner_zero_right _
    change intrinsicFixedNReducedOperator μ e he N ψ v = 0
    unfold intrinsicFixedNReducedOperator
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
      InnerProductSpace.rankOne_apply, hinner, zero_smul, smul_zero, Finset.sum_const_zero]

/-- WHOLE endpoint 5: ALL bounded physical P-mode expectations of ORIGINAL psi
are represented by the actual reduced operator's TRUE finite-support trace,
and this condition uniquely characterizes the supported reduced operator.
The actual state's duality is proved first; only a competing S is quantified
in the uniqueness clause. Number-changing mode observables are allowed. -/
theorem finiteSubspaceReducedPartialTrace
    (P : Submodule ℂ (Lp ℂ 2 μ)) [FiniteDimensional ℂ P] (N : ℕ) (ψ : SymmetricSector μ N) :
    (∀ A : FiniteSubspaceFock μ P →L[ℂ] FiniteSubspaceFock μ P,
      inner ℂ ψ (finiteSubspacePhysicalObservable μ P N A ψ) =
        ((finiteSubspaceReducedOnSupport μ P N ψ).comp
          (finiteSubspaceSupportedObservable μ P N A)).toLinearMap.trace ℂ
            (FiniteSubspaceOccupationSupport μ P N)) ∧
    (∀ S : FiniteSubspaceOccupationSupport μ P N →L[ℂ] FiniteSubspaceOccupationSupport μ P N,
      (∀ A : FiniteSubspaceFock μ P →L[ℂ] FiniteSubspaceFock μ P,
        inner ℂ ψ (finiteSubspacePhysicalObservable μ P N A ψ) =
          (S.comp (finiteSubspaceSupportedObservable μ P N A)).toLinearMap.trace ℂ
            (FiniteSubspaceOccupationSupport μ P N)) →
      S = finiteSubspaceReducedOnSupport μ P N ψ) := by
  exact ⟨fun A => physicalFixedNModeObservable_intrinsic_reduced_trace μ
      (finiteSubspaceModeFrame μ P) (finiteSubspaceModeFrame_orthonormal μ P) N ψ A,
    fun S hS => intrinsicFixedNReducedOnSupport_unique μ
      (finiteSubspaceModeFrame μ P) (finiteSubspaceModeFrame_orthonormal μ P) N ψ S hS⟩

end LiebLiniger.FixedPeriod.Quantum
