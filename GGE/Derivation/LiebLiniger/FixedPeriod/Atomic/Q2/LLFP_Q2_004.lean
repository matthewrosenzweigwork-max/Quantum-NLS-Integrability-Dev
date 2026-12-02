import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_004Trace
import LiebLiniger.FixedPeriod.Atomic.Q0.LLFP_Q0_005

/-! LLFP-Q2-004: the characteristic function of the Husimi measure.

Source (frozen manuscript, lines 1007-1011): for `f ∈ P_d H` the Husimi probability of the
reduced state `ρ_d` of `ψ` has characteristic function
`∫ e^{2 i Re <f,z>} η_{ρ,ε}(dz) = e^{-ε ‖f‖²/2} Tr(ρ B_ε(f))`, and for `ρ` the reduced state of `ψ`
the trace is `<ψ, B_ε(f) ψ>`.

Objects (all accepted providers, nothing assumed):
* `e : Fin d → L²(μ)` orthonormal; `PH = oneParticleModeSpace μ e = span e`; `Fock(PH)` is
  `IntrinsicFiniteModeFock μ e` (the Hilbert sum of the symmetric sectors over `PH`);
* `η_{ρ,ε} = intrinsicPositiveHusimiMeasure μ e ε ρ` (Q2-003): density
  `(π ε)^{-d} <z/√ε | ρ | z/√ε>` with respect to complex Lebesgue measure on `ℂ^d`;
* `B_ε(f)` on the physical Fock space is `exponentialWeyl μ ε f` (Q0-003/004), equal to the
  spectral exponential `exp(i √ε Φ(f))` by Q0-005; its d-mode version for `f ∈ PH` is
  `q2004ModeWeyl μ e ε f`, the compression of the physical operator to `Fock(PH)`; it is proved to
  be the restriction of the physical operator (`q2004_inclusion_intertwines`), to have the coherent
  action `B Exp(w) = e^{-ε‖f‖²/2 + i√ε<f,w>} Exp(w + i√ε f)` (`q2004ModeWeyl_exponential`) and to be
  the unique bounded operator with that action (`q2004ModeWeyl_unique`);
* `Tr(ρ A) = Σ_a <b_a, ρ A b_a>` over the occupation basis of `Fock(PH)` (`q2004Trace`);
* the reduced state is `intrinsicFixedNReducedOperator` (Q2-001);
* the character is `q2004Character μ e f z = exp(2 i Re <f, Σ_j z_j e_j>)`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate BigOperators ComplexOrder
open scoped Classical
open LiebLiniger.FixedPeriod.EXT.Stone
namespace LiebLiniger.FixedPeriod.Quantum
variable {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] [IsFiniteMeasure μ]

private instance q2004MainNormedSpace {d : ℕ} (e : Fin d → Lp ℂ 2 μ) :
    NormedSpace ℂ (IntrinsicFiniteModeFock μ e) := inferInstance

private instance q2004MainInnerProduct {d : ℕ} (e : Fin d → Lp ℂ 2 μ) :
    InnerProductSpace ℂ (IntrinsicFiniteModeFock μ e) := inferInstance

/-- The accepted occupation basis is the Q2-001 fixed-N occupation vector family. -/
theorem q2004_occupationVector_eq {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e) (N : ℕ)
    (a : FixedNModeOccupationIndex N d) :
    intrinsicFixedNOccupationVector μ e he N a =
      intrinsicAllOccupationBasis μ e he (fixedNAllOccupation a) := by
  simp only [intrinsicAllOccupationBasis_apply, intrinsicFixedNOccupationVector,
    intrinsicAllOccupationVector, fixedNAllOccupation]

/-- **Claim 2, trace form.** The basis trace of the Q2-001 reduced operator of `ψ` against any
bounded observable `A` of Fock(PH) is the expectation `<ψ, A_phys ψ>` of the Q2-001 physical
mode observable. -/
theorem q2004Trace_reduced_eq {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e) (N : ℕ)
    (ψ : SymmetricSector μ N)
    (A : IntrinsicFiniteModeFock μ e →L[ℂ] IntrinsicFiniteModeFock μ e) :
    q2004Trace μ e he (intrinsicFixedNReducedOperator μ e he N ψ) A =
      inner ℂ ψ (physicalFixedNModeObservable μ e N A ψ) := by
  rw [intrinsicFixedNReducedOperator_eq_occupationOperator,
    q2004Trace_occupationOperator μ e he fixedNAllOccupation fixedNAllOccupation_injective,
    physicalFixedNModeObservable_trace μ e he N ψ A]
  unfold Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply, intrinsicModeObservableMatrix, q2004_occupationVector_eq]

/-- **Claim 2.** For the reduced state `ρ_d` of `ψ` (Q2-001), the trace of `ρ_d B_ε(f)` equals
`<ψ, B_ε(f) ψ>` for the accepted physical Weyl operator `exponentialWeyl` on the physical Fock
space (`ψ` placed in the `N`-particle sector). -/
theorem llfpQ2004_trace_eq_expectation {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e)
    (ε : ℝ) (hε : 0 ≤ ε) (f : oneParticleModeSpace μ e) (N : ℕ) (ψ : SymmetricSector μ N) :
    q2004Trace μ e he (intrinsicFixedNReducedOperator μ e he N ψ) (q2004ModeWeyl μ e ε f) =
      inner ℂ (lp.single (E := fun n : ℕ => SymmetricSector μ n) 2 N ψ)
        (exponentialWeyl μ ε (f : Lp ℂ 2 μ)
          (lp.single (E := fun n : ℕ => SymmetricSector μ n) 2 N ψ)) := by
  rw [q2004Trace_reduced_eq]
  exact q2004_physical_sesq_eq μ e ε hε f N ψ ψ

/-- **Claim 1** (general positive finite-trace operator on Fock(PH)). -/
theorem llfpQ2004_characteristic_function {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e)
    (ε : ℝ) (hε : 0 < ε) (f : oneParticleModeSpace μ e)
    (ρ : IntrinsicFiniteModeFock μ e →L[ℂ] IntrinsicFiniteModeFock μ e) (hρ : ρ.IsPositive)
    (htr : intrinsicOccupationTraceENN μ e he ρ ≠ ⊤) :
    Summable (fun a : AllModeOccupation d => inner ℂ (intrinsicAllOccupationBasis μ e he a)
      (ρ (q2004ModeWeyl μ e ε f (intrinsicAllOccupationBasis μ e he a)))) ∧
    ∫ z : Fin d → ℂ, q2004Character μ e (f : Lp ℂ 2 μ) z ∂(intrinsicPositiveHusimiMeasure μ e ε ρ) =
      Complex.exp (-(ε : ℂ) * (‖(f : Lp ℂ 2 μ)‖ : ℂ) ^ 2 / 2) *
        q2004Trace μ e he ρ (q2004ModeWeyl μ e ε f) :=
  q2004_characteristic_function μ e he ε hε f ρ hρ htr

/-- **LLFP-Q2-004.** For the reduced state `ρ_d` of a normalized `N`-particle `ψ` and `f ∈ PH`:
`ρ_d` is a positive trace-one operator, its Husimi measure is a probability measure, and

  `∫ e^{2 i Re <f,z>} η_{ρ_d,ε}(dz) = e^{-ε ‖f‖²/2} Tr(ρ_d B_ε(f)) = e^{-ε ‖f‖²/2} <ψ, B_ε(f) ψ>`,

where `B_ε(f) = exponentialWeyl μ ε f` is the physical Weyl operator and `ψ` sits in the
`N`-particle sector. -/
theorem llfpQ2004_main {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e)
    (ε : ℝ) (hε : 0 < ε) (f : oneParticleModeSpace μ e) (N : ℕ) (ψ : SymmetricSector μ N)
    (hψ : ‖ψ‖ = 1) :
    (intrinsicFixedNReducedOperator μ e he N ψ).IsPositive ∧
    intrinsicOccupationTraceENN μ e he (intrinsicFixedNReducedOperator μ e he N ψ) = 1 ∧
    IsProbabilityMeasure (intrinsicPositiveHusimiMeasure μ e ε
      (intrinsicFixedNReducedOperator μ e he N ψ)) ∧
    (∫ z : Fin d → ℂ, q2004Character μ e (f : Lp ℂ 2 μ) z
        ∂(intrinsicPositiveHusimiMeasure μ e ε (intrinsicFixedNReducedOperator μ e he N ψ)) =
      Complex.exp (-(ε : ℂ) * (‖(f : Lp ℂ 2 μ)‖ : ℂ) ^ 2 / 2) *
        q2004Trace μ e he (intrinsicFixedNReducedOperator μ e he N ψ) (q2004ModeWeyl μ e ε f)) ∧
    (q2004Trace μ e he (intrinsicFixedNReducedOperator μ e he N ψ) (q2004ModeWeyl μ e ε f) =
      inner ℂ (lp.single (E := fun n : ℕ => SymmetricSector μ n) 2 N ψ)
        (exponentialWeyl μ ε (f : Lp ℂ 2 μ)
          (lp.single (E := fun n : ℕ => SymmetricSector μ n) 2 N ψ))) := by
  have hρ := intrinsicFixedNReducedOperator_isPositive μ e he N ψ
  have htr := intrinsicFixedNReducedOperator_occupationTrace_one μ e he N ψ hψ
  refine ⟨hρ, htr, llfpQ2007_husimi_isProbability μ ε hε e he N ψ hψ, ?_,
    llfpQ2004_trace_eq_expectation μ e he ε hε.le f N ψ⟩
  exact (llfpQ2004_characteristic_function μ e he ε hε f _ hρ (by rw [htr]; exact ENNReal.one_ne_top)).2

/-- Subspace form: `P` an arbitrary finite-dimensional spatial subspace, `f ∈ P`, reduced state the
accepted `finiteSubspaceReducedOperator`. -/
theorem llfpQ2004_subspace_main (P : Submodule ℂ (Lp ℂ 2 μ)) [FiniteDimensional ℂ P]
    (ε : ℝ) (hε : 0 < ε) (f : Lp ℂ 2 μ) (hf : f ∈ P) (N : ℕ) (ψ : SymmetricSector μ N)
    (hψ : ‖ψ‖ = 1) :
    ∃ f' : oneParticleModeSpace μ (finiteSubspaceModeFrame μ P), (f' : Lp ℂ 2 μ) = f ∧
      IsProbabilityMeasure (intrinsicPositiveHusimiMeasure μ (finiteSubspaceModeFrame μ P) ε
        (finiteSubspaceReducedOperator μ P N ψ)) ∧
      (∫ z : Fin (Module.finrank ℂ P) → ℂ,
          q2004Character μ (finiteSubspaceModeFrame μ P) f z
          ∂(intrinsicPositiveHusimiMeasure μ (finiteSubspaceModeFrame μ P) ε
            (finiteSubspaceReducedOperator μ P N ψ)) =
        Complex.exp (-(ε : ℂ) * (‖f‖ : ℂ) ^ 2 / 2) *
          inner ℂ (lp.single (E := fun n : ℕ => SymmetricSector μ n) 2 N ψ)
            (exponentialWeyl μ ε f (lp.single (E := fun n : ℕ => SymmetricSector μ n) 2 N ψ))) := by
  have hspan := (finiteSubspaceModePresentation μ P).2.2.1
  have hmem : f ∈ oneParticleModeSpace μ (finiteSubspaceModeFrame μ P) := by rw [hspan]; exact hf
  refine ⟨⟨f, hmem⟩, rfl, ?_⟩
  obtain ⟨_, _, hprob, hchar, hexp⟩ := llfpQ2004_main μ (finiteSubspaceModeFrame μ P)
    (finiteSubspaceModeFrame_orthonormal_of μ P) ε hε ⟨f, hmem⟩ N ψ hψ
  exact ⟨hprob, hchar.trans (congrArg _ hexp)⟩

/-- Q0-005 identification: the physical `B_ε(f)` is the spectral exponential `exp(i √ε Φ(f))` of
the self-adjoint closed field operator. -/
theorem llfpQ2004_weyl_eq_spectralExp (f : Lp ℂ 2 μ) :
    ∃ hΦ : IsSelfAdjoint (llfpQ0005Field μ f),
      ∀ ε : ℝ, 0 ≤ ε → exponentialWeyl μ ε f = spectralExp hΦ (Real.sqrt ε) := by
  obtain ⟨hΦ, _, h⟩ := llfpQ0005_main μ f
  exact ⟨hΦ, h⟩

end LiebLiniger.FixedPeriod.Quantum
end
