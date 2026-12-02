import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_009
import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_008
import LiebLiniger.FixedPeriod.Quantum.HusimiNormalOrderMoments
import LiebLiniger.FixedPeriod.Quantum.Q2014PhysicalCoreExpectation
import LiebLiniger.FixedPeriod.Quantum.Q4005CoordinateWordKernel
import LiebLiniger.FixedPeriod.Quantum.FiniteModeMixedKernelSpan
import LiebLiniger.FixedPeriod.Quantum.Q2014PolynomialWickSymbols

/-! LLFP-Q2-016 (core): finite-mode Wick expectations along the Q2-008 subsequence.

Source (frozen TeX, Lemma `fld:lem:Wigner`, eq. `fld:eq:compactWick`, proof lines 1019-1023):
"Finite-mode polynomial Husimi moments are anti-normally ordered field moments. Commuting creation
and annihilation operators converts them into normally ordered moments plus terms with a positive
power of `eps_l`. Every such term is bounded by a fixed scaled-number moment, by
`eq:Wicksector`. Hence the corrections vanish and `eq:compactWick` holds for finite-mode kernels."

Objects (all pre-existing, none introduced here):

* the d-mode Husimi probability of the fixed-N state `llfpQ2008HusimiProb` (Q2-003/Q2-008);
* the actual Wick expectation `fixedNSectorWickExpectation` of a kernel
  `A : Sym^p →L Sym^q` in the fixed-N state, paired in the full Fock carrier
  (equal to the component pairing of `sourceFiniteParticleWick`,
  `sourceFixedNFiniteParticleExpectation_wick`);
* the classical symbol `b_A(u) = ⟨u^{⊗q}, A u^{⊗p}⟩` (`wickKernelPolynomial`);
* the finite-mode symmetric sector `Sym^n(span e) = finiteModeSymmetricSpace μ e n`
  (closure of the span of symmetric tensors of vectors of `span e`), whose orthogonal projection is
  the restriction of `P_d^{⊗n}` to `Sym^n`.

A kernel `A` is *supported on the modes `e`* when `A = P_d^{⊗q} A P_d^{⊗p}` on the symmetric
sectors, written `(Π_q ∘ A) ∘ Π_p = A` (`FiniteModeSupported`).

The proof here follows the source route: expand a finite-mode kernel in word rank-one kernels
(`finiteModeKernelCompression_mem_mixedRankOne_span`), use the Q2-014 identity
"Husimi word moment minus Wick expectation → 0" (Q2-014 + Q2-015) and the Q2-009 convergence of
the Husimi polynomial integrals. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate BigOperators
namespace LiebLiniger.FixedPeriod.Quantum

namespace LLFPQ2016

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] [IsFiniteMeasure μ]

/-- The d-mode symmetric sector has its orthogonal projection (closed subspace of a Hilbert
space). A `Prop`-valued class, so this agrees with the private copies in upstream files. -/
instance finiteModeSymmetricSpace_hasOrthogonalProjection {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (n : ℕ) :
    (finiteModeSymmetricSpace μ e n).HasOrthogonalProjection := by
  have : CompleteSpace (finiteModeSymmetricSpace μ e n) := by
    change CompleteSpace (symmetricSubspace μ (oneParticleModeSpace μ e) n)
    exact symmetricSubspace_completeSpace μ (oneParticleModeSpace μ e) n
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace (finiteModeSymmetricSpace μ e n)

/-- A kernel `A : Sym^p →L Sym^q` is supported on the modes `e` when it equals its compression
`P^{⊗q} A P^{⊗p}` to the finite-mode symmetric sectors. -/
def FiniteModeSupported {d : ℕ} (e : Fin d → Lp ℂ 2 μ) {p q : ℕ}
    (A : SymmetricSector μ p →L[ℂ] SymmetricSector μ q) : Prop :=
  ((finiteModeSymmetricSpace μ e q).starProjection.comp A).comp
    (finiteModeSymmetricSpace μ e p).starProjection = A

/-- The word rank-one kernel `|sym e_h⟩⟨sym e_g|`. -/
def wordKernel {d : ℕ} (e : Fin d → Lp ℂ 2 μ) {p q : ℕ} (g : Fin p → Fin d) (h : Fin q → Fin d) :
    SymmetricSector μ p →L[ℂ] SymmetricSector μ q :=
  InnerProductSpace.rankOne ℂ
    (symmetricTensorContinuousMultilinear μ q (fun i => e (h i)))
    (symmetricTensorContinuousMultilinear μ p (fun i => e (g i)))

/-- Non-vacuity: every word rank-one kernel is supported on the modes `e`. -/
theorem wordKernel_supported {d : ℕ} (e : Fin d → Lp ℂ 2 μ) {p q : ℕ} (g : Fin p → Fin d)
    (h : Fin q → Fin d) : FiniteModeSupported μ e (wordKernel μ e g h) :=
  coordinateMixedRankOne_compression μ e h g

/-- The polynomial `∏_j X_j^α_j Xbar_j^β_j` in `MvPolynomial (Fin d ⊕ Fin d) ℂ`. -/
def monomialPoly {d : ℕ} (α β : Fin d → ℕ) : MvPolynomial (Fin d ⊕ Fin d) ℂ :=
  ∏ j, (MvPolynomial.X (Sum.inl j) ^ α j * MvPolynomial.X (Sum.inr j) ^ β j)

theorem llfpQ2009Eval_monomialPoly {d : ℕ} (α β : Fin d → ℕ) :
    llfpQ2009Eval (monomialPoly α β) = husimiCoordinateMonomial α β := by
  funext z
  simp [llfpQ2009Eval, monomialPoly, husimiCoordinateMonomial, map_prod]

/-- The d-mode Husimi probability of Q2-008 is the planar measure `fixedNStateHusimiMeasure` used in
Q2-014. -/
theorem husimiProb_toMeasure {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e) (ε : ℝ)
    (hε : 0 < ε) (N : ℕ) (ψ : SymmetricSector μ N) (hψ : ‖ψ‖ = 1) :
    (llfpQ2008HusimiProb μ e he ε hε N ψ hψ : Measure (Fin d → ℂ)) =
      fixedNStateHusimiMeasure μ e he ε N ψ := by
  change intrinsicPositiveHusimiMeasure μ e ε (intrinsicFixedNReducedOperator μ e he N ψ) = _
  rw [intrinsicFixedNReducedOperator_eq_occupationOperator, occupationOperator_husimi_eq μ ε hε e he]
  rfl

/-- The classical symbol of a word kernel is the coordinate monomial. -/
theorem wordKernel_symbol {d : ℕ} (e : Fin d → Lp ℂ 2 μ) {p q : ℕ} (g : Fin p → Fin d)
    (h : Fin q → Fin d) (u : Lp ℂ 2 μ) :
    wickKernelPolynomial μ (wordKernel μ e g h) u =
      husimiCoordinateMonomial (occupationWordCount g) (occupationWordCount h)
        (fun j => inner ℂ (e j) u) := by
  unfold wordKernel
  rw [coordinateMixedRankOne_wick_symbol]
  have hg := Fintype.prod_fiberwise' g (fun j => inner ℂ (e j) u)
  have hh := Fintype.prod_fiberwise' h (fun j => conj (inner ℂ (e j) u))
  simp only [Finset.prod_const, Finset.card_univ] at hg hh
  simp only [husimiCoordinateMonomial, Finset.prod_mul_distrib, occupationWordCount]
  rw [hg, hh]

omit [IsFiniteMeasure μ] in
/-- `wickKernelPolynomial` is a ℂ-linear function of the kernel. -/
theorem wickKernelPolynomial_sum {ι : Type*} (s : Finset ι) {p q : ℕ} (c : ι → ℂ)
    (K : ι → SymmetricSector μ p →L[ℂ] SymmetricSector μ q) (u : Lp ℂ 2 μ) :
    wickKernelPolynomial μ (∑ i ∈ s, c i • K i) u =
      ∑ i ∈ s, c i * wickKernelPolynomial μ (K i) u := by
  unfold wickKernelPolynomial
  simp [inner_sum, inner_smul_right]

/-- The Wick expectation is a ℂ-linear function of the kernel. -/
theorem fixedNSectorWickExpectation_sum {ι : Type*} (s : Finset ι) (ε : ℝ) {p q : ℕ}
    (c : ι → ℂ) (K : ι → SymmetricSector μ p →L[ℂ] SymmetricSector μ q) (N : ℕ)
    (ψ : SymmetricSector μ N) :
    fixedNSectorWickExpectation μ ε (∑ i ∈ s, c i • K i) N ψ =
      ∑ i ∈ s, c i * fixedNSectorWickExpectation μ ε (K i) N ψ := by
  classical
  let T : (SymmetricSector μ p →L[ℂ] SymmetricSector μ q) →ₗ[ℂ]
      Module.End ℂ (SourceFiniteParticleSpace μ) :=
    { toFun := fun A => sourceFiniteParticleWick μ ε A
      map_add' := fun A B => sourceFiniteParticleWick_add_kernel μ ε A B
      map_smul' := fun a A => sourceFiniteParticleWick_smul_kernel μ ε A a }
  have key : ∀ A : SymmetricSector μ p →L[ℂ] SymmetricSector μ q,
      fixedNSectorWickExpectation μ ε A N ψ =
        sourceFixedNFiniteParticleExpectation μ N ψ (T A) := fun A =>
    (sourceFixedNFiniteParticleExpectation_wick μ ε A N ψ).symm
  rw [key, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [key, map_smul, map_smul, smul_eq_mul]

end LLFPQ2016

end LiebLiniger.FixedPeriod.Quantum
end
