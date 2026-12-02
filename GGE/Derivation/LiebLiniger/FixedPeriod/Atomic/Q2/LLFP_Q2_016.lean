import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_016Core

/-! LLFP-Q2-016: convergence of finite-mode Wick expectations along the Q2-008 subsequence.

Source: frozen TeX Lemma `fld:lem:Wigner`, equation `fld:eq:compactWick`, finite-mode part of its
proof (lines 1019-1023): for a kernel `A` supported on finitely many Fourier modes, with arbitrary
fixed input/output degrees `p, q`,
`⟨ψ_l, Wick_{ε_l}(A) ψ_l⟩ → ∫ b_A dν`
along the subsequence `φ` for which the d-mode Husimi laws converge weakly, where `ν` is a Borel
probability on the Hilbert space `ℋ = L²` whose Fourier-frame coordinate marginals are the weak limits
(the Hilbert-space law of Q2-013).

This file is the carrier-generic statement: the measure space `(X, μ)`, a finite orthonormal frame
`e`, a Borel probability `P` on `Lp ℂ 2 μ` whose `e`-coordinate marginal is the weak limit `ν` of the
Husimi laws. `LLFP_Q2_016Physical` specializes to the physical circle and the nested physical Fourier
frame and supplies `P = physicalLaw`.

The mixed case `p ≠ q` is not special-cased: the Wick expectation `fixedNSectorWickExpectation` is
zero there (orthogonal Fock sectors, `fixedNSectorWickExpectation_eq_zero_of_ne`), so for `p ≠ q`
the theorem implies `∫ b_A dν = 0`; the classical test is meaningful and its vanishing is a conclusion,
not an assumption (`llfpQ2016_classical_mixed_vanishes`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate BigOperators
namespace LiebLiniger.FixedPeriod.Quantum

namespace LLFPQ2016

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] [IsFiniteMeasure μ]

theorem continuous_husimiCoordinateMonomial {d : ℕ} (α β : Fin d → ℕ) :
    Continuous (husimiCoordinateMonomial α β) := by
  unfold husimiCoordinateMonomial
  exact continuous_finsetProd _ fun j _ =>
    ((continuous_apply j).pow _).mul ((Complex.continuous_conj.comp (continuous_apply j)).pow _)

section Limit

variable (ε : ℕ → ℝ) (hε : ∀ l, 0 < ε l) (hε0 : Tendsto ε atTop (𝓝 0)) (N : ℕ → ℕ) (M : ℝ)
  (hM : Tendsto (fun l => ε l * (N l : ℝ)) atTop (𝓝 M))
  (ψ : ∀ l, SymmetricSector μ (N l)) (hψ : ∀ l, ‖ψ l‖ = 1)

include hε0 hM

/-- **Word-kernel step.** Along any strictly increasing `φ` for which the d-mode Husimi laws converge
weakly to `ν`, the Wick expectation of the word kernel `|sym e_h⟩⟨sym e_g|` converges to the
`ν`-integral of the coordinate monomial `z^{occ g} z̄^{occ h}`, which is `ν`-integrable. -/
theorem word_limit {d : ℕ} (hd : 1 ≤ d) (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (ν : ProbabilityMeasure (Fin d → ℂ))
    (hν : Tendsto (fun l => llfpQ2008HusimiProb μ e he (ε (φ l)) (hε (φ l)) (N (φ l))
      (ψ (φ l)) (hψ (φ l))) atTop (𝓝 ν))
    {p q : ℕ} (g : Fin p → Fin d) (h : Fin q → Fin d) :
    Integrable (husimiCoordinateMonomial (occupationWordCount g) (occupationWordCount h))
        (ν : Measure (Fin d → ℂ)) ∧
      Tendsto (fun l => fixedNSectorWickExpectation μ (ε (φ l)) (wordKernel μ e g h)
          (N (φ l)) (ψ (φ l))) atTop
        (𝓝 (∫ z, husimiCoordinateMonomial (occupationWordCount g) (occupationWordCount h) z
          ∂(ν : Measure (Fin d → ℂ)))) := by
  set P := monomialPoly (occupationWordCount g) (occupationWordCount h) with hP
  have hmain := llfpQ2009_polynomial_husimi_limit μ hd ε hε hε0 N M hM ψ hψ e he φ hφ
    (fun l => llfpQ2008HusimiProb μ e he (ε (φ l)) (hε (φ l)) (N (φ l)) (ψ (φ l)) (hψ (φ l)))
    (fun l => rfl) ν hν P
  obtain ⟨-, -, -, hlim, hrad⟩ := hmain
  have hEval := llfpQ2009Eval_monomialPoly (occupationWordCount g) (occupationWordCount h)
  rw [← hP] at hEval
  have hint : Integrable (husimiCoordinateMonomial (occupationWordCount g)
      (occupationWordCount h)) (ν : Measure (Fin d → ℂ)) := by
    rw [← hEval]
    exact llfpQ2009_integrable_eval P (hrad _).1
  refine ⟨hint, ?_⟩
  -- the moment limit, rewritten with the planar Husimi measure of Q2-014
  have hI : Tendsto (fun l => ∫ z, husimiCoordinateMonomial (occupationWordCount g)
      (occupationWordCount h) z
        ∂fixedNStateHusimiMeasure μ e he (ε (φ l)) (N (φ l)) (ψ (φ l))) atTop
      (𝓝 (∫ z, husimiCoordinateMonomial (occupationWordCount g) (occupationWordCount h) z
        ∂(ν : Measure (Fin d → ℂ)))) := by
    simp only [hEval, husimiProb_toMeasure] at hlim
    exact hlim
  have hε' : Tendsto (fun l => ε (φ l)) atTop (𝓝 0) := hε0.comp hφ.tendsto_atTop
  have hscaled : ∃ M' : ℝ, ∀ᶠ l in atTop, ε (φ l) * (N (φ l) : ℝ) ≤ M' :=
    ⟨M + 1, (hM.comp hφ.tendsto_atTop).eventually (gt_mem_nhds (lt_add_one M)) |>.mono
      fun l hl => hl.le⟩
  have hdiff : Tendsto (fun l =>
      (∫ z, husimiCoordinateMonomial (occupationWordCount g) (occupationWordCount h) z
        ∂fixedNStateHusimiMeasure μ e he (ε (φ l)) (N (φ l)) (ψ (φ l))) -
      fixedNSectorWickExpectation μ (ε (φ l)) (wordKernel μ e g h) (N (φ l)) (ψ (φ l)))
      atTop (𝓝 0) :=
    fixedNStateHusimi_word_minus_Wick_tendsto μ e he p q g h
      (fun l => ε (φ l)) (fun l => N (φ l)) (fun l => ψ (φ l)) (fun l => hε (φ l)) hε'
      (fun l => hψ (φ l)) hscaled
  have := hI.sub hdiff
  simp only [sub_zero] at this
  refine this.congr fun l => ?_
  ring

/-- **LLFP-Q2-016 (carrier-generic).** Let `ε_l → 0`, `ε_l N_l → M`, `ψ_l` unit vectors of the
`N_l`-particle symmetric sector, `e` an orthonormal `d`-frame, `φ` strictly increasing with the
d-mode Husimi laws of `ψ_{φ(l)}` converging weakly to `ν`, and `P` a Borel measure on the one-particle
Hilbert space whose `e`-coordinate marginal is `ν`. Then for every kernel `A : Sym^p →L Sym^q`
supported on the modes `e` (arbitrary `p, q`), the symbol `b_A` is `P`-integrable and
`⟨ψ_{φ(l)}, Wick_{ε_{φ(l)}}(A) ψ_{φ(l)}⟩ → ∫ b_A dP`. -/
theorem llfpQ2016_generic [MeasurableSpace (Lp ℂ 2 μ)] [BorelSpace (Lp ℂ 2 μ)]
    {d : ℕ} (hd : 1 ≤ d) (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (ν : ProbabilityMeasure (Fin d → ℂ))
    (hν : Tendsto (fun l => llfpQ2008HusimiProb μ e he (ε (φ l)) (hε (φ l)) (N (φ l))
      (ψ (φ l)) (hψ (φ l))) atTop (𝓝 ν))
    (P : Measure (Lp ℂ 2 μ))
    (hP : P.map (fun u : Lp ℂ 2 μ => fun j : Fin d => inner ℂ (e j) u) =
      (ν : Measure (Fin d → ℂ)))
    {p q : ℕ} (A : SymmetricSector μ p →L[ℂ] SymmetricSector μ q)
    (hA : FiniteModeSupported μ e A) :
    Integrable (wickKernelPolynomial μ A) P ∧
      Tendsto (fun l => fixedNSectorWickExpectation μ (ε (φ l)) A (N (φ l)) (ψ (φ l))) atTop
        (𝓝 (∫ u, wickKernelPolynomial μ A u ∂P)) := by
  classical
  -- expand `A` in word rank-one kernels
  have hmem := finiteModeKernelCompression_mem_mixedRankOne_span μ e he p q A
  unfold FiniteModeSupported at hA
  rw [hA] at hmem
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hmem
  -- the family of word kernels, indexed by `(h, g)`
  let K : (Fin q → Fin d) × (Fin p → Fin d) → SymmetricSector μ p →L[ℂ] SymmetricSector μ q :=
    fun fg => wordKernel μ e fg.2 fg.1
  have hc' : A = ∑ i, c i • K i := hc.symm
  let coord : Lp ℂ 2 μ → (Fin d → ℂ) := fun u j => inner ℂ (e j) u
  have hcoord : Continuous coord :=
    continuous_pi fun j => continuous_const.inner continuous_id
  have hcoordm : AEMeasurable coord P := hcoord.measurable.aemeasurable
  let mono : (Fin q → Fin d) × (Fin p → Fin d) → (Fin d → ℂ) → ℂ := fun i =>
    husimiCoordinateMonomial (occupationWordCount i.2) (occupationWordCount i.1)
  have hmono_cont : ∀ i, Continuous (mono i) := fun i => continuous_husimiCoordinateMonomial _ _
  have hwl := fun i : (Fin q → Fin d) × (Fin p → Fin d) => word_limit μ ε hε hε0 N M hM ψ hψ hd e he φ hφ ν hν i.2 i.1
  -- classical side
  have hsymb : wickKernelPolynomial μ A = fun u => ∑ i, c i * mono i (coord u) := by
    funext u
    rw [hc', wickKernelPolynomial_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [K, mono, coord, wordKernel_symbol]
  have hint_i : ∀ i, Integrable (fun u => mono i (coord u)) P := fun i => by
    have h1 : Integrable (mono i) (P.map coord) := by
      change Integrable (mono i) (P.map (fun u : Lp ℂ 2 μ => fun j : Fin d => inner ℂ (e j) u))
      rw [hP]
      exact (hwl i).1
    exact (integrable_map_measure (hmono_cont i).aestronglyMeasurable hcoordm).1 h1
  have hintg_i : ∀ i, ∫ u, mono i (coord u) ∂P =
      ∫ z, mono i z ∂(ν : Measure (Fin d → ℂ)) := fun i => by
    rw [← hP, integral_map hcoordm (hmono_cont i).aestronglyMeasurable]
  refine ⟨?_, ?_⟩
  · rw [hsymb]
    exact integrable_finsetSum _ fun i _ => (hint_i i).const_mul (c i)
  · rw [hsymb]
    have hsum : ∫ u, ∑ i, c i * mono i (coord u) ∂P = ∑ i, c i * ∫ z, mono i z ∂(ν : Measure (Fin d → ℂ)) := by
      rw [integral_finsetSum _ fun i _ => (hint_i i).const_mul (c i)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_const_mul, hintg_i]
    rw [hsum]
    have hq : ∀ l, fixedNSectorWickExpectation μ (ε (φ l)) A (N (φ l)) (ψ (φ l)) =
        ∑ i, c i * fixedNSectorWickExpectation μ (ε (φ l)) (K i) (N (φ l)) (ψ (φ l)) := fun l => by
      conv_lhs => rw [hc']
      exact fixedNSectorWickExpectation_sum μ _ _ _ _ _ _
    simp only [hq]
    exact tendsto_finsetSum _ fun i _ => (hwl i).2.const_mul (c i)

/-- **Mixed degrees.** For `p ≠ q` the classical test `∫ b_A dP` vanishes: the quantum expectation
is identically zero (orthogonal sectors), so the limit is zero. This is a consequence of
`llfpQ2016_generic`, not an extra hypothesis. -/
theorem llfpQ2016_classical_mixed_vanishes [MeasurableSpace (Lp ℂ 2 μ)] [BorelSpace (Lp ℂ 2 μ)]
    {d : ℕ} (hd : 1 ≤ d) (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (ν : ProbabilityMeasure (Fin d → ℂ))
    (hν : Tendsto (fun l => llfpQ2008HusimiProb μ e he (ε (φ l)) (hε (φ l)) (N (φ l))
      (ψ (φ l)) (hψ (φ l))) atTop (𝓝 ν))
    (P : Measure (Lp ℂ 2 μ))
    (hP : P.map (fun u : Lp ℂ 2 μ => fun j : Fin d => inner ℂ (e j) u) =
      (ν : Measure (Fin d → ℂ)))
    {p q : ℕ} (hpq : p ≠ q) (A : SymmetricSector μ p →L[ℂ] SymmetricSector μ q)
    (hA : FiniteModeSupported μ e A) :
    ∫ u, wickKernelPolynomial μ A u ∂P = 0 := by
  have h := (llfpQ2016_generic μ ε hε hε0 N M hM ψ hψ hd e he φ hφ ν hν P hP A hA).2
  have h0 : (fun l => fixedNSectorWickExpectation μ (ε (φ l)) A (N (φ l)) (ψ (φ l))) =
      fun _ => 0 := funext fun l => fixedNSectorWickExpectation_eq_zero_of_ne μ _ A _ _ hpq
  rw [h0] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

end Limit

end LLFPQ2016

end LiebLiniger.FixedPeriod.Quantum
end
