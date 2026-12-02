import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_016
import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_010Physical
import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_013Unique

/-! LLFP-Q2-016, physical carrier.

The physical one-particle space is `ℋ = L²(AddCircle L)` with Lebesgue measure; the d-mode frame is
the length-`d` prefix `q2003PhysicalFourierFrame L d` of the nested physical Fourier order, with
`frameCoord L d` the corresponding coordinate map `ℋ → ℂ^d`. The Hilbert-space law is the
`physicalLaw` of Q2-013, obtained from the weak limits of Q2-008/Q2-010.

* `llfpQ2016_physical_of_law`: the carrier theorem for given Q2-008/Q2-013 data (a strictly increasing
  `φ`, weak limits `ν_d`, a Borel probability `P` on `ℋ` with `frameCoord`-marginals `ν_d`).
* `llfpQ2016_physical`: the assembled statement. Starting only from `ε_l → 0`, `ε_l N_l → M` and unit
  `ψ_l ∈ Sym^{N_l}` it produces `φ` and the Hilbert-space probability `ν`, supported in
  `{‖u‖² ≤ M}`, whose `d`-coordinate marginals are the weak limits of the Husimi laws, and proves
  the Wick expectation convergence for every finite-mode kernel of every bidegree `(p, q)`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
namespace LiebLiniger.FixedPeriod.Quantum

namespace LLFPQ2016

variable (L : ℝ) [Fact (0 < L)]

/-- **LLFP-Q2-016, physical carrier, given the Q2-008/Q2-013 data.** -/
theorem llfpQ2016_physical_of_law (ε : ℕ → ℝ) (hε : ∀ l, 0 < ε l) (hε0 : Tendsto ε atTop (𝓝 0))
    (N : ℕ → ℕ) (M : ℝ) (hM : Tendsto (fun l => ε l * (N l : ℝ)) atTop (𝓝 M))
    (ψ : ∀ l, SymmetricSector (volume : Measure (AddCircle L)) (N l)) (hψ : ∀ l, ‖ψ l‖ = 1)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) {d : ℕ} (hd : 1 ≤ d) (ν : ProbabilityMeasure (Fin d → ℂ))
    (hν : Tendsto (fun l => llfpQ2008HusimiProb (volume : Measure (AddCircle L))
      (q2003PhysicalFourierFrame L d) (q2003PhysicalFourierFrame_orthonormal L d) (ε (φ l))
      (hε (φ l)) (N (φ l)) (ψ (φ l)) (hψ (φ l))) atTop (𝓝 ν))
    (P : ProbabilityMeasure (Lp ℂ 2 (volume : Measure (AddCircle L))))
    (hP : (P : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))).map (LLFPQ2013.frameCoord L d) =
      (ν : Measure (Fin d → ℂ)))
    {p q : ℕ} (A : SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) q)
    (hA : FiniteModeSupported (volume : Measure (AddCircle L)) (q2003PhysicalFourierFrame L d) A) :
    Integrable (wickKernelPolynomial (volume : Measure (AddCircle L)) A)
        (P : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))) ∧
      Tendsto (fun l => fixedNSectorWickExpectation (volume : Measure (AddCircle L)) (ε (φ l)) A
          (N (φ l)) (ψ (φ l))) atTop
        (𝓝 (∫ u, wickKernelPolynomial (volume : Measure (AddCircle L)) A u
          ∂(P : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))))) :=
  llfpQ2016_generic (volume : Measure (AddCircle L)) ε hε hε0 N M hM ψ hψ hd
    (q2003PhysicalFourierFrame L d) (q2003PhysicalFourierFrame_orthonormal L d) φ hφ ν hν
    (P : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))) hP A hA

/-- Consistency of a `1 ≤ d`-indexed family, extended by the Dirac law at `d = 0`. -/
theorem extendPos_consistent
    (ν : (d : ℕ) → 1 ≤ d → ProbabilityMeasure (Fin d → ℂ))
    (hν : ∀ (d e : ℕ) (hd : 1 ≤ d) (he : 1 ≤ e) (h : d ≤ e),
      ν d hd = (ν e he).map (fun z : Fin e → ℂ => fun i : Fin d => z (Fin.castLE h i)))
    (d e : ℕ) (h : d ≤ e) :
    LLFPQ2011.extendPos ν d = (LLFPQ2011.extendPos ν e).map
      (fun z : Fin e → ℂ => fun i : Fin d => z (Fin.castLE h i)) := by
  by_cases hd : 1 ≤ d
  · have he : 1 ≤ e := le_trans hd h
    rw [LLFPQ2011.extendPos_of_pos ν hd, LLFPQ2011.extendPos_of_pos ν he]
    exact hν d e hd he h
  · have hd0 : d = 0 := by omega
    subst hd0
    refine Subtype.ext ?_
    change (LLFPQ2011.extendPos ν 0 : Measure (Fin 0 → ℂ)) =
      (LLFPQ2011.extendPos ν e : Measure (Fin e → ℂ)).map
        (fun z : Fin e → ℂ => fun i : Fin 0 => z (Fin.castLE h i))
    rw [LLFPQ2011.extendPos_zero]
    exact (LLFPQ2011.map_to_fin_zero _ _).symm

/-- **LLFP-Q2-016 (assembled; the original claim on the physical circle).**
Let `ε_l > 0`, `ε_l → 0`, `ε_l N_l → M` and `ψ_l ∈ Sym^{N_l} L²(AddCircle L)` unit vectors. There
is a strictly increasing `φ` and a Borel probability `ν` on `ℋ = L²(AddCircle L)` such that

* `ν{‖u‖² ≤ M} = 1`;
* for every `d ≥ 1` the d-mode Husimi probabilities of `ψ_{φ(l)}` on the first `d` physical Fourier
  modes converge weakly to a probability `ν_d`, and `ν_d` is the `frameCoord`-marginal of `ν`;
* for every `d ≥ 1`, every `p, q` and every kernel `A : Sym^p →L Sym^q` supported on the first `d`
  physical Fourier modes (`A = P_d^{⊗q} A P_d^{⊗p}`), the classical symbol `b_A` is `ν`-integrable
  and `⟨ψ_{φ(l)}, Wick_{ε_{φ(l)}}(A) ψ_{φ(l)}⟩ → ∫ b_A dν`.

For `p ≠ q` the quantum expectation vanishes identically (orthogonal Fock sectors) and the
classical test is therefore `0` (`llfpQ2016_classical_mixed_vanishes`). -/
theorem llfpQ2016_physical (ε : ℕ → ℝ) (hε : ∀ l, 0 < ε l) (hε0 : Tendsto ε atTop (𝓝 0))
    (N : ℕ → ℕ) (M : ℝ) (hM : Tendsto (fun l => ε l * (N l : ℝ)) atTop (𝓝 M))
    (ψ : ∀ l, SymmetricSector (volume : Measure (AddCircle L)) (N l)) (hψ : ∀ l, ‖ψ l‖ = 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ ν : ProbabilityMeasure (Lp ℂ 2 (volume : Measure (AddCircle L))),
        (ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))) {u | ‖u‖ ^ 2 ≤ M} = 1 ∧
        (∃ μ0 : ProbabilityMeasure (ℕ → ℂ), ν = LLFPQ2013.physicalLaw L μ0) ∧
        (∀ d : ℕ, 1 ≤ d → ∃ νd : ProbabilityMeasure (Fin d → ℂ),
          Tendsto (fun l => llfpQ2008HusimiProb (volume : Measure (AddCircle L))
            (q2003PhysicalFourierFrame L d) (q2003PhysicalFourierFrame_orthonormal L d) (ε (φ l))
            (hε (φ l)) (N (φ l)) (ψ (φ l)) (hψ (φ l))) atTop (𝓝 νd) ∧
          (ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))).map (LLFPQ2013.frameCoord L d) =
            (νd : Measure (Fin d → ℂ))) ∧
        ∀ (d : ℕ), 1 ≤ d → ∀ (p q : ℕ)
          (A : SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
            SymmetricSector (volume : Measure (AddCircle L)) q),
          FiniteModeSupported (volume : Measure (AddCircle L)) (q2003PhysicalFourierFrame L d) A →
          Integrable (wickKernelPolynomial (volume : Measure (AddCircle L)) A)
              (ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))) ∧
            Tendsto (fun l => fixedNSectorWickExpectation (volume : Measure (AddCircle L))
                (ε (φ l)) A (N (φ l)) (ψ (φ l))) atTop
              (𝓝 (∫ u, wickKernelPolynomial (volume : Measure (AddCircle L)) A u
                ∂(ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))))) := by
  have hM0 : 0 ≤ M :=
    ge_of_tendsto hM (Eventually.of_forall fun l => mul_nonneg (hε l).le (Nat.cast_nonneg _))
  obtain ⟨φ, hφ, ν, hlim, hcons⟩ :=
    llfpQ2010_physical_projective_limit L ε hε hε0 N M hM ψ hψ
  -- radial moment bounds of the limits (Q2-009)
  have hrad : ∀ (d : ℕ) (hd : 1 ≤ d) (r : ℕ),
      Integrable (fun z : Fin d → ℂ => (∑ j, ‖z j‖ ^ 2) ^ r) (ν d hd : Measure (Fin d → ℂ)) ∧
        ∫ z, (∑ j, ‖z j‖ ^ 2) ^ r ∂(ν d hd : Measure (Fin d → ℂ)) ≤ M ^ r := fun d hd r =>
    (llfpQ2009_polynomial_husimi_limit (volume : Measure (AddCircle L)) hd ε hε hε0 N M hM ψ hψ
      (q2003PhysicalFourierFrame L d) (q2003PhysicalFourierFrame_orthonormal L d) φ hφ
      (fun l => llfpQ2008HusimiProb (volume : Measure (AddCircle L))
        (q2003PhysicalFourierFrame L d) (q2003PhysicalFourierFrame_orthonormal L d) (ε (φ l))
        (hε (φ l)) (N (φ l)) (ψ (φ l)) (hψ (φ l))) (fun l => rfl) (ν d hd) (hlim d hd) 0).2.2.2.2 r
  have hext := extendPos_consistent ν hcons
  have hint : ∀ d : ℕ, 1 ≤ d → ∀ r : ℕ, 1 ≤ r →
      Integrable (fun z : Fin d → ℂ => (∑ j, ‖z j‖ ^ 2) ^ r)
        (LLFPQ2011.extendPos ν d : Measure (Fin d → ℂ)) := fun d hd r _ => by
    rw [LLFPQ2011.extendPos_of_pos ν hd]
    exact (hrad d hd r).1
  have hmom : ∀ d : ℕ, 1 ≤ d → ∀ r : ℕ, 1 ≤ r →
      ∫ z, (∑ j, ‖z j‖ ^ 2) ^ r ∂(LLFPQ2011.extendPos ν d : Measure (Fin d → ℂ)) ≤ M ^ r :=
    fun d hd r _ => by
      rw [LLFPQ2011.extendPos_of_pos ν hd]
      exact (hrad d hd r).2
  -- the Kolmogorov extension of Q2-011 and its Hilbert-space law `physicalLaw` of Q2-013
  obtain ⟨μ0, hμ0, -⟩ := LLFPQ2011.llfpQ2011_projective_extension (LLFPQ2011.extendPos ν) hext
  have hM' := LLFPQ2012.llfpQ2012_countable_radial_bound hM0 (LLFPQ2011.extendPos ν) μ0 hμ0
    hint hmom
  have hS := LLFPQ2013.ae_mem_sqSummableSet hM'
  have hPd : ∀ (d : ℕ) (hd : 1 ≤ d),
      (LLFPQ2013.physicalLaw L μ0 : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))).map
        (LLFPQ2013.frameCoord L d) = (ν d hd : Measure (Fin d → ℂ)) := fun d hd => by
    have h2 := congrArg (fun m : ProbabilityMeasure (Fin d → ℂ) => (m : Measure (Fin d → ℂ)))
      (hμ0 d)
    simp only [ProbabilityMeasure.toMeasure_map] at h2
    rw [LLFPQ2013.map_frameCoord_physicalLaw L hS d, h2, LLFPQ2011.extendPos_of_pos ν hd]
  refine ⟨φ, hφ, LLFPQ2013.physicalLaw L μ0, LLFPQ2013.physicalLaw_support L hM',
    ⟨μ0, rfl⟩, fun d hd => ⟨ν d hd, hlim d hd, hPd d hd⟩, ?_⟩
  intro d hd p q A hA
  exact llfpQ2016_physical_of_law L ε hε hε0 N M hM ψ hψ φ hφ hd (ν d hd) (hlim d hd)
    (LLFPQ2013.physicalLaw L μ0) (hPd d hd) A hA

end LLFPQ2016

end LiebLiniger.FixedPeriod.Quantum
end
