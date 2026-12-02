import LiebLiniger.FixedPeriod.Atomic.Q4.LLFP_Q4_007

/-! LLFP-Q4-007, physical carrier: the Wick expectation of `{τ_ζ,b}` converges to `∫ {τ_ζ,b} dν`
along the SAME Wigner subsequence `φ` and law `ν` as Q2-018.

Source: frozen TeX Proposition `fld:prop:stationarity` (equation `fld:eq:stationarity`), first paragraph
of the proof, lines 1130-1140, with Lemma `fld:lem:commutator` (the Poisson-bracket Wick series).

`llfpQ4007_physical` takes exactly the data of `LLFPQ2018.llfpQ2018_physical` (`ε_l > 0`, `ε_l → 0`,
`ε_l N_l → M`, unit `ψ_l ∈ Sym^{N_l} L²(AddCircle L)`).  It returns the subsequence `φ` and the law `ν`
obtained from Q2-018 (supported in `{‖u‖² ≤ M}`, equal to `physicalLaw L μ0`, with the Husimi weak
limits as `frameCoord` marginals, and with the compact-kernel Wick limit), and, for those very
`φ, ν`, the Q4-007 conclusion for every transfer parameter `ζ` (any complex number) and every
finite-mode polynomial `b` (any bidegree `(p, q)`, any orthonormal mode family `e`, any bounded
sector kernel `B0` compressed to those modes). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
namespace LiebLiniger.FixedPeriod.Quantum

namespace LLFPQ4007

variable (L : ℝ) [Fact (0 < L)]

/-- **LLFP-Q4-007 (assembled on the physical circle).** -/
theorem llfpQ4007_physical (ε : ℕ → ℝ) (hε : ∀ l, 0 < ε l) (hε0 : Tendsto ε atTop (𝓝 0))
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
        (∀ (p q : ℕ) (A : SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
            SymmetricSector (volume : Measure (AddCircle L)) q), IsCompactOperator A →
          Integrable (wickKernelPolynomial (volume : Measure (AddCircle L)) A)
              (ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))) ∧
            Tendsto (fun l => fixedNSectorWickExpectation (volume : Measure (AddCircle L))
                (ε (φ l)) A (N (φ l)) (ψ (φ l))) atTop
              (𝓝 (∫ u, wickKernelPolynomial (volume : Measure (AddCircle L)) A u
                ∂(ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle L))))))) ∧
        ∀ (ζ : ℂ) {d : ℕ} (e : Fin d → Lp ℂ 2 (volume : Measure (AddCircle L)))
          (he : Orthonormal ℂ e) (p q : ℕ)
          (B0 : SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
            SymmetricSector (volume : Measure (AddCircle L)) q),
          Integrable (fun u => q4001CanonicalRealPoisson (volume : Measure (AddCircle L))
              (transferSymbolSeries L ζ)
              (wickKernelPolynomial (volume : Measure (AddCircle L))
                (finiteModeKernel L e p q B0)) u)
            (ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))) ∧
          Tendsto (fun l => transferPoissonWickExpectation L (ε (φ l)) ζ
              (finiteModeKernel L e p q B0) (N (φ l)) (ψ (φ l))) atTop
            (𝓝 (∫ u, q4001CanonicalRealPoisson (volume : Measure (AddCircle L))
              (transferSymbolSeries L ζ)
              (wickKernelPolynomial (volume : Measure (AddCircle L))
                (finiteModeKernel L e p q B0)) u
              ∂(ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))))) := by
  obtain ⟨φ, hφ, ν, hsupp, hlaw, hmarg, hfin⟩ :=
    LLFPQ2018.llfpQ2018_physical L ε hε hε0 N M hM ψ hψ
  have hcompact : ∀ (p q : ℕ) (A : SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) q), IsCompactOperator A →
      Integrable (wickKernelPolynomial (volume : Measure (AddCircle L)) A)
          (ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))) ∧
        Tendsto (fun l => fixedNSectorWickExpectation (volume : Measure (AddCircle L))
            (ε (φ l)) A (N (φ l)) (ψ (φ l))) atTop
          (𝓝 (∫ u, wickKernelPolynomial (volume : Measure (AddCircle L)) A u
            ∂(ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))))) :=
    fun p q A hA => (hfin p q A hA).1
  exact ⟨φ, hφ, ν, hsupp, hlaw, hmarg, hcompact,
    fun ζ _ e he p q B0 =>
      llfpQ4007_of_wickLimit L ε hε hε0 N M hM ψ hψ φ hφ ν hsupp hcompact ζ e he p q B0⟩

end LLFPQ4007
end LiebLiniger.FixedPeriod.Quantum
end
