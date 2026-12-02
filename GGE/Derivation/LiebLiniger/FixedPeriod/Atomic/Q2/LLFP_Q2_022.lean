import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_018Physical
import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_020
import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_021

/-! # LLFP-Q2-022: Wigner-measure assembly (fixed scaled number)

Source: frozen TeX Lemma `fld:lem:Wigner` (lines 989-1032): equations `fld:eq:Wignerchar` (all-test
Weyl characteristic convergence), `fld:eq:compactWick` (compact-kernel Wick convergence) and the
final sentence (phase invariance of `ν`), with support in the BALL `{‖u‖² ≤ M}` (no claim that
`‖u‖² = M`).

The three accepted providers (Q2-018, Q2-020, Q2-021) each state their own existential
`∃ φ ν, ...`.  They are made to share ONE subsequence `φ` and ONE law `ν` by a direct argument that
needs no re-extraction and no uniqueness-of-limit step:

* Q2-018 (`llfpQ2018_physical`) supplies `φ`, `ν`, the ball support, and for every `d ≥ 1` a weak
  limit `νd` of the `d`-mode Husimi laws along `φ` with `ν.map frameCoord_d = νd`, together with the
  compact-kernel Wick convergence along that very `φ`;
* Q2-020's all-`f` convergence lemma `llfpQ2020_characteristic_convergence_aux` is stated for an
  ARBITRARY strictly monotone `φ`, arbitrary `νd` with `hlim` (Husimi limits along `φ`) and an
  arbitrary Borel probability `P` with ball support and marginals `νd` — exactly the data supplied
  by Q2-018 — so it applies verbatim to Q2-018's `(φ, ν)`;
* Q2-021's `llfpQ2021_gauge_invariance_of_characteristic` is stated for ARBITRARY sequences
  `(ε, N, ψ)` and a finite measure with the all-`f` Weyl limit, so it applies to the sequence
  `(ε∘φ, N∘φ, ψ∘φ)` and `ν`.

Nothing is assumed beyond the source hypotheses. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace
namespace LiebLiniger.FixedPeriod.Quantum

open LLFPQ2013 LLFPQ2021

variable (L : ℝ) [Fact (0 < L)]

/-- **LLFP-Q2-022 (original claim, physical circle).** For `ε_l > 0`, `ε_l → 0`, `ε_l N_l → M` and
unit `ψ_l ∈ Sym^{N_l} L²(𝕋_L)` there are ONE strictly increasing `φ` and ONE Borel probability `ν`
on `ℋ = L²(𝕋_L;ℂ)`, carried by the ball `{‖u‖² ≤ M}`, such that (i) every Weyl characteristic
converges along `φ` to `∫ e^{2i Re⟨f,u⟩} dν`, (ii) every compact-kernel Wick expectation converges
along `φ` to `∫ b_A dν` (with `b_A` `ν`-integrable), and (iii) `ν` is invariant under every phase
rotation `u ↦ e^{iθ}u`. -/
theorem llfpQ2022_physical_wigner_measure (ε : ℕ → ℝ) (hε : ∀ l, 0 < ε l)
    (hε0 : Tendsto ε atTop (𝓝 0)) (N : ℕ → ℕ) (M : ℝ)
    (hM : Tendsto (fun l => ε l * (N l : ℝ)) atTop (𝓝 M))
    (ψ : ∀ l, SymmetricSector (volume : Measure (AddCircle L)) (N l)) (hψ : ∀ l, ‖ψ l‖ = 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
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
        (∀ (p q : ℕ) (A : SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
            SymmetricSector (volume : Measure (AddCircle L)) q),
          IsCompactOperator A →
          Integrable (wickKernelPolynomial (volume : Measure (AddCircle L)) A)
              (ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))) ∧
            Tendsto (fun l => fixedNSectorWickExpectation (volume : Measure (AddCircle L))
                (ε (φ l)) A (N (φ l)) (ψ (φ l))) atTop
              (𝓝 (∫ u, wickKernelPolynomial (volume : Measure (AddCircle L)) A u
                ∂(ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle L))))))) ∧
        ∀ θ : ℝ, (ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))).map
            (fun u : Lp ℂ 2 (volume : Measure (AddCircle L)) =>
              Complex.exp ((θ : ℂ) * Complex.I) • u) =
          (ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))) := by
  -- Q2-018 (through Q2-016/Q2-013/Q2-010): one `φ`, one `ν`, Husimi marginals, Wick convergence
  obtain ⟨φ, hφ, ν, hsupp, -, hmargEx, hwick⟩ :=
    LLFPQ2018.llfpQ2018_physical L ε hε hε0 N M hM ψ hψ
  choose νd hlim hmarg using hmargEx
  -- Q2-020, applied to the SAME `(φ, ν)`: all-`f` Weyl convergence
  have hconv : ∀ f : Lp ℂ 2 (volume : Measure (AddCircle L)),
      Tendsto (fun l => inner ℂ
          (lp.single (E := fun n : ℕ => SymmetricSector (volume : Measure (AddCircle L)) n) 2
            (N (φ l)) (ψ (φ l)))
          (exponentialWeyl (volume : Measure (AddCircle L)) (ε (φ l)) f
            (lp.single (E := fun n : ℕ => SymmetricSector (volume : Measure (AddCircle L)) n) 2
              (N (φ l)) (ψ (φ l))))) atTop
        (𝓝 (∫ u, Complex.exp (2 * Complex.I * (((inner ℂ f u).re : ℝ) : ℂ))
          ∂(ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))))) := fun f =>
    llfpQ2020_characteristic_convergence_aux L ε hε hε0 N M hM ψ hψ φ hφ νd hlim ν hsupp hmarg f
  refine ⟨φ, hφ, ν, hsupp, hconv, fun p q A hA => (hwick p q A hA).1, fun θ => ?_⟩
  -- Q2-021, applied to the SAME `(φ, ν)`: gauge invariance
  exact llfpQ2021_gauge_invariance_of_characteristic L (fun l => ε (φ l)) (fun l => N (φ l))
    (fun l => ψ (φ l)) (ν : Measure _) hconv θ

end LiebLiniger.FixedPeriod.Quantum
end
