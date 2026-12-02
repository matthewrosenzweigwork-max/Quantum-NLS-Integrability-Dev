import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_020Main
import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_010Physical
import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_009
import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_013Unique

/-! # LLFP-Q2-020: subsequential Weyl characteristic convergence

Source: `fld:lem:Wigner`, equation `fld:eq:Wignerchar` and the last paragraph of its proof
(frozen manuscript lines 1002-1031).

**Claim.** Let `ε_ℓ ↓ 0` (`ε_ℓ > 0`, `ε_ℓ → 0`), `ψ_ℓ` a unit vector of the `N_ℓ`-particle
symmetric sector of the physical circle `AddCircle L`, and `ε_ℓ N_ℓ → M < ∞`. Then there are a
strictly increasing subsequence `φ` and a Borel probability `ν` on `H = L²(𝕋_L;ℂ)` carried by
`{‖u‖² ≤ M}`, whose Fourier-frame marginals are the weak limits of the `d`-mode Husimi laws, such
that for every `f ∈ H`

  `<ψ_{φ ℓ}, B_{ε_{φ ℓ}}(f) ψ_{φ ℓ}> → ∫ e^{2i Re<f,u>} ν(du)`.

For `g = P_d f` the quantum differences are bounded by `√(ε(2N+1))‖f-g‖ + ε|Im<g,f-g>|`
(`llfpQ2020_quantum_difference_bound`) and the classical differences by `2√M‖f-g‖`
(`llfpQ2020_classical_difference_bound`).

Assembly of the accepted nodes:
* LLFP-Q2-010 (with LLFP-Q2-008): one subsequence `φ` and consistent weak limits `ν_d`;
* LLFP-Q2-009: integrability and `∫ ‖z‖^{2r} dν_d ≤ M^r`;
* LLFP-Q2-013: a Borel probability `P` on `H` with `{‖u‖² ≤ M}`-support and marginals `ν_d`;
* LLFP-Q2-004 / Q2-019 / G-005 / Q0-005 (parts 1-3): the characteristic convergence for all `f`.

The phase invariance of `ν` (last sentence of the source lemma) is a separate statement and is
not part of this node. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace
namespace LiebLiniger.FixedPeriod.Quantum

open LLFPQ2013

/-- Two probability measures on a subsingleton space coincide. -/
theorem llfpQ2020_probabilityMeasure_subsingleton {Ω : Type*} [MeasurableSpace Ω] [Subsingleton Ω]
    (a b : ProbabilityMeasure Ω) : a = b := by
  refine Subtype.ext (Measure.ext fun s _ => ?_)
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  · have hs : s = Set.univ := Set.eq_univ_of_forall fun x => by
      obtain ⟨y, hy⟩ := hne
      rwa [Subsingleton.elim x y]
    subst hs
    change (a : Measure Ω) Set.univ = (b : Measure Ω) Set.univ
    rw [measure_univ, measure_univ]

variable (L : ℝ) [Fact (0 < L)]

/-- **LLFP-Q2-020 (original claim, physical circle).** -/
theorem llfpQ2020_physical_subsequential_weyl_characteristic (ε : ℕ → ℝ) (hε : ∀ l, 0 < ε l)
    (hε0 : Tendsto ε atTop (𝓝 0)) (N : ℕ → ℕ) (M : ℝ)
    (hM : Tendsto (fun l => ε l * (N l : ℝ)) atTop (𝓝 M))
    (ψ : ∀ l, SymmetricSector (volume : Measure (AddCircle L)) (N l)) (hψ : ∀ l, ‖ψ l‖ = 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ ν : ProbabilityMeasure (Lp ℂ 2 (volume : Measure (AddCircle L))),
        (ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))) {u | ‖u‖ ^ 2 ≤ M} = 1 ∧
        (∀ d : ℕ, 1 ≤ d → ∃ νd : ProbabilityMeasure (Fin d → ℂ),
          (ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))).map (frameCoord L d) =
            (νd : Measure (Fin d → ℂ)) ∧
          Tendsto (fun l => llfpQ2008HusimiProb (volume : Measure (AddCircle L))
            (q2003PhysicalFourierFrame L d) (q2003PhysicalFourierFrame_orthonormal L d)
            (ε (φ l)) (hε (φ l)) (N (φ l)) (ψ (φ l)) (hψ (φ l))) atTop (𝓝 νd)) ∧
        ∀ f : Lp ℂ 2 (volume : Measure (AddCircle L)),
          Tendsto (fun l => inner ℂ
              (lp.single (E := fun n : ℕ => SymmetricSector (volume : Measure (AddCircle L)) n) 2
                (N (φ l)) (ψ (φ l)))
              (exponentialWeyl (volume : Measure (AddCircle L)) (ε (φ l)) f
                (lp.single (E := fun n : ℕ => SymmetricSector (volume : Measure (AddCircle L)) n) 2
                  (N (φ l)) (ψ (φ l))))) atTop
            (𝓝 (∫ u, Complex.exp (2 * Complex.I * (((inner ℂ f u).re : ℝ) : ℂ))
              ∂(ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))))) := by
  -- Q2-010 (and Q2-008): the diagonal subsequence and its consistent weak limits
  obtain ⟨φ, hφ, νd, hlim, hcons⟩ :=
    llfpQ2010_physical_projective_limit L ε hε hε0 N M hM ψ hψ
  have hM0 : 0 ≤ M := ge_of_tendsto' hM fun l => mul_nonneg (hε l).le (Nat.cast_nonneg _)
  -- Q2-009: radial moments of the limit laws
  have hmom : ∀ (d : ℕ) (hd : 1 ≤ d) (r : ℕ),
      Integrable (fun z : Fin d → ℂ => (∑ j, ‖z j‖ ^ 2) ^ r) (νd d hd : Measure (Fin d → ℂ)) ∧
      ∫ z, (∑ j, ‖z j‖ ^ 2) ^ r ∂(νd d hd : Measure (Fin d → ℂ)) ≤ M ^ r := by
    intro d hd r
    exact (llfpQ2009_polynomial_husimi_limit (volume : Measure (AddCircle L)) hd ε hε hε0 N M hM
      ψ hψ (q2003PhysicalFourierFrame L d) (q2003PhysicalFourierFrame_orthonormal L d) φ hφ
      (fun l => llfpQ2008HusimiProb (volume : Measure (AddCircle L))
        (q2003PhysicalFourierFrame L d) (q2003PhysicalFourierFrame_orthonormal L d) (ε (φ l))
        (hε (φ l)) (N (φ l)) (ψ (φ l)) (hψ (φ l))) (fun l => rfl) (νd d hd) (hlim d hd) 0).2.2.2.2 r
  -- the family over all `d`, with a harmless choice at `d = 0`
  let ν' : (d : ℕ) → ProbabilityMeasure (Fin d → ℂ) := fun d =>
    if hd : 1 ≤ d then νd d hd else ⟨Measure.dirac (fun _ => 0), inferInstance⟩
  have hν'pos : ∀ (d : ℕ) (hd : 1 ≤ d), ν' d = νd d hd := fun d hd => by simp [ν', hd]
  have hν'cons : ∀ (d e : ℕ) (h : d ≤ e),
      ν' d = (ν' e).map (fun z : Fin e → ℂ => fun i : Fin d => z (Fin.castLE h i)) := by
    intro d e h
    by_cases hd : 1 ≤ d
    · have he : 1 ≤ e := hd.trans h
      rw [hν'pos d hd, hν'pos e he]
      exact hcons d e hd he h
    · have hd0 : d = 0 := by omega
      subst hd0
      exact llfpQ2020_probabilityMeasure_subsingleton _ _
  have hint : ∀ d : ℕ, 1 ≤ d → ∀ r : ℕ, 1 ≤ r →
      Integrable (fun z : Fin d → ℂ => (∑ j, ‖z j‖ ^ 2) ^ r) (ν' d : Measure (Fin d → ℂ)) := by
    intro d hd r _
    rw [hν'pos d hd]
    exact (hmom d hd r).1
  have hmom' : ∀ d : ℕ, 1 ≤ d → ∀ r : ℕ, 1 ≤ r →
      ∫ z, (∑ j, ‖z j‖ ^ 2) ^ r ∂(ν' d : Measure (Fin d → ℂ)) ≤ M ^ r := by
    intro d hd r _
    rw [hν'pos d hd]
    exact (hmom d hd r).2
  -- Q2-011/012/013: the Hilbert-space law
  obtain ⟨P, hPmarg, -⟩ := (llfpQ2013_consistent_physical_law L hM0 ν' hν'cons hint hmom').1
  have hsupp := (llfpQ2013_consistent_physical_law L hM0 ν' hν'cons hint hmom').2 P hPmarg
  have hmarg : ∀ (d : ℕ) (hd : 1 ≤ d),
      (P : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))).map (frameCoord L d) =
        (νd d hd : Measure (Fin d → ℂ)) := by
    intro d hd
    rw [hPmarg d, hν'pos d hd]
  refine ⟨φ, hφ, P, hsupp, fun d hd => ⟨νd d hd, hmarg d hd, hlim d hd⟩, fun f => ?_⟩
  exact llfpQ2020_characteristic_convergence_aux L ε hε hε0 N M hM ψ hψ φ hφ νd hlim P hsupp hmarg f

/-- **LLFP-Q2-020, difference bounds for `g = P_d f` (physical circle).** With `P_d` the
orthogonal projection onto the span of the first `d` physical Fourier modes:

* quantum, for every `N`, unit `ψ ∈ Sym^N`, `ε > 0`:
  `|<ψ,B_ε(f)ψ> - <ψ,B_ε(P_d f)ψ>| ≤ √(ε(2N+1))‖f-P_d f‖ + ε|Im<P_d f, f-P_d f>|`;
* classical, for every Borel probability `ν` carried by `{‖u‖² ≤ M}`:
  `|∫ e^{2i Re<f,u>}dν - ∫ e^{2i Re<P_d f,u>}dν| ≤ 2√M‖f-P_d f‖`. -/
theorem llfpQ2020_physical_projection_bounds (d : ℕ)
    (f : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    (∀ (N : ℕ) (ψ : SymmetricSector (volume : Measure (AddCircle L)) N), ‖ψ‖ = 1 →
      ∀ ε : ℝ, 0 < ε →
        ‖inner ℂ (lp.single (E := fun n : ℕ => SymmetricSector (volume : Measure (AddCircle L)) n) 2 N ψ)
            (exponentialWeyl (volume : Measure (AddCircle L)) ε f
              (lp.single (E := fun n : ℕ => SymmetricSector (volume : Measure (AddCircle L)) n) 2 N ψ)) -
          inner ℂ (lp.single (E := fun n : ℕ => SymmetricSector (volume : Measure (AddCircle L)) n) 2 N ψ)
            (exponentialWeyl (volume : Measure (AddCircle L)) ε
              (llfpQ2020Proj L d f : Lp ℂ 2 (volume : Measure (AddCircle L)))
              (lp.single (E := fun n : ℕ => SymmetricSector (volume : Measure (AddCircle L)) n) 2 N ψ))‖ ≤
          Real.sqrt (ε * (2 * (N : ℝ) + 1)) *
              ‖f - (llfpQ2020Proj L d f : Lp ℂ 2 (volume : Measure (AddCircle L)))‖ +
            ε * |(inner ℂ (llfpQ2020Proj L d f : Lp ℂ 2 (volume : Measure (AddCircle L)))
              (f - (llfpQ2020Proj L d f : Lp ℂ 2 (volume : Measure (AddCircle L))))).im|) ∧
    (∀ (M : ℝ) (ν : ProbabilityMeasure (Lp ℂ 2 (volume : Measure (AddCircle L)))),
      (ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))) {u | ‖u‖ ^ 2 ≤ M} = 1 →
        ‖∫ u, Complex.exp (2 * Complex.I * (((inner ℂ f u).re : ℝ) : ℂ))
              ∂(ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))) -
          ∫ u, Complex.exp (2 * Complex.I * (((inner ℂ
              (llfpQ2020Proj L d f : Lp ℂ 2 (volume : Measure (AddCircle L))) u).re : ℝ) : ℂ))
              ∂(ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle L))))‖ ≤
          2 * Real.sqrt M *
            ‖f - (llfpQ2020Proj L d f : Lp ℂ 2 (volume : Measure (AddCircle L)))‖) :=
  ⟨fun N ψ hψ ε hε => llfpQ2020_quantum_difference_bound (volume : Measure (AddCircle L)) N ψ hψ ε hε
      f _,
    fun M ν hν => llfpQ2020_classical_difference_bound (ν : Measure _) M hν f _⟩

end LiebLiniger.FixedPeriod.Quantum
end
