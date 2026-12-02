import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_010

/-! LLFP-Q2-010, projective consistency of the diagonal weak limits: general nested frames and the
physical Fourier frame of the circle `AddCircle L` (prefixes of `q2003PhysicalFourierFrame`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
namespace LiebLiniger.FixedPeriod.Quantum

/-- **LLFP-Q2-010 (diagonal limit, general nested frames).** With `ε_l → 0`, `ε_l N_l → M`, unit
vectors `ψ_l ∈ Sym^{N_l}` and orthonormal frames `e d` such that `e d` is the length-`d` prefix of
`e e'` for `d ≤ e'`, there is one strictly increasing `φ` and probabilities `ν_d` on `ℂ^d`
(`d ≥ 1`) such that the d-mode Husimi probabilities of `ψ_{φ(l)}` converge weakly to `ν_d`, and
`ν_d` is the coordinate projection of `ν_{e'}` whenever `d ≤ e'`. -/
theorem llfpQ2010_projective_limit {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    [IsFiniteMeasure μ] (ε : ℕ → ℝ) (hε : ∀ l, 0 < ε l) (hε0 : Tendsto ε atTop (𝓝 0))
    (N : ℕ → ℕ) (M : ℝ) (hM : Tendsto (fun l => ε l * (N l : ℝ)) atTop (𝓝 M))
    (ψ : ∀ l, SymmetricSector μ (N l)) (hψ : ∀ l, ‖ψ l‖ = 1)
    (e : ∀ d : ℕ, Fin d → Lp ℂ 2 μ) (he : ∀ d, Orthonormal ℂ (e d))
    (hnest : ∀ (d e' : ℕ) (h : d ≤ e') (i : Fin d), e d i = e e' (Fin.castLE h i)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ν : ∀ d : ℕ, 1 ≤ d → ProbabilityMeasure (Fin d → ℂ),
      (∀ (d : ℕ) (hd : 1 ≤ d), Tendsto (fun l => llfpQ2008HusimiProb μ (e d) (he d) (ε (φ l))
        (hε (φ l)) (N (φ l)) (ψ (φ l)) (hψ (φ l))) atTop (𝓝 (ν d hd))) ∧
      ∀ (d e' : ℕ) (hd : 1 ≤ d) (he' : 1 ≤ e') (hde : d ≤ e'),
        ν d hd = (ν e' he').map (fun z : Fin e' → ℂ => fun i : Fin d => z (Fin.castLE hde i)) := by
  obtain ⟨φ, hφ, hlim⟩ := llfpQ2008_diagonal_weak_limit μ ε hε hε0 N M hM ψ hψ e he
  choose ν hν using hlim
  exact ⟨φ, hφ, ν, hν, fun d e' hd he' hde =>
    llfpQ2010_limit_consistency μ ε hε N ψ hψ e he hnest φ hde (ν d hd) (ν e' he')
      (hν d hd) (hν e' he')⟩

variable (L : ℝ) [Fact (0 < L)]

/-- **LLFP-Q2-010, physical circle.** For `ε_l > 0`, `ε_l → 0`, `ε_l N_l → M` and unit vectors
`ψ_l ∈ Sym^{N_l}` on the physical circle `AddCircle L` with Lebesgue measure, there is one strictly
increasing `φ` and probabilities `ν_d` on `ℂ^d` (`d ≥ 1`) such that the d-mode Husimi probabilities
of `ψ_{φ(l)}` on the first `d` physical Fourier modes converge weakly to `ν_d` and `ν_d` is the
coordinate projection of `ν_{e'}` onto the first `d` coordinates whenever `d ≤ e'`. -/
theorem llfpQ2010_physical_projective_limit (ε : ℕ → ℝ) (hε : ∀ l, 0 < ε l)
    (hε0 : Tendsto ε atTop (𝓝 0)) (N : ℕ → ℕ) (M : ℝ)
    (hM : Tendsto (fun l => ε l * (N l : ℝ)) atTop (𝓝 M))
    (ψ : ∀ l, SymmetricSector (volume : Measure (AddCircle L)) (N l)) (hψ : ∀ l, ‖ψ l‖ = 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ν : ∀ d : ℕ, 1 ≤ d → ProbabilityMeasure (Fin d → ℂ),
      (∀ (d : ℕ) (hd : 1 ≤ d), Tendsto (fun l => llfpQ2008HusimiProb
        (volume : Measure (AddCircle L)) (q2003PhysicalFourierFrame L d)
        (q2003PhysicalFourierFrame_orthonormal L d) (ε (φ l)) (hε (φ l)) (N (φ l))
        (ψ (φ l)) (hψ (φ l))) atTop (𝓝 (ν d hd))) ∧
      ∀ (d e' : ℕ) (hd : 1 ≤ d) (he' : 1 ≤ e') (hde : d ≤ e'),
        ν d hd = (ν e' he').map (fun z : Fin e' → ℂ => fun i : Fin d => z (Fin.castLE hde i)) :=
  llfpQ2010_projective_limit (volume : Measure (AddCircle L)) ε hε hε0 N M hM ψ hψ
    (fun d => q2003PhysicalFourierFrame L d)
    (fun d => q2003PhysicalFourierFrame_orthonormal L d)
    (fun _ _ _ _ => rfl)

end LiebLiniger.FixedPeriod.Quantum
end
