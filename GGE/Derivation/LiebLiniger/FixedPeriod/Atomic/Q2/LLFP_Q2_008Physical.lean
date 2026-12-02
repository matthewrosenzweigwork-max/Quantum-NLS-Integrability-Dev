import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_008
import LiebLiniger.FixedPeriod.Quantum.Q2003PhysicalNestedFourier

/-! LLFP-Q2-008, physical carrier. The modes are the physical Fourier frame of the circle
`AddCircle L` with Lebesgue measure `volume`: the d-mode frame is `q2003PhysicalFourierFrame L d`,
the first `d` modes in the repo's nested ordering. This frame is orthonormal
(`q2003PhysicalFourierFrame_orthonormal`), so the general theorem applies. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
namespace LiebLiniger.FixedPeriod.Quantum

variable (L : ℝ) [Fact (0 < L)]

/-- **LLFP-Q2-008, physical circle.** For `ε_l > 0`, `ε_l → 0`, `ε_l N_l → M` and unit vectors
`ψ_l ∈ Sym^{N_l}` on the physical circle, there is one strictly increasing `φ` such that for every
`d ≥ 1` the d-mode Husimi probabilities of `ψ_{φ(l)}` on the first `d` physical Fourier modes
converge weakly on `ℂ^d`. -/
theorem llfpQ2008_physical_diagonal_weak_limit (ε : ℕ → ℝ) (hε : ∀ l, 0 < ε l)
    (hε0 : Tendsto ε atTop (𝓝 0)) (N : ℕ → ℕ) (M : ℝ)
    (hM : Tendsto (fun l => ε l * (N l : ℝ)) atTop (𝓝 M))
    (ψ : ∀ l, SymmetricSector (volume : Measure (AddCircle L)) (N l)) (hψ : ∀ l, ‖ψ l‖ = 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ d : ℕ, 1 ≤ d → ∃ ν : ProbabilityMeasure (Fin d → ℂ),
      Tendsto (fun l => llfpQ2008HusimiProb (volume : Measure (AddCircle L))
        (q2003PhysicalFourierFrame L d) (q2003PhysicalFourierFrame_orthonormal L d) (ε (φ l))
        (hε (φ l)) (N (φ l)) (ψ (φ l)) (hψ (φ l))) atTop (𝓝 ν) :=
  llfpQ2008_diagonal_weak_limit (volume : Measure (AddCircle L)) ε hε hε0 N M hM ψ hψ
    (fun d => q2003PhysicalFourierFrame L d) (fun d => q2003PhysicalFourierFrame_orthonormal L d)

end LiebLiniger.FixedPeriod.Quantum
end
