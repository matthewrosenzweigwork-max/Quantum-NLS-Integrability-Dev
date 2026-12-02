import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_016Physical

/-! LLFP-Q2-016: arbitrary finite sets of Fourier modes.

"A kernel supported on fixed finitely many Fourier modes": the set `{m_1, …, m_k} ⊂ ℤ` of modes
need not be an initial segment of the nested order `q2003PhysicalModeIndex`. Support on the modes
`e = (physicalFourierMode L m_j)_j` is `FiniteModeSupported`, and it is monotone in the
one-particle mode space, so it implies support on the first `d` nested physical modes for `d`
large; the prefix theorem `llfpQ2016_physical` then applies. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory Filter Topology
namespace LiebLiniger.FixedPeriod.Quantum

namespace LLFPQ2016

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] [IsFiniteMeasure μ]

/-- Enlarging the one-particle mode space enlarges the symmetric mode sectors. -/
theorem finiteModeSymmetricSpace_mono {d d' : ℕ} (e : Fin d → Lp ℂ 2 μ) (e' : Fin d' → Lp ℂ 2 μ)
    (h : oneParticleModeSpace μ e ≤ oneParticleModeSpace μ e') (n : ℕ) :
    finiteModeSymmetricSpace μ e n ≤ finiteModeSymmetricSpace μ e' n := by
  unfold finiteModeSymmetricSpace
  refine Submodule.topologicalClosure_mono (Submodule.span_mono ?_)
  rintro _ ⟨u, rfl⟩
  exact ⟨fun i => ⟨(u i : Lp ℂ 2 μ), h (u i).2⟩, rfl⟩

/-- Support on fewer modes implies support on more modes. -/
theorem FiniteModeSupported.mono {d d' : ℕ} {e : Fin d → Lp ℂ 2 μ} {e' : Fin d' → Lp ℂ 2 μ}
    (h : oneParticleModeSpace μ e ≤ oneParticleModeSpace μ e') {p q : ℕ}
    {A : SymmetricSector μ p →L[ℂ] SymmetricSector μ q} (hA : FiniteModeSupported μ e A) :
    FiniteModeSupported μ e' A := by
  have hp := finiteModeSymmetricSpace_mono μ e e' h p
  have hq := finiteModeSymmetricSpace_mono μ e e' h q
  unfold FiniteModeSupported at hA ⊢
  refine ContinuousLinearMap.ext fun x => ?_
  have h1 : ∀ y, (finiteModeSymmetricSpace μ e' q).starProjection
      ((finiteModeSymmetricSpace μ e q).starProjection y) =
      (finiteModeSymmetricSpace μ e q).starProjection y := fun y =>
    Submodule.starProjection_eq_self_iff.2 (hq (Submodule.starProjection_apply_mem _ y))
  have h2 := DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le hp) x
  have hAx := DFunLike.congr_fun hA x
  have hAy := DFunLike.congr_fun hA ((finiteModeSymmetricSpace μ e' p).starProjection x)
  simp only [ContinuousLinearMap.comp_apply] at hAx hAy h2 ⊢
  rw [h2, hAx] at hAy
  rw [← hAy, ← hAx, h1]

variable (L : ℝ) [Fact (0 < L)]

/-- Any finite family of integer Fourier modes lies in the span of the first `d ≥ 1` nested physical
modes, for `d` large. -/
theorem exists_prefix_containing {k : ℕ} (m : Fin k → ℤ) :
    ∃ d : ℕ, 1 ≤ d ∧
      oneParticleModeSpace (volume : Measure (AddCircle L))
          (fun j : Fin k => physicalFourierMode L (m j)) ≤
        oneParticleModeSpace (volume : Measure (AddCircle L)) (q2003PhysicalFourierFrame L d) := by
  refine ⟨1 + Finset.univ.sup (fun j : Fin k => Equiv.intEquivNat (m j)), by omega, ?_⟩
  unfold oneParticleModeSpace
  refine Submodule.span_le.2 ?_
  rintro _ ⟨j, rfl⟩
  have hlt : Equiv.intEquivNat (m j) <
      1 + Finset.univ.sup (fun j : Fin k => Equiv.intEquivNat (m j)) := by
    have := Finset.le_sup (f := fun j : Fin k => Equiv.intEquivNat (m j)) (Finset.mem_univ j)
    omega
  refine Submodule.subset_span ⟨⟨Equiv.intEquivNat (m j), hlt⟩, ?_⟩
  simp [q2003PhysicalFourierFrame, q2003PhysicalModeIndex]

/-- **LLFP-Q2-016 (assembled; arbitrary finite sets of Fourier modes).** The statement of
`llfpQ2016_physical`, with the finite-mode kernels `A` supported on an arbitrary finite family of
integer Fourier modes `(m_j)_{j < k}` (`A = P^{⊗q} A P^{⊗p}` for the projection `P` onto their span). -/
theorem llfpQ2016_physical_modes (ε : ℕ → ℝ) (hε : ∀ l, 0 < ε l) (hε0 : Tendsto ε atTop (𝓝 0))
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
        ∀ (k : ℕ) (m : Fin k → ℤ) (p q : ℕ)
          (A : SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
            SymmetricSector (volume : Measure (AddCircle L)) q),
          FiniteModeSupported (volume : Measure (AddCircle L))
            (fun j : Fin k => physicalFourierMode L (m j)) A →
          Integrable (wickKernelPolynomial (volume : Measure (AddCircle L)) A)
              (ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))) ∧
            Tendsto (fun l => fixedNSectorWickExpectation (volume : Measure (AddCircle L))
                (ε (φ l)) A (N (φ l)) (ψ (φ l))) atTop
              (𝓝 (∫ u, wickKernelPolynomial (volume : Measure (AddCircle L)) A u
                ∂(ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))))) := by
  obtain ⟨φ, hφ, ν, hsupp, hlaw, hmarg, hfin⟩ := llfpQ2016_physical L ε hε hε0 N M hM ψ hψ
  refine ⟨φ, hφ, ν, hsupp, hlaw, hmarg, fun k m p q A hA => ?_⟩
  obtain ⟨d, hd, hle⟩ := exists_prefix_containing L m
  exact hfin d hd p q A (FiniteModeSupported.mono _ hle hA)

end LLFPQ2016

end LiebLiniger.FixedPeriod.Quantum
end
