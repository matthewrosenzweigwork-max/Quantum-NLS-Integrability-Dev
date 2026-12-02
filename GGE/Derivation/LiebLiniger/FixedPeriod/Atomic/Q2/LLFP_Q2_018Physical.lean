import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_018
import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_018Support

/-! LLFP-Q2-018, physical carrier: the Wick expectation limit for every compact kernel.

Source: frozen TeX Lemma `fld:lem:Wigner`, equation `fld:eq:compactWick` (line 1023): "for every
compact kernel `A : ℋ^{⊗_s p} → ℋ^{⊗_s q}`", with the proof of lines 1023-1024 (compact `A`: the
kernels `P_d^{⊗q} A P_d^{⊗p}` converge to `A` in operator norm; the sector estimate `eq:Wicksector` is
uniform for bounded `ε_l N_l`; its classical counterpart on the mass ball is `|b_A(u)| ≤ ‖A‖ M^{(p+q)/2}`).

`llfpQ2018_physical` states the result for exactly the data of `LLFPQ2016.llfpQ2016_physical`
(`ε_l > 0`, `ε_l → 0`, `ε_l N_l → M`, unit `ψ_l ∈ Sym^{N_l} L²(AddCircle L)`): the subsequence `φ` and
the Borel probability `ν = physicalLaw L μ0` (supported in `{‖u‖² ≤ M}`, with `frameCoord` marginals the
Husimi weak limits) are those of Q2-016/Q2-013, and for every compact `A` (any `p, q`):

* `b_A` is `ν`-integrable and `⟨ψ_{φ(l)}, Wick_{ε_{φ(l)}}(A) ψ_{φ(l)}⟩ → ∫ b_A dν`;
* the Q2-017 compressions `A_D = P_D^{⊗q} A P_D^{⊗p}` are finite-mode supported (on the first `2D+1`
  nested modes), converge to `A` in operator norm, and satisfy the approximation bounds
  quantum: eventually in `l`, `‖⟨ψ,Wick(A)ψ⟩ - ⟨ψ,Wick(A_D)ψ⟩‖ ≤ (M+1+q)^{(p+q)/2} ‖A - A_D‖`
  (uniform in `l`; `M+1` is a common eventual bound of `ε_l N_l`), and classical:
  `|b_A(u) - b_{A_D}(u)| ≤ M^{(p+q)/2} ‖A - A_D‖` on the mass ball, hence for the `ν`-integrals.

Mixed degrees `p ≠ q` are not special-cased (the limit is then `0` since the quantum expectations
vanish identically). Not claimed here: the characteristic-function statement (Q2-020). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
namespace LiebLiniger.FixedPeriod.Quantum

namespace LLFPQ2018

variable (L : ℝ) [Fact (0 < L)]

/-- **LLFP-Q2-018 (assembled; the original claim on the physical circle).** -/
theorem llfpQ2018_physical (ε : ℕ → ℝ) (hε : ∀ l, 0 < ε l) (hε0 : Tendsto ε atTop (𝓝 0))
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
        ∀ (p q : ℕ) (A : SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
            SymmetricSector (volume : Measure (AddCircle L)) q),
          IsCompactOperator A →
          (Integrable (wickKernelPolynomial (volume : Measure (AddCircle L)) A)
              (ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))) ∧
            Tendsto (fun l => fixedNSectorWickExpectation (volume : Measure (AddCircle L))
                (ε (φ l)) A (N (φ l)) (ψ (φ l))) atTop
              (𝓝 (∫ u, wickKernelPolynomial (volume : Measure (AddCircle L)) A u
                ∂(ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle L))))))) ∧
          ∃ AD : ℕ → (SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
              SymmetricSector (volume : Measure (AddCircle L)) q),
            (∀ D : ℕ, LLFPQ2016.FiniteModeSupported (volume : Measure (AddCircle L))
              (q2003PhysicalFourierFrame L (2 * D + 1)) (AD D)) ∧
            Tendsto (fun D => ‖AD D - A‖) atTop (𝓝 0) ∧
            ∀ D : ℕ,
              (∀ᶠ l in atTop,
                ‖fixedNSectorWickExpectation (volume : Measure (AddCircle L)) (ε (φ l)) A
                    (N (φ l)) (ψ (φ l)) -
                  fixedNSectorWickExpectation (volume : Measure (AddCircle L)) (ε (φ l)) (AD D)
                    (N (φ l)) (ψ (φ l))‖ ≤
                  (M + 1 + (q : ℝ)) ^ (((p : ℝ) + (q : ℝ)) / 2) * ‖A - AD D‖) ∧
              (∀ u : Lp ℂ 2 (volume : Measure (AddCircle L)), ‖u‖ ^ 2 ≤ M →
                ‖wickKernelPolynomial (volume : Measure (AddCircle L)) A u -
                    wickKernelPolynomial (volume : Measure (AddCircle L)) (AD D) u‖ ≤
                  M ^ (((p : ℝ) + (q : ℝ)) / 2) * ‖A - AD D‖) ∧
              ‖(∫ u, wickKernelPolynomial (volume : Measure (AddCircle L)) A u
                    ∂(ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle L))))) -
                  ∫ u, wickKernelPolynomial (volume : Measure (AddCircle L)) (AD D) u
                    ∂(ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle L))))‖ ≤
                M ^ (((p : ℝ) + (q : ℝ)) / 2) * ‖A - AD D‖ := by
  obtain ⟨φ, hφ, ν, hsupp, hlaw, hmarg, hfin⟩ :=
    LLFPQ2016.llfpQ2016_physical L ε hε hε0 N M hM ψ hψ
  refine ⟨φ, hφ, ν, hsupp, hlaw, hmarg, fun p q A hA => ?_⟩
  -- the Q2-017 compressions
  let AD : ℕ → (SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) q) := fun D =>
    ((symmetricFourierProjection L D q).comp A).comp (symmetricFourierProjection L D p)
  have hsup : ∀ D : ℕ, LLFPQ2016.FiniteModeSupported (volume : Measure (AddCircle L))
      (q2003PhysicalFourierFrame L (2 * D + 1)) (AD D) := fun D =>
    compress_finiteModeSupported L D p q A
  have hAD : Tendsto (fun D => ‖AD D - A‖) atTop (𝓝 0) :=
    compactKernel_compress_norm_tendsto L p q A hA
  have hgood : ∀ D : ℕ, Integrable (wickKernelPolynomial (volume : Measure (AddCircle L)) (AD D))
        (ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))) ∧
      Tendsto (fun l => fixedNSectorWickExpectation (volume : Measure (AddCircle L))
          (ε (φ l)) (AD D) (N (φ l)) (ψ (φ l))) atTop
        (𝓝 (∫ u, wickKernelPolynomial (volume : Measure (AddCircle L)) (AD D) u
          ∂(ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))))) := fun D =>
    hfin (2 * D + 1) (by omega) p q (AD D) (hsup D)
  have hball := ae_sq_le_of_measure_eq_one (volume : Measure (AddCircle L))
    (ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))) M hsupp
  have hlim := compact_extension_generic (volume : Measure (AddCircle L))
    (fun l => ε (φ l)) (fun l => hε (φ l)) (hε0.comp hφ.tendsto_atTop) (fun l => N (φ l)) M
    (hM.comp hφ.tendsto_atTop) (fun l => ψ (φ l)) (fun l => hψ (φ l))
    (ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))) hball A AD hAD hgood
  refine ⟨hlim, AD, hsup, hAD, fun D => ⟨?_, ?_, ?_⟩⟩
  · have hq := quantum_error_bound_eventually (volume : Measure (AddCircle L))
      (fun l => ε (φ l)) (fun l => hε (φ l)) (hε0.comp hφ.tendsto_atTop) (fun l => N (φ l)) M
      (hM.comp hφ.tendsto_atTop) p q
    filter_upwards [hq] with l hl
    exact hl A (AD D) (ψ (φ l)) (hψ (φ l))
  · intro u hu
    exact wickKernelPolynomial_sub_norm_le_ball (volume : Measure (AddCircle L)) A (AD D) M u hu
  · exact integral_wickKernelPolynomial_sub_norm_le (volume : Measure (AddCircle L))
      (ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))) M hball A (AD D) hlim.1 (hgood D).1

end LLFPQ2018

end LiebLiniger.FixedPeriod.Quantum
end
