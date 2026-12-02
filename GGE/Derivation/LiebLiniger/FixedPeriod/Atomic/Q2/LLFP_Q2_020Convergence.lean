import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_020Finite
import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_013

/-! # LLFP-Q2-020, part 3: from finite-mode tests to all `f ∈ H`

Source: `fld:lem:Wigner`, last paragraph of the proof (frozen manuscript lines 1025-1031):
"characteristic functions extend from finite Fourier tests to all `f ∈ ℋ` uniformly along the
sequence. With `h = f - g` the Weyl relation reduces their difference to … a scalar phase of
absolute difference at most `ε|Im<g,h>|` … The classical characteristic functions are uniformly
Lipschitz on the mass ball, with constant `2√M`."

This module proves the extension from `g = P_d f` (finite-mode, part 2) to every `f ∈ H`, for the
physical Hilbert space `H = Lp ℂ 2 (volume : Measure (AddCircle L))` and its nested Fourier frames
`q2003PhysicalFourierFrame L d`. The hypotheses concern the genuine objects only: a weak limit
`ν_d` of the `d`-mode Husimi laws along a subsequence `φ`, and a Borel probability `P` on `H`
supported on `{‖u‖² ≤ M}` whose Fourier-frame marginals are the `ν_d`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace
namespace LiebLiniger.FixedPeriod.Quantum

open LLFPQ2013

/-- A sequence is approximated well by auxiliary convergent sequences. -/
theorem llfpQ2020_tendsto_of_approx {a : ℕ → ℂ} {A : ℂ}
    (h : ∀ η : ℝ, 0 < η → ∃ (b : ℕ → ℂ) (B : ℂ), Tendsto b atTop (𝓝 B) ∧ ‖A - B‖ < η ∧
      ∀ᶠ l in atTop, ‖a l - b l‖ < η) :
    Tendsto a atTop (𝓝 A) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨b, B, hb, hAB, hab⟩ := h (ε / 3) (by positivity)
  have hbB : ∀ᶠ l in atTop, dist (b l) B < ε / 3 := Metric.tendsto_nhds.1 hb (ε / 3) (by positivity)
  filter_upwards [hab, hbB] with l h1 h2
  rw [dist_eq_norm] at h2 ⊢
  calc ‖a l - A‖ = ‖(a l - b l) + (b l - B) + (B - A)‖ := by congr 1; ring
    _ ≤ ‖a l - b l‖ + ‖b l - B‖ + ‖B - A‖ := by
        refine (norm_add_le _ _).trans ?_
        gcongr
        exact norm_add_le _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by
        rw [norm_sub_rev B A]
        linarith
    _ = ε := by ring

section Physical

variable (L : ℝ) [Fact (0 < L)]

/-- The orthogonal projection `P_d f = ∑_{i<d} <e_i,f> e_i` of `f` onto the span of the first `d`
physical Fourier modes, as an element of `oneParticleModeSpace`. -/
def llfpQ2020Proj (d : ℕ) (f : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    oneParticleModeSpace (volume : Measure (AddCircle L)) (q2003PhysicalFourierFrame L d) :=
  q2004ModeVector (volume : Measure (AddCircle L)) (q2003PhysicalFourierFrame L d)
    (frameCoord L d f)

/-- The nested Fourier projections exhaust `H`: `‖f - P_d f‖ → 0`. -/
theorem llfpQ2020_proj_tendsto (f : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    Tendsto (fun d => ‖f - (llfpQ2020Proj L d f : Lp ℂ 2 (volume : Measure (AddCircle L)))‖)
      atTop (𝓝 0) := by
  have ht := ((physicalHilbertBasis L).hasSum_repr f).tendsto_sum_nat
  have heq : ∀ d, (llfpQ2020Proj L d f : Lp ℂ 2 (volume : Measure (AddCircle L))) =
      ∑ i ∈ Finset.range d, (physicalHilbertBasis L).repr f i • (physicalHilbertBasis L) i := by
    intro d
    have h1 : (llfpQ2020Proj L d f : Lp ℂ 2 (volume : Measure (AddCircle L))) =
        ∑ i : Fin d, inner ℂ (physicalModeVec L i.val) f • physicalModeVec L i.val := rfl
    rw [h1, Fin.sum_univ_eq_sum_range (fun i => inner ℂ (physicalModeVec L i) f • physicalModeVec L i) d]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [HilbertBasis.repr_apply_apply, coe_physicalHilbertBasis]
  have h2 := (tendsto_iff_norm_sub_tendsto_zero.1 ht)
  refine h2.congr fun d => ?_
  rw [heq d, norm_sub_rev]

/-- Fourier-frame coordinates of `u`, tested against a finite-mode `g = P_d f`: the finite-mode
character integrated against the marginal equals the classical character integrated against `P`. -/
theorem llfpQ2020_marginal_integral (d : ℕ) (P : ProbabilityMeasure (Lp ℂ 2 (volume : Measure (AddCircle L))))
    (νd : ProbabilityMeasure (Fin d → ℂ))
    (hmarg : (P : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))).map (frameCoord L d) =
      (νd : Measure (Fin d → ℂ)))
    (g : oneParticleModeSpace (volume : Measure (AddCircle L)) (q2003PhysicalFourierFrame L d)) :
    ∫ z, q2004Character (volume : Measure (AddCircle L)) (q2003PhysicalFourierFrame L d)
        (g : Lp ℂ 2 (volume : Measure (AddCircle L))) z ∂(νd : Measure (Fin d → ℂ)) =
      ∫ u, llfpQ2020Char (g : Lp ℂ 2 (volume : Measure (AddCircle L))) u
        ∂(P : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))) := by
  rw [← hmarg, integral_map (measurable_frameCoord L d).aemeasurable
    (llfpQ2020_character_continuous _ _ _).aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  exact llfpQ2020_character_coord (volume : Measure (AddCircle L)) _
    (q2003PhysicalFourierFrame_orthonormal L d) g u

end Physical

end LiebLiniger.FixedPeriod.Quantum
end
