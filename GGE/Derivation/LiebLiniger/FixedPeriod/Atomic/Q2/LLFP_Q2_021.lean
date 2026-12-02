import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_021Gauge
import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_021Char
import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_020

/-! # LLFP-Q2-021: gauge (`U(1)`) invariance of the subsequential law

Source: last two sentences of the proof of `fld:lem:Wigner` (frozen manuscript line 1031):
"Finally, a fixed-number state is gauge invariant. Passing to its characteristic functions proves
the phase invariance of `ν`."

**Claim.** In the setting of LLFP-Q2-020 (`ε_ℓ → 0`, unit `ψ_ℓ ∈ Sym^{N_ℓ}(𝕋_L)`,
`ε_ℓ N_ℓ → M`), the Borel probability `ν` on `ℋ = L²(𝕋_L;ℂ)` produced there, i.e. the limit of
the Weyl characteristics `<ψ_{φℓ}, B_{ε_{φℓ}}(f) ψ_{φℓ}> → ∫ e^{2i Re<f,u>} dν`, is invariant under
`u ↦ e^{iθ}u` for every real `θ`: the pushforward of `ν` under this unitary equals `ν`.

Route (source):
1. `G_θ = e^{iθ𝒩}` acts as the scalar `e^{iθN}` on `ψ_ℓ`, and `G_θ B_ε(f) G_θ⁻¹ = B_ε(e^{iθ}f)`
   (`LLFPQ2021.gaugeOperator_comp_exponentialWeyl`), so
   `<ψ, B_ε(e^{iθ}f) ψ> = <ψ, B_ε(f) ψ>` (`LLFPQ2021.inner_exponentialWeyl_gauge_single`);
2. pass to the all-`f` limit of LLFP-Q2-020: `∫ e^{2i Re<f,e^{iθ}u>}dν = ∫ e^{2i Re<f,u>}dν`;
3. equal characteristic functionals imply equal Borel laws on the separable Hilbert space
   (`LLFPQ2021.ext_of_weylChar`: Mathlib's `Measure.ext_of_charFunDual`; every real-linear
   continuous functional is `2 Re<f,·>`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace
namespace LiebLiniger.FixedPeriod.Quantum

open LLFPQ2013 LLFPQ2021

variable (L : ℝ) [Fact (0 < L)]

/-- The physical Hilbert space `L²(𝕋_L;ℂ)` is second countable (isometric to the separable
`ℓ²(ℕ;ℂ)` via the Fourier isometry of LLFP-Q2-013). -/
instance physicalH_secondCountableTopology :
    SecondCountableTopology (Lp ℂ 2 (volume : Measure (AddCircle L))) := by
  have : SecondCountableTopology Ell2 := inferInstance
  exact (physicalFourierIso L).toHomeomorph.isEmbedding.secondCountableTopology

theorem gaugeUnit_mul_gaugeUnit_neg (θ : ℝ) : gaugeUnit θ * gaugeUnit (-θ) = 1 := by
  unfold gaugeUnit
  rw [← Complex.exp_add]
  push_cast
  simp

theorem conj_gaugeUnit_neg (θ : ℝ) : (starRingEnd ℂ) (gaugeUnit (-θ)) = gaugeUnit θ := by
  unfold gaugeUnit
  rw [← Complex.exp_conj]
  congr 1
  simp

/-- **Gauge invariance from the Weyl characteristic limits.** Let `ν` be a finite Borel measure
on `ℋ = L²(𝕋_L;ℂ)` such that, along some sequence of fixed-number states `ψ_l ∈ Sym^{N_l}`,
every Weyl characteristic converges: `<ψ_l, B_{ε_l}(f) ψ_l> → ∫ e^{2i Re<f,u>} dν` for all `f ∈ ℋ`.
Then `ν` is invariant under `u ↦ e^{iθ}u` for every real `θ`. -/
theorem llfpQ2021_gauge_invariance_of_characteristic (ε : ℕ → ℝ) (N : ℕ → ℕ)
    (ψ : ∀ l, SymmetricSector (volume : Measure (AddCircle L)) (N l))
    (ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))) [IsFiniteMeasure ν]
    (hconv : ∀ f : Lp ℂ 2 (volume : Measure (AddCircle L)),
      Tendsto (fun l => inner ℂ
          (lp.single (E := fun n : ℕ => SymmetricSector (volume : Measure (AddCircle L)) n) 2
            (N l) (ψ l))
          (exponentialWeyl (volume : Measure (AddCircle L)) (ε l) f
            (lp.single (E := fun n : ℕ => SymmetricSector (volume : Measure (AddCircle L)) n) 2
              (N l) (ψ l)))) atTop
        (𝓝 (∫ u, Complex.exp (2 * Complex.I * (((inner ℂ f u).re : ℝ) : ℂ)) ∂ν)))
    (θ : ℝ) :
    ν.map (fun u : Lp ℂ 2 (volume : Measure (AddCircle L)) => gaugeUnit θ • u) = ν := by
  have hmeas : Measurable
      (fun u : Lp ℂ 2 (volume : Measure (AddCircle L)) => gaugeUnit θ • u) :=
    (by fun_prop : Continuous
      (fun u : Lp ℂ 2 (volume : Measure (AddCircle L)) => gaugeUnit θ • u)).measurable
  refine ext_of_weylChar fun f => ?_
  have hcont : Continuous (fun u : Lp ℂ 2 (volume : Measure (AddCircle L)) =>
      Complex.exp (2 * Complex.I * (((inner ℂ f u).re : ℝ) : ℂ))) := by fun_prop
  rw [integral_map hmeas.aemeasurable hcont.aestronglyMeasurable]
  -- the rotated test function is the test function of `w = e^{-iθ} f`
  set w : Lp ℂ 2 (volume : Measure (AddCircle L)) := gaugeUnit (-θ) • f with hw
  have hrot : ∀ u : Lp ℂ 2 (volume : Measure (AddCircle L)),
      inner ℂ f (gaugeUnit θ • u) = inner ℂ w u := fun u => by
    rw [hw, inner_smul_left, conj_gaugeUnit_neg, inner_smul_right]
  simp_rw [hrot]
  have hback : gaugeUnit θ • w = f := by
    rw [hw, smul_smul, gaugeUnit_mul_gaugeUnit_neg, one_smul]
  refine tendsto_nhds_unique (hconv w) ?_
  have heq : ∀ l, inner ℂ
      (lp.single (E := fun n : ℕ => SymmetricSector (volume : Measure (AddCircle L)) n) 2
        (N l) (ψ l))
      (exponentialWeyl (volume : Measure (AddCircle L)) (ε l) w
        (lp.single (E := fun n : ℕ => SymmetricSector (volume : Measure (AddCircle L)) n) 2
          (N l) (ψ l))) = inner ℂ
      (lp.single (E := fun n : ℕ => SymmetricSector (volume : Measure (AddCircle L)) n) 2
        (N l) (ψ l))
      (exponentialWeyl (volume : Measure (AddCircle L)) (ε l) f
        (lp.single (E := fun n : ℕ => SymmetricSector (volume : Measure (AddCircle L)) n) 2
          (N l) (ψ l))) := fun l => by
    rw [← hback]
    exact (inner_exponentialWeyl_gauge_single (volume : Measure (AddCircle L)) θ (ε l) w (N l)
      (ψ l)).symm
  simpa only [heq] using hconv f

end LiebLiniger.FixedPeriod.Quantum
end
