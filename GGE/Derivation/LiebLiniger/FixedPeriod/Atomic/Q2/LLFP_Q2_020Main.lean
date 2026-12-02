import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_020Convergence

/-! # LLFP-Q2-020, part 4: characteristic convergence for every `f ∈ H`

Given the accepted diagonal subsequence `φ` (LLFP-Q2-008), its weak limits `ν_d` of the `d`-mode
Husimi laws, and a Borel probability `P` on `H` supported on `{‖u‖² ≤ M}` with Fourier-frame
marginals `ν_d` (the object of LLFP-Q2-013), the Weyl characteristic converges for every
`f ∈ H`:

  `<ψ_{φ l}, B_{ε_{φ l}}(f) ψ_{φ l}> → ∫ e^{2i Re<f,u>} P(du)`.

Route (source lines 1025-1031): first `l → ∞` for the finite-mode `g = P_d f`
(`llfpQ2020_finite_mode_convergence`, with the Gaussian prefactor tending to one), then
`d → ∞` using the quantum difference bound
`√(ε(2N+1))‖f-g‖ + ε|Im<g,f-g>|` (Weyl relation + LLFP-Q2-019) and the classical difference bound
`2√M‖f-g‖` (mass ball). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace
namespace LiebLiniger.FixedPeriod.Quantum

open LLFPQ2013

/-- Numeric step: for `ε → 0` and `ε N → M`, once `(√(2M)+1+2√M)·r < η/2`, eventually
`√(ε(2N+1)) r + ε |s| < η`. -/
theorem llfpQ2020_numeric (ε : ℕ → ℝ) (N : ℕ → ℕ) (M : ℝ) (hε0 : Tendsto ε atTop (𝓝 0))
    (hM : Tendsto (fun l => ε l * (N l : ℝ)) atTop (𝓝 M)) (η r s : ℝ) (hη : 0 < η) (hr : 0 ≤ r)
    (hrs : (Real.sqrt (2 * M) + 1 + 2 * Real.sqrt M) * r < η / 2) :
    ∀ᶠ l in atTop, Real.sqrt (ε l * (2 * (N l : ℝ) + 1)) * r + ε l * |s| < η := by
  have hroot : Tendsto (fun l => Real.sqrt (ε l * (2 * (N l : ℝ) + 1))) atTop
      (𝓝 (Real.sqrt (2 * M))) := by
    have h1 : Tendsto (fun l => ε l * (2 * (N l : ℝ) + 1)) atTop (𝓝 (2 * M)) := by
      have := (hM.const_mul 2).add hε0
      rw [add_zero] at this
      refine this.congr fun l => ?_
      ring
    exact (Real.continuous_sqrt.tendsto _).comp h1
  have hs : Tendsto (fun l => ε l * |s|) atTop (𝓝 0) := by
    simpa using hε0.mul_const |s|
  filter_upwards [hroot.eventually (gt_mem_nhds (show Real.sqrt (2 * M) < Real.sqrt (2 * M) + 1
    by linarith)), hs.eventually (gt_mem_nhds (show (0 : ℝ) < η / 4 by positivity))] with l hl1 hl2
  have h3 : Real.sqrt (ε l * (2 * (N l : ℝ) + 1)) * r ≤
      (Real.sqrt (2 * M) + 1 + 2 * Real.sqrt M) * r := by
    refine mul_le_mul_of_nonneg_right ?_ hr
    have := Real.sqrt_nonneg M
    linarith
  linarith

/-- The Weyl characteristic `<ψ, B_ε(f) ψ>` of an `N`-particle state on the physical circle. -/
def llfpQ2020Expect (L : ℝ) [Fact (0 < L)] (N : ℕ) (ψ : SymmetricSector (volume : Measure (AddCircle L)) N)
    (ε : ℝ) (f : Lp ℂ 2 (volume : Measure (AddCircle L))) : ℂ :=
  inner ℂ (lp.single (E := fun n : ℕ => SymmetricSector (volume : Measure (AddCircle L)) n) 2 N ψ)
    (exponentialWeyl (volume : Measure (AddCircle L)) ε f
      (lp.single (E := fun n : ℕ => SymmetricSector (volume : Measure (AddCircle L)) n) 2 N ψ))

variable (L : ℝ) [Fact (0 < L)]

/-- **Characteristic convergence for all `f ∈ H` along the subsequence `φ`.**  -/
theorem llfpQ2020_characteristic_convergence_aux (ε : ℕ → ℝ) (hε : ∀ l, 0 < ε l)
    (hε0 : Tendsto ε atTop (𝓝 0)) (N : ℕ → ℕ) (M : ℝ)
    (hM : Tendsto (fun l => ε l * (N l : ℝ)) atTop (𝓝 M))
    (ψ : ∀ l, SymmetricSector (volume : Measure (AddCircle L)) (N l)) (hψ : ∀ l, ‖ψ l‖ = 1)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (νd : ∀ d : ℕ, 1 ≤ d → ProbabilityMeasure (Fin d → ℂ))
    (hlim : ∀ (d : ℕ) (hd : 1 ≤ d), Tendsto (fun l => llfpQ2008HusimiProb
      (volume : Measure (AddCircle L)) (q2003PhysicalFourierFrame L d)
      (q2003PhysicalFourierFrame_orthonormal L d) (ε (φ l)) (hε (φ l)) (N (φ l))
      (ψ (φ l)) (hψ (φ l))) atTop (𝓝 (νd d hd)))
    (P : ProbabilityMeasure (Lp ℂ 2 (volume : Measure (AddCircle L))))
    (hsupp : (P : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))) {u | ‖u‖ ^ 2 ≤ M} = 1)
    (hmarg : ∀ (d : ℕ) (hd : 1 ≤ d),
      (P : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))).map (frameCoord L d) =
        (νd d hd : Measure (Fin d → ℂ)))
    (f : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    Tendsto (fun l => llfpQ2020Expect L (N (φ l)) (ψ (φ l)) (ε (φ l)) f) atTop
      (𝓝 (∫ u, llfpQ2020Char f u ∂(P : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))))) := by
  have hεφ : Tendsto (fun l => ε (φ l)) atTop (𝓝 0) := hε0.comp hφ.tendsto_atTop
  have hMφ : Tendsto (fun l => ε (φ l) * (N (φ l) : ℝ)) atTop (𝓝 M) := hM.comp hφ.tendsto_atTop
  have hM0 : 0 ≤ M := ge_of_tendsto' hMφ fun l => mul_nonneg (hε (φ l)).le (Nat.cast_nonneg _)
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = Real.sqrt (2 * M) + 1 + 2 * Real.sqrt M := ⟨_, rfl⟩
  have hKpos : 0 < K := by
    have := Real.sqrt_nonneg (2 * M)
    have := Real.sqrt_nonneg M
    rw [hK]; linarith
  refine llfpQ2020_tendsto_of_approx fun η hη => ?_
  -- choose `d ≥ 1` with `‖f - P_d f‖` small
  obtain ⟨d, hd1, hdsmall⟩ : ∃ d : ℕ, 1 ≤ d ∧
      ‖f - (llfpQ2020Proj L d f : Lp ℂ 2 (volume : Measure (AddCircle L)))‖ < η / (2 * K) := by
    have hev := (llfpQ2020_proj_tendsto L f).eventually
      (gt_mem_nhds (show (0 : ℝ) < η / (2 * K) by positivity))
    exact (hev.and (eventually_ge_atTop 1)).exists.imp fun d hd => ⟨hd.2, hd.1⟩
  obtain ⟨g, hg⟩ : ∃ g : oneParticleModeSpace (volume : Measure (AddCircle L))
      (q2003PhysicalFourierFrame L d), g = llfpQ2020Proj L d f := ⟨_, rfl⟩
  rw [← hg] at hdsmall
  have hrs : K * ‖f - (g : Lp ℂ 2 (volume : Measure (AddCircle L)))‖ < η / 2 := by
    calc K * ‖f - (g : Lp ℂ 2 (volume : Measure (AddCircle L)))‖ < K * (η / (2 * K)) :=
          mul_lt_mul_of_pos_left hdsmall hKpos
      _ = η / 2 := by field_simp
  -- the finite-mode convergence for `g`
  have hfin := llfpQ2020_finite_mode_convergence (volume : Measure (AddCircle L))
    (fun l => ε (φ l)) (fun l => hε (φ l)) hεφ
    (fun l => N (φ l)) (fun l => ψ (φ l)) (fun l => hψ (φ l)) (q2003PhysicalFourierFrame L d)
    (q2003PhysicalFourierFrame_orthonormal L d) (νd d hd1) (hlim d hd1) g
  rw [llfpQ2020_marginal_integral L d P (νd d hd1) (hmarg d hd1) g] at hfin
  have hfin' : Tendsto (fun l => llfpQ2020Expect L (N (φ l)) (ψ (φ l)) (ε (φ l))
      (g : Lp ℂ 2 (volume : Measure (AddCircle L)))) atTop
      (𝓝 (∫ u, llfpQ2020Char (g : Lp ℂ 2 (volume : Measure (AddCircle L))) u
        ∂(P : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))))) := hfin
  refine ⟨fun l => llfpQ2020Expect L (N (φ l)) (ψ (φ l)) (ε (φ l))
    (g : Lp ℂ 2 (volume : Measure (AddCircle L))), _, hfin', ?_, ?_⟩
  · -- classical difference
    have hcl := llfpQ2020_classical_difference_bound
      (P : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))) M hsupp f
      (g : Lp ℂ 2 (volume : Measure (AddCircle L)))
    have hKle : 2 * Real.sqrt M ≤ K := by
      rw [hK]
      have := Real.sqrt_nonneg (2 * M)
      linarith
    calc _ ≤ 2 * Real.sqrt M * ‖f - (g : Lp ℂ 2 (volume : Measure (AddCircle L)))‖ := hcl
      _ ≤ K * ‖f - (g : Lp ℂ 2 (volume : Measure (AddCircle L)))‖ :=
          mul_le_mul_of_nonneg_right hKle (norm_nonneg _)
      _ < η / 2 := hrs
      _ < η := half_lt_self hη
  · -- quantum difference
    have hnum := llfpQ2020_numeric (fun l => ε (φ l)) (fun l => N (φ l)) M hεφ hMφ η
      ‖f - (g : Lp ℂ 2 (volume : Measure (AddCircle L)))‖
      ((inner ℂ (g : Lp ℂ 2 (volume : Measure (AddCircle L)))
        (f - (g : Lp ℂ 2 (volume : Measure (AddCircle L))))).im) hη (norm_nonneg _)
      (by rw [← hK]; exact hrs)
    filter_upwards [hnum] with l hl
    exact lt_of_le_of_lt (llfpQ2020_quantum_difference_bound (volume : Measure (AddCircle L))
      (N (φ l)) (ψ (φ l)) (hψ (φ l)) (ε (φ l)) (hε (φ l)) f _) hl

end LiebLiniger.FixedPeriod.Quantum
end
