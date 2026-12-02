import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_020Bounds
import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_004
import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_008

/-! # LLFP-Q2-020, part 2: finite-mode characteristic convergence

Source: `fld:lem:Wigner`, proof (frozen manuscript lines 1002-1013 and 1025). For a finite-mode
`g ∈ P_d H` (`g` in the span of an orthonormal `d`-frame `e`), the accepted LLFP-Q2-004 identity
`∫ e^{2i Re<g,z>} η_{l,d}(dz) = e^{-ε_l ‖g‖²/2} <ψ_l, B_{ε_l}(g) ψ_l>` turns weak convergence of the
`d`-mode Husimi laws `η_{l,d} → ν_d` (accepted LLFP-Q2-008) into convergence of the physical
Weyl expectations `<ψ_l, B_{ε_l}(g) ψ_l> → ∫ e^{2i Re<g,z>} ν_d(dz)`: the Gaussian prefactor
`e^{ε_l‖g‖²/2}` tends to `1` because `ε_l → 0`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace LiebLiniger.FixedPeriod.Quantum

/-- Weak convergence of probability measures gives convergence of integrals of continuous
complex-valued functions bounded by `1`. -/
theorem llfpQ2020_tendsto_integral_complex {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] (η : ℕ → ProbabilityMeasure Ω) (ν : ProbabilityMeasure Ω)
    (hη : Tendsto η atTop (𝓝 ν)) (F : Ω → ℂ) (hF : Continuous F) (hb : ∀ z, ‖F z‖ ≤ 1) :
    Tendsto (fun l => ∫ z, F z ∂(η l : Measure Ω)) atTop (𝓝 (∫ z, F z ∂(ν : Measure Ω))) := by
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1 hη
    (BoundedContinuousFunction.ofNormedAddCommGroup F hF 1 hb)
  simpa using h

section Frame

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] [IsFiniteMeasure μ]

omit [SigmaFinite μ] [IsFiniteMeasure μ] in
theorem llfpQ2020_character_continuous {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (f : Lp ℂ 2 μ) :
    Continuous (q2004Character μ e f) := by
  unfold q2004Character q2004ModeVector
  simp only
  fun_prop

omit [SigmaFinite μ] [IsFiniteMeasure μ] in
theorem llfpQ2020_character_norm {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (f : Lp ℂ 2 μ) (z : Fin d → ℂ) :
    ‖q2004Character μ e f z‖ = 1 := by
  unfold q2004Character
  have : 2 * Complex.I * (((inner ℂ f (q2004ModeVector μ e z : Lp ℂ 2 μ)).re : ℝ) : ℂ) =
      Complex.I * ((2 * (inner ℂ f (q2004ModeVector μ e z : Lp ℂ 2 μ)).re : ℝ) : ℂ) := by
    push_cast; ring
  rw [this]
  exact Complex.norm_exp_I_mul_ofReal _

omit [IsFiniteMeasure μ] in
/-- For `g` in the span of an orthonormal frame, the finite-mode character of the coordinates
`(<e_i,u>)_i` of `u` is the classical character `e^{2i Re<g,u>}` of `u` itself. -/
theorem llfpQ2020_character_coord {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e)
    (g : oneParticleModeSpace μ e) (u : Lp ℂ 2 μ) :
    q2004Character μ e (g : Lp ℂ 2 μ) (fun i => inner ℂ (e i) u) =
      llfpQ2020Char (g : Lp ℂ 2 μ) u := by
  unfold q2004Character llfpQ2020Char
  congr 4
  have hg := q2004_expand μ e he g
  have h1 : inner ℂ (g : Lp ℂ 2 μ) (q2004ModeVector μ e (fun i => inner ℂ (e i) u) : Lp ℂ 2 μ) =
      ∑ j, inner ℂ (e j) u * inner ℂ (g : Lp ℂ 2 μ) (e j) := by
    change inner ℂ (g : Lp ℂ 2 μ) (∑ j, inner ℂ (e j) u • e j) = _
    rw [inner_sum]
    simp only [inner_smul_right]
  have h2 : inner ℂ (g : Lp ℂ 2 μ) u =
      ∑ j, inner ℂ (e j) u * inner ℂ (g : Lp ℂ 2 μ) (e j) := by
    conv_lhs => rw [hg]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_left, inner_conj_symm]
    ring
  rw [h1, h2]

end Frame

section Convergence

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] [IsFiniteMeasure μ]

/-- **Finite-mode convergence.** Let `ε_l → 0`, `ψ_l` unit vectors of the `N_l`-particle sector,
`e` an orthonormal `d`-frame whose `d`-mode Husimi probabilities `η_l` converge weakly to `ν_d`,
and `g ∈ span e`. Then `<ψ_l, B_{ε_l}(g) ψ_l> → ∫ e^{2i Re<g,z>} ν_d(dz)`. -/
theorem llfpQ2020_finite_mode_convergence {d : ℕ} (ε : ℕ → ℝ) (hε : ∀ l, 0 < ε l)
    (hε0 : Tendsto ε atTop (𝓝 0)) (N : ℕ → ℕ) (ψ : ∀ l, SymmetricSector μ (N l))
    (hψ : ∀ l, ‖ψ l‖ = 1) (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e)
    (νd : ProbabilityMeasure (Fin d → ℂ))
    (hlim : Tendsto (fun l => llfpQ2008HusimiProb μ e he (ε l) (hε l) (N l) (ψ l) (hψ l))
      atTop (𝓝 νd))
    (g : oneParticleModeSpace μ e) :
    Tendsto (fun l => inner ℂ (lp.single (E := fun n : ℕ => SymmetricSector μ n) 2 (N l) (ψ l))
        (exponentialWeyl μ (ε l) (g : Lp ℂ 2 μ)
          (lp.single (E := fun n : ℕ => SymmetricSector μ n) 2 (N l) (ψ l)))) atTop
      (𝓝 (∫ z, q2004Character μ e (g : Lp ℂ 2 μ) z ∂(νd : Measure (Fin d → ℂ)))) := by
  -- the Gaussian prefactor
  set E : ℕ → ℂ := fun l => Complex.exp (-(ε l : ℂ) * (‖(g : Lp ℂ 2 μ)‖ : ℂ) ^ 2 / 2) with hE
  have hE1 : Tendsto E atTop (𝓝 1) := by
    have h0 : Tendsto (fun l => (ε l : ℂ)) atTop (𝓝 0) := by
      have := (Complex.continuous_ofReal.tendsto 0).comp hε0
      simpa [Function.comp_def] using this
    have h1 : Tendsto (fun l => -(ε l : ℂ) * (‖(g : Lp ℂ 2 μ)‖ : ℂ) ^ 2 / 2) atTop (𝓝 0) := by
      simpa using ((h0.neg).mul_const ((‖(g : Lp ℂ 2 μ)‖ : ℂ) ^ 2)).div_const 2
    have h2 := h1.cexp
    rw [Complex.exp_zero] at h2
    exact h2
  have hE0 : ∀ l, E l ≠ 0 := fun l => Complex.exp_ne_zero _
  -- weak convergence of the characteristic integrals
  have hI := llfpQ2020_tendsto_integral_complex _ νd hlim (q2004Character μ e (g : Lp ℂ 2 μ))
    (llfpQ2020_character_continuous μ e _) (fun z => (llfpQ2020_character_norm μ e _ z).le)
  -- the accepted LLFP-Q2-004 identity
  have hid : ∀ l, inner ℂ (lp.single (E := fun n : ℕ => SymmetricSector μ n) 2 (N l) (ψ l))
        (exponentialWeyl μ (ε l) (g : Lp ℂ 2 μ)
          (lp.single (E := fun n : ℕ => SymmetricSector μ n) 2 (N l) (ψ l))) =
      (E l)⁻¹ * ∫ z, q2004Character μ e (g : Lp ℂ 2 μ) z
        ∂(llfpQ2008HusimiProb μ e he (ε l) (hε l) (N l) (ψ l) (hψ l) : Measure (Fin d → ℂ)) := by
    intro l
    obtain ⟨_, _, _, hchar, hexp⟩ := llfpQ2004_main μ e he (ε l) (hε l) g (N l) (ψ l) (hψ l)
    rw [← hexp]
    change _ = (E l)⁻¹ * ∫ z, q2004Character μ e (g : Lp ℂ 2 μ) z
      ∂(intrinsicPositiveHusimiMeasure μ e (ε l)
        (intrinsicFixedNReducedOperator μ e he (N l) (ψ l)))
    rw [hchar]
    exact (inv_mul_cancel_left₀ (hE0 l) _).symm
  have hEinv : Tendsto (fun l => (E l)⁻¹) atTop (𝓝 1) := by
    simpa using hE1.inv₀ one_ne_zero
  simpa [hid] using hEinv.mul hI

end Convergence

end LiebLiniger.FixedPeriod.Quantum
end
