import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_019
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # LLFP-Q2-020, part 1: the quantum and classical difference bounds

Source: `fld:lem:Wigner`, the final paragraph of its proof (frozen manuscript lines 1025-1031).
With `g = P_d f` and `h = f - g`:

* quantum: `|<ψ, B_ε(f) ψ> - <ψ, B_ε(g) ψ>| ≤ √(ε(2N+1)) ‖h‖ + ε |Im <g,h>|`.
  The Weyl relation `B(g)B(h) = e^{-iε Im<g,h>} B(g+h)` (accepted G-005, `exponentialWeyl_mul`)
  gives `B(f) = e^{+iε Im<g,h>} B(g) B(h)`; the scalar phase differs from `1` by at most
  `ε|Im<g,h>|`, and `‖(B(h)-1)ψ‖ ≤ √(ε(2N+1)) ‖h‖` is the accepted LLFP-Q2-019 increment bound.
  The proof only uses the absolute value of the phase difference, so the sign convention of the
  Weyl scalar phase is irrelevant, but it is the literal accepted `exponentialWeyl_mul`.
* classical: for a probability `ν` carried by `{‖u‖² ≤ M}`,
  `|∫ e^{2i Re<f,u>} dν - ∫ e^{2i Re<g,u>} dν| ≤ 2 √M ‖f-g‖`, from `|e^{ix}-e^{iy}| ≤ |x-y|`,
  Cauchy-Schwarz and the mass ball. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace LiebLiniger.FixedPeriod.Quantum

/-- `‖e^{ix} - e^{iy}‖ ≤ |x - y|` for real `x,y`. -/
theorem llfpQ2020_norm_exp_I_sub_le (x y : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ))‖ ≤ |x - y| := by
  have h1 : Complex.exp (Complex.I * (x : ℂ)) =
      Complex.exp (Complex.I * (y : ℂ)) * Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h2 : Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ)) =
      Complex.exp (Complex.I * (y : ℂ)) *
        (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← h1]
  rw [h2, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  exact Real.norm_eq_abs (x - y) ▸ Real.norm_exp_I_mul_ofReal_sub_one_le

section Quantum

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] [IsFiniteMeasure μ]

/-- Abstract Hilbert-space step: if `U_f = c U_g U_h` with `‖c‖ = 1`, `‖c-1‖ ≤ δ`, `U_g` isometric,
`Ψ` a unit vector and `‖U_hΨ - Ψ‖ ≤ κ`, then `|<Ψ,U_fΨ> - <Ψ,U_gΨ>| ≤ κ + δ`. -/
theorem llfpQ2020_abstract_difference {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (Uf Ug Uh : F →L[ℂ] F) (hUg : ∀ x, ‖Ug x‖ = ‖x‖) (c : ℂ) (hc1 : ‖c‖ = 1) (δ κ : ℝ)
    (hcδ : ‖c - 1‖ ≤ δ) (hU : Uf = c • (Ug * Uh)) (Ψ : F) (hΨ : ‖Ψ‖ = 1)
    (hκ : ‖Uh Ψ - Ψ‖ ≤ κ) (hδ : 0 ≤ δ) :
    ‖inner ℂ Ψ (Uf Ψ) - inner ℂ Ψ (Ug Ψ)‖ ≤ κ + δ := by
  have hYle : ‖inner ℂ Ψ (Ug Ψ)‖ ≤ 1 := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hUg, hΨ]; norm_num
  have hUfΨ : Uf Ψ = c • Ug (Uh Ψ) := by
    rw [hU]; rfl
  have hdec : inner ℂ Ψ (Uf Ψ) - inner ℂ Ψ (Ug Ψ) =
      c * inner ℂ Ψ (Ug (Uh Ψ - Ψ)) + (c - 1) * inner ℂ Ψ (Ug Ψ) := by
    rw [hUfΨ, inner_smul_right, map_sub, inner_sub_right]
    ring
  have hfirst : ‖c * inner ℂ Ψ (Ug (Uh Ψ - Ψ))‖ ≤ κ := by
    rw [norm_mul, hc1, one_mul]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hUg, hΨ, one_mul]
    exact hκ
  have hsecond : ‖(c - 1) * inner ℂ Ψ (Ug Ψ)‖ ≤ δ := by
    rw [norm_mul]
    calc ‖c - 1‖ * ‖inner ℂ Ψ (Ug Ψ)‖ ≤ δ * 1 :=
          mul_le_mul hcδ hYle (norm_nonneg _) hδ
      _ = δ := mul_one _
  rw [hdec]
  exact (norm_add_le _ _).trans (add_le_add hfirst hsecond)

/-- The Weyl phase: for real `a`, `c = e^{i a}` satisfies `c * e^{-i a} = 1`. -/
theorem llfpQ2020_phase_mul (a : ℝ) :
    Complex.exp (Complex.I * (a : ℂ)) * Complex.exp (-Complex.I * (a : ℂ)) = 1 := by
  rw [← Complex.exp_add]
  have : Complex.I * (a : ℂ) + -Complex.I * (a : ℂ) = 0 := by ring
  rw [this, Complex.exp_zero]

/-- Core form of the quantum difference bound, with `f = g + h`. -/
theorem llfpQ2020_quantum_difference_bound_add (N : ℕ) (ψ : SymmetricSector μ N) (hψ : ‖ψ‖ = 1)
    (ε : ℝ) (hε : 0 < ε) (g h : Lp ℂ 2 μ) :
    ‖inner ℂ (lp.single (E := fun n : ℕ => SymmetricSector μ n) 2 N ψ)
        (exponentialWeyl μ ε (g + h) (lp.single (E := fun n : ℕ => SymmetricSector μ n) 2 N ψ)) -
      inner ℂ (lp.single (E := fun n : ℕ => SymmetricSector μ n) 2 N ψ)
        (exponentialWeyl μ ε g (lp.single (E := fun n : ℕ => SymmetricSector μ n) 2 N ψ))‖ ≤
      Real.sqrt (ε * (2 * (N : ℝ) + 1)) * ‖h‖ + ε * |(inner ℂ g h).im| := by
  have hΨ : ‖lp.single (E := fun n : ℕ => SymmetricSector μ n) 2 N ψ‖ = 1 := by
    rw [lp.norm_single (by norm_num), hψ]
  -- the Weyl relation, as an identity of operators
  have hop : exponentialWeyl μ ε (g + h) =
      Complex.exp (Complex.I * ((ε * (inner ℂ g h).im : ℝ) : ℂ)) •
        (exponentialWeyl μ ε g * exponentialWeyl μ ε h) := by
    rw [exponentialWeyl_mul μ ε hε.le g h, smul_smul]
    have h1 := llfpQ2020_phase_mul (ε * (inner ℂ g h).im)
    have h2 : (-Complex.I * ((ε * (inner ℂ g h).im : ℝ) : ℂ)) = -Complex.I * ε * (inner ℂ g h).im := by
      push_cast; ring
    rw [h2] at h1
    rw [h1, one_smul]
  have hcsub : ‖Complex.exp (Complex.I * ((ε * (inner ℂ g h).im : ℝ) : ℂ)) - 1‖ ≤
      ε * |(inner ℂ g h).im| := by
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hε]
  have hinc : ‖exponentialWeyl μ ε h (lp.single (E := fun n : ℕ => SymmetricSector μ n) 2 N ψ) -
      lp.single (E := fun n : ℕ => SymmetricSector μ n) 2 N ψ‖ ≤
        Real.sqrt (ε * (2 * (N : ℝ) + 1)) * ‖h‖ := by
    have hb := (llfpQ2019_weyl_increment_bound μ N ψ hψ ε hε h)
    have hsq : ‖exponentialWeyl μ ε h (lp.single (E := fun n : ℕ => SymmetricSector μ n) 2 N ψ) -
        lp.single (E := fun n : ℕ => SymmetricSector μ n) 2 N ψ‖ ^ 2 ≤
          ε * (2 * (N : ℝ) + 1) * ‖h‖ ^ 2 := hb.1.trans hb.2
    have hnn : 0 ≤ Real.sqrt (ε * (2 * (N : ℝ) + 1)) * ‖h‖ := by positivity
    refine abs_le_of_sq_le_sq' ?_ hnn |>.2
    calc _ ≤ ε * (2 * (N : ℝ) + 1) * ‖h‖ ^ 2 := hsq
      _ = (Real.sqrt (ε * (2 * (N : ℝ) + 1)) * ‖h‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact llfpQ2020_abstract_difference _ _ _ (norm_exponentialWeyl μ ε g) _
    (Complex.norm_exp_I_mul_ofReal _) _ _ hcsub hop _ hΨ hinc (by positivity)

/-- **Quantum difference bound.** For a unit vector `ψ` of the `N`-particle symmetric sector
(placed in the Fock space), `ε > 0`, and any `f, g` in the one-particle space,
`|<ψ, B_ε(f) ψ> - <ψ, B_ε(g) ψ>| ≤ √(ε(2N+1)) ‖f-g‖ + ε |Im <g, f-g>|`. -/
theorem llfpQ2020_quantum_difference_bound (N : ℕ) (ψ : SymmetricSector μ N) (hψ : ‖ψ‖ = 1)
    (ε : ℝ) (hε : 0 < ε) (f g : Lp ℂ 2 μ) :
    ‖inner ℂ (lp.single (E := fun n : ℕ => SymmetricSector μ n) 2 N ψ)
        (exponentialWeyl μ ε f (lp.single (E := fun n : ℕ => SymmetricSector μ n) 2 N ψ)) -
      inner ℂ (lp.single (E := fun n : ℕ => SymmetricSector μ n) 2 N ψ)
        (exponentialWeyl μ ε g (lp.single (E := fun n : ℕ => SymmetricSector μ n) 2 N ψ))‖ ≤
      Real.sqrt (ε * (2 * (N : ℝ) + 1)) * ‖f - g‖ + ε * |(inner ℂ g (f - g)).im| := by
  have := llfpQ2020_quantum_difference_bound_add μ N ψ hψ ε hε g (f - g)
  rwa [add_sub_cancel] at this

end Quantum

section Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The classical Weyl characteristic function `u ↦ e^{2i Re <f,u>}`. -/
def llfpQ2020Char (f : E) (u : E) : ℂ :=
  Complex.exp (2 * Complex.I * (((inner ℂ f u).re : ℝ) : ℂ))

theorem llfpQ2020Char_norm (f u : E) : ‖llfpQ2020Char f u‖ = 1 := by
  unfold llfpQ2020Char
  have : 2 * Complex.I * (((inner ℂ f u).re : ℝ) : ℂ) = Complex.I * ((2 * (inner ℂ f u).re : ℝ) : ℂ) := by
    push_cast; ring
  rw [this]
  exact Complex.norm_exp_I_mul_ofReal _

theorem llfpQ2020Char_continuous (f : E) : Continuous (llfpQ2020Char f) := by
  unfold llfpQ2020Char
  fun_prop

theorem llfpQ2020Char_integrable [MeasurableSpace E] [OpensMeasurableSpace E] (f : E)
    (ν : Measure E) [IsFiniteMeasure ν] :
    Integrable (llfpQ2020Char f) ν := by
  refine Integrable.mono' (integrable_const (1 : ℝ))
    (llfpQ2020Char_continuous f).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u => (llfpQ2020Char_norm f u).le)

theorem llfpQ2020Char_sub_le (f g u : E) :
    ‖llfpQ2020Char f u - llfpQ2020Char g u‖ ≤ 2 * ‖f - g‖ * ‖u‖ := by
  have hx : ∀ k : E, 2 * Complex.I * (((inner ℂ k u).re : ℝ) : ℂ) =
      Complex.I * ((2 * (inner ℂ k u).re : ℝ) : ℂ) := fun k => by push_cast; ring
  unfold llfpQ2020Char
  rw [hx f, hx g]
  refine (llfpQ2020_norm_exp_I_sub_le _ _).trans ?_
  have hre : 2 * (inner ℂ f u).re - 2 * (inner ℂ g u).re = 2 * (inner ℂ (f - g) u).re := by
    rw [inner_sub_left, Complex.sub_re]; ring
  rw [hre, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have : |(inner ℂ (f - g) u).re| ≤ ‖f - g‖ * ‖u‖ :=
    (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
  nlinarith [this]

/-- **Classical difference bound.** For a probability `ν` carried by `{‖u‖² ≤ M}`,
`‖∫ e^{2i Re<f,u>} dν - ∫ e^{2i Re<g,u>} dν‖ ≤ 2 √M ‖f - g‖`. -/
theorem llfpQ2020_classical_difference_bound [MeasurableSpace E] [OpensMeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν] (M : ℝ)
    (hν : ν {u : E | ‖u‖ ^ 2 ≤ M} = 1) (f g : E) :
    ‖∫ u, llfpQ2020Char f u ∂ν - ∫ u, llfpQ2020Char g u ∂ν‖ ≤ 2 * Real.sqrt M * ‖f - g‖ := by
  have hmeas : MeasurableSet {u : E | ‖u‖ ^ 2 ≤ M} :=
    (isClosed_le (continuous_norm.pow 2) continuous_const).measurableSet
  have hae : ∀ᵐ u ∂ν, ‖u‖ ^ 2 ≤ M := by
    have hc : ν {u : E | ‖u‖ ^ 2 ≤ M}ᶜ = 0 := by
      rw [measure_compl hmeas (measure_ne_top ν _), hν, measure_univ]
      simp
    exact ae_iff.2 hc
  rw [← integral_sub (llfpQ2020Char_integrable f ν) (llfpQ2020Char_integrable g ν)]
  have hb : ∀ᵐ u ∂ν, ‖llfpQ2020Char f u - llfpQ2020Char g u‖ ≤ 2 * Real.sqrt M * ‖f - g‖ := by
    filter_upwards [hae] with u hu
    refine (llfpQ2020Char_sub_le f g u).trans ?_
    have hu' : ‖u‖ ≤ Real.sqrt M := by
      have := Real.abs_le_sqrt hu
      rwa [abs_of_nonneg (norm_nonneg u)] at this
    nlinarith [norm_nonneg (f - g), norm_nonneg u, hu']
  have := norm_integral_le_of_norm_le_const hb
  simpa [measureReal_def] using this

end Classical

end LiebLiniger.FixedPeriod.Quantum
end
