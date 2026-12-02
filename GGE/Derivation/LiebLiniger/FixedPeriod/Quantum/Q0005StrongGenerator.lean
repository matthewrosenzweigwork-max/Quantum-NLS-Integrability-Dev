import LiebLiniger.FixedPeriod.Quantum.Q0005SpectralMoment
import Mathlib.Analysis.Calculus.Taylor

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ComplexConjugate
namespace LiebLiniger.FixedPeriod.Quantum

private theorem second_order_taylor_zero
    (F : ℝ → ℂ) (hF : ContDiff ℝ 2 F) :
    Tendsto
      (fun t : ℝ => ((t ^ 2)⁻¹ : ℝ) •
        (F t - (F 0 + (t : ℝ) • deriv F 0 +
          ((t ^ 2 / 2 : ℝ)) • deriv (deriv F) 0)))
      (𝓝 0) (𝓝 0) := by
  have h := taylor_tendsto (s := Set.univ) (x₀ := (0 : ℝ)) convex_univ (Set.mem_univ _) hF.contDiffOn
  have hpoly : ∀ t : ℝ,
      taylorWithinEval F 2 Set.univ 0 t =
        F 0 + t • deriv F 0 + (t ^ 2 / 2) • deriv (deriv F) 0 := by
    intro t
    simp [taylorWithinEval_succ, iteratedDerivWithin_univ, iteratedDeriv_succ]; left; ring
  simpa only [sub_zero, hpoly, nhdsWithin_univ] using h


private theorem real_second_difference_quotient_limit
    (F : ℝ → ℂ) (hF : ContDiff ℝ 2 F)
    (hfirst : (deriv F 0).re = 0) :
    Tendsto (fun t : ℝ => (2 / t^2) * ((F 0).re - (F t).re))
      (𝓝[≠] (0 : ℝ)) (𝓝 (-(deriv (deriv F) 0).re)) := by
  let R : ℝ → ℂ := fun t => ((t ^ 2)⁻¹ : ℝ) •
    (F t - (F 0 + t • deriv F 0 + (t ^ 2 / 2) • deriv (deriv F) 0))
  have hR : Tendsto R (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℂ)) :=
    (second_order_taylor_zero F hF).mono_left nhdsWithin_le_nhds
  have hre : Tendsto (fun t => (R t).re) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    (Complex.continuous_re.tendsto _).comp hR
  have hmain : Tendsto
      (fun t => -(deriv (deriv F) 0).re - 2 * (R t).re)
      (𝓝[≠] (0 : ℝ)) (𝓝 (-(deriv (deriv F) 0).re)) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hre)
  have heq : (fun t : ℝ => (2 / t^2) * ((F 0).re - (F t).re)) =ᶠ[𝓝[≠] (0 : ℝ)]
      (fun t => -(deriv (deriv F) 0).re - 2 * (R t).re) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := by simpa using ht
    have ht2 : t^2 ≠ 0 := pow_ne_zero 2 ht0
    dsimp [R]
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, sub_zero, zero_mul]
    rw [hfirst]
    field_simp
    ring
  exact hmain.congr' heq.symm


variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]
local notation "H" => Lp ℂ 2 μ

omit [SigmaFinite μ] [IsFiniteMeasure μ] in
private theorem coherentWeylCharacteristic_firstDeriv_re_zero
    (f g : H) :
    (deriv (coherentWeylCharacteristic μ f g) 0).re = 0 := by
  rw [coherentWeylCharacteristic_deriv]
  simp [coherentWeylCharacteristic, ← Complex.ofReal_pow, Complex.exp_ofReal_im, Complex.mul_re]

/-- The second derivative controls the diagonal second difference quotient of
an actual coherent-state Weyl expectation, at the full two-sided real limit. -/
theorem coherentWeylCharacteristic_real_second_quotient_limit (f g : H) :
    Tendsto
      (fun t : ℝ => (2 / t^2) *
        ((coherentWeylCharacteristic μ f g 0).re -
          (coherentWeylCharacteristic μ f g t).re))
      (𝓝[≠] (0 : ℝ))
      (𝓝 (Real.exp (‖g‖^2) * (‖f‖^2 + 4 * (inner ℂ f g).re^2))) := by
  have hc : ContDiff ℝ 2 (coherentWeylCharacteristic μ f g) :=
    (coherentWeylCharacteristic_contDiff μ f g).of_le (by simp)
  have ht := real_second_difference_quotient_limit _ hc
    (coherentWeylCharacteristic_firstDeriv_re_zero μ f g)
  rw [coherentWeylCharacteristic_secondDeriv_zero] at ht
  convert ht using 1
  simp [← Complex.ofReal_pow, Complex.exp_ofReal_re, Complex.exp_ofReal_im]


/-- Exact second moment of the actual nonzero-parameter coherent Weyl quotient.
No generator-domain assumption enters this identity. -/
theorem coherentWeylQuotient_norm_sq
    (f g : H) (t : ℝ) (ht : t ≠ 0) :
    ‖(t⁻¹ : ℝ) •
      (weylOperator μ t f (exponentialVector μ g) - exponentialVector μ g)‖^2 =
    (2 / t^2) * ((coherentWeylCharacteristic μ f g 0).re -
      (coherentWeylCharacteristic μ f g t).re) := by
  let v := exponentialVector μ g
  have h0 : (coherentWeylCharacteristic μ f g 0).re = ‖v‖^2 := by
    rw [coherentWeylCharacteristic_eq_diagonal]
    simp only [weylOperator_realParameter_zero, one_apply_eq_self]
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) v).symm
  have htchar :
      (inner ℂ (weylOperator μ t f v) v).re =
        (coherentWeylCharacteristic μ f g t).re := by
    rw [coherentWeylCharacteristic_eq_diagonal]
    have hs := congrArg Complex.re
      ((inner_conj_symm (𝕜 := ℂ) v (weylOperator μ t f v)).symm)
    simpa only [Complex.conj_re] using hs.symm
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sub_sq (𝕜 := ℂ)]
  rw [norm_weylOperator, ← h0]
  dsimp [v] at htchar
  change t⁻¹ ^ 2 *
    ((coherentWeylCharacteristic μ f g 0).re -
      2 * (inner ℂ (weylOperator μ t f (exponentialVector μ g))
        (exponentialVector μ g)).re +
      (coherentWeylCharacteristic μ f g 0).re) = _
  rw [htchar]
  field_simp [ht]
  ring

/-- The physical coherent Weyl difference quotient has a precise limiting
squared norm, namely its coherent-state second spectral moment. -/
theorem coherentWeylQuotient_norm_sq_tendsto (f g : H) :
    Tendsto
      (fun t : ℝ => ‖(t⁻¹ : ℝ) •
        (weylOperator μ t f (exponentialVector μ g) - exponentialVector μ g)‖^2)
      (𝓝[≠] (0 : ℝ))
      (𝓝 (Real.exp (‖g‖^2) * (‖f‖^2 + 4 * (inner ℂ f g).re^2))) := by
  apply (coherentWeylCharacteristic_real_second_quotient_limit μ f g).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (coherentWeylQuotient_norm_sq μ f g t (by simpa using ht)).symm


/-- The time-increment of the physical coherent Weyl characteristic has the
exact divided-difference limit, with only single-variable differentiation. -/
theorem coherentWeylCharacteristic_increment_difference_tendsto
    (f g : H) (s : ℝ) :
    Tendsto (fun t : ℝ => (t⁻¹ : ℝ) •
      (coherentWeylCharacteristic μ f g (t - s) -
        coherentWeylCharacteristic μ f g (-s) -
        (coherentWeylCharacteristic μ f g t -
          coherentWeylCharacteristic μ f g 0)))
      (𝓝[≠] (0 : ℝ))
      (𝓝 (deriv (coherentWeylCharacteristic μ f g) (-s) -
          deriv (coherentWeylCharacteristic μ f g) 0)) := by
  have hl := (coherentWeylCharacteristic_hasDerivAt μ f g (-s)).tendsto_slope_zero
  have hr := (coherentWeylCharacteristic_hasDerivAt μ f g 0).tendsto_slope_zero
  have h := hl.sub hr
  rw [coherentWeylCharacteristic_deriv μ f g (-s),
    coherentWeylCharacteristic_deriv μ f g 0]
  convert h using 1
  ext t
  simp only [zero_add, smul_sub]
  congr 2
  · congr 1
    ring

end LiebLiniger.FixedPeriod.Quantum
