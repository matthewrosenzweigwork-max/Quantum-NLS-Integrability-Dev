import LiebLiniger.FixedPeriod.Conditional.Nls004G25Charge
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # NLS-004 G25: physical spectral-charge dilation

The unit field uses the existing physical-volume/Haar equivalence at period
one. Its representative and the identity of its actual scaled potential are
proved below. The charge identity uses the genuine monodromy height scaling
and change of variables in extended nonnegative integrals, for every L² field;
it assumes neither smoothness nor finiteness of any charge.
-/

set_option autoImplicit false
noncomputable section
open scoped ENNReal
namespace LiebLiniger.FixedPeriod.Conditional.Nls004

open MeasureTheory NlsGge.Pilot NlsGge.Analysis NlsGge.SpectralFoundations
open LiebLiniger.FixedPeriod.Quantum
open LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open LiebLiniger.FixedPeriod.Conditional.F0007Chain

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- The existing `L*u(L·)` field, expressed using physical unit volume rather
than unit probability Haar. These two measures are equal, as already proved. -/
def G25_SL (L : ℝ) [Fact (0 < L)] (u : PeriodL2 L) : PeriodL2 1 :=
  (physicalHaarL2Equiv 1).symm (periodRescaledPhysicalPotential L u)

/-- At unit period both existing physical carrier presentations give the same
field, with no scalar normalization left over. -/
theorem G25_periodRescaled_one (u : PeriodL2 1) :
    periodRescaledPhysicalPotential 1 u = physicalHaarL2Equiv 1 u := by
  have hd : ∀ y : AddCircle (1 : ℝ), periodDilationEquiv 1 y = y := by
    intro y
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
    simpa only [one_mul] using periodDilationEquiv_apply_coe 1 t
  apply Lp.ext
  filter_upwards [periodRescaledPhysicalPotential_coeFn 1 u,
    physicalHaarL2Equiv_coeFn 1 u] with y hq hu
  simp only [hd, Complex.ofReal_one, one_mul, Real.sqrt_one] at hq hu
  exact hq.trans hu.symm

/-- The chosen unit-period physical-volume field has exactly the original
actual rescaled potential, not just an equal spectral invariant. -/
theorem G25_SL_rescaled (L : ℝ) [Fact (0 < L)] (u : PeriodL2 L) :
    periodRescaledPhysicalPotential 1 (G25_SL L u) = periodRescaledPhysicalPotential L u := by
  rw [G25_periodRescaled_one, G25_SL, (physicalHaarL2Equiv 1).apply_symm_apply]

/-- The literal representative formula uses physical volume in the codomain. -/
theorem G25_SL_coeFn (L : ℝ) [Fact (0 < L)] (u : PeriodL2 L) :
    (G25_SL L u : AddCircle (1 : ℝ) → ℂ) =ᵐ[volume]
      fun y => (L : ℂ) * u (periodDilationEquiv L y) := by
  have hae : MeasureTheory.ae (volume : Measure (AddCircle (1 : ℝ))) =
      MeasureTheory.ae (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))) :=
    congrArg (fun μ : Measure (AddCircle (1 : ℝ)) => MeasureTheory.ae μ)
      periodOne_volume_eq_haar
  rw [hae]
  have h := physicalHaarL2Equiv_symm_coeFn 1 (periodRescaledPhysicalPotential L u)
  rw [hae] at h
  filter_upwards [h, periodRescaledPhysicalPotential_coeFn L u] with y hy hq
  simp only [Real.sqrt_one, Complex.ofReal_one, inv_one, one_mul] at hy
  exact hy.trans hq

/-- Positive scalar substitution for nonnegative extended Lebesgue integrals. -/
theorem G25_lintegral_dilate (L : ℝ) (hL : 0 < L) (f : ℝ → ℝ≥0∞)
    (hf : Measurable f) :
    (∫⁻ t : ℝ, f t) = ENNReal.ofReal L * ∫⁻ x : ℝ, f (L * x) := by
  calc
    (∫⁻ t : ℝ, f t) = ∫⁻ t : ℝ, f t ∂
        (ENNReal.ofReal |L| • Measure.map (fun x : ℝ => L * x) volume) := by
      rw [Real.smul_map_volume_mul_left hL.ne']
    _ = ENNReal.ofReal L * ∫⁻ x : ℝ, f (L * x) := by
      rw [lintegral_smul_measure, lintegral_map (g := fun x : ℝ => L * x) hf (measurable_const_mul L),
        abs_of_pos hL]
      rfl

/-- The normalized real charge densities have precisely the required power
of L. This uses the height theorem earned from physical monodromy. -/
theorem G25_chargeDensity_dilate (L : ℝ) [Fact (0 < L)]
    (j : ℕ) (u : PeriodL2 L) (x : ℝ) :
    L * ((2 / Real.pi) * ((2 * (L * x)) ^ (2 * j) *
      actualGapHeightE02_38 (periodRescaledPhysicalPotential L u) (L * x))) =
    L ^ (2 * j + 1) * ((2 * L / Real.pi) *
      ((2 * x) ^ (2 * j) * rescaledPeriodHeight L u x)) := by
  have hL : 0 < L := Fact.out
  rw [rescaledPeriodHeight_eq_unit, show 2 * (L * x) = L * (2 * x) by ring,
    mul_pow, pow_succ]
  field_simp [hL.ne']

/-- Spectral charge dilation on every physical L² field, even when the charge
is infinite. `G25_SL` is the actual earned `L*u(L·)` map in physical unit volume. -/
theorem G25_QENN_dilation (L : ℝ) [Fact (0 < L)] (j : ℕ) (u : PeriodL2 L) :
    QENN 1 j (G25_SL L u) = ENNReal.ofReal (L ^ (2 * j + 1)) * QENN L j u := by
  have hL : 0 < L := Fact.out
  let f : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal
    ((2 / Real.pi) * ((2 * t) ^ (2 * j) *
      actualGapHeightE02_38 (periodRescaledPhysicalPotential L u) t))
  have hf : Measurable f := by
    apply Measurable.ennreal_ofReal
    exact (continuous_const.mul (((continuous_const.mul continuous_id).pow _).mul
      (continuous_actualGapHeightE02_38 _))).measurable
  have hunit : QENN 1 j (G25_SL L u) = ∫⁻ t : ℝ, f t := by
    unfold QENN
    simp only [rescaledPeriodHeight_eq_unit, G25_SL_rescaled, one_mul, mul_one, div_one]
    rfl
  rw [hunit, G25_lintegral_dilate L hL f hf]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  unfold QENN
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro x
  dsimp only [f]
  rw [← ENNReal.ofReal_mul hL.le, ← ENNReal.ofReal_mul (pow_nonneg hL.le _),
    G25_chargeDensity_dilate]

end LiebLiniger.FixedPeriod.Conditional.Nls004
