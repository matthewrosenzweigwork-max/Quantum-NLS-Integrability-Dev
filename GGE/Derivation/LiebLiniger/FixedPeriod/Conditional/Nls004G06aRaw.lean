import LiebLiniger.FixedPeriod.Conditional.Nls004G05Convergence
import NlsGge.Hierarchy.FullEnergyExistenceW01_38

/-!
# NLS-004 G06a: finite-plane raw integrability, positivity and probability (SUPPORT-ONLY)

Geometric twins of `integrable_exp_neg_fullEnergy38` / `partition38_pos_le`, for the frozen
`geomEnergy` of `Nls004G05Defs`. `planeVolume N` is literally `Measure.pi (fun _ => volume)` on
`Fin (2*N+1) → ℂ`. The comparison majorant is the product Gaussian with equal rates `lo`
(from `geomEnergy_ge_lower_mass`). The clause `∫ f_N dγ = Z_N(V)` of G06 needs G04 and is out of scope.
No hypothesis is added; `N = 0` is covered.
-/

set_option autoImplicit false
noncomputable section

namespace LiebLiniger.FixedPeriod.Conditional.Nls004

open NlsGge NlsGge.Pilot NlsGge.Measure MeasureTheory

/-- The original plane raw integral `∫ exp(-E_V) d(planeVolume N)`. -/
def rawZ (b : ℝ) (c : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∫ z : FourierPlane N, Real.exp (-(geomEnergy b c N z)) ∂(planeVolume N)

/-- The raw physical law `exp(-E_V) / rawZ` on the finite plane. -/
def nuN (b : ℝ) (c : ℕ → ℝ) (N : ℕ) : MeasureTheory.Measure (FourierPlane N) :=
  (planeVolume N).withDensity
    (fun z => ENNReal.ofReal (Real.exp (-(geomEnergy b c N z)) / rawZ b c N))

theorem rawZ_def (b : ℝ) (c : ℕ → ℝ) (N : ℕ) :
    rawZ b c N = ∫ z : FourierPlane N, Real.exp (-(geomEnergy b c N z)) ∂(planeVolume N) := rfl

theorem nuN_def (b : ℝ) (c : ℕ → ℝ) (N : ℕ) :
    nuN b c N = (planeVolume N).withDensity
      (fun z => ENNReal.ofReal (Real.exp (-(geomEnergy b c N z)) / rawZ b c N)) := rfl

/-- Pointwise Gaussian majorant `exp(-E_V) ≤ ∏ᵢ exp(-lo ‖zᵢ‖²)`. -/
theorem exp_neg_geomEnergy_le (lo up b : ℝ) (hb : 0 < b) (hlo : 0 < lo) (hlu : lo ≤ up)
    (d : BoundedCoefficients lo up) (N : ℕ) (z : FourierPlane N) :
    Real.exp (-(geomEnergy b d.val N z)) ≤ ∏ i, Real.exp (-lo * ‖z i‖ ^ 2) := by
  rw [← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  have := geomEnergy_ge_lower_mass lo up b hb hlo hlu d N z
  rw [Finset.mul_sum] at this
  simp only [neg_mul, Finset.sum_neg_distrib]
  linarith

/-- (G06a.1) Integrability of the geometric Boltzmann factor on every finite plane. -/
theorem integrable_exp_neg_geomEnergy (lo up b : ℝ) (hb : 0 < b) (hlo : 0 < lo) (hlu : lo ≤ up)
    (d : BoundedCoefficients lo up) (N : ℕ) :
    Integrable (fun z : FourierPlane N => Real.exp (-(geomEnergy b d.val N z))) (planeVolume N) := by
  have hdom : Integrable (fun z : FourierPlane N => ∏ i, Real.exp (-lo * ‖z i‖ ^ 2))
      (planeVolume N) :=
    Integrable.fintype_prod (fun _ => integrable_complexGaussianKernel lo hlo)
  refine hdom.mono' ?_ (Filter.Eventually.of_forall fun z => ?_)
  · exact (Real.continuous_exp.comp
      (continuous_geomEnergy lo up b hb hlo hlu d N).neg).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact exp_neg_geomEnergy_le lo up b hb hlo hlu d N z

/-- (G06a.2) Positivity of the raw normalizer. -/
theorem rawZ_pos (lo up b : ℝ) (hb : 0 < b) (hlo : 0 < lo) (hlu : lo ≤ up)
    (d : BoundedCoefficients lo up) (N : ℕ) : 0 < rawZ b d.val N := by
  have : NeZero (planeVolume N) := by unfold planeVolume; infer_instance
  exact integral_exp_pos (integrable_exp_neg_geomEnergy lo up b hb hlo hlu d N)

/-- (G06a.3) `rawZ ≤ (π/lo)^(2N+1)`. -/
theorem rawZ_le (lo up b : ℝ) (hb : 0 < b) (hlo : 0 < lo) (hlu : lo ≤ up)
    (d : BoundedCoefficients lo up) (N : ℕ) :
    rawZ b d.val N ≤ (Real.pi / lo) ^ (2 * N + 1) := by
  calc rawZ b d.val N
      ≤ ∫ z : FourierPlane N, ∏ i, Real.exp (-lo * ‖z i‖ ^ 2) ∂(planeVolume N) :=
        integral_mono (integrable_exp_neg_geomEnergy lo up b hb hlo hlu d N)
          (Integrable.fintype_prod (fun _ => integrable_complexGaussianKernel lo hlo))
          (fun z => exp_neg_geomEnergy_le lo up b hb hlo hlu d N z)
    _ = ∏ _i : Fin (2 * N + 1), (Real.pi / lo) := by
        unfold planeVolume
        rw [integral_fintype_prod_eq_prod (fun _ (w : ℂ) => Real.exp (-lo * ‖w‖ ^ 2)),
          integral_complexGaussianKernel lo hlo]
    _ = (Real.pi / lo) ^ (2 * N + 1) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- (G06a.4) The raw physical law is a probability measure. -/
theorem isProbabilityMeasure_nuN (lo up b : ℝ) (hb : 0 < b) (hlo : 0 < lo) (hlu : lo ≤ up)
    (d : BoundedCoefficients lo up) (N : ℕ) : IsProbabilityMeasure (nuN b d.val N) := by
  have hint := integrable_exp_neg_geomEnergy lo up b hb hlo hlu d N
  have hpos := rawZ_pos lo up b hb hlo hlu d N
  refine ⟨?_⟩
  rw [nuN, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint' : Integrable (fun z : FourierPlane N =>
      Real.exp (-(geomEnergy b d.val N z)) / rawZ b d.val N) (planeVolume N) :=
    hint.div_const _
  rw [← ofReal_integral_eq_lintegral_ofReal hint'
    (Filter.Eventually.of_forall fun z => div_nonneg (Real.exp_pos _).le hpos.le)]
  rw [integral_div, ← rawZ_def, div_self hpos.ne']
  simp

end LiebLiniger.FixedPeriod.Conditional.Nls004

end
