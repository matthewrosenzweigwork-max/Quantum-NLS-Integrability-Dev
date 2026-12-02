/-
`LLFP-Q1-021` (general, contract-free core): "Finite-net upgrade to locally uniform Cauchy convergence".  Frozen source
`handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex` l.973-975.

For finite measures `mu` on `R` with `mu(R) <= M` and `eta > 0`, on `{ |Im zeta| >= eta }`:
* `|C_mu(zeta)| <= M/eta`                                        (`norm_cauchyTransform_le_of_mass`),
* resolvent difference identity: `|C_mu(zeta) - C_mu(w)| <= M |zeta - w| / eta^2`   (`norm_cauchyTransform_sub_le_of_mass`),
* `C_mu` is complex differentiable there with `|C_mu'(zeta)| <= M/eta^2`        (`cauchyTransform_deriv_of_mass`),
* if `mu_i -> nu` weakly along a filter and `mu_i(R) <= M` eventually, then `C_{mu_i} -> C_nu` uniformly on every compact `K` with
  `|Im| >= eta` on `K`, by a finite delta-net and the pointwise convergence of Q1-020 at the centers
  (`cauchyTransform_tendstoUniformlyOn_of_weak`), hence locally uniformly on `{Im zeta != 0}`
  (`cauchyTransform_tendstoLocallyUniformlyOn_of_weak`).
No contract field.
-/
import Mathlib
import LiebLiniger.FixedPeriod.Conditional.Q1020Core

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set Filter Metric
open scoped Topology ENNReal BoundedContinuousFunction

section Bounds

/-- The distance of `zeta` from the real axis is `|Im zeta|` (so "distance `>= eta` from `R`" means `eta <= |Im zeta|`). -/
theorem infDist_real_eq_abs_im (z : ℂ) : Metric.infDist z (Set.range ((↑) : ℝ → ℂ)) = |z.im| := by
  apply le_antisymm
  · have := Metric.infDist_le_dist_of_mem (x := z) (Set.mem_range_self (f := ((↑) : ℝ → ℂ)) z.re)
    refine this.trans_eq ?_
    rw [Complex.dist_eq]
    have : z - (z.re : ℂ) = (z.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [this]; simp
  · refine (Metric.le_infDist (Set.range_nonempty _)).2 ?_
    rintro _ ⟨r, rfl⟩
    rw [Complex.dist_eq]
    have := Complex.abs_im_le_norm (z - (r : ℂ))
    simpa using this

/-- Resolvent difference identity, quantitative: `|C(z) - C(w)| <= mu(R) |z-w| / (|Im z| |Im w|)`. -/
theorem norm_cauchyTransform_sub_le (μ : Measure ℝ) [IsFiniteMeasure μ] {z w : ℂ} (hz : z.im ≠ 0) (hw : w.im ≠ 0) :
    ‖cauchyTransform μ z - cauchyTransform μ w‖ ≤ μ.real univ * (‖z - w‖ / (|z.im| * |w.im|)) := by
  have h1 : Integrable (fun r : ℝ => (z - (r : ℂ))⁻¹) μ := (cauchyKernel z hz).integrable μ
  have h2 : Integrable (fun r : ℝ => (w - (r : ℂ))⁻¹) μ := (cauchyKernel w hw).integrable μ
  unfold cauchyTransform
  rw [← integral_sub h1 h2]
  have hb : ∀ r : ℝ, ‖(z - (r : ℂ))⁻¹ - (w - (r : ℂ))⁻¹‖ ≤ ‖z - w‖ / (|z.im| * |w.im|) := by
    intro r
    have hzr := cauchyKernel_ne_zero hz r
    have hwr := cauchyKernel_ne_zero hw r
    have key : (z - (r : ℂ))⁻¹ - (w - (r : ℂ))⁻¹ = (w - z) * ((z - (r : ℂ))⁻¹ * (w - (r : ℂ))⁻¹) := by
      field_simp
      ring
    rw [key, norm_mul, norm_mul, norm_sub_rev w z, div_eq_mul_inv, mul_inv]
    gcongr
    exacts [cauchyKernel_norm_le hz r, cauchyKernel_norm_le hw r]
  have := norm_integral_le_of_norm_le_const (μ := μ) (Filter.Eventually.of_forall hb)
  simpa [mul_comm] using this

/-- `|C_mu(z) - C_mu(w)| <= M |z-w| / eta^2` when `mu(R) <= M` and `|Im z|, |Im w| >= eta` (no connectedness is used: `z, w`
may lie in different half planes). -/
theorem norm_cauchyTransform_sub_le_of_mass (μ : Measure ℝ) [IsFiniteMeasure μ] {M η : ℝ} (hη : 0 < η)
    (hM : μ.real univ ≤ M) {z w : ℂ} (hz : η ≤ |z.im|) (hw : η ≤ |w.im|) :
    ‖cauchyTransform μ z - cauchyTransform μ w‖ ≤ M * ‖z - w‖ / η ^ 2 := by
  have hz0 : z.im ≠ 0 := fun h => by simp [h] at hz; linarith
  have hw0 : w.im ≠ 0 := fun h => by simp [h] at hw; linarith
  refine (norm_cauchyTransform_sub_le μ hz0 hw0).trans ?_
  have hm0 : 0 ≤ μ.real univ := measureReal_nonneg
  have hd : ‖z - w‖ / (|z.im| * |w.im|) ≤ ‖z - w‖ / η ^ 2 := by
    apply div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
    rw [sq]
    exact mul_le_mul hz hw hη.le (hη.le.trans hz)
  calc μ.real univ * (‖z - w‖ / (|z.im| * |w.im|)) ≤ μ.real univ * (‖z - w‖ / η ^ 2) :=
        mul_le_mul_of_nonneg_left hd hm0
    _ ≤ M * (‖z - w‖ / η ^ 2) := mul_le_mul_of_nonneg_right hM (by positivity)
    _ = M * ‖z - w‖ / η ^ 2 := by ring

/-- `|C_mu(z)| <= M/eta` when `mu(R) <= M` and `|Im z| >= eta`. -/
theorem norm_cauchyTransform_le_of_mass (μ : Measure ℝ) [IsFiniteMeasure μ] {M η : ℝ} (hη : 0 < η)
    (hM : μ.real univ ≤ M) {z : ℂ} (hz : η ≤ |z.im|) : ‖cauchyTransform μ z‖ ≤ M / η := by
  have hz0 : z.im ≠ 0 := fun h => by simp [h] at hz; linarith
  refine (norm_cauchyTransform_le μ hz0).trans ?_
  have hm0 : 0 ≤ μ.real univ := measureReal_nonneg
  calc μ.real univ * |z.im|⁻¹ ≤ μ.real univ * η⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ hη hz) hm0
    _ ≤ M * η⁻¹ := mul_le_mul_of_nonneg_right hM (inv_nonneg.2 hη.le)
    _ = M / η := by rw [div_eq_mul_inv]

end Bounds

section Derivative

/-- `C_mu` is complex differentiable at each nonreal point, with derivative `int -(z-r)^(-2) dmu(r)`. -/
theorem hasDerivAt_cauchyTransform (μ : Measure ℝ) [IsFiniteMeasure μ] {z : ℂ} (hz : z.im ≠ 0) :
    HasDerivAt (cauchyTransform μ) (∫ r : ℝ, -(((z - (r : ℂ)) ^ 2)⁻¹) ∂μ) z := by
  set s : ℝ := |z.im| / 2 with hs
  have hspos : 0 < s := by have := abs_pos.2 hz; positivity
  have hball : ∀ x ∈ ball z s, s < |x.im| := by
    intro x hx
    rw [mem_ball, Complex.dist_eq] at hx
    have h1 : |(z - x).im| ≤ ‖z - x‖ := Complex.abs_im_le_norm _
    rw [norm_sub_rev] at hx
    have h2 : |z.im| - |x.im| ≤ |(z - x).im| := by
      have := abs_sub_abs_le_abs_sub z.im x.im
      simpa using this
    linarith
  have hxne : ∀ x ∈ ball z s, x.im ≠ 0 := fun x hx h => by
    have := hball x hx; rw [h] at this; simp at this; linarith
  have hmeas : ∀ x ∈ ball z s, AEStronglyMeasurable (fun r : ℝ => (x - (r : ℂ))⁻¹) μ := fun x hx =>
    (cauchyKernel_continuous (hxne x hx)).aestronglyMeasurable
  have hF : ∀ᶠ x in 𝓝 z, AEStronglyMeasurable (fun r : ℝ => (x - (r : ℂ))⁻¹) μ :=
    Filter.eventually_of_mem (ball_mem_nhds z hspos) hmeas
  have hint : Integrable (fun r : ℝ => (z - (r : ℂ))⁻¹) μ := (cauchyKernel z hz).integrable μ
  have hcont' : Continuous fun r : ℝ => -(((z - (r : ℂ)) ^ 2)⁻¹) := by
    refine continuous_iff_continuousAt.2 fun r => ?_
    exact (((continuous_const.sub Complex.continuous_ofReal).pow 2).continuousAt.inv₀
      (pow_ne_zero 2 (cauchyKernel_ne_zero hz r))).neg
  have hbound : ∀ᵐ r : ℝ ∂μ, ∀ x ∈ ball z s, ‖-(((x - (r : ℂ)) ^ 2)⁻¹)‖ ≤ (s ^ 2)⁻¹ := by
    refine Filter.Eventually.of_forall fun r x hx => ?_
    rw [norm_neg, norm_inv, norm_pow]
    refine inv_anti₀ (by positivity) ?_
    apply pow_le_pow_left₀ hspos.le
    have := Complex.abs_im_le_norm (x - (r : ℂ))
    have h3 : |x.im| ≤ |(x - (r : ℂ)).im| := by simp
    linarith [hball x hx]
  have hdiff : ∀ᵐ r : ℝ ∂μ, ∀ x ∈ ball z s, HasDerivAt (fun y : ℂ => (y - (r : ℂ))⁻¹) (-(((x - (r : ℂ)) ^ 2)⁻¹)) x := by
    refine Filter.Eventually.of_forall fun r x hx => ?_
    have h := ((hasDerivAt_id x).sub_const (r : ℂ)).inv (cauchyKernel_ne_zero (hxne x hx) r)
    convert h using 1 <;> first | (funext y; simp) | simp [div_eq_mul_inv]
  have := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := fun (y : ℂ) (r : ℝ) => (y - (r : ℂ))⁻¹)
    (F' := fun (y : ℂ) (r : ℝ) => -(((y - (r : ℂ)) ^ 2)⁻¹)) (x₀ := z) (bound := fun _ => (s ^ 2)⁻¹) (ball_mem_nhds z hspos) hF hint
    hcont'.aestronglyMeasurable hbound (integrable_const _) hdiff).2
  exact this

/-- Local derivative bound: `|C_mu'(z)| <= mu(R)/|Im z|^2`; in particular `<= M/eta^2` on `{|Im z| >= eta}` when `mu(R) <= M`. -/
theorem norm_integral_cauchyDeriv_le (μ : Measure ℝ) [IsFiniteMeasure μ] {z : ℂ} (hz : z.im ≠ 0) :
    ‖∫ r : ℝ, -(((z - (r : ℂ)) ^ 2)⁻¹) ∂μ‖ ≤ μ.real univ * (|z.im| ^ 2)⁻¹ := by
  have hb : ∀ r : ℝ, ‖-(((z - (r : ℂ)) ^ 2)⁻¹)‖ ≤ (|z.im| ^ 2)⁻¹ := by
    intro r
    rw [norm_neg, norm_inv, norm_pow]
    refine inv_anti₀ (by have := abs_pos.2 hz; positivity) ?_
    apply pow_le_pow_left₀ (abs_nonneg _)
    have := Complex.abs_im_le_norm (z - (r : ℂ))
    simpa using this
  have := norm_integral_le_of_norm_le_const (μ := μ) (Filter.Eventually.of_forall hb)
  simpa [mul_comm] using this

/-- **Local derivative bound.**  If `mu(R) <= M` and `|Im z| >= eta > 0` then `C_mu` is complex differentiable at `z` with a
derivative of norm `<= M/eta^2`. -/
theorem cauchyTransform_deriv_of_mass (μ : Measure ℝ) [IsFiniteMeasure μ] {M η : ℝ} (hη : 0 < η)
    (hM : μ.real univ ≤ M) {z : ℂ} (hz : η ≤ |z.im|) :
    ∃ d : ℂ, HasDerivAt (cauchyTransform μ) d z ∧ ‖d‖ ≤ M / η ^ 2 := by
  have hz0 : z.im ≠ 0 := fun h => by simp [h] at hz; linarith
  refine ⟨_, hasDerivAt_cauchyTransform μ hz0, (norm_integral_cauchyDeriv_le μ hz0).trans ?_⟩
  have hm0 : 0 ≤ μ.real univ := measureReal_nonneg
  calc μ.real univ * (|z.im| ^ 2)⁻¹ ≤ μ.real univ * (η ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_left₀ hη.le hz 2)) hm0
    _ ≤ M * (η ^ 2)⁻¹ := mul_le_mul_of_nonneg_right hM (by positivity)
    _ = M / η ^ 2 := by rw [div_eq_mul_inv]

end Derivative

section Uniform

/-- **`LLFP-Q1-021` (general form).**  Finite measures `mu_i -> nu` weakly along `l` with `mu_i(R) <= M` eventually.  Then on
every compact `K` with `|Im z| >= eta > 0` on `K`, `C_{mu_i} -> C_nu` uniformly (finite delta-net + pointwise convergence at the
centers + the resolvent-difference equicontinuity of `C_{mu_i}` and `C_nu`). -/
theorem cauchyTransform_tendstoUniformlyOn_of_weak {ι : Type*} {l : Filter ι} {μ : ι → FiniteMeasure ℝ} {ν : FiniteMeasure ℝ}
    (hμ : Tendsto μ l (𝓝 ν)) {M : ℝ} (hM : ∀ᶠ i in l, (μ i : Measure ℝ).real univ ≤ M)
    {K : Set ℂ} (hK : IsCompact K) {η : ℝ} (hη : 0 < η) (hKη : ∀ z ∈ K, η ≤ |z.im|) :
    TendstoUniformlyOn (fun i z => cauchyTransform (μ i : Measure ℝ) z) (cauchyTransform (ν : Measure ℝ)) l K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hz0 : ∀ z ∈ K, z.im ≠ 0 := fun z hz h => by
    have := hKη z hz; rw [h] at this; simp at this; linarith
  set A : ℝ := max M 0 + (ν : Measure ℝ).real univ with hA
  have hνm : 0 ≤ (ν : Measure ℝ).real univ := measureReal_nonneg
  have hA0 : 0 ≤ A := add_nonneg (le_max_right _ _) hνm
  set δ : ℝ := ε * η ^ 2 / (3 * (A + 1)) with hδ
  have hδpos : 0 < δ := by positivity
  obtain ⟨t, htK, htfin, hcover⟩ := hK.finite_cover_balls hδpos
  have hcent : ∀ᶠ i in l, ∀ c ∈ t, dist (cauchyTransform (ν : Measure ℝ) c) (cauchyTransform (μ i : Measure ℝ) c) < ε / 3 := by
    rw [Filter.eventually_all_finite htfin]
    intro c hc
    have h := cauchyTransform_tendsto_of_weak' hμ (hz0 c (htK hc))
    exact (Metric.tendsto_nhds.1 h (ε / 3) (by positivity)).mono fun i hi => by rwa [dist_comm]
  -- Lipschitz constant bound: `A / eta^2 * delta <= eps / 3`
  have hLδ : A / η ^ 2 * δ ≤ ε / 3 := by
    have : A / η ^ 2 * δ = ε / 3 * (A / (A + 1)) := by
      rw [hδ]; field_simp
    rw [this]
    have : A / (A + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    nlinarith [hε]
  filter_upwards [hcent, hM] with i hi hiM
  intro z hz
  obtain ⟨c, hc, hzc⟩ := Set.mem_iUnion₂.1 (hcover hz)
  have hcK := htK hc
  have hzc' : ‖z - c‖ < δ := by rwa [mem_ball, Complex.dist_eq] at hzc
  have hmax : (μ i : Measure ℝ).real univ ≤ A := by
    calc (μ i : Measure ℝ).real univ ≤ max M 0 := hiM.trans (le_max_left _ _)
      _ ≤ A := by rw [hA]; linarith
  have hνA : (ν : Measure ℝ).real univ ≤ A := by rw [hA]; linarith [le_max_right M 0]
  have e1 := norm_cauchyTransform_sub_le_of_mass (μ i : Measure ℝ) hη hmax (hKη c hcK) (hKη z hz)
  have hL : A * ‖z - c‖ / η ^ 2 ≤ ε / 3 := by
    calc A * ‖z - c‖ / η ^ 2 = A / η ^ 2 * ‖z - c‖ := by ring
      _ ≤ A / η ^ 2 * δ := mul_le_mul_of_nonneg_left hzc'.le (by positivity)
      _ ≤ ε / 3 := hLδ
  have hL' : A * ‖c - z‖ / η ^ 2 ≤ ε / 3 := by rwa [norm_sub_rev]
  have e2 := hi c hc
  rw [dist_eq_norm] at e2 ⊢
  calc ‖cauchyTransform (ν : Measure ℝ) z - cauchyTransform (μ i : Measure ℝ) z‖
      = ‖(cauchyTransform (ν : Measure ℝ) z - cauchyTransform (ν : Measure ℝ) c)
          + (cauchyTransform (ν : Measure ℝ) c - cauchyTransform (μ i : Measure ℝ) c)
          + (cauchyTransform (μ i : Measure ℝ) c - cauchyTransform (μ i : Measure ℝ) z)‖ := by congr 1; ring
    _ ≤ ‖cauchyTransform (ν : Measure ℝ) z - cauchyTransform (ν : Measure ℝ) c‖
          + ‖cauchyTransform (ν : Measure ℝ) c - cauchyTransform (μ i : Measure ℝ) c‖
          + ‖cauchyTransform (μ i : Measure ℝ) c - cauchyTransform (μ i : Measure ℝ) z‖ :=
        (norm_add₃_le)
    _ < ε := by
        have e3' : ‖cauchyTransform (ν : Measure ℝ) z - cauchyTransform (ν : Measure ℝ) c‖ ≤ ε / 3 := by
          have := norm_cauchyTransform_sub_le_of_mass (ν : Measure ℝ) hη hνA (hKη z hz) (hKη c hcK)
          exact this.trans hL
        have e1' : ‖cauchyTransform (μ i : Measure ℝ) c - cauchyTransform (μ i : Measure ℝ) z‖ ≤ ε / 3 :=
          e1.trans hL'
        linarith

/-- **`LLFP-Q1-021` (general form), locally uniform on `{Im z != 0}`** (the shape of the record's proposed declaration). -/
theorem cauchyTransform_tendstoLocallyUniformlyOn_of_weak {ι : Type*} {l : Filter ι} {μ : ι → FiniteMeasure ℝ}
    {ν : FiniteMeasure ℝ} (hμ : Tendsto μ l (𝓝 ν)) {M : ℝ} (hM : ∀ᶠ i in l, (μ i : Measure ℝ).real univ ≤ M) :
    TendstoLocallyUniformlyOn (fun i z => cauchyTransform (μ i : Measure ℝ) z) (cauchyTransform (ν : Measure ℝ)) l
      {z : ℂ | z.im ≠ 0} := by
  have hopen : IsOpen {z : ℂ | z.im ≠ 0} :=
    (isClosed_eq Complex.continuous_im continuous_const).isOpen_compl
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hopen]
  intro K hKs hK
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact tendstoUniformlyOn_empty
  obtain ⟨z0, hz0, hmin⟩ := hK.exists_isMinOn hne (continuous_abs.comp Complex.continuous_im).continuousOn
  have hpos : 0 < |z0.im| := abs_pos.2 (hKs hz0)
  exact cauchyTransform_tendstoUniformlyOn_of_weak hμ hM hK hpos fun z hz => hmin hz

end Uniform

end LiebLiniger.FixedPeriod.Conditional
