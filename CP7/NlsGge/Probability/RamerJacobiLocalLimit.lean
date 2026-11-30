import NlsGge.Probability.RamerJacobiLimits
import NlsGge.Probability.RamerJacobiInjectivity
import NlsGge.Probability.RamerJacobiMeasureBound
import NlsGge.Probability.RamerJacobiDensity

/-!
# The local Fatou bound for H-C¹ Ramer transforms

The finite Jacobi identity, eventual injectivity on an actual ambient ball,
and the projection-divergence subsequence give measure domination. Positivity
then yields local null-preimage preservation. This is the forward inequality;
the inverse inequality and reciprocal cancellation are required for equality.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

namespace NlsGge.Probability.RamerJacobiLocalLimit
open NlsGge.Analysis.RegularizedDeterminant RamerJacobiProjection RamerJacobiBasis

local instance cmComplete
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (γ : Measure E) [IsGaussian γ] :
    CompleteSpace (CameronMartinSpace γ) := by
  change CompleteSpace
    (Submodule.span ℝ (Set.range (gaussianDualToL2 γ))).topologicalClosure
  infer_instance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] (γ : Measure E) [IsGaussian γ]

/-- The actual finite transforms converge at each original ambient point. -/
theorem tendsto_sectionTransform (b : RamerJacobiProbe.RamerProjectionBasis γ)
    (K : E → CameronMartinSpace γ) (x : E) :
    Tendsto (fun n => RamerJacobiFiniteChange.sectionTransform γ
      (fun j : ↥(b.section γ n) => b.basis j) K x) atTop
      (𝓝 (x + cameronMartinInclusion γ (K x))) := by
  have hp : Tendsto (fun n => basisProjection γ b n (K x)) atTop (𝓝 (K x)) := by
    simpa only [basisProjection_apply] using b.tendsto_sum_repr γ (K x)
  exact tendsto_const_nhds.add (((cameronMartinInclusion γ).continuous.tendsto _).comp hp)

/-- Fatou gives the local weighted-test inequality from the exact source
projection limits and the genuine finite Jacobi formula. -/
theorem lintegral_mul_jacobian_le
    (hcenter : ∀ ell : E →L[ℝ] ℝ, (∫ x, ell x ∂γ) = 0)
    (b : RamerJacobiProbe.RamerProjectionBasis γ)
    {K : E → CameronMartinSpace γ}
    {D : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ)}
    (hK : Continuous K)
    (hD : ∀ x, HasFDerivAt
      (fun h : CameronMartinSpace γ => K (x + cameronMartinInclusion γ h))
      (HilbertSchmidt.toCLM (D x)) 0) (hDc : Continuous D)
    {U : Set E} (hU : IsOpen U)
    (hi : ∀ᶠ n : ℕ in atTop, InjOn (RamerJacobiFiniteChange.sectionTransform γ
      (fun j : ↥(b.section γ n) => b.basis j) K) U)
    {d : E → ℝ} (hd : RamerJacobiProbe.LocalGaussianDivergence γ K D univ d)
    (F : E → ℝ) (hF : Continuous F) :
    (∫⁻ x in U, ENNReal.ofReal (F (x + cameronMartinInclusion γ (K x))) *
      ENNReal.ofReal (|det2 (D x)| * Real.exp (-d x - cameronMartinNormSq γ (K x) / 2)) ∂γ) ≤
      ∫⁻ y, ENNReal.ofReal (F y) ∂γ := by
  obtain ⟨ns, hns, hn⟩ := (hd.2 U hU (subset_univ U) b).2.1
  let f : ℕ → E → ℝ≥0∞ := fun n x =>
    ENNReal.ofReal (F (RamerJacobiFiniteChange.sectionTransform γ
      (fun j : ↥(b.section γ n) => b.basis j) K x)) *
    ENNReal.ofReal (RamerJacobiFiniteChange.sectionJacobian γ
      (fun j : ↥(b.section γ n) => b.basis j)
      (fun j : ↥(b.section γ n) => b.dual j) K D x)
  have hm : ∀ n, Measurable (f n) := by
    intro n
    have hc : Continuous (RamerJacobiFiniteChange.sectionTransform γ
        (fun j : ↥(b.section γ n) => b.basis j) K) :=
      continuous_id.add ((cameronMartinInclusion γ).continuous.comp
        ((basisProjection γ b n).continuous.comp hK))
    exact ((hF.comp hc).measurable.ennreal_ofReal).mul
      (RamerJacobiFiniteChange.continuous_sectionJacobian γ _ _ hK hDc).measurable.ennreal_ofReal
  have hlim : ∀ᵐ x ∂γ.restrict U,
      Tendsto (fun k => f (ns k) x) atTop
        (𝓝 (ENNReal.ofReal (F (x + cameronMartinInclusion γ (K x))) *
          ENNReal.ofReal (|det2 (D x)| * Real.exp (-d x - cameronMartinNormSq γ (K x) / 2)))) := by
    filter_upwards [hn] with x hx
    exact ENNReal.Tendsto.mul
      (ENNReal.tendsto_ofReal ((hF.tendsto _).comp
        ((tendsto_sectionTransform γ b K x).comp hns.tendsto_atTop)))
      (Or.inr ENNReal.ofReal_ne_top)
      (ENNReal.tendsto_ofReal (RamerJacobiLimits.tendsto_sectionJacobian γ b K D d hns x hx))
      (Or.inr ENNReal.ofReal_ne_top)
  have hb : ∀ᶠ k : ℕ in atTop,
      (∫⁻ x in U, f (ns k) x ∂γ) ≤ ∫⁻ y, ENNReal.ofReal (F y) ∂γ := by
    filter_upwards [hns.tendsto_atTop.eventually hi] with k hk
    have he : Orthonormal ℝ (fun j : ↥(b.section γ (ns k)) => b.basis j) :=
      b.basis.orthonormal.comp _ Subtype.val_injective
    dsimp only [f]
    rw [← RamerJacobiFiniteChange.lintegral_image_sectionTransform γ hcenter
      he
      (fun j : ↥(b.section γ (ns k)) => b.dual_eq j) hK hD hDc U hU.measurableSet hk
      (fun y => ENNReal.ofReal (F y)) hF.measurable.ennreal_ofReal]
    simpa only [Measure.restrict_univ] using
      (lintegral_mono_set (μ := γ) (f := fun y => ENNReal.ofReal (F y))
        (subset_univ (RamerJacobiFiniteChange.sectionTransform γ
          (fun j : ↥(b.section γ (ns k)) => b.basis j) K '' U)))
  calc
    _ = ∫⁻ x in U, liminf (fun k => f (ns k) x) atTop ∂γ :=
      lintegral_congr_ae (hlim.mono fun x hx => hx.liminf_eq.symm)
    _ ≤ liminf (fun k => ∫⁻ x in U, f (ns k) x ∂γ) atTop :=
      lintegral_liminf_le (fun k => hm (ns k))
    _ ≤ _ := liminf_le_of_frequently_le' hb.frequently

/-- The local weighted pushforward is dominated by the original Gaussian.
No quasi-invariance assumption enters this conclusion. -/
theorem map_withDensity_restrict_le
    (hcenter : ∀ ell : E →L[ℝ] ℝ, (∫ x, ell x ∂γ) = 0)
    (b : RamerJacobiProbe.RamerProjectionBasis γ)
    {K : E → CameronMartinSpace γ}
    {D : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ)}
    (hK : Continuous K)
    (hD : ∀ x, HasFDerivAt
      (fun h : CameronMartinSpace γ => K (x + cameronMartinInclusion γ h))
      (HilbertSchmidt.toCLM (D x)) 0) (hDc : Continuous D)
    {U : Set E} (hU : IsOpen U)
    (hi : ∀ᶠ n : ℕ in atTop, InjOn (RamerJacobiFiniteChange.sectionTransform γ
      (fun j : ↥(b.section γ n) => b.basis j) K) U)
    {d : E → ℝ} (hdm : Measurable d)
    (hd : RamerJacobiProbe.LocalGaussianDivergence γ K D univ d) :
    Measure.map (fun x => x + cameronMartinInclusion γ (K x))
      ((γ.restrict U).withDensity (fun x => ENNReal.ofReal
        (|det2 (D x)| * Real.exp (-d x - cameronMartinNormSq γ (K x) / 2)))) ≤ γ := by
  have hJ : Measurable (fun x => ENNReal.ofReal
      (|det2 (D x)| * Real.exp (-d x - cameronMartinNormSq γ (K x) / 2))) := by
    exact ((continuous_det2.comp hDc).abs.measurable.mul
      (Real.measurable_exp.comp (hdm.neg.sub ((hK.norm.pow 2).div_const 2).measurable))).ennreal_ofReal
  apply RamerJacobiMeasureBound.le_of_lintegral_bounded_continuous γ
  intro F hF _ _
  have hT : Measurable (fun x => x + cameronMartinInclusion γ (K x)) :=
    (continuous_id.add ((cameronMartinInclusion γ).continuous.comp hK)).measurable
  rw [lintegral_map hF.measurable.ennreal_ofReal hT]
  have heq := lintegral_withDensity_eq_lintegral_mul (γ.restrict U) hJ
    (hF.measurable.ennreal_ofReal.comp hT)
  simp only [Function.comp_def] at heq
  rw [heq]
  have hh := lintegral_mul_jacobian_le γ hcenter b hK hD hDc hU hi hd F hF
  simpa only [Function.comp_def, Pi.mul_apply, mul_comm] using hh

/-- Local lower bounds and null-preimage preservation follow from the actual
finite approximations. The pointwise invertibility is exactly the root premise. -/
theorem exists_local_lower_bound
    (hcenter : ∀ ell : E →L[ℝ] ℝ, (∫ x, ell x ∂γ) = 0)
    (T : E ≃ₜ E) {K : E → CameronMartinSpace γ}
    {D : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ)}
    (hT : ∀ x, T x = x + cameronMartinInclusion γ (K x))
    (hK : Continuous K)
    (hD : ∀ x, HasFDerivAt
      (fun h : CameronMartinSpace γ => K (x + cameronMartinInclusion γ h))
      (HilbertSchmidt.toCLM (D x)) 0) (hDc : Continuous D)
    (hinv : ∀ x, IsUnit (1 + HilbertSchmidt.toCLM (D x)))
    {d : E → ℝ} (hdm : Measurable d)
    (hd : RamerJacobiProbe.LocalGaussianDivergence γ K D univ d) (x₀ : E) :
    ∃ U : Set E, IsOpen U ∧ x₀ ∈ U ∧
      (∀ A : Set E, (∫⁻ x in U ∩ T ⁻¹' A, ENNReal.ofReal
        (|det2 (D x)| * Real.exp (-d x - cameronMartinNormSq γ (K x) / 2)) ∂γ) ≤ γ A) ∧
      (∀ N : Set E, γ N = 0 → γ (U ∩ T ⁻¹' N) = 0) := by
  obtain ⟨b⟩ := hd.1
  obtain ⟨r, hr, hi⟩ := RamerJacobiInjectivity.eventually_injOn_sectionTransform γ b hD hDc x₀ (hinv x₀)
  let U := Metric.ball x₀ r
  let J : E → ℝ≥0∞ := fun x => ENNReal.ofReal
    (|det2 (D x)| * Real.exp (-d x - cameronMartinNormSq γ (K x) / 2))
  have hU : IsOpen U := Metric.isOpen_ball
  have hle : Measure.map T ((γ.restrict U).withDensity J) ≤ γ := by
    have hh := map_withDensity_restrict_le γ hcenter b hK hD hDc hU hi hdm hd
    have he : (fun x => x + cameronMartinInclusion γ (K x)) = T := funext fun x => (hT x).symm
    rwa [he] at hh
  have hJ : Measurable J := by
    exact ((continuous_det2.comp hDc).abs.measurable.mul
      (Real.measurable_exp.comp (hdm.neg.sub ((hK.norm.pow 2).div_const 2).measurable))).ennreal_ofReal
  have hform : ∀ A : Set E, MeasurableSet A → (∫⁻ x in U ∩ T ⁻¹' A, J x ∂γ) ≤ γ A := by
    intro A hA
    have hh := hle A
    rw [Measure.map_apply T.continuous.measurable hA,
      withDensity_apply _ (T.continuous.measurable hA),
      Measure.restrict_restrict (T.continuous.measurable hA), inter_comm] at hh
    exact hh
  refine ⟨U, hU, Metric.mem_ball_self hr, fun A => ?_, fun N hN => ?_⟩
  · calc
      _ ≤ ∫⁻ x in U ∩ T ⁻¹' toMeasurable γ A, J x ∂γ :=
        lintegral_mono_set (inter_subset_inter_right _ (preimage_mono (subset_toMeasurable γ A)))
      _ ≤ γ (toMeasurable γ A) := hform _ (measurableSet_toMeasurable γ A)
      _ = γ A := measure_toMeasurable A
  · let N' := toMeasurable γ N
    have hN' : γ N' = 0 := by simpa only [N', measure_toMeasurable] using hN
    have hm : MeasurableSet (U ∩ T ⁻¹' N') := hU.measurableSet.inter
      (T.continuous.measurable (measurableSet_toMeasurable γ N))
    have h0 : (∫⁻ x in U ∩ T ⁻¹' N', J x ∂γ) = 0 :=
      nonpos_iff_eq_zero.mp ((hform N' (measurableSet_toMeasurable γ N)).trans_eq hN')
    have hae := (lintegral_eq_zero_iff' hJ.aemeasurable.restrict).mp h0
    have hh : γ (U ∩ T ⁻¹' N') = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      have he := (ae_restrict_iff' hm).mp hae
      filter_upwards [he] with x hx hxN
      have hz := hx hxN
      have hp := RamerJacobiProbe.ramer_jacobian_pos γ K D d hinv x
      exact (ne_of_gt (ENNReal.ofReal_pos.mpr hp)) hz
    exact measure_mono_null
      (inter_subset_inter_right _ (preimage_mono (subset_toMeasurable γ N))) hh

end NlsGge.Probability.RamerJacobiLocalLimit
