import NlsGge.Probability.RamerJacobiSmoothing
import NlsGge.Probability.RamerJacobiBasis
import NlsGge.Probability.RamerJacobiGluing

/-!
# Hilbert--Schmidt product derivatives for Banach H-C¹ localization

All rank-one operators are packaged after their finite energy is proved. The
cutoff construction uses the canonical Cameron--Martin space of the same law.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace NlsGge.Probability.RamerJacobiLocalization

open NlsGge.Analysis.RegularizedDeterminant

section RankOne
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Real Parseval for an actual bounded functional. -/
theorem hasSum_functional_sq (a : H →L[ℝ] ℝ) :
    HasSum (fun i => a (basis H i) ^ 2) (‖a‖ ^ 2) := by
  let v : H := (InnerProductSpace.toDual ℝ H).symm a
  have hs := (basis H).hasSum_inner_mul_inner v v
  have heq (i : basisIndex H) :
      inner ℝ v (basis H i) * inner ℝ (basis H i) v = a (basis H i) ^ 2 := by
    have ha : inner ℝ v (basis H i) = a (basis H i) :=
      InnerProductSpace.toDual_symm_apply
    rw [real_inner_comm v (basis H i), ha]
    ring
  have hv : inner ℝ v v = ‖a‖ ^ 2 := by
    rw [real_inner_self_eq_norm_sq]
    exact congrArg (fun t : ℝ => t ^ 2) ((InnerProductSpace.toDual ℝ H).symm.norm_map a)
  simpa only [heq, hv] using hs

/-- A functional has finite-dimensional codomain, so finite HS energy. -/
def functionalHS (a : H →L[ℝ] ℝ) : HilbertSchmidt H ℝ :=
  HilbertSchmidt.ofCLM a (isHilbertSchmidt_of_finiteCodomain a)

theorem norm_functionalHS (a : H →L[ℝ] ℝ) : ‖functionalHS a‖ = ‖a‖ := by
  have hs := HilbertSchmidt.hasSum_columns_sq (functionalHS a)
  have heq (i : basisIndex H) :
      ‖HilbertSchmidt.toCLM (functionalHS a) (basis H i)‖ ^ 2 = a (basis H i) ^ 2 := by
    change ‖a (basis H i)‖ ^ 2 = _
    rw [Real.norm_eq_abs, sq_abs]
  have hs' : HasSum (fun i => a (basis H i) ^ 2) (‖functionalHS a‖ ^ 2) := by
    simpa only [heq] using hs
  have he := hs'.unique (hasSum_functional_sq a)
  exact (sq_eq_sq₀ (norm_nonneg _) (ContinuousLinearMap.opNorm_nonneg a)).mp he

/-- The rank-one map h ↦ a(h) v, in the genuine HS norm. -/
def rankOneHS (v : H) (a : H →L[ℝ] ℝ) : HilbertSchmidt H H :=
  HilbertSchmidt.postcompose (ContinuousLinearMap.toSpanSingleton ℝ v) (functionalHS a)

theorem rankOneHS_apply (v : H) (a : H →L[ℝ] ℝ) (h : H) :
    HilbertSchmidt.toCLM (rankOneHS v a) h = a h • v := rfl

theorem norm_rankOneHS_le (v : H) (a : H →L[ℝ] ℝ) :
    ‖rankOneHS v a‖ ≤ ‖v‖ * ‖a‖ := by
  exact (HilbertSchmidt.norm_postcompose_le _ _).trans_eq (by
    rw [ContinuousLinearMap.norm_toSpanSingleton, norm_functionalHS])

/-- Algebraic bilinearity is proved on the actual operators. -/
def rankOneHSLinear : H →ₗ[ℝ] (H →L[ℝ] ℝ) →ₗ[ℝ] HilbertSchmidt H H :=
  LinearMap.mk₂ ℝ rankOneHS
    (fun v w a => by
      apply HilbertSchmidt.ext; intro h
      simp only [rankOneHS_apply, HilbertSchmidt.toCLM_add, add_apply, smul_add])
    (fun c v a => by
      apply HilbertSchmidt.ext; intro h
      simp only [rankOneHS_apply, HilbertSchmidt.toCLM_smul, smul_apply]
      exact smul_comm _ _ _)
    (fun v a b => by
      apply HilbertSchmidt.ext; intro h
      simp only [rankOneHS_apply, HilbertSchmidt.toCLM_add, add_apply, add_smul])
    (fun c v a => by
      apply HilbertSchmidt.ext; intro h
      simp only [rankOneHS_apply, HilbertSchmidt.toCLM_smul, smul_apply, smul_eq_mul, mul_smul])

def rankOneHSBilinear : H →L[ℝ] (H →L[ℝ] ℝ) →L[ℝ] HilbertSchmidt H H :=
  rankOneHSLinear.mkContinuous₂ 1 (fun v a => by
    change ‖rankOneHS v a‖ ≤ 1 * ‖v‖ * ‖a‖
    rw [one_mul]
    exact norm_rankOneHS_le v a)

theorem continuous_rankOneHS {X : Type*} [TopologicalSpace X]
    {v : X → H} {a : X → (H →L[ℝ] ℝ)} (hv : Continuous v) (ha : Continuous a) :
    Continuous (fun x => rankOneHS (v x) (a x)) :=
  (rankOneHSBilinear.continuous.comp hv).clm_apply ha

end RankOne

section Localization
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] (γ : Measure E) [IsGaussian γ]

local instance cmComplete : CompleteSpace (CameronMartinSpace γ) := by
  change CompleteSpace
    (Submodule.span ℝ (Set.range (gaussianDualToL2 γ))).topologicalClosure
  infer_instance

/-- The actual HS product derivative, including its rank-one term. -/
def cutoffDerivative (χ : E → ℝ)
    (A : E → (CameronMartinSpace γ →L[ℝ] ℝ))
    (K : E → CameronMartinSpace γ)
    (D : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ)) (x : E) :
    HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ) :=
  χ x • D x + rankOneHS (K x) (A x)

theorem hasFDerivAt_cutoff_product {χ : E → ℝ}
    {A : E → (CameronMartinSpace γ →L[ℝ] ℝ)}
    {K : E → CameronMartinSpace γ}
    {D : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ)}
    (hχ : ∀ x, HasFDerivAt (fun h : CameronMartinSpace γ =>
      χ (x + cameronMartinInclusion γ h)) (A x) 0)
    (hD : ∀ x, HasFDerivAt (fun h : CameronMartinSpace γ =>
      K (x + cameronMartinInclusion γ h)) (HilbertSchmidt.toCLM (D x)) 0) (x : E) :
    HasFDerivAt (fun h : CameronMartinSpace γ =>
      χ (x + cameronMartinInclusion γ h) • K (x + cameronMartinInclusion γ h))
      (HilbertSchmidt.toCLM (cutoffDerivative γ χ A K D x)) 0 := by
  change HasFDerivAt (fun h : CameronMartinSpace γ =>
      χ (x + cameronMartinInclusion γ h) • K (x + cameronMartinInclusion γ h))
    (χ x • HilbertSchmidt.toCLM (D x) + (A x).smulRight (K x)) 0
  convert! (hχ x).smul (hD x) using 1
  simp only [map_zero, add_zero]

omit [CompleteSpace E] [SecondCountableTopology E] in
theorem continuous_cutoffDerivative {χ : E → ℝ}
    {A : E → (CameronMartinSpace γ →L[ℝ] ℝ)}
    {K : E → CameronMartinSpace γ}
    {D : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ)}
    (hχ : Continuous χ) (hA : Continuous A) (hK : Continuous K) (hD : Continuous D) :
    Continuous (cutoffDerivative γ χ A K D) :=
  (hχ.smul hD).add (continuous_rankOneHS hK hA)

/-- Exact vanishing on an ambient neighborhood forces the ACTUAL H derivative
of the cutoff to vanish. No derivative-support premise is assumed. -/
theorem cutoff_hDerivative_eq_zero_off_larger_ball {χ : E → ℝ}
    {A : E → (CameronMartinSpace γ →L[ℝ] ℝ)}
    {x₀ x : E} {r : ℝ} (hr : 0 < r)
    (hχ0 : EqOn χ (fun _ => 0) (Metric.ball x₀ (2 * r))ᶜ)
    (hχD : ∀ y, HasFDerivAt (fun h : CameronMartinSpace γ =>
      χ (y + cameronMartinInclusion γ h)) (A y) 0)
    (hx : x ∉ Metric.ball x₀ (3 * r)) : A x = 0 := by
  have hxU : 2 * r < dist x x₀ := by
    have hx' : 3 * r ≤ dist x x₀ := not_lt.mp hx
    linarith only [hr, hx']
  have hopen : IsOpen {y : E | 2 * r < dist y x₀} :=
    isOpen_lt continuous_const (continuous_id.dist continuous_const)
  have hc : Continuous (fun h : CameronMartinSpace γ => x + cameronMartinInclusion γ h) :=
    continuous_const.add (cameronMartinInclusion γ).continuous
  have hx0 : x + cameronMartinInclusion γ (0 : CameronMartinSpace γ) ∈
      {y : E | 2 * r < dist y x₀} := by
    change 2 * r < dist (x + cameronMartinInclusion γ (0 : CameronMartinSpace γ)) x₀
    simpa only [map_zero, add_zero] using hxU
  have heq : (fun h : CameronMartinSpace γ => χ (x + cameronMartinInclusion γ h))
      =ᶠ[𝓝 0] (fun _ => (0 : ℝ)) :=
    (hc.continuousAt.eventually (hopen.mem_nhds hx0)).mono fun h hh => hχ0 (not_lt.mpr hh.le)
  exact (hχD x).unique (heq.hasFDerivAt_iff.mpr (hasFDerivAt_const (0 : ℝ) 0))

/-- Every H-C¹/HS-continuous field has a bounded H-C¹ extension on a genuine
open neighborhood. Both square energies of the extension are integrable.
The original field is not assumed globally square integrable. -/
theorem exists_bounded_local_extension
    (hcenter : ∀ L : E →L[ℝ] ℝ, (∫ x, L x ∂γ) = 0)
    {K : E → CameronMartinSpace γ}
    {D : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ)}
    (hK : Continuous K)
    (hD : ∀ x, HasFDerivAt (fun h : CameronMartinSpace γ =>
      K (x + cameronMartinInclusion γ h)) (HilbertSchmidt.toCLM (D x)) 0)
    (hDc : Continuous D) (x₀ : E) :
    ∃ r : ℝ, 0 < r ∧ ∃ (G : E → CameronMartinSpace γ)
      (B : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ)),
      Continuous G ∧ Continuous B ∧
      (∀ x, HasFDerivAt (fun h : CameronMartinSpace γ =>
        G (x + cameronMartinInclusion γ h)) (HilbertSchmidt.toCLM (B x)) 0) ∧
      Integrable (fun x => ‖G x‖ ^ 2) γ ∧ Integrable (fun x => ‖B x‖ ^ 2) γ ∧
      EqOn G K (Metric.ball x₀ r) ∧ EqOn B D (Metric.ball x₀ r) := by
  have h1 : ∀ᶠ x in 𝓝 x₀, ‖K x‖ < ‖K x₀‖ + 1 :=
    hK.continuousAt.norm.eventually (gt_mem_nhds (by linarith only [norm_nonneg (K x₀)]))
  have h2 : ∀ᶠ x in 𝓝 x₀, ‖D x‖ < ‖D x₀‖ + 1 :=
    hDc.continuousAt.norm.eventually (gt_mem_nhds (by linarith only [norm_nonneg (D x₀)]))
  obtain ⟨ρ, hρ, hρb⟩ := Metric.eventually_nhds_iff_ball.mp (h1.and h2)
  let r : ℝ := ρ / 4
  have hr : 0 < r := by positivity
  obtain ⟨χ, A, hχc, hχb, hχ1, hχ0, hAc, ⟨M, hM⟩, hχD⟩ :=
    RamerJacobiSmoothing.exists_bounded_hC1_cutoff γ hcenter x₀ hr
  let G : E → CameronMartinSpace γ := fun x => χ x • K x
  let B := cutoffDerivative γ χ A K D
  have hGc : Continuous G := hχc.smul hK
  have hBc : Continuous B := continuous_cutoffDerivative γ hχc hAc hK hDc
  have hBD := hasFDerivAt_cutoff_product γ hχD hD
  have hM0 : 0 ≤ M := (ContinuousLinearMap.opNorm_nonneg (A x₀)).trans (hM x₀)
  have hGb (x : E) : ‖G x‖ ≤ ‖K x₀‖ + 1 := by
    by_cases hx : x ∈ Metric.ball x₀ (3 * r)
    · have hxρ : x ∈ Metric.ball x₀ ρ := by
        have hx' : dist x x₀ < 3 * r := hx
        change dist x x₀ < ρ
        dsimp only [r] at hx'
        linarith only [hx', hρ]
      calc
        ‖G x‖ = χ x * ‖K x‖ := by
          dsimp only [G]
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχb x).1]
        _ ≤ 1 * (‖K x₀‖ + 1) := mul_le_mul (hχb x).2 (hρb x hxρ).1.le (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    · have hχz : χ x = 0 := hχ0 (fun h => hx (Metric.ball_subset_ball (by linarith only [hr]) h))
      simp only [G, hχz, zero_smul, norm_zero]
      positivity
  have hBb (x : E) : ‖B x‖ ≤ ‖D x₀‖ + 1 + (‖K x₀‖ + 1) * M := by
    by_cases hx : x ∈ Metric.ball x₀ (3 * r)
    · have hxρ : x ∈ Metric.ball x₀ ρ := by
        have hx' : dist x x₀ < 3 * r := hx
        change dist x x₀ < ρ
        dsimp only [r] at hx'
        linarith only [hx', hρ]
      calc
        ‖B x‖ ≤ ‖χ x • D x‖ + ‖rankOneHS (K x) (A x)‖ := norm_add_le _ _
        _ ≤ χ x * ‖D x‖ + ‖K x‖ * ‖A x‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχb x).1]
          exact add_le_add le_rfl (norm_rankOneHS_le _ _)
        _ ≤ (‖D x₀‖ + 1) + (‖K x₀‖ + 1) * M := by
          apply add_le_add
          · simpa only [one_mul] using mul_le_mul (hχb x).2 (hρb x hxρ).2.le (norm_nonneg _) zero_le_one
          · exact mul_le_mul (hρb x hxρ).1.le (hM x) (ContinuousLinearMap.opNorm_nonneg _) (by positivity)
    · have hχz : χ x = 0 := hχ0 (fun h => hx (Metric.ball_subset_ball (by linarith only [hr]) h))
      have hAz := cutoff_hDerivative_eq_zero_off_larger_ball γ hr hχ0 hχD hx
      have hBz : B x = 0 := by
        apply HilbertSchmidt.ext
        intro h
        simp only [B, cutoffDerivative, hχz, hAz, zero_smul, zero_add,
          rankOneHS_apply, zero_apply, HilbertSchmidt.toCLM_zero]
      rw [hBz, norm_zero]
      positivity
  have hGI : Integrable (fun x => ‖G x‖ ^ 2) γ := by
    apply Integrable.mono' (integrable_const ((‖K x₀‖ + 1) ^ 2)) ((hGc.norm.pow 2).aestronglyMeasurable)
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hGb x) 2
  have hBI : Integrable (fun x => ‖B x‖ ^ 2) γ := by
    apply Integrable.mono' (integrable_const ((‖D x₀‖ + 1 + (‖K x₀‖ + 1) * M) ^ 2))
      ((hBc.norm.pow 2).aestronglyMeasurable)
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hBb x) 2
  have hGK : EqOn G K (Metric.ball x₀ r) := fun x hx => by
    dsimp only [G]; rw [hχ1 hx, one_smul]
  exact ⟨r, hr, G, B, hGc, hBc, hBD, hGI, hBI, hGK,
    RamerJacobiProbe.hDerivative_eqOn γ Metric.isOpen_ball hGK (fun x _ => hBD x) (fun x _ => hD x)⟩

/-- Localized projection divergence exists at the approved H-C¹ regularity.
The original field has NO global L² energy hypothesis. All energy assumptions
of the intermediate §4.2 result are discharged by the actual cutoff fields. -/
theorem exists_localGaussianDivergence
    (hcenter : ∀ L : E →L[ℝ] ℝ, (∫ x, L x ∂γ) = 0)
    {K : E → CameronMartinSpace γ}
    {D : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ)}
    (hK : Continuous K)
    (hD : ∀ x, HasFDerivAt (fun h : CameronMartinSpace γ =>
      K (x + cameronMartinInclusion γ h)) (HilbertSchmidt.toCLM (D x)) 0)
    (hDc : Continuous D) :
    ∃ d : E → ℝ, Measurable d ∧
      RamerJacobiProbe.LocalGaussianDivergence γ K D univ d := by
  classical
  choose r hr G B hGc hBc hBD hGI hBI hGK hBDeq using
    (fun x : E => exists_bounded_local_extension γ hcenter hK hD hDc x)
  obtain ⟨S, hSc, hScov⟩ := TopologicalSpace.countable_cover_nhds
    (f := fun x : E => Metric.ball x (r x)) (fun x => Metric.ball_mem_nhds x (hr x))
  have hSne : S.Nonempty := by
    have hz : (0 : E) ∈ ⋃ x ∈ S, Metric.ball x (r x) := by rw [hScov]; trivial
    obtain ⟨x, hx, _⟩ := mem_iUnion₂.mp hz
    exact ⟨x, hx⟩
  obtain ⟨u, hu⟩ := hSc.exists_eq_range hSne
  let U : ℕ → Set E := fun k => Metric.ball (u k) (r (u k))
  have hU : ∀ k, MeasurableSet (U k) := fun k => Metric.isOpen_ball.measurableSet
  have hcov : ∀ x : E, ∃ k, x ∈ U k := by
    intro x
    have hx : x ∈ ⋃ y ∈ S, Metric.ball y (r y) := by rw [hScov]; trivial
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp hx
    rw [hu] at hy
    obtain ⟨k, rfl⟩ := hy
    exact ⟨k, hxy⟩
  choose d hd ht hloc using (fun k : ℕ =>
    RamerJacobiBasis.exists_localGaussianDivergence_of_integrable γ hcenter
      (hGc (u k)) (hBD (u k)) (hBc (u k)) (hGI (u k)) (hBI (u k)))
  have hlocal (b : RamerJacobiProbe.RamerProjectionBasis γ) (k : ℕ) :
      Tendsto (fun n => eLpNorm (RamerJacobiProbe.projectionDivergence γ b K D n - d k)
        2 (γ.restrict (U k))) atTop (𝓝 0) := by
    have hres : Tendsto (fun n => eLpNorm
        (RamerJacobiProbe.projectionDivergence γ b (G (u k)) (B (u k)) n - d k)
        2 (γ.restrict (U k))) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (ht k b)
        (Eventually.of_forall fun _ => zero_le)
        (Eventually.of_forall fun n => eLpNorm_mono_measure _ Measure.restrict_le_self)
    apply hres.congr'
    apply Eventually.of_forall
    intro n
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem (hU k)] with x hx
    simp only [Pi.sub_apply, RamerJacobiProbe.projectionDivergence,
      hGK (u k) hx, hBDeq (u k) hx]
  have : Nonempty (RamerJacobiProbe.RamerProjectionBasis γ) :=
    RamerJacobiProbe.nonempty_ramerProjectionBasis γ
  obtain ⟨g, hgm, _, hgl⟩ := RamerJacobiGluing.exists_glued_all_projectionLimits γ U hU hcov
    (fun b n => RamerJacobiProbe.projectionDivergence γ b K D n)
    (fun b n => (RamerJacobiProbe.continuous_projectionDivergence γ b hK hDc n).aestronglyMeasurable)
    d (fun k => (hd k).aestronglyMeasurable) hlocal
  exact ⟨g, hgm, ⟨inferInstance, fun V _ _ b => hgl b V⟩⟩

end Localization

end NlsGge.Probability.RamerJacobiLocalization
