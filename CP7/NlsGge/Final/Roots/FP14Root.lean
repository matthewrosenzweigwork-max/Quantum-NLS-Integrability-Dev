import NlsGge.Signed.FP14D1Normalizer
import NlsGge.Signed.FiniteGapLimit
import NlsGge.Signed.PeriodicGaussian
import NlsGge.ThirdConsultation.G6.BirkhoffBasic
import NlsGge.Hierarchy.Positive.Definitions
import NlsGge.Spectral.ActualSpectralRemainderE02_38
import NlsGge.Sobolev.PhysicalProjection
import NlsGge.Birkhoff.BirkhoffInput38
import NlsGge.Signed.FiniteGapChart
import NlsGge.Signed.FourierChartIdentification
import NlsGge.Signed.FiniteGapLimitPsi
import NlsGge.Signed.FiniteGapLimitNorm
import NlsGge.Signed.PhysicalPeriodNormalizers
import NlsGge.Signed.FourierPartitionBoundPlane
import NlsGge.Signed.FixedChargeRoot.Props


/-!
Generalizes the `G ≡ 1` route of FP14D1Normalizer (c846b740: `fp14_fixedN_identity`, `pointwise`,
`localizedNormalizer_of_fixedN`) to an arbitrary bounded continuous test `G` on the weighted space, following the
same source proof (02c:395-432): fixed-`N` change of variables with real Jacobian, then dominated convergence
with the Galerkin-branch pointwise limit.  The proofs are mechanical copies of those in FP14D1Normalizer with the
extra factor `G (gPt v)` (resp. `G (physOf …) → G (Ψ y)` by `physOf_tendsto`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open NlsGge.Pilot NlsGge.Sobolev38 NlsGge.Birkhoff NlsGge.ThirdConsultation.PDE

namespace NlsGge.Signed.Periodic.P1FP14
open NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Probability NlsGge.Hierarchy.Positive
open NlsGge.Signed.Periodic.FiniteGap NlsGge.Signed.Periodic.FixedChargeRoot.CP7FP06Probe
open NlsGge.GKDefinitionDesign NlsGge.SpectralFoundations NlsGge.InfiniteVolume
open NlsGge.Signed.Periodic.SonnetA2 NlsGge.Signed.Periodic.FP06HC NlsGge.Signed.Periodic.FP04HC
open NlsGge.Signed.Periodic.CP7PhysicalPeriodProbe
open NlsGge.Signed.Periodic.FP14FiniteNR2 NlsGge.Signed.Periodic.FP14D1

attribute [local instance] mV bV

section PartG
variable {σ : ℕ → ℝ} [Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ)]

/-- `G`-weighted plane integrand on the left: `G(gPt v) · χ(ι₂ gPt v) · f_N(fromV v)`. -/
def GfunG {L s : ℝ} (G : BoundedContinuousFunction (GaussianHilbert (evenSeries σ) L s) ℝ)
    (ι2 : GaussianHilbert (evenSeries σ) L s →L[ℝ] PeriodicSobolev L 2)
    (χ : PeriodicSobolev L 2 → ℝ) (N : ℕ) (v : (cp38 N).V) : ℝ :=
  G (gPt (σ := σ) L s N v) * Gfun (σ := σ) L s ι2 χ N v

/-- the transformed integrand with the test `G` (source 02c:405-409, general `G`). -/
def branchWeightG {L s : ℝ} (G : BoundedContinuousFunction (GaussianHilbert (evenSeries σ) L s) ℝ)
    (ℓ : GaussianHilbert (evenSeries σ) L s →L[ℝ] lp (fun _ : ℤ => ℂ) 2)
    (ι2 : GaussianHilbert (evenSeries σ) L s →L[ℝ] PeriodicSobolev L 2) (χ : PeriodicSobolev L 2 → ℝ)
    (N : ℕ) (v : (cp38 N).V) : ℝ :=
  G (gPt (σ := σ) L s N v) * branchWeight L s ℓ ι2 χ N v

/-- the fixed-`N` Gaussian-side integrand with the test `G` (cf. `fixedNIntegrand`). -/
def fixedNIntegrandG {L s : ℝ} (G : BoundedContinuousFunction (GaussianHilbert (evenSeries σ) L s) ℝ)
    (ℓ : GaussianHilbert (evenSeries σ) L s →L[ℝ] lp (fun _ : ℤ => ℂ) 2)
    (ι2 : GaussianHilbert (evenSeries σ) L s →L[ℝ] PeriodicSobolev L 2) (χ : PeriodicSobolev L 2 → ℝ)
    (R : ℝ) (N : ℕ) (c : ℤ → ℂ) : ℝ :=
  Set.indicator (actualBirkhoffInput38.TN N '' ballV38 N (radiusR L R))
    (fun w => branchWeightG G ℓ ι2 χ N
      (Function.invFunOn (actualBirkhoffInput38.TN N) (ballV38 N (radiusR L R)) w))
    (toVc L N c)

theorem measurable_GfunG {L : ℝ} (hL : 0 < L) (s : ℝ)
    (ι2 : GaussianHilbert (evenSeries σ) L s →L[ℝ] PeriodicSobolev L 2)
    (χ : PeriodicSobolev L 2 → ℝ) (hχ : Continuous χ)
    (G : BoundedContinuousFunction (GaussianHilbert (evenSeries σ) L s) ℝ) (N : ℕ) :
    Measurable (GfunG G ι2 χ N) :=
  (G.continuous.comp (continuous_gPt hL s N)).measurable.mul (measurable_Gfun hL s ι2 χ hχ N)

theorem branchWeightG_eq {p b : ℝ} (hp : 2 < p) (hb : 0 < b) (hσ : IsConvexReference p b σ)
    {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p) {L : ℝ} (hL : 0 < L)
    (ℓ : GaussianHilbert (evenSeries σ) L s →L[ℝ] lp (fun _ : ℤ => ℂ) 2)
    (hℓ : ∀ x n, (ℓ x : ℤ → ℂ) n = cmPhysicalCoefficients (evenSeries σ) L s x n)
    (ι2 : GaussianHilbert (evenSeries σ) L s →L[ℝ] PeriodicSobolev L 2) (χ : PeriodicSobolev L 2 → ℝ)
    (G : BoundedContinuousFunction (GaussianHilbert (evenSeries σ) L s) ℝ)
    (N : ℕ) (v : (cp38 N).V) :
    branchWeightG G ℓ ι2 χ N v =
      GfunG G ι2 χ N v * Real.exp (-QV σ L N v + QV σ L N (actualBirkhoffInput38.TN N v)) /
        |actualBirkhoffInput38.detTN N v| := by
  unfold branchWeightG GfunG
  rw [branchWeight_eq hp hb hσ hs1 hs2 hL ℓ hℓ ι2 χ N v]
  ring

theorem measurable_branchWeightG {p b : ℝ} (hp : 2 < p) (hb : 0 < b) (hσ : IsConvexReference p b σ)
    {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p) {L : ℝ} (hL : 0 < L)
    (ℓ : GaussianHilbert (evenSeries σ) L s →L[ℝ] lp (fun _ : ℤ => ℂ) 2)
    (hℓ : ∀ x n, (ℓ x : ℤ → ℂ) n = cmPhysicalCoefficients (evenSeries σ) L s x n)
    (ι2 : GaussianHilbert (evenSeries σ) L s →L[ℝ] PeriodicSobolev L 2) (χ : PeriodicSobolev L 2 → ℝ)
    (hχ : Continuous χ) (G : BoundedContinuousFunction (GaussianHilbert (evenSeries σ) L s) ℝ) (N : ℕ) :
    Measurable (branchWeightG G ℓ ι2 χ N) :=
  (G.continuous.comp (continuous_gPt hL s N)).measurable.mul
    (measurable_branchWeight hp hb hσ hs1 hs2 hL ℓ hℓ ι2 χ hχ N)

/-- `fixedNIntegrandG = G(gPt x_N) · fixedNIntegrand` (both vanish off the change-of-variable image). -/
theorem fixedNIntegrandG_eq {L s : ℝ} (G : BoundedContinuousFunction (GaussianHilbert (evenSeries σ) L s) ℝ)
    (ℓ : GaussianHilbert (evenSeries σ) L s →L[ℝ] lp (fun _ : ℤ => ℂ) 2)
    (ι2 : GaussianHilbert (evenSeries σ) L s →L[ℝ] PeriodicSobolev L 2) (χ : PeriodicSobolev L 2 → ℝ)
    (R : ℝ) (N : ℕ) (c : ℤ → ℂ) :
    fixedNIntegrandG G ℓ ι2 χ R N c =
      G (gPt (σ := σ) L s N (Function.invFunOn (actualBirkhoffInput38.TN N) (ballV38 N (radiusR L R))
        (toVc L N c))) * fixedNIntegrand L s ℓ ι2 χ R N c := by
  unfold fixedNIntegrandG fixedNIntegrand
  by_cases hw : toVc L N c ∈ actualBirkhoffInput38.TN N '' ballV38 N (radiusR L R)
  · rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw]
    rfl
  · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw, mul_zero]

theorem abs_fixedNIntegrandG_le {L s : ℝ} (G : BoundedContinuousFunction (GaussianHilbert (evenSeries σ) L s) ℝ)
    (ℓ : GaussianHilbert (evenSeries σ) L s →L[ℝ] lp (fun _ : ℤ => ℂ) 2)
    (ι2 : GaussianHilbert (evenSeries σ) L s →L[ℝ] PeriodicSobolev L 2) (χ : PeriodicSobolev L 2 → ℝ)
    (R : ℝ) (N : ℕ) (c : ℤ → ℂ)
    (h : 0 ≤ fixedNIntegrand L s ℓ ι2 χ R N c ∧ fixedNIntegrand L s ℓ ι2 χ R N c ≤ 2) :
    |fixedNIntegrandG G ℓ ι2 χ R N c| ≤ 2 * ‖G‖ := by
  rw [fixedNIntegrandG_eq, abs_mul, abs_of_nonneg h.1]
  have hG := G.norm_coe_le_norm (gPt (σ := σ) L s N (Function.invFunOn (actualBirkhoffInput38.TN N)
    (ballV38 N (radiusR L R)) (toVc L N c)))
  rw [Real.norm_eq_abs] at hG
  calc _ ≤ ‖G‖ * 2 := mul_le_mul hG h.2 h.1 (norm_nonneg _)
    _ = 2 * ‖G‖ := mul_comm _ _

/-- **Fixed-`N` localized identity with a test `G`** (source 02c:402-410, general `G`; copy of
`fp14_fixedN_identity` with the factor `G`). -/
theorem fixedN_identityG {p b : ℝ} (hp : 2 < p) (hb : 0 < b) (hσ : IsConvexReference p b σ)
    {L : ℝ} (hL : 0 < L) {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p)
    (Γ : Measure (GaussianHilbert (evenSeries σ) L s))
    (ℓ : GaussianHilbert (evenSeries σ) L s →L[ℝ] lp (fun _ : ℤ => ℂ) 2)
    (hΓm : Γ.map (cmPhysicalCoefficients (evenSeries σ) L s) = fourierCoordinateLaw (evenSeries σ) L)
    (hℓ : ∀ x n, (ℓ x : ℤ → ℂ) n = cmPhysicalCoefficients (evenSeries σ) L s x n)
    (ι2 : GaussianHilbert (evenSeries σ) L s →L[ℝ] PeriodicSobolev L 2)
    (hι2 : ∀ x n, (show WeightedHilbert (physicalSobolevWeight L 2) from ι2 x) n =
      cmPhysicalCoefficients (evenSeries σ) L s x n)
    {R : ℝ} (hR : 0 < R) (χ : PeriodicSobolev L 2 → ℝ) (hχc : Continuous χ)
    (hχ0 : ∀ y, 2 * R < ‖y‖ → χ y = 0)
    (G : BoundedContinuousFunction (GaussianHilbert (evenSeries σ) L s) ℝ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (∫ x, G (weightedRealProjectionContinuous
          (cmPhysicalAmbientWeight (evenSeries σ) L s) (symmetricModes N) x) * χ (ι2 (weightedRealProjectionContinuous
          (cmPhysicalAmbientWeight (evenSeries σ) L s) (symmetricModes N) x)) *
          fourierLikelihood σ L N (cmPhysicalCoefficients (evenSeries σ) L s x) ∂Γ =
        ∫ z, fixedNIntegrandG G ℓ ι2 χ R N (cmPhysicalCoefficients (evenSeries σ) L s z) ∂Γ) ∧
      Measurable (fixedNIntegrandG G ℓ ι2 χ R N) := by
  obtain ⟨N₀, hN₀⟩ := concrete_integral_eq_image_reciprocal_det (radiusR L R)
  obtain ⟨N₁, hN₁⟩ := fixedR_threshold (radiusR L R)
  refine ⟨max N₀ N₁, fun N hN => ?_⟩
  have hN0 : N ≥ N₀ := le_trans (le_max_left _ _) hN
  have hN1 : N ≥ N₁ := le_trans (le_max_right _ _) hN
  have hinj := (hN₁ N hN1).1
  have hUm : MeasurableSet (ballV38 N (radiusR L R)) := measurableSet_ballV38 N _
  have hSm : MeasurableSet (actualBirkhoffInput38.TN N '' ballV38 N (radiusR L R)) :=
    measurable_image_of_fderivWithin hUm (TN_hasFDerivWithinAt N _) hinj
  have hbm := measurable_branchWeightG hp hb hσ hs1 hs2 hL ℓ hℓ ι2 χ hχc G N
  have hHm := measurable_indicator_branch hUm hinj _ hbm
  have hfixeq : ∀ c, fixedNIntegrandG G ℓ ι2 χ R N c =
      Set.indicator (actualBirkhoffInput38.TN N '' ballV38 N (radiusR L R))
        (fun w => branchWeightG G ℓ ι2 χ N
          (Function.invFunOn (actualBirkhoffInput38.TN N) (ballV38 N (radiusR L R)) w)) (toVc L N c) :=
    fun c => rfl
  refine ⟨?_, ?_⟩
  · -- the identity
    have hL1 : ∫ x, G (weightedRealProjectionContinuous
          (cmPhysicalAmbientWeight (evenSeries σ) L s) (symmetricModes N) x) * χ (ι2 (weightedRealProjectionContinuous
          (cmPhysicalAmbientWeight (evenSeries σ) L s) (symmetricModes N) x)) *
          fourierLikelihood σ L N (cmPhysicalCoefficients (evenSeries σ) L s x) ∂Γ =
        ∫ x, GfunG G ι2 χ N (toVc L N (cmPhysicalCoefficients (evenSeries σ) L s x)) ∂Γ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      show _ = GfunG G ι2 χ N (toVc L N (cmPhysicalCoefficients (evenSeries σ) L s x))
      unfold GfunG Gfun
      rw [← PN_eq_gPt hL s N x, ← fourierLikelihood_toVc hL N]
      exact mul_assoc _ _ _
    rw [hL1, gamma_plane hL s Γ hΓm N _ (measurable_GfunG hL s ι2 χ hχc G N)]
    rw [show (∫ z, fixedNIntegrandG G ℓ ι2 χ R N (cmPhysicalCoefficients (evenSeries σ) L s z) ∂Γ) =
      ∫ z, Set.indicator (actualBirkhoffInput38.TN N '' ballV38 N (radiusR L R))
        (fun w => branchWeightG G ℓ ι2 χ N
          (Function.invFunOn (actualBirkhoffInput38.TN N) (ballV38 N (radiusR L R)) w))
          (toVc L N (cmPhysicalCoefficients (evenSeries σ) L s z)) ∂Γ from rfl]
    rw [gamma_plane hL s Γ hΓm N _ hHm]
    have e1 : (fun v => GfunG G ι2 χ N v * (Cn σ L N * Real.exp (-QV σ L N v))) =
        fun v => Cn σ L N * (GfunG G ι2 χ N v * Real.exp (-QV σ L N v)) :=
      funext fun v => by ring
    have e2 : (fun v => Set.indicator (actualBirkhoffInput38.TN N '' ballV38 N (radiusR L R))
          (fun w => branchWeightG G ℓ ι2 χ N
            (Function.invFunOn (actualBirkhoffInput38.TN N) (ballV38 N (radiusR L R)) w)) v *
          (Cn σ L N * Real.exp (-QV σ L N v))) =
        fun v => Cn σ L N * (Set.indicator (actualBirkhoffInput38.TN N '' ballV38 N (radiusR L R))
          (fun w => branchWeightG G ℓ ι2 χ N
            (Function.invFunOn (actualBirkhoffInput38.TN N) (ballV38 N (radiusR L R)) w)) v *
          Real.exp (-QV σ L N v)) :=
      funext fun v => by ring
    rw [e1, e2, integral_const_mul, integral_const_mul]
    congr 1
    -- restrict to the localized set
    have hz : ∀ v, v ∉ ballV38 N (radiusR L R) →
        GfunG G ι2 χ N v * Real.exp (-QV σ L N v) = 0 := by
      intro v hv
      by_contra hne
      have hχne : χ (ι2 (gPt (σ := σ) L s N v)) ≠ 0 := fun h => hne (by unfold GfunG Gfun; rw [h]; ring)
      exact hv (mem_ball_of_chi hL s ι2 hι2 hR χ hχ0 N v hχne)
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := μV hL N) hz]
    -- the change of variables (reciprocal-Jacobian form)
    have hcov := (hN₀ N hN0 (μV hL N) (ballV38 N (radiusR L R)) hUm subset_rfl
      (fun v => GfunG G ι2 χ N v * Real.exp (-QV σ L N v))).1
    beta_reduce at hcov
    rw [hcov, integral_indicator_mul (μV hL N) _ hSm]
    refine setIntegral_congr_fun hSm (fun w hw => ?_)
    have hTx : actualBirkhoffInput38.TN N
        (Function.invFunOn (actualBirkhoffInput38.TN N) (ballV38 N (radiusR L R)) w) = w :=
      Function.invFunOn_eq hw
    show _ = branchWeightG G ℓ ι2 χ N
        (Function.invFunOn (actualBirkhoffInput38.TN N) (ballV38 N (radiusR L R)) w) * Real.exp (-QV σ L N w)
    rw [branchWeightG_eq hp hb hσ hs1 hs2 hL ℓ hℓ ι2 χ G N, hTx]
    set x := Function.invFunOn (actualBirkhoffInput38.TN N) (ballV38 N (radiusR L R)) w
    have ee : Real.exp (-QV σ L N x) = Real.exp (-QV σ L N x + QV σ L N w) * Real.exp (-QV σ L N w) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [ee]
    ring
  · -- measurability
    have h : fixedNIntegrandG G ℓ ι2 χ R N = (Set.indicator (actualBirkhoffInput38.TN N '' ballV38 N (radiusR L R))
        (fun w => branchWeightG G ℓ ι2 χ N
          (Function.invFunOn (actualBirkhoffInput38.TN N) (ballV38 N (radiusR L R)) w))) ∘
        (fun c : ℤ → ℂ => eV hL N (fun i => c i)) := by
      funext c
      rw [hfixeq c, Function.comp_apply, toVc_eq_eV hL]
    rw [h]
    exact hHm.comp ((continuous_eV hL N).measurable.comp
      (measurable_pi_iff.2 fun i => measurable_pi_apply _))

end PartG

section MainG
variable {p b : ℝ} {σ : ℕ → ℝ} [Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ)]

open Classical in
/-- **Pointwise limit with a test `G`** (copy of `FP14D1.pointwise` with the factor `G`). -/
theorem pointwiseG (hp : 2 < p) (hb : 0 < b) (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L)
    (s : ℝ) (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p)
    (ℓ : GaussianHilbert (evenSeries σ) L s →L[ℝ] lp (fun _ : ℤ => ℂ) 2)
    (hℓ : ∀ x n, (ℓ x : ℤ → ℂ) n = cmPhysicalCoefficients (evenSeries σ) L s x n)
    (Ψ : GaussianHilbert (evenSeries σ) L s → GaussianHilbert (evenSeries σ) L s)
    (hΨ : ∀ z n, cmPhysicalCoefficients (evenSeries σ) L s (Ψ z) n =
      -((Real.sqrt L : ℂ)⁻¹ * fourierSeq38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) (-n)))
    (ι2 : GaussianHilbert (evenSeries σ) L s →L[ℝ] PeriodicSobolev L 2)
    (hι2 : ∀ x n, (show WeightedHilbert (physicalSobolevWeight L 2) from ι2 x) n =
      cmPhysicalCoefficients (evenSeries σ) L s x n)
    (R : ℝ) (hR : 0 < R) (χ : PeriodicSobolev L 2 → ℝ) (hχc : Continuous χ)
    (hχ0 : ∀ y, 2 * R < ‖y‖ → χ y = 0) (G : BoundedContinuousFunction (GaussianHilbert (evenSeries σ) L s) ℝ)
    (y : GaussianHilbert (evenSeries σ) L s) :
    Tendsto (fun N => Set.indicator (actualBirkhoffInput38.TN N '' ballV38 N (radiusR L R))
        (fun w => branchWeightG G ℓ ι2 χ N
          (Function.invFunOn (actualBirkhoffInput38.TN N) (ballV38 N (radiusR L R)) w))
        (zPlane L s ℓ N y)) atTop
      (𝓝 (G (Ψ y) * (χ (ι2 (Ψ y)) *
        Real.exp (-(remainderLFP (evenSeries σ) L (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ y))))))) := by
  have hs : (0 : ℝ) ≤ s := by linarith
  have hs1' : s < 1 := by
    have := one_div_pos.2 (by linarith : (0 : ℝ) < p); linarith
  have hsL : (Real.sqrt L : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hL).ne'
  set RR := RL hp hb hσ L hL with hRR
  set z' : ECarrierG38 RR s := eMkG38 RR s _ (zprime_mem hp hb hσ L hL s hs ℓ hℓ y) with hz'
  obtain ⟨xN, hlim, hsol, hball⟩ :=
    actualBirkhoffInput38.W09_localGalerkinInverse_ballG actualOneSmoothingInput38 RR s z'
  set x := (actualBirkhoffInput38.weightedHomeoEG38 actualOneSmoothingInput38 RR s).symm z' with hx
  have hxc : eCoeG38 RR s x = fourierSeq38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ y)) := by
    rw [hx, BirkhoffInput38.weightedHomeoEG38_symm_apply, ← actualTinv38_lp]
    rfl
  have hxΨ : physOf (σ := σ) L s (eCoeG38 RR s x) = Ψ y := by
    apply cmPhysicalCoefficients_injective (evenSeries σ) L s
    funext n
    rw [physOf_coeff hp hb hσ L hL s hs _ (eCoeG38_mem RR s x), hΨ, hxc]
  have hRz := FP06HC.remTilde_psi L hL s ℓ hℓ Ψ hΨ y
  -- radii
  set Rad := max (radiusR L R) (‖eToSobG38 RR s (((1 + 1 : ℕ)) : ℝ) x‖ + 1) with hRadd
  have hRad : ‖eToSobG38 RR s (((1 + 1 : ℕ)) : ℝ) x‖ < Rad :=
    lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  obtain ⟨N₁, huniq⟩ := hball Rad hRad
  have hconv : Tendsto (fun N => eToSobG38 RR s (((1 + 1 : ℕ)) : ℝ) (xN N)) atTop
      (𝓝 (eToSobG38 RR s (((1 + 1 : ℕ)) : ℝ) x)) :=
    ((continuous_eToSobG38 RR s _).tendsto x).comp hlim
  have hnormT : Tendsto (fun N => ‖eToSobG38 RR s (((1 + 1 : ℕ)) : ℝ) (xN N)‖) atTop
      (𝓝 ‖eToSobG38 RR s (((1 + 1 : ℕ)) : ℝ) x‖) := (continuous_norm.tendsto _).comp hconv
  have hnormRad : ∀ᶠ N in atTop, ‖eToSobG38 RR s (((1 + 1 : ℕ)) : ℝ) (xN N)‖ < Rad :=
    hnormT.eventually (gt_mem_nhds hRad)
  -- the plane points of the Galerkin branch
  have hmem0 : ∀ N, eCoeG38 RR s (xN N) ∈ seqSobolev38 0 :=
    fun N => seqE38_subset_seqSobolevG38 RR s 0 (eCoeG38_mem RR s (xN N))
  let xV : ∀ N : ℕ, (cp38 N).V := fun N =>
    ⟨(cp38 N).P (carrierZero38 (eCoeG38 RR s (xN N)) (hmem0 N)), (cp38 N).P_mem_V _⟩
  have hvx : ∀ N, actualBirkhoffInput38.GalerkinSol38 N (eCoeG38 RR s z') (eCoeG38 RR s (xN N)) →
      vcoe (xV N) = eCoeG38 RR s (xN N) := by
    intro N hS
    funext n
    show carrierCoe38 _ ((cp38 N).P _) n = _
    rw [cp38_P, carrierCoe38_projC38, carrierCoe38_carrierZero38]
    split_ifs with h
    · rfl
    · exact (hS.1 n h).symm
  have hTx : ∀ N, actualBirkhoffInput38.GalerkinSol38 N (eCoeG38 RR s z') (eCoeG38 RR s (xN N)) →
      actualBirkhoffInput38.TN N (xV N) = zPlane L s ℓ N y := by
    intro N hS
    apply vcoe_ext
    funext n
    rw [vcoe_TN, vcoe_zPlane, hvx N hS]
    split_ifs with h
    · exact hS.2 n h
    · rfl
  have hxball : ∀ N (r : ℝ), actualBirkhoffInput38.GalerkinSol38 N (eCoeG38 RR s z') (eCoeG38 RR s (xN N)) →
      ‖eToSobG38 RR s (((1 + 1 : ℕ)) : ℝ) (xN N)‖ ≤ r → xV N ∈ ballV38 N r := by
    intro N r hS hr
    refine ⟨eToSobG38 RR s _ (xN N), hr, ?_⟩
    apply carrierExt38
    rw [i20_38, carrierCoe38_incl38, carrierCoe_eToSobG38]
    exact (hvx N hS).symm
  -- identification of the change-of-variable preimage with the Galerkin branch (IN-LOCAL-GALERKIN (III))
  have hbranch : ∀ N ≥ N₁, actualBirkhoffInput38.GalerkinSol38 N (eCoeG38 RR s z') (eCoeG38 RR s (xN N)) →
      zPlane L s ℓ N y ∈ actualBirkhoffInput38.TN N '' ballV38 N (radiusR L R) →
      Function.invFunOn (actualBirkhoffInput38.TN N) (ballV38 N (radiusR L R)) (zPlane L s ℓ N y) = xV N := by
    intro N hN hS hz
    have hv := Function.invFunOn_mem hz
    have hTv := Function.invFunOn_eq hz
    set v := Function.invFunOn (actualBirkhoffInput38.TN N) (ballV38 N (radiusR L R)) (zPlane L s ℓ N y)
    obtain ⟨w, hw, hwv⟩ := hv
    have hcw : carrierCoe38 (((1 + 1 : ℕ)) : ℝ) w = vcoe v := by
      have := congrArg (carrierCoe38 ((0 : ℕ) : ℝ)) hwv
      rw [i20_38, carrierCoe38_incl38] at this
      exact this
    have hGal : actualBirkhoffInput38.GalerkinSol38 N (eCoeG38 RR s z') (carrierCoe38 (((1 + 1 : ℕ)) : ℝ) w) := by
      rw [hcw]
      refine ⟨fun n hn => vcoe_off v n hn, fun n hn => ?_⟩
      have := congrFun (congrArg vcoe hTv) n
      rw [vcoe_TN, vcoe_zPlane, if_pos hn, if_pos hn] at this
      exact this
    have := huniq N hN w (le_trans hw (le_max_left _ _)) hGal
    apply vcoe_ext
    rw [hvx N hS, ← hcw, this]
  -- the four factors
  have hA : Tendsto (fun N => χ (ι2 (physOf (σ := σ) L s (eCoeG38 RR s (xN N))))) atTop
      (𝓝 (χ (ι2 (Ψ y)))) := by
    rw [← hxΨ]
    exact ((hχc.comp ι2.continuous).tendsto _).comp (physOf_tendsto hp hb hσ L hL s hs hlim)
  have hB : Tendsto (fun N => Real.exp (-FP06HC.remTilde L s ℓ (physOf (σ := σ) L s (eCoeG38 RR s (xN N)))))
      atTop (𝓝 (Real.exp (-FP06HC.remTilde L s ℓ (Ψ y)))) := by
    rw [← hxΨ]
    exact ((Real.continuous_exp.comp (FP06HC.continuous_remTilde hp hb hσ L hL s hs1 hs2 ℓ hℓ).neg).tendsto _).comp
      (physOf_tendsto hp hb hσ L hL s hs hlim)
  have hC : Tendsto (fun N => Real.exp (-tailE σ L N (eCoeG38 RR s (xN N)))) atTop (𝓝 1) := by
    have h0 : Tendsto (fun N => tailE σ L N (eCoeG38 RR s (xN N))) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun N => tailE_nonneg L hL N _) ?_ (tail_tendsto RR s hlim)
      filter_upwards [hsol] with N hS
      exact tailE_le RR L (RL_a hp hb hσ L hL) s hs1' N (xN N) hS.1
    have h1 := h0.neg
    rw [neg_zero] at h1
    have h2 := (Real.continuous_exp.tendsto 0).comp h1
    rw [Real.exp_zero] at h2
    exact h2
  have hD : Tendsto (fun N => |actualBirkhoffInput38.detTN N (xV N)|) atTop (𝓝 1) := by
    obtain ⟨-, -, h3⟩ := local_galerkin_finite_section Rad
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [h3 ε hε, hsol, hnormRad] with N hN hS hn
    rw [Real.dist_eq]
    exact hN _ (hxball N Rad hS hn.le)
  have hA0 : Tendsto (fun N => G (physOf (σ := σ) L s (eCoeG38 RR s (xN N)))) atTop (𝓝 (G (Ψ y))) := by
    rw [← hxΨ]
    exact (G.continuous.tendsto _).comp (physOf_tendsto hp hb hσ L hL s hs hlim)
  set H : ℕ → ℝ := fun N => G (physOf (σ := σ) L s (eCoeG38 RR s (xN N))) *
      (χ (ι2 (physOf (σ := σ) L s (eCoeG38 RR s (xN N)))) *
      Real.exp (-FP06HC.remTilde L s ℓ (physOf (σ := σ) L s (eCoeG38 RR s (xN N)))) *
      Real.exp (-tailE σ L N (eCoeG38 RR s (xN N))) / |actualBirkhoffInput38.detTN N (xV N)|) with hH
  have hHt : Tendsto H atTop
      (𝓝 (G (Ψ y) * (χ (ι2 (Ψ y)) * Real.exp (-FP06HC.remTilde L s ℓ (Ψ y)) * 1 / 1))) :=
    hA0.mul (((hA.mul hB).mul hC).div hD one_ne_zero)
  -- eventual form of the integrand
  have hev : ∀ᶠ N in atTop, Set.indicator (actualBirkhoffInput38.TN N '' ballV38 N (radiusR L R))
        (fun w => branchWeightG G ℓ ι2 χ N
          (Function.invFunOn (actualBirkhoffInput38.TN N) (ballV38 N (radiusR L R)) w))
        (zPlane L s ℓ N y) =
      if zPlane L s ℓ N y ∈ actualBirkhoffInput38.TN N '' ballV38 N (radiusR L R) then H N else 0 := by
    filter_upwards [eventually_ge_atTop N₁, hsol] with N hN hS
    rw [Set.indicator_apply]
    split_ifs with hz
    · rw [hbranch N hN hS hz]
      unfold branchWeightG branchWeight
      rw [gPt_eq_physOf hp hb hσ L hL s hs, tailA_eq L hL, hvx N hS]
    · rfl
  rw [hRz]
  by_cases hχ : χ (ι2 (Ψ y)) = 0
  · simp only [hχ, zero_mul, mul_zero]
    rw [hχ] at hHt
    simp only [zero_mul, zero_div, mul_zero] at hHt
    refine squeeze_zero_norm' ?_ (by simpa using hHt.norm)
    · filter_upwards [hev] with N hN
      rw [hN]
      split_ifs
      · exact le_rfl
      · simp
    all_goals simp
  · -- the branch eventually lies in the change-of-variable domain
    have hlt := norm_lt_of_ne χ hχc R hR hχ0 _ hχ
    have hxr : ‖eToSobG38 RR s (((1 + 1 : ℕ)) : ℝ) x‖ < radiusR L R := by
      have hw : ∀ m, carrierCoe38 (((1 + 1 : ℕ)) : ℝ) (eToSobG38 RR s (((1 + 1 : ℕ)) : ℝ) x) m =
          -((Real.sqrt L : ℂ) * (show WeightedHilbert (physicalSobolevWeight L 2) from ι2 (Ψ y)) (-m)) := by
        intro m
        rw [carrierCoe_eToSobG38, hι2, ← hxΨ, physOf_coeff hp hb hσ L hL s hs _ (eCoeG38_mem RR s x), neg_neg]
        field_simp
      have h1 := h2_le L hL (ι2 (Ψ y)) _ hw
      have hK : 0 < Real.sqrt (L * (1 + (L / (2 * Real.pi)) ^ 2) ^ 2) := Real.sqrt_pos.2 (by positivity)
      unfold radiusR
      calc _ ≤ Real.sqrt (L * (1 + (L / (2 * Real.pi)) ^ 2) ^ 2) * ‖ι2 (Ψ y)‖ := h1
        _ < Real.sqrt (L * (1 + (L / (2 * Real.pi)) ^ 2) ^ 2) * (2 * R) := mul_lt_mul_of_pos_left hlt hK
        _ = _ := by ring
    have hin : ∀ᶠ N in atTop, zPlane L s ℓ N y ∈ actualBirkhoffInput38.TN N '' ballV38 N (radiusR L R) := by
      filter_upwards [hnormT.eventually (gt_mem_nhds hxr), hsol] with N hn hS
      exact ⟨xV N, hxball N _ hS hn.le, hTx N hS⟩
    have hHt' : Tendsto H atTop (𝓝 (G (Ψ y) * (χ (ι2 (Ψ y)) * Real.exp (-FP06HC.remTilde L s ℓ (Ψ y))))) := by
      simpa using hHt
    refine hHt'.congr' ?_
    filter_upwards [hev, hin] with N h1 h2
    rw [h1, if_pos h2]


end MainG

/-- **`G`-weighted localized limit** (source FP-14 for a bounded continuous test `G` on the weighted space, at fixed
cutoff; copy of `localizedNormalizer_of_fixedN` with the factor `G`):
`∫ G(P_N x) χ(ι₂ P_N x) f_N(x) dΓ → ∫ G(Ψ z) χ(ι₂ Ψ z) e^{-R(z)} dΓ`. -/
theorem localized_limitG {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {σ : ℕ → ℝ} (hσ : IsConvexReference p b σ)
    [Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ)]
    {L : ℝ} (hL : 0 < L) {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p)
    (Γ : Measure (GaussianHilbert (evenSeries σ) L s))
    (ℓ : GaussianHilbert (evenSeries σ) L s →L[ℝ] lp (fun _ : ℤ => ℂ) 2)
    (Ψ : GaussianHilbert (evenSeries σ) L s → GaussianHilbert (evenSeries σ) L s)
    (hΓp : IsProbabilityMeasure Γ)
    (hΓm : Γ.map (cmPhysicalCoefficients (evenSeries σ) L s) = fourierCoordinateLaw (evenSeries σ) L)
    (hℓ : ∀ x n, (ℓ x : ℤ → ℂ) n = cmPhysicalCoefficients (evenSeries σ) L s x n)
    (hΨ : ∀ z n, cmPhysicalCoefficients (evenSeries σ) L s (Ψ z) n = -((Real.sqrt L : ℂ)⁻¹ *
        NlsGge.Birkhoff.fourierSeq38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) (-n)))
    (ι2 : GaussianHilbert (evenSeries σ) L s →L[ℝ] PeriodicSobolev L 2)
    (hι2 : ∀ x n, (show WeightedHilbert (physicalSobolevWeight L 2) from ι2 x) n =
      cmPhysicalCoefficients (evenSeries σ) L s x n)
    {R : ℝ} (hR : 0 < R) (χ : PeriodicSobolev L 2 → ℝ) (hχc : Continuous χ) (hχb : ∀ y, 0 ≤ χ y ∧ χ y ≤ 1)
    (hχ0 : ∀ y, 2 * R < ‖y‖ → χ y = 0)
    (G : BoundedContinuousFunction (GaussianHilbert (evenSeries σ) L s) ℝ) :
    Tendsto (fun N : ℕ => ∫ x, G (weightedRealProjectionContinuous
          (cmPhysicalAmbientWeight (evenSeries σ) L s) (symmetricModes N) x) * χ (ι2 (weightedRealProjectionContinuous
          (cmPhysicalAmbientWeight (evenSeries σ) L s) (symmetricModes N) x)) *
          fourierLikelihood σ L N (cmPhysicalCoefficients (evenSeries σ) L s x) ∂Γ) atTop
      (𝓝 (∫ z, G (Ψ z) * (χ (ι2 (Ψ z)) *
        Real.exp (-(remainderLFP (evenSeries σ) L (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z))))) ∂Γ)) := by
  obtain ⟨N₀, hN₀⟩ := fixedN_identityG hp hb hσ hL hs1 hs2 Γ ℓ hΓm hℓ ι2 hι2 hR χ hχc hχ0 G
  obtain ⟨N₁, hN₁⟩ := FP14FiniteNR2.fp14_fixedN_identity p b hp hb σ hσ L hL s hs1 hs2 Γ ℓ hΓp hΓm hℓ ι2 hι2
    R hR χ hχc hχb hχ0
  obtain ⟨ρm, hρ⟩ := FP06HC.rho_exists (σ := σ) L s
  have hρm := FP06HC.measurable_rho ρm hρ
  have hmap := FP06HC.map_rho ρm hρ Γ hΓm
  have hΨc := FP04HC.psi_continuous hp hb hσ L hL s hs1 hs2 ℓ hℓ Ψ hΨ
  set f : GaussianHilbert (evenSeries σ) L s → ℝ := fun z => G (Ψ z) * (χ (ι2 (Ψ z)) *
    Real.exp (-(remainderLFP (evenSeries σ) L (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z))))) with hf
  have hfc : Continuous f :=
    (G.continuous.comp hΨc).mul (((hχc.comp ι2.continuous).comp hΨc).mul
      (Real.continuous_exp.comp (FP04HC.remainder_continuous hp hb hσ L hL s hs1 hs2 ℓ hℓ Ψ hΨ).neg))
  have hint : ∫ z, f (ρm z) ∂Γ = ∫ z, f z ∂Γ := by
    rw [← integral_map hρm.aemeasurable hfc.aestronglyMeasurable, hmap]
  have hpt : ∀ z, Tendsto (fun N => fixedNIntegrandG G ℓ ι2 χ R N (cmPhysicalCoefficients (evenSeries σ) L s z))
      atTop (𝓝 (f (ρm z))) := by
    intro z
    have e : ∀ N, fixedNIntegrandG G ℓ ι2 χ R N (cmPhysicalCoefficients (evenSeries σ) L s z) =
        Set.indicator (actualBirkhoffInput38.TN N '' ballV38 N (radiusR L R))
          (fun w => branchWeightG G ℓ ι2 χ N
            (Function.invFunOn (actualBirkhoffInput38.TN N) (ballV38 N (radiusR L R)) w))
          (zPlane L s ℓ N (ρm z)) := fun N => by
      unfold fixedNIntegrandG
      rw [toVc_eq_zPlane L s ℓ hℓ N (ρm z) z (hρ z)]
    simp only [e]
    exact pointwiseG hp hb hσ L hL s hs1 hs2 ℓ hℓ Ψ hΨ ι2 hι2 R hR χ hχc hχ0 G (ρm z)
  have hDCT : Tendsto (fun N => ∫ z, fixedNIntegrandG G ℓ ι2 χ R N
      (cmPhysicalCoefficients (evenSeries σ) L s z) ∂Γ) atTop (𝓝 (∫ z, f (ρm z) ∂Γ)) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ => 2 * ‖G‖)
      (eventually_atTop.2 ⟨N₀, fun N hN => ((hN₀ N hN).2.comp
        (continuous_cmPhysicalCoefficients (evenSeries σ) L s).measurable).aestronglyMeasurable⟩)
      (eventually_atTop.2 ⟨N₁, fun N hN => Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs]
        exact abs_fixedNIntegrandG_le G ℓ ι2 χ R N _ ((hN₁ N hN).2.2 _)⟩)
      (integrable_const _) (Eventually.of_forall hpt)
  rw [hint] at hDCT
  exact hDCT.congr' (eventually_atTop.2 ⟨N₀, fun N hN => ((hN₀ N hN).1).symm⟩)

end NlsGge.Signed.Periodic.P1FP14


end -- noncomputable section of part 1

/-! ===== Part 2 (p1-fp14): the FP-14 literal objects, bridges, non-limit clauses and the root.

namespace `FP14Stmt`, because `NlsGge.Signed.Periodic.planeEnergy/liftedLikelihood` are already FP-15's (different) defs
in the frozen candidate.  `remainderTermFP`/`remainderLFP`/`finiteGapRelNorm` are the frozen FiniteGapLimitEnergy defs
(identical bodies; checked by `rfl` in the probe).  The ported lemmas in `FP14Stmt.Aux` are q1
LocalFourierIdentificationObjects.lean lines 41-110 and 121-193 verbatim (that module is not in the frozen tree). -/
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction ContDiff

namespace NlsGge.Signed.Periodic.FP14Stmt
open NlsGge.Signed NlsGge.Hierarchy.Positive NlsGge.Pilot NlsGge.GKDefinitionDesign NlsGge.SpectralFoundations
open NlsGge.Signed.Periodic.FiniteGap

/-- Full charge energy `E_{σ,L}` of the shared Fourier chart (`FourierChartIdentification.fourierChart`: the smooth field
`∑_{|n|≤N} fourierTerm L (z_n) n`, zero mode included) of the modes `|n| ≤ N` of a coefficient sequence. -/
def planeEnergy (σ : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (N : ℕ) (c : ℤ → ℂ) : ℝ :=
  ∑' j : ℕ, σ j * periodCharge j L
    (FourierChart.fourierChart L hL N (fun m : FourierChart.Modes N => c m)).val.toFun

/-- Lifted Fourier likelihood `f_{S;S,L,N} = exp[-E(P_N u) + ∑_{|n|≤N} a_n |û_n|²]`, `a_n = S(2πn/L)`. -/
def liftedLikelihood (σ : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (N : ℕ) (c : ℤ → ℂ) : ℝ :=
  Real.exp (-planeEnergy σ L hL N c +
    ∑ n ∈ FourierChart.Modes N, evenSeries σ (physicalFrequency L n) * ‖c n‖ ^ 2)

end NlsGge.Signed.Periodic.FP14Stmt

namespace NlsGge.Signed.Periodic.FP14Stmt.Aux
open NlsGge.Signed NlsGge.Pilot NlsGge.GKDefinitionDesign NlsGge.Probability
open CP7PhysicalPeriodProbe NlsGge.Hierarchy.Positive

/-- `Fin (2N+1) ≃ Modes N`, `i ↦ i − N`. -/
def modesEquiv (N : ℕ) : Fin (2 * N + 1) ≃ ↥(FourierChart.Modes N) :=
  Equiv.ofBijective (fun i => ⟨mode N i, by
      have := i.2
      simp only [Finset.mem_Icc, mode]
      omega⟩) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun i j h => ?_, by simp; omega⟩
    have h' : mode N i = mode N j := congrArg Subtype.val h
    unfold mode at h'
    apply Fin.ext
    omega)

theorem modesEquiv_val (N : ℕ) (i : Fin (2 * N + 1)) : ((modesEquiv N i : ↥(FourierChart.Modes N)) : ℤ) = mode N i := rfl

/-- The shared Fourier chart field is the literal plane synthesis. -/
theorem fourierChart_eq_planeField (L : ℝ) (hL : 0 < L) (N : ℕ) (c : ↥(FourierChart.Modes N) → ℂ) :
    (FourierChart.fourierChart L hL N c).val.toFun = CP7PhysicalPeriodProbe.planeField L N (fun i => c (modesEquiv N i)) := by
  funext x
  rw [FourierChart.fourierChart_toFun]
  unfold CP7PhysicalPeriodProbe.planeField
  rw [← Equiv.sum_comp (modesEquiv N), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold NlsGge.InfiniteVolume.fourierTerm
  have hf : NlsGge.InfiniteVolume.freq L ((modesEquiv N i : ↥(FourierChart.Modes N)) : ℤ) =
      physicalFrequency L (mode N i) := rfl
  rw [hf]
  push_cast
  ring_nf

/-- FP-02 bridge on the shared chart: the full charge series converges at every Fourier chart field. -/
theorem fourierChart_energy_summable {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {σ : ℕ → ℝ} (hσ : IsConvexReference p b σ)
    (L : ℝ) (hL : 0 < L) (N : ℕ) (c : ↥(FourierChart.Modes N) → ℂ) :
    Summable fun j : ℕ => σ j * periodCharge j L (FourierChart.fourierChart L hL N c).val.toFun := by
  obtain ⟨B, η, hW⟩ := hσ
  have := energySummable_plane hp hb L hL σ B hW.2.2.1 N (fun i => c (modesEquiv N i))
  rwa [← fourierChart_eq_planeField L hL N c] at this

/-- The Fourier-plane energy density `e^{-E(P_N u)}` is Lebesgue integrable on the mode coordinates (FP-02: finite partition). -/
theorem integrable_exp_planeEnergy {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {σ : ℕ → ℝ} (hσ : IsConvexReference p b σ)
    (L : ℝ) (hL : 0 < L) (N : ℕ) :
    Integrable (fun c : ↥(FourierChart.Modes N) → ℂ =>
      Real.exp (-∑' j : ℕ, σ j * periodCharge j L (FourierChart.fourierChart L hL N c).val.toFun)) volume := by
  obtain ⟨hEa, hEb, h0, h2, -⟩ := physical_period_normalizers L hL p b hp hb σ hσ (0 : ℕ →₀ ℝ) N
  unfold rawCanonical at h2
  simp only [Finsupp.coe_zero, Pi.zero_apply, add_zero] at h2
  set E0 : (↥(FourierChart.Modes N) → ℂ) → ℝ := fun c =>
    ∑' j : ℕ, σ j * periodCharge j L (FourierChart.fourierChart L hL N c).val.toFun with hE0
  have hmeas : Measurable (fun c : ↥(FourierChart.Modes N) → ℂ => Real.exp (-E0 c)) :=
    Real.measurable_exp.comp (FourierChart.measurable_fourierEnergy σ L hL N).neg
  have hmp := MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : ↥(FourierChart.Modes N) => ℂ) (modesEquiv N)
  have hG : Measurable (fun c : ↥(FourierChart.Modes N) → ℂ => ENNReal.ofReal (Real.exp (-E0 c))) :=
    ENNReal.measurable_ofReal.comp hmeas
  have htrans := hmp.lintegral_comp hG
  have hfin : ∫⁻ c, ENNReal.ofReal (Real.exp (-E0 c)) < ⊤ := by
    rw [← htrans]
    refine lt_of_le_of_lt (le_of_eq ?_) h2
    refine lintegral_congr fun x => ?_
    simp only [hE0]
    congr 3
    refine tsum_congr fun j => ?_
    rw [fourierChart_eq_planeField]
    congr 3
    funext i
    rw [MeasurableEquiv.coe_piCongrLeft]
    simp [Equiv.piCongrLeft_apply_eq_cast]
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun c => (Real.exp_pos _).le)]
  exact hfin

/-- The lifted likelihood is `Γ`-integrable: `∫ f dΓ = ∏ a_n/π · ∫ e^{-E}` (finite Gaussian density + FP-02 partition). -/
theorem lifted_integrable {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {σ : ℕ → ℝ} (hσ : IsConvexReference p b σ)
    [Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ)] (L : ℝ) (hL : 0 < L) (s : ℝ)
    (Γ : Measure (GaussianHilbert (evenSeries σ) L s))
    (hΓm : Γ.map (cmPhysicalCoefficients (evenSeries σ) L s) = fourierCoordinateLaw (evenSeries σ) L) (N : ℕ) :
    Integrable (fun u => liftedLikelihood σ L hL N (cmPhysicalCoefficients (evenSeries σ) L s u)) Γ := by
  have hapos : ∀ i : ↥(FourierChart.Modes N), 0 < evenSeries σ (2 * Real.pi * ((i : ℤ) : ℝ) / L) :=
    fun i => (Fact.out : ∀ ξ : ℝ, 0 < evenSeries σ ξ) _
  set a : ↥(FourierChart.Modes N) → ℝ := fun i => evenSeries σ (2 * Real.pi * ((i : ℤ) : ℝ) / L) with ha
  set E0 : (↥(FourierChart.Modes N) → ℂ) → ℝ := fun c =>
    ∑' j : ℕ, σ j * periodCharge j L (FourierChart.fourierChart L hL N c).val.toFun with hE0
  set G : (↥(FourierChart.Modes N) → ℂ) → ℝ := fun c =>
    Real.exp (-E0 c + ∑ n : ↥(FourierChart.Modes N), a n * ‖c n‖ ^ 2) with hG
  have hGm : Measurable G := by
    refine Real.measurable_exp.comp ?_
    exact ((FourierChart.measurable_fourierEnergy σ L hL N).neg).add (by fun_prop)
  have hmap := activeCoords_map (σ := σ) L s (FourierChart.Modes N) Γ hΓm
  have hmeasA := measurable_activeCoords (σ := σ) L s (FourierChart.Modes N)
  have hfun : (fun u => liftedLikelihood σ L hL N (cmPhysicalCoefficients (evenSeries σ) L s u)) =
      fun u => G (activeCoords (σ := σ) L s (FourierChart.Modes N) u) := by
    funext u
    unfold liftedLikelihood planeEnergy
    simp only [hG, hE0, ha, activeCoords]
    rw [← Finset.sum_coe_sort (FourierChart.Modes N)]
    rfl
  rw [hfun]
  refine (integrable_map_measure hGm.aestronglyMeasurable hmeasA.aemeasurable).mp ?_
  rw [hmap]
  set pdf : (↥(FourierChart.Modes N) → ℂ) → ℝ := fun ζ => ∏ i : ↥(FourierChart.Modes N), (a i / Real.pi) * Real.exp (-a i * ‖ζ i‖ ^ 2) with hpdf
  have hden : NlsGge.Measure.finiteComplexGaussian a =
      (volume : Measure (↥(FourierChart.Modes N) → ℂ)).withDensity (fun ζ => ENNReal.ofReal (pdf ζ)) :=
    NlsGge.Measure.finiteComplexGaussian_density a hapos
  have hpdfm : Measurable pdf := NlsGge.Measure.measurable_finiteGaussianPDF a
  have hpdfnn : ∀ ζ, 0 ≤ pdf ζ := fun ζ => Finset.prod_nonneg fun i _ =>
    mul_nonneg (div_nonneg (hapos i).le Real.pi_pos.le) (Real.exp_pos _).le
  have hdens : Measurable (fun ζ : ↥(FourierChart.Modes N) → ℂ => ENNReal.ofReal (pdf ζ)) :=
    ENNReal.measurable_ofReal.comp hpdfm
  rw [show NlsGge.Measure.finiteComplexGaussian (fun i : ↥(FourierChart.Modes N) => evenSeries σ (2 * Real.pi * ((i : ℤ) : ℝ) / L)) =
    NlsGge.Measure.finiteComplexGaussian a from rfl, hden,
    integrable_withDensity_iff hdens (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  set C : ℝ := ∏ i : ↥(FourierChart.Modes N), a i / Real.pi with hC
  have hprod : ∀ ζ, (ENNReal.ofReal (pdf ζ)).toReal • G ζ = C * Real.exp (-E0 ζ) := by
    intro ζ
    rw [ENNReal.toReal_ofReal (hpdfnn ζ), smul_eq_mul]
    have e1 : pdf ζ = C * Real.exp (-∑ i : ↥(FourierChart.Modes N), a i * ‖ζ i‖ ^ 2) := by
      simp only [hpdf, hC]
      rw [Finset.prod_mul_distrib, ← Real.exp_sum]
      congr 2
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1, hG]
    rw [mul_assoc, ← Real.exp_add]
    congr 2; ring
  exact ((integrable_exp_planeEnergy hp hb hσ L hL N).const_mul C).congr
    (Filter.Eventually.of_forall fun ζ => by
      have h := (hprod ζ).symm
      rw [smul_eq_mul] at h
      change C * Real.exp (-E0 ζ) = G ζ * _
      rw [mul_comm (G ζ)]; exact h)

/-- Weighted tests: a bounded continuous test and a `[0,1]` cutoff against an integrable likelihood. -/
theorem weighted_tests_integrable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {H : Type*} [TopologicalSpace H] [MeasurableSpace H] [OpensMeasurableSpace H] (Γ : Measure H)
    (lik : H → ℝ) (hlik : Integrable lik Γ) (G : BoundedContinuousFunction X ℝ) (T : H → X) (hT : Continuous T)
    (χ : Y → ℝ) (hχc : Continuous χ) (hχ01 : ∀ y, 0 ≤ χ y ∧ χ y ≤ 1) (S : H → Y) (hS : Continuous S) :
    Integrable (fun u => G (T u) * χ (S u) * lik u) Γ := by
  have hf : Continuous (fun u => G (T u) * χ (S u)) := (G.continuous.comp hT).mul (hχc.comp hS)
  refine hlik.bdd_mul hf.aestronglyMeasurable (c := ‖G‖) (Filter.Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have h1 : |G (T u)| ≤ ‖G‖ := by simpa [Real.norm_eq_abs] using G.norm_coe_le_norm (T u)
  have h2 : |χ (S u)| ≤ 1 := by rw [abs_of_nonneg (hχ01 _).1]; exact (hχ01 _).2
  calc |G (T u)| * |χ (S u)| ≤ ‖G‖ * 1 := mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
    _ = ‖G‖ := mul_one _

/-- The FP-14 lifted likelihood is the FP-06 probe likelihood (same chart field, same mode set, same frequencies). -/
theorem lifted_eq (σ : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (N : ℕ) (c : ℤ → ℂ) :
    liftedLikelihood σ L hL N c =
      NlsGge.Signed.Periodic.FixedChargeRoot.CP7FP06Probe.fourierLikelihood σ L N c := by
  have h : (FourierChart.fourierChart L hL N (fun m : FourierChart.Modes N => c m)).val.toFun =
      fourierPartial L N c :=
    NlsGge.Signed.Periodic.FP14FiniteNR2.fourierPartial_congr L N (fun n hn => by
      have hn' : n ∈ FourierChart.Modes N := hn
      simp [FiniteGap.extZeroFun, hn'])
  unfold liftedLikelihood planeEnergy NlsGge.Signed.Periodic.FixedChargeRoot.CP7FP06Probe.fourierLikelihood
    NlsGge.Signed.chargeEnergy
  rw [h]
  rfl

/-- `Z · ∫ F dμ = ∫ F(Ψ z) e^{-R(z)} dΓ` for `μ = Ψ_*(Z⁻¹ e^{-R} Γ)`, `Z = ∫ e^{-R} dΓ > 0`. -/
theorem integral_mu_eq {H : Type*} [TopologicalSpace H] [MeasurableSpace H] [OpensMeasurableSpace H]
    [TopologicalSpace.PseudoMetrizableSpace H] (Γ : Measure H) (Ψ : H → H) (hΨm : Measurable Ψ)
    (Rz : H → ℝ) (hRz : AEMeasurable Rz Γ) (hZ : 0 < ∫ z, Real.exp (-Rz z) ∂Γ) (F : H → ℝ) (hF : Continuous F) :
    (∫ z, Real.exp (-Rz z) ∂Γ) * ∫ u, F u ∂(Measure.map Ψ ((ENNReal.ofReal (∫ z, Real.exp (-Rz z) ∂Γ))⁻¹ •
        Γ.withDensity fun z => ENNReal.ofReal (Real.exp (-Rz z)))) =
      ∫ z, F (Ψ z) * Real.exp (-Rz z) ∂Γ := by
  have hfm : AEMeasurable (fun z => ENNReal.ofReal (Real.exp (-Rz z))) Γ :=
    (Real.measurable_exp.comp_aemeasurable hRz.neg).ennreal_ofReal
  rw [integral_map hΨm.aemeasurable hF.aestronglyMeasurable, integral_smul_measure,
    integral_withDensity_eq_integral_toReal_smul₀ (f := fun z => ENNReal.ofReal (Real.exp (-Rz z))) hfm
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hZ.le, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hZ.ne', one_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  ring

/-- Clause (a) for the literal FP-14 objects (from `localized_limitG`, `lifted_eq`, `integral_mu_eq`). -/
theorem clause_a {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {σ : ℕ → ℝ} (hσ : IsConvexReference p b σ)
    [Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ)] {L : ℝ} (hL : 0 < L) {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p)
    (Γ : Measure (GaussianHilbert (evenSeries σ) L s))
    (ℓ : GaussianHilbert (evenSeries σ) L s →L[ℝ] lp (fun _ : ℤ => ℂ) 2)
    (Ψ : GaussianHilbert (evenSeries σ) L s → GaussianHilbert (evenSeries σ) L s)
    (hΓp : IsProbabilityMeasure Γ)
    (hΓm : Γ.map (cmPhysicalCoefficients (evenSeries σ) L s) = fourierCoordinateLaw (evenSeries σ) L)
    (hℓ : ∀ x n, (ℓ x : ℤ → ℂ) n = cmPhysicalCoefficients (evenSeries σ) L s x n) (hΨm : Measurable Ψ)
    (hΨ : ∀ z n, cmPhysicalCoefficients (evenSeries σ) L s (Ψ z) n = -((Real.sqrt L : ℂ)⁻¹ *
        NlsGge.Birkhoff.fourierSeq38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) (-n)))
    (ι₂ : GaussianHilbert (evenSeries σ) L s →L[ℝ] PeriodicSobolev L 2)
    (hι₂ : ∀ x n, (show WeightedHilbert (physicalSobolevWeight L 2) from ι₂ x) n =
      cmPhysicalCoefficients (evenSeries σ) L s x n)
    {R : ℝ} (hR : 0 < R) (χ : PeriodicSobolev L 2 → ℝ) (hχc : Continuous χ) (hχ01 : ∀ y, 0 ≤ χ y ∧ χ y ≤ 1)
    (hχ0 : ∀ y, 2 * R < ‖y‖ → χ y = 0)
    (hAEM : AEMeasurable (fun z => remainderLFP (evenSeries σ) L
      (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z))) Γ)
    (hZ : 0 < ∫ z, Real.exp (-remainderLFP (evenSeries σ) L
      (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z))) ∂Γ)
    (G : BoundedContinuousFunction (GaussianHilbert (evenSeries σ) L s) ℝ) :
    Tendsto (fun N : ℕ => ∫ u, G (weightedRealProjectionContinuous
          (cmPhysicalAmbientWeight (evenSeries σ) L s) (symmetricModes N) u) * χ (ι₂ (weightedRealProjectionContinuous
          (cmPhysicalAmbientWeight (evenSeries σ) L s) (symmetricModes N) u)) *
          liftedLikelihood σ L hL N (cmPhysicalCoefficients (evenSeries σ) L s u) ∂Γ) atTop
      (𝓝 ((∫ z, Real.exp (-remainderLFP (evenSeries σ) L
          (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z))) ∂Γ) *
        ∫ u, G u * χ (ι₂ u) ∂(Measure.map Ψ ((ENNReal.ofReal (∫ z, Real.exp (-remainderLFP (evenSeries σ) L
          (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z))) ∂Γ))⁻¹ •
          Γ.withDensity fun z => ENNReal.ofReal (Real.exp (-remainderLFP (evenSeries σ) L
            (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)))))))) := by
  have hlim := NlsGge.Signed.Periodic.P1FP14.localized_limitG hp hb hσ hL hs1 hs2 Γ ℓ Ψ hΓp hΓm hℓ hΨ ι₂ hι₂ hR
    χ hχc hχ01 hχ0 G
  have e1 : (fun N : ℕ => ∫ u, G (weightedRealProjectionContinuous
          (cmPhysicalAmbientWeight (evenSeries σ) L s) (symmetricModes N) u) * χ (ι₂ (weightedRealProjectionContinuous
          (cmPhysicalAmbientWeight (evenSeries σ) L s) (symmetricModes N) u)) *
          liftedLikelihood σ L hL N (cmPhysicalCoefficients (evenSeries σ) L s u) ∂Γ) =
      fun N : ℕ => ∫ u, G (weightedRealProjectionContinuous
          (cmPhysicalAmbientWeight (evenSeries σ) L s) (symmetricModes N) u) * χ (ι₂ (weightedRealProjectionContinuous
          (cmPhysicalAmbientWeight (evenSeries σ) L s) (symmetricModes N) u)) *
          NlsGge.Signed.Periodic.FixedChargeRoot.CP7FP06Probe.fourierLikelihood σ L N
            (cmPhysicalCoefficients (evenSeries σ) L s u) ∂Γ := by
    funext N
    simp only [lifted_eq]
  rw [e1, integral_mu_eq Γ Ψ hΨm _ hAEM hZ (fun u => G u * χ (ι₂ u))
    (G.continuous.mul (hχc.comp ι₂.continuous))]
  have e2 : (∫ z, G (Ψ z) * χ (ι₂ (Ψ z)) * Real.exp (-remainderLFP (evenSeries σ) L
      (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z))) ∂Γ) =
      ∫ z, G (Ψ z) * (χ (ι₂ (Ψ z)) * Real.exp (-(remainderLFP (evenSeries σ) L
        (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z))))) ∂Γ :=
    integral_congr_ae (Eventually.of_forall fun z => mul_assoc _ _ _)
  rw [e2]
  exact hlim

/-- Clause (b) from clause (a) applied to `G ∘ ι_m`. -/
theorem clause_b {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {σ : ℕ → ℝ} (hσ : IsConvexReference p b σ)
    [Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ)] {L : ℝ} (hL : 0 < L) {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p)
    (Γ : Measure (GaussianHilbert (evenSeries σ) L s))
    (ℓ : GaussianHilbert (evenSeries σ) L s →L[ℝ] lp (fun _ : ℤ => ℂ) 2)
    (Ψ : GaussianHilbert (evenSeries σ) L s → GaussianHilbert (evenSeries σ) L s)
    (hΓp : IsProbabilityMeasure Γ)
    (hΓm : Γ.map (cmPhysicalCoefficients (evenSeries σ) L s) = fourierCoordinateLaw (evenSeries σ) L)
    (hℓ : ∀ x n, (ℓ x : ℤ → ℂ) n = cmPhysicalCoefficients (evenSeries σ) L s x n) (hΨm : Measurable Ψ)
    (hΨ : ∀ z n, cmPhysicalCoefficients (evenSeries σ) L s (Ψ z) n = -((Real.sqrt L : ℂ)⁻¹ *
        NlsGge.Birkhoff.fourierSeq38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) (-n)))
    (ι₂ : GaussianHilbert (evenSeries σ) L s →L[ℝ] PeriodicSobolev L 2)
    (hι₂ : ∀ x n, (show WeightedHilbert (physicalSobolevWeight L 2) from ι₂ x) n =
      cmPhysicalCoefficients (evenSeries σ) L s x n)
    {R : ℝ} (hR : 0 < R) (χ : PeriodicSobolev L 2 → ℝ) (hχc : Continuous χ) (hχ01 : ∀ y, 0 ≤ χ y ∧ χ y ≤ 1)
    (hχ0 : ∀ y, 2 * R < ‖y‖ → χ y = 0)
    (hAEM : AEMeasurable (fun z => remainderLFP (evenSeries σ) L
      (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z))) Γ)
    (hZ : 0 < ∫ z, Real.exp (-remainderLFP (evenSeries σ) L
      (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z))) ∂Γ)
    (m : ℕ) :
    ∃ ιm : GaussianHilbert (evenSeries σ) L s →L[ℝ] PeriodicSobolev L m,
      (∀ x n, (show WeightedHilbert (physicalSobolevWeight L m) from ιm x) n =
        cmPhysicalCoefficients (evenSeries σ) L s x n) ∧
      ∀ G : BoundedContinuousFunction (PeriodicSobolev L m) ℝ,
        (∀ N : ℕ, Integrable (fun u => G (ιm (weightedRealProjectionContinuous
            (cmPhysicalAmbientWeight (evenSeries σ) L s) (symmetricModes N) u)) *
            χ (ι₂ (weightedRealProjectionContinuous (cmPhysicalAmbientWeight (evenSeries σ) L s) (symmetricModes N) u)) *
            liftedLikelihood σ L hL N (cmPhysicalCoefficients (evenSeries σ) L s u)) Γ) ∧
        Tendsto (fun N : ℕ => ∫ u, G (ιm (weightedRealProjectionContinuous
            (cmPhysicalAmbientWeight (evenSeries σ) L s) (symmetricModes N) u)) *
            χ (ι₂ (weightedRealProjectionContinuous (cmPhysicalAmbientWeight (evenSeries σ) L s) (symmetricModes N) u)) *
            liftedLikelihood σ L hL N (cmPhysicalCoefficients (evenSeries σ) L s u) ∂Γ) atTop
          (𝓝 ((∫ z, Real.exp (-remainderLFP (evenSeries σ) L
              (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z))) ∂Γ) *
            ∫ u, G (ιm u) * χ (ι₂ u) ∂(Measure.map Ψ ((ENNReal.ofReal (∫ z, Real.exp (-remainderLFP (evenSeries σ) L
              (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z))) ∂Γ))⁻¹ •
              Γ.withDensity fun z => ENNReal.ofReal (Real.exp (-remainderLFP (evenSeries σ) L
                (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)))))))) := by
  obtain ⟨ιm, hιm⟩ := NlsGge.Signed.Periodic.iota_exists (by linarith : (0 : ℝ) < p) hb hσ L s
    (by linarith : (0 : ℝ) ≤ s) m
  have hPN : ∀ N, Continuous (weightedRealProjectionContinuous (cmPhysicalAmbientWeight (evenSeries σ) L s)
      (symmetricModes N)) := fun N => (weightedRealProjectionContinuous _ _).continuous
  refine ⟨ιm, hιm, fun G => ⟨fun N => weighted_tests_integrable Γ _
    (lifted_integrable hp hb hσ L hL s Γ hΓm N) G _ (ιm.continuous.comp (hPN N)) χ hχc hχ01 _
    (ι₂.continuous.comp (hPN N)), ?_⟩⟩
  exact clause_a hp hb hσ hL hs1 hs2 Γ ℓ Ψ hΓp hΓm hℓ hΨm hΨ ι₂ hι₂ hR χ hχc hχ01 hχ0 hAEM hZ
    (G.compContinuous ⟨ιm, ιm.continuous⟩)

end NlsGge.Signed.Periodic.FP14Stmt.Aux

namespace NlsGge.Signed.Periodic.FP14Stmt
open NlsGge.Signed NlsGge.Hierarchy.Positive NlsGge.Pilot NlsGge.GKDefinitionDesign NlsGge.SpectralFoundations
open NlsGge.Signed.Periodic.FiniteGap

/--
named `_root_.NlsGge.Signed.Periodic.localized_fourier_identification` (crosswalk name) and elaborated inside
`FP14Stmt` so that `planeEnergy`/`liftedLikelihood` denote the literal FP-14 definitions. -/
theorem _root_.NlsGge.Signed.Periodic.localized_fourier_identification (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ)
    (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L) (s : ℝ) (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p)
    (R : ℝ) (hR : 0 < R) (χ : PeriodicSobolev L 2 → ℝ) (hχc : Continuous χ)
    (hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (hχ1 : ∀ x, ‖x‖ ≤ R → χ x = 1) (hχ0 : ∀ x, 2 * R < ‖x‖ → χ x = 0) :
    letI : Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ) :=
      ⟨IsConvexReference.evenSeries_pos (by linarith) hσ⟩
    let coeff : GaussianHilbert (evenSeries σ) L s → ℤ → ℂ :=
      NlsGge.Probability.cmPhysicalCoefficients (evenSeries σ) L s
    let PN : ℕ → GaussianHilbert (evenSeries σ) L s →L[ℝ] GaussianHilbert (evenSeries σ) L s := fun N =>
      weightedRealProjectionContinuous (NlsGge.Probability.cmPhysicalAmbientWeight (evenSeries σ) L s)
        (symmetricModes N)
    ∃ (Γ : Measure (GaussianHilbert (evenSeries σ) L s))
      (ι₂ : GaussianHilbert (evenSeries σ) L s →L[ℝ] PeriodicSobolev L 2)
      (ℓ : GaussianHilbert (evenSeries σ) L s →L[ℝ] lp (fun _ : ℤ => ℂ) 2)
      (Ψ : GaussianHilbert (evenSeries σ) L s → GaussianHilbert (evenSeries σ) L s),
      IsProbabilityMeasure Γ ∧ Γ.map coeff = fourierCoordinateLaw (evenSeries σ) L ∧
      (∀ x n, (show WeightedHilbert (physicalSobolevWeight L 2) from ι₂ x) n = coeff x n) ∧ (∀ x n, (ℓ x : ℤ → ℂ) n = coeff x n) ∧
      Measurable Ψ ∧
      -- Ψ z = Fourier coefficients of the physical field Φ_L⁻¹ z (unit class Φ_1⁻¹(√L z))
      (∀ z n, coeff (Ψ z) n = -((Real.sqrt L : ℂ)⁻¹ *
        NlsGge.Birkhoff.fourierSeq38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) (-n))) ∧
      let Rz : GaussianHilbert (evenSeries σ) L s → ℝ := fun z =>
        remainderLFP (evenSeries σ) L (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z))
      let Z : ℝ := ∫ z, Real.exp (-Rz z) ∂Γ
      let μ : Measure (GaussianHilbert (evenSeries σ) L s) :=
        Measure.map Ψ ((ENNReal.ofReal Z)⁻¹ • Γ.withDensity fun z => ENNReal.ofReal (Real.exp (-Rz z)))
      -- FP-02 bridge (before `planeEnergy`'s tsum is used): the full charge series converges on every Fourier plane
      (∀ (N : ℕ) (c : FourierChart.Modes N → ℂ),
        Summable fun j : ℕ => σ j * periodCharge j L (FourierChart.fourierChart L hL N c).val.toFun) ∧
      -- the finite Fourier expectations are genuine: the lifted likelihood and every tested integrand are Γ-integrable
      (∀ N : ℕ, Integrable (fun u => liftedLikelihood σ L hL N (coeff u)) Γ) ∧
      (∀ (G : BoundedContinuousFunction (GaussianHilbert (evenSeries σ) L s) ℝ) (N : ℕ),
        Integrable (fun u => G (PN N u) * χ (ι₂ (PN N u)) * liftedLikelihood σ L hL N (coeff u)) Γ) ∧
      -- source identification of the remainder and of the limit law (FP-04 rev2): the remainder series is a genuine
      -- nonnegative absolutely convergent sum of interval-integrable terms on Γ-almost every input, Rz is measurable,
      -- `0 < Z ≤ 1`, and μ is the weak limit of the guarded finite-gap laws along every increasing exhaustion
      (∀ᵐ z ∂Γ, (∀ n : ℤ, IntervalIntegrable (fun x => (evenSeries σ (2 * x / L) - evenSeries σ (2 * Real.pi * n / L)) *
            actualGapHeightE02_38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) x) volume
          (actualGapLowerAllE02_38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) n)
          (actualGapUpperAllE02_38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) n)) ∧
        Summable (fun n : ℤ => |remainderTermFP (evenSeries σ) L
          (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) n|) ∧ 0 ≤ Rz z) ∧
      (Integrable (fun z => Real.exp (-Rz z)) Γ ∧ AEMeasurable Rz Γ ∧ 0 < Z ∧ Z ≤ 1) ∧
      (∀ Λ : Finset ℤ, ∃ hE : FiniteGapEnergySummable σ L hL Λ,
        0 < finiteGapPartition σ L hL Λ hE ∧ finiteGapPartition σ L hL Λ hE < ⊤) ∧
      (∀ Λ : Finset ℤ, (∃ e : (Λ → ℂ) → GaussianHilbert (evenSeries σ) L s,
          ∀ z n, coeff (e z) n = extZeroFun Λ z n) ∧
        ∀ e : (Λ → ℂ) → GaussianHilbert (evenSeries σ) L s, (∀ z n, coeff (e z) n = extZeroFun Λ z n) →
          ∀ z n, coeff (Ψ (e z)) n = smoothFourierCoefficients L (finiteGapChart L hL Λ z) n) ∧
      (∀ Λ : ℕ → Finset ℤ, Monotone Λ → (∀ n : ℤ, ∃ k, n ∈ Λ k) →
        ∀ (hE : ∀ k, FiniteGapEnergySummable σ L hL (Λ k))
          (hpos : ∀ k, 0 < finiteGapPartition σ L hL (Λ k) (hE k))
          (hfin : ∀ k, finiteGapPartition σ L hL (Λ k) (hE k) < ⊤)
          (e : ∀ k, (Λ k → ℂ) → GaussianHilbert (evenSeries σ) L s),
          (∀ k z n, coeff (e k z) n = extZeroFun (Λ k) z n) →
        Tendsto (fun k => finiteGapRelNorm σ L hL (Λ k) (hE k)) atTop (𝓝 Z) ∧
        (∀ G : BoundedContinuousFunction (GaussianHilbert (evenSeries σ) L s) ℝ,
          Tendsto (fun k => ∫ x, G x ∂(Measure.map (fun z => Ψ (e k z))
              (finiteGapCoordinateMeasure σ L hL (Λ k) (hE k) (hpos k) (hfin k))))
            atTop (𝓝 (∫ x, G x ∂μ)))) ∧
      -- (a) bounded continuous tests on the weighted space
      (∀ G : BoundedContinuousFunction (GaussianHilbert (evenSeries σ) L s) ℝ,
        Tendsto (fun N : ℕ => ∫ u, G (PN N u) * χ (ι₂ (PN N u)) *
            liftedLikelihood σ L hL N (coeff u) ∂Γ) atTop
          (𝓝 (Z * ∫ u, G u * χ (ι₂ u) ∂μ))) ∧
      -- (b) bounded continuous tests on every fixed Sobolev space
      (∀ m : ℕ, 1 ≤ m → ∃ ιm : GaussianHilbert (evenSeries σ) L s →L[ℝ] PeriodicSobolev L m,
        (∀ x n, (show WeightedHilbert (physicalSobolevWeight L m) from ιm x) n = coeff x n) ∧
        ∀ G : BoundedContinuousFunction (PeriodicSobolev L m) ℝ,
          (∀ N : ℕ, Integrable (fun u => G (ιm (PN N u)) * χ (ι₂ (PN N u)) *
              liftedLikelihood σ L hL N (coeff u)) Γ) ∧
          Tendsto (fun N : ℕ => ∫ u, G (ιm (PN N u)) * χ (ι₂ (PN N u)) *
              liftedLikelihood σ L hL N (coeff u) ∂Γ) atTop
            (𝓝 (Z * ∫ u, G (ιm u) * χ (ι₂ u) ∂μ))) := by
  haveI hF : Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ) := ⟨IsConvexReference.evenSeries_pos (by linarith) hσ⟩
  have hp0 : 0 < p := by linarith
  have hs0 : 0 ≤ s := by linarith
  obtain ⟨Γ, ℓ, Ψ, hΓ, hΓm, hℓ, hΨm, hΨ, hR⟩ :=
    NlsGge.Signed.Periodic.fp04Statement_holds p b hp hb σ hσ L hL s hs1 hs2
  obtain ⟨ι₂, hι⟩ := NlsGge.Signed.Periodic.iota_exists hp0 hb hσ L s hs0 2
  obtain ⟨hAE, hI, ⟨hAEM, hZpos, hZle⟩, hEmb, -, hGuard, hExh, -⟩ := hR
  have hPN : ∀ N, Continuous (weightedRealProjectionContinuous
      (NlsGge.Probability.cmPhysicalAmbientWeight (evenSeries σ) L s) (symmetricModes N)) :=
    fun N => (weightedRealProjectionContinuous _ _).continuous
  refine ⟨Γ, ι₂, ℓ, Ψ, hΓ, hΓm, hι, hℓ, hΨm, hΨ, ?_⟩
  refine ⟨fun N c => Aux.fourierChart_energy_summable hp hb hσ L hL N c,
    fun N => Aux.lifted_integrable hp hb hσ L hL s Γ hΓm N,
    fun G N => Aux.weighted_tests_integrable Γ _ (Aux.lifted_integrable hp hb hσ L hL s Γ hΓm N) G _ (hPN N)
      χ hχc hχ01 _ (ι₂.continuous.comp (hPN N)),
    hAE, ⟨hI, hAEM, hZpos, hZle⟩, hGuard, hEmb,
    fun Λ h1 h2 hE hpos hfin e he =>
      ⟨(hExh Λ h1 h2 hE hpos hfin e he).1, (hExh Λ h1 h2 hE hpos hfin e he).2.1⟩, ?_, ?_⟩
  · exact fun G => Aux.clause_a hp hb hσ hL hs1 hs2 Γ ℓ Ψ hΓ hΓm hℓ hΨm hΨ ι₂ hι hR χ hχc hχ01 hχ0 hAEM hZpos G
  · exact fun m _ => Aux.clause_b hp hb hσ hL hs1 hs2 Γ ℓ Ψ hΓ hΓm hℓ hΨm hΨ ι₂ hι hR χ hχc hχ01 hχ0 hAEM hZpos m

end NlsGge.Signed.Periodic.FP14Stmt
