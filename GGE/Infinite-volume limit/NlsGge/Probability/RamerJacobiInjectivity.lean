import NlsGge.Probability.RamerJacobiBasis
import NlsGge.Probability.RamerJacobiFiniteChange
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Local injectivity of the actual finite CM transforms

The mean-value estimate is made along CM fibers inside a convex ambient set.
It uses only the genuine H derivative. The projection retains the original
argument of K, as required by the source finite approximants.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace NlsGge.Probability.RamerJacobiInjectivity
open NlsGge.Analysis.RegularizedDeterminant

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

/-- A derivative perturbation of a fixed invertible CM map is injective along
all relevant fibers of a convex ambient set. This is a mean-value lemma,
not an assumed finite-section or global Jacobi identity. -/
theorem injOn_projected_transform_of_derivative_bound
    {K : E → CameronMartinSpace γ}
    {D : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ)}
    (hD : ∀ x, HasFDerivAt
      (fun h : CameronMartinSpace γ => K (x + cameronMartinInclusion γ h))
      (HilbertSchmidt.toCLM (D x)) 0)
    (Q : CameronMartinSpace γ →L[ℝ] CameronMartinSpace γ)
    (L : CameronMartinSpace γ ≃L[ℝ] CameronMartinSpace γ)
    {U : Set E} (hU : Convex ℝ U) {c : ℝ}
    (hc : ∀ z ∈ U, ‖ContinuousLinearMap.id ℝ (CameronMartinSpace γ) +
      Q.comp (HilbertSchmidt.toCLM (D z)) -
        (L : CameronMartinSpace γ →L[ℝ] CameronMartinSpace γ)‖ ≤ c)
    (hsmall : ‖(L.symm : CameronMartinSpace γ →L[ℝ] CameronMartinSpace γ)‖ * c < 1) :
    InjOn (fun x => x + cameronMartinInclusion γ (Q (K x))) U := by
  intro x hx y hy hxy
  let v := Q (K y) - Q (K x)
  have hyv : y + cameronMartinInclusion γ v = x := by
    simp only [v, map_sub]
    have hh : x + cameronMartinInclusion γ (Q (K x)) =
        y + cameronMartinInclusion γ (Q (K y)) := hxy
    calc
      _ = (y + cameronMartinInclusion γ (Q (K y))) -
          cameronMartinInclusion γ (Q (K x)) := by abel
      _ = x := by rw [← hh]; abel
  let V : Set (CameronMartinSpace γ) := {h | y + cameronMartinInclusion γ h ∈ U}
  have hV : Convex ℝ V := by
    intro p hp q hq a b ha hb hab
    have hh := hU hp hq ha hb hab
    change y + cameronMartinInclusion γ (a • p + b • q) ∈ U
    convert hh using 1
    simp only [map_add, map_smul, smul_add]
    rw [add_add_add_comm, ← add_smul, hab, one_smul]
  have hz : (0 : CameronMartinSpace γ) ∈ V := by
    simpa only [V, mem_ofPred_eq, map_zero, add_zero] using hy
  have hv : v ∈ V := by simpa only [V, mem_ofPred_eq, hyv] using hx
  let F : CameronMartinSpace γ → CameronMartinSpace γ :=
    fun h => h + Q (K (y + cameronMartinInclusion γ h)) - L h
  have hFd : ∀ h, HasFDerivAt F
      (ContinuousLinearMap.id ℝ (CameronMartinSpace γ) +
        Q.comp (HilbertSchmidt.toCLM (D (y + cameronMartinInclusion γ h))) -
          (L : CameronMartinSpace γ →L[ℝ] CameronMartinSpace γ)) h := by
    intro h
    exact ((hasFDerivAt_id h).add
      (Q.hasFDerivAt.comp h (RamerJacobiProbe.hasFDerivAt_cm_fiber γ hD y h))).sub L.hasFDerivAt
  have hbound := hV.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun h _ => (hFd h).hasFDerivWithinAt) (fun h hh => hc _ hh) hz hv
  have he : F v - F 0 = -L v := by
    simp only [F, hyv, map_zero, add_zero, zero_add]
    dsimp only [v]
    abel
  rw [he, norm_neg, sub_zero] at hbound
  have hn : ‖v‖ ≤ ‖(L.symm : CameronMartinSpace γ →L[ℝ] CameronMartinSpace γ)‖ * (c * ‖v‖) := by
    calc
      ‖v‖ = ‖L.symm (L v)‖ := by rw [L.symm_apply_apply]
      _ ≤ ‖(L.symm : CameronMartinSpace γ →L[ℝ] CameronMartinSpace γ)‖ * ‖L v‖ :=
        (L.symm : CameronMartinSpace γ →L[ℝ] CameronMartinSpace γ).le_opNorm (L v)
      _ ≤ _ := mul_le_mul_of_nonneg_left hbound (norm_nonneg (L.symm : CameronMartinSpace γ →L[ℝ] CameronMartinSpace γ))
  have hv0 : v = 0 := by
    by_contra hh
    have hp : 0 < ‖v‖ := norm_pos_iff.mpr hh
    nlinarith only [hn, hsmall, hp]
  simpa only [hv0, map_zero, add_zero] using hyv.symm

/-- Pointwise invertibility and HS-continuity give a single ambient ball on
which all sufficiently large numbered finite transforms are injective.
No restriction on the dimension or smallness of D itself is imposed. -/
theorem eventually_injOn_sectionTransform
    (b : RamerJacobiProbe.RamerProjectionBasis γ)
    {K : E → CameronMartinSpace γ}
    {D : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ)}
    (hD : ∀ x, HasFDerivAt
      (fun h : CameronMartinSpace γ => K (x + cameronMartinInclusion γ h))
      (HilbertSchmidt.toCLM (D x)) 0)
    (hDc : Continuous D) (x₀ : E)
    (hinv : IsUnit (1 + HilbertSchmidt.toCLM (D x₀))) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ n : ℕ in atTop,
      InjOn (RamerJacobiFiniteChange.sectionTransform γ
        (fun j : ↥(b.section γ n) => b.basis j) K) (Metric.ball x₀ r) := by
  obtain ⟨u, hu⟩ := hinv
  let L := ContinuousLinearEquiv.ofUnit u
  have hL : (L : CameronMartinSpace γ →L[ℝ] CameronMartinSpace γ) =
      ContinuousLinearMap.id ℝ (CameronMartinSpace γ) + HilbertSchmidt.toCLM (D x₀) := hu
  obtain ⟨ε, hε, hsmall⟩ := exists_pos_mul_lt (show (0 : ℝ) < 1 by norm_num)
    (2 * ‖(L.symm : CameronMartinSpace γ →L[ℝ] CameronMartinSpace γ)‖)
  obtain ⟨r, hr, hclose⟩ := Metric.continuousAt_iff.mp hDc.continuousAt ε hε
  have htail : ∀ᶠ n : ℕ in atTop,
      ‖HilbertSchmidt.postcompose (RamerJacobiBasis.basisResidual γ b n) (D x₀)‖ < ε := by
    have ht := (RamerJacobiBasis.tendsto_basisResidual_hs γ b (D x₀)).norm
    rw [norm_zero] at ht
    exact ht.eventually (gt_mem_nhds hε)
  refine ⟨r, hr, htail.mono fun n hn => ?_⟩
  let Q := RamerJacobiBasis.basisProjection γ b n
  have hQ : ‖Q‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro h
    simpa only [one_mul, Q, RamerJacobiBasis.basisProjection, Function.comp_def] using
      RamerJacobiBasis.norm_finiteProjection_le
        (b.basis.orthonormal.comp _ Subtype.val_injective) h
  have hc : ∀ z ∈ Metric.ball x₀ r,
      ‖ContinuousLinearMap.id ℝ (CameronMartinSpace γ) +
        Q.comp (HilbertSchmidt.toCLM (D z)) -
          (L : CameronMartinSpace γ →L[ℝ] CameronMartinSpace γ)‖ ≤ 2 * ε := by
    intro z hz
    have hdz : ‖D z - D x₀‖ < ε := by
      simpa only [dist_eq_norm] using hclose (Metric.mem_ball.mp hz)
    have he : ContinuousLinearMap.id ℝ (CameronMartinSpace γ) +
        Q.comp (HilbertSchmidt.toCLM (D z)) -
          (L : CameronMartinSpace γ →L[ℝ] CameronMartinSpace γ) =
        Q.comp (HilbertSchmidt.toCLM (D z - D x₀)) -
          HilbertSchmidt.toCLM
            (HilbertSchmidt.postcompose (RamerJacobiBasis.basisResidual γ b n) (D x₀)) := by
      rw [hL]
      apply ContinuousLinearMap.ext
      intro h
      simp only [HilbertSchmidt.toCLM_sub, HilbertSchmidt.toCLM_postcompose,
        add_apply, sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        RamerJacobiBasis.basisResidual, Q, map_sub]
      abel
    rw [he]
    calc
      _ ≤ ‖Q.comp (HilbertSchmidt.toCLM (D z - D x₀))‖ +
          ‖HilbertSchmidt.toCLM
            (HilbertSchmidt.postcompose (RamerJacobiBasis.basisResidual γ b n) (D x₀))‖ :=
        norm_sub_le _ _
      _ ≤ ‖D z - D x₀‖ +
          ‖HilbertSchmidt.postcompose (RamerJacobiBasis.basisResidual γ b n) (D x₀)‖ := by
        apply add_le_add
        · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
            ((mul_le_mul_of_nonneg_right hQ (norm_nonneg _)).trans
              (by simpa only [one_mul] using HilbertSchmidt.opNorm_le (D z - D x₀)))
        · exact HilbertSchmidt.opNorm_le _
      _ ≤ 2 * ε := by linarith only [hdz, hn]
  have hi := injOn_projected_transform_of_derivative_bound γ hD Q L (convex_ball x₀ r) hc
    (show ‖(L.symm : CameronMartinSpace γ →L[ℝ] CameronMartinSpace γ)‖ * (2 * ε) < 1 by
      nlinarith only [hsmall])
  exact hi

end NlsGge.Probability.RamerJacobiInjectivity
