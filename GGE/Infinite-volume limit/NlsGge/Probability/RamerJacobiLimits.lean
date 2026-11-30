import NlsGge.Probability.RamerJacobiBasis
import NlsGge.Probability.RamerJacobiFiniteChange
import NlsGge.Analysis.RegularizedDeterminant.Det2Transport
import NlsGge.Analysis.RegularizedDeterminant.Det2FiniteDim

/-!
# Limits of the actual finite Ramer Jacobians

Finite output projections are compared with the intrinsic real det₂ through
the rectangular finite-rank identity. The divergence is the approved local
projection representative, and every approximation evaluates K at the original x.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

namespace NlsGge.Probability.RamerJacobiLimits
open NlsGge.Analysis.RegularizedDeterminant RamerJacobiProjection RamerJacobiBasis

section Hilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {ι : Type*} [Fintype ι]

/-- Rectangular Sylvester interchange identifies the true finite-coordinate
determinant with the det₂ of the finite output projection on CM space. -/
theorem det2_finiteProjection (e : ι → H) (A : HilbertSchmidt H H) :
    det2 (HilbertSchmidt.postcompose (finiteProjection e) A) =
      NlsGge.Ramer.finiteDet2 ((analysis e).comp ((HilbertSchmidt.toCLM A).comp (synthesis e))) := by
  let X := (analysis e).comp (HilbertSchmidt.toCLM A)
  let Y := synthesis e
  have hX : FiniteDimensional ℝ (LinearMap.range X.toLinearMap) := inferInstance
  have hY : FiniteDimensional ℝ (LinearMap.range Y.toLinearMap) := inferInstance
  have hXY : FiniteDimensional ℝ (LinearMap.range (X.comp Y).toLinearMap) := inferInstance
  have hYX : FiniteDimensional ℝ (LinearMap.range (Y.comp X).toLinearMap) :=
    Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range X.toLinearMap Y.toLinearMap)
  let Z := HilbertSchmidt.ofCLM (X.comp Y) (isHilbertSchmidt_of_finiteDomain (X.comp Y))
  have hfin : finiteRankDet2 (X.comp Y).toLinearMap hXY =
      finiteDet2 (X.comp Y).toLinearMap := by
    change finiteRankDet2 Z.toCLM.toLinearMap hXY = finiteDet2 Z.toCLM.toLinearMap
    exact (det2_of_finiteRank Z hXY).symm.trans (det2_eq_finiteDet2 Z)
  have he : (HilbertSchmidt.postcompose (finiteProjection e) A).toCLM = Y.comp X := by
    apply ContinuousLinearMap.ext
    intro h
    rfl
  have hproj : HilbertSchmidt.HasFiniteRank
      (HilbertSchmidt.postcompose (finiteProjection e) A).toCLM := by rw [he]; exact hYX
  have hp := det2_of_finiteRank (HilbertSchmidt.postcompose (finiteProjection e) A) hproj
  simp only [he] at hp
  calc
    _ = finiteRankDet2 (Y.comp X).toLinearMap hYX := hp
    _ = finiteRankDet2 (X.comp Y).toLinearMap hXY :=
      (finiteRankDet2_comp_comm X.toLinearMap Y.toLinearMap hX hXY hYX).symm
    _ = _ := hfin

end Hilbert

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

/-- Strong output projections converge in HS norm on each genuine HS operator. -/
theorem tendsto_basisProjection_hs (b : RamerJacobiProbe.RamerProjectionBasis γ)
    (A : HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ)) :
    Tendsto (fun n => HilbertSchmidt.postcompose (basisProjection γ b n) A)
      atTop (𝓝 A) := by
  have he : ∀ n, HilbertSchmidt.postcompose (basisProjection γ b n) A =
      A - HilbertSchmidt.postcompose (basisResidual γ b n) A := by
    intro n
    apply HilbertSchmidt.ext
    intro h
    simp only [HilbertSchmidt.toCLM_postcompose, HilbertSchmidt.toCLM_sub,
      ContinuousLinearMap.comp_apply, basisResidual, sub_apply, ContinuousLinearMap.id_apply]
    abel
  simpa only [he, sub_zero] using
    ((tendsto_const_nhds (x := A)).sub (tendsto_basisResidual_hs γ b A))

omit [CompleteSpace E] [SecondCountableTopology E] in
/-- The finite coordinate norm has the exact intrinsic CM norm limit. -/
theorem tendsto_norm_analysis_sq (b : RamerJacobiProbe.RamerProjectionBasis γ)
    (h : CameronMartinSpace γ) :
    Tendsto (fun n => ‖analysis (fun j : ↥(b.section γ n) => b.basis j) h‖ ^ 2)
      atTop (𝓝 (‖h‖ ^ 2)) := by
  have ht := (b.tendsto_sum_repr γ h).norm.pow 2
  have he : ∀ n, ‖analysis (fun j : ↥(b.section γ n) => b.basis j) h‖ ^ 2 =
      ‖basisProjection γ b n h‖ ^ 2 := by
    intro n
    have he : Orthonormal ℝ (fun j : ↥(b.section γ n) => b.basis j) :=
      b.basis.orthonormal.comp _ Subtype.val_injective
    rw [basisProjection, norm_finiteProjection_sq he,
      EuclideanSpace.real_norm_sq_eq]
    simp only [analysis_apply]
  simpa only [he, basisProjection_apply] using ht

/-- Along any actual divergence-convergent subsequence the ordinary finite
Jacobian converges to the exact approved det₂ density. -/
theorem tendsto_sectionJacobian
    (b : RamerJacobiProbe.RamerProjectionBasis γ)
    (K : E → CameronMartinSpace γ)
    (D : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ))
    (d : E → ℝ) {ns : ℕ → ℕ} (hns : StrictMono ns) (x : E)
    (hd : Tendsto (fun k => RamerJacobiProbe.projectionDivergence γ b K D (ns k) x)
      atTop (𝓝 (d x))) :
    Tendsto (fun k => RamerJacobiFiniteChange.sectionJacobian γ
      (fun j : ↥(b.section γ (ns k)) => b.basis j)
      (fun j : ↥(b.section γ (ns k)) => b.dual j) K D x) atTop
      (𝓝 (|det2 (D x)| * Real.exp (-d x - cameronMartinNormSq γ (K x) / 2))) := by
  have hdet := ((continuous_det2.tendsto (D x)).comp
    (tendsto_basisProjection_hs γ b (D x))).comp hns.tendsto_atTop
  have hnorm := (tendsto_norm_analysis_sq γ b (K x)).comp hns.tendsto_atTop
  have hlim := hdet.abs.mul ((Real.continuous_exp.tendsto _).comp
    (hd.neg.sub (hnorm.div_const 2)))
  convert hlim using 1
  · funext k
    simp only [Function.comp_def, basisProjection]
    rw [RamerJacobiFiniteChange.sectionJacobian_eq_det2_form,
      det2_finiteProjection]
    congr 2
    rw [RamerJacobiProbe.projectionDivergence]
    exact congrArg (fun t => -t - ‖analysis
      (fun j : ↥(b.section γ (ns k)) => b.basis j) (K x)‖ ^ 2 / 2)
      (Finset.sum_coe_sort (b.section γ (ns k)) (fun j =>
        inner ℝ (K x) (b.basis j) * b.dual j x -
          inner ℝ (HilbertSchmidt.toCLM (D x) (b.basis j)) (b.basis j)))
  
  · rfl

end NlsGge.Probability.RamerJacobiLimits
