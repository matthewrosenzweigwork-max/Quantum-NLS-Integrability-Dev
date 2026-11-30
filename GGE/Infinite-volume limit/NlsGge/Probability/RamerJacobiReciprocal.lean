import NlsGge.Probability.RamerJacobiDivergence

/-!
# Reciprocal Ramer Jacobians at H-C¹ regularity

The inverse relation is differentiated on actual affine Cameron--Martin fibers.
The finite projection divergences then cancel directly; their remaining terms
converge by Parseval and the Hilbert--Schmidt trace pairing. No ambient derivative
or second derivative is used.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

namespace NlsGge.Probability.RamerJacobiProbe

open NlsGge.Analysis.RegularizedDeterminant

local instance cmCompleteReciprocal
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

/-- The inverse-displacement relation on an open set gives the inverse identity
for the actual H derivatives, without ambient differentiability. -/
theorem hDerivative_inverse_comp
    {T : E → E} {K G : E → CameronMartinSpace γ}
    {D B : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ)}
    (hT : ∀ x, T x = x + cameronMartinInclusion γ (K x))
    (hD : ∀ x, HasFDerivAt
      (fun h : CameronMartinSpace γ => K (x + cameronMartinInclusion γ h))
      (HilbertSchmidt.toCLM (D x)) 0)
    (hB : ∀ x, HasFDerivAt
      (fun h : CameronMartinSpace γ => G (x + cameronMartinInclusion γ h))
      (HilbertSchmidt.toCLM (B x)) 0)
    {U : Set E} (hU : IsOpen U)
    (hGT : ∀ x ∈ U, G (T x) = -K x) {x : E} (hx : x ∈ U) :
    (ContinuousLinearMap.id ℝ (CameronMartinSpace γ) + HilbertSchmidt.toCLM (B (T x))).comp
      (ContinuousLinearMap.id ℝ (CameronMartinSpace γ) + HilbertSchmidt.toCLM (D x)) =
      ContinuousLinearMap.id ℝ (CameronMartinSpace γ) := by
  let F : CameronMartinSpace γ → CameronMartinSpace γ :=
    fun h => h + K (x + cameronMartinInclusion γ h) - K x
  have hf : HasFDerivAt F
      (ContinuousLinearMap.id ℝ (CameronMartinSpace γ) + HilbertSchmidt.toCLM (D x)) 0 :=
    ((hasFDerivAt_id (0 : CameronMartinSpace γ)).add (hD x)).sub_const (K x)
  have hb0 : HasFDerivAt
      (fun h : CameronMartinSpace γ => G (T x + cameronMartinInclusion γ h))
      (HilbertSchmidt.toCLM (B (T x))) (F 0) := by
    simpa only [F, map_zero, add_zero, zero_add, sub_self] using hB (T x)
  have hc : HasFDerivAt
      (fun h : CameronMartinSpace γ => G (T (x + cameronMartinInclusion γ h)))
      ((HilbertSchmidt.toCLM (B (T x))).comp
        (ContinuousLinearMap.id ℝ (CameronMartinSpace γ) + HilbertSchmidt.toCLM (D x))) 0 := by
    convert hb0.comp 0 hf using 1
    funext h
    congr 1
    simp only [F, hT, map_sub, map_add]
    abel
  have heq : (fun h : CameronMartinSpace γ => G (T (x + cameronMartinInclusion γ h)))
      =ᶠ[𝓝 0] (fun h => -K (x + cameronMartinInclusion γ h)) := by
    have hc0 : Continuous (fun h : CameronMartinSpace γ => x + cameronMartinInclusion γ h) :=
      continuous_const.add (cameronMartinInclusion γ).continuous
    have hx0 : x + cameronMartinInclusion γ (0 : CameronMartinSpace γ) ∈ U := by
      simpa only [map_zero, add_zero] using hx
    exact (hc0.continuousAt.eventually (hU.mem_nhds hx0)).mono fun h hh => hGT _ hh
  have he := (hc.congr_of_eventuallyEq heq.symm).unique (hD x).neg
  apply ContinuousLinearMap.ext
  intro v
  have hv := DFunLike.congr_fun he v
  simp only [ContinuousLinearMap.comp_apply, add_apply,
    ContinuousLinearMap.id_apply, neg_apply, map_add] at hv ⊢
  calc
    _ = v + HilbertSchmidt.toCLM (D x) v +
        (HilbertSchmidt.toCLM (B (T x)) v +
          HilbertSchmidt.toCLM (B (T x)) (HilbertSchmidt.toCLM (D x) v)) := by abel
    _ = v := by rw [hv]; abel

/-- In the inverse case the Gaussian pairings cancel in every finite section.
The remaining product trace is a product of genuine HS derivatives. -/
theorem projectionDivergence_inverse_add
    (hcenter : ∀ ell : E →L[ℝ] ℝ, (∫ x, ell x ∂γ) = 0)
    (b : RamerProjectionBasis γ)
    {T : E → E} {K G : E → CameronMartinSpace γ}
    {D B : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ)}
    (hT : ∀ x, T x = x + cameronMartinInclusion γ (K x))
    {x : E} (hGT : G (T x) = -K x)
    (hBD : (ContinuousLinearMap.id ℝ (CameronMartinSpace γ) + HilbertSchmidt.toCLM (B (T x))).comp
      (ContinuousLinearMap.id ℝ (CameronMartinSpace γ) + HilbertSchmidt.toCLM (D x)) =
      ContinuousLinearMap.id ℝ (CameronMartinSpace γ)) (n : ℕ) :
    projectionDivergence γ b G B n (T x) + projectionDivergence γ b K D n x =
      -(∑ j ∈ b.section γ n, inner ℝ (K x) (b.basis j) ^ 2) +
        ∑ j ∈ b.section γ n,
          inner ℝ (HilbertSchmidt.toCLM (B (T x))
            (HilbertSchmidt.toCLM (D x) (b.basis j))) (b.basis j) := by
  classical
  unfold projectionDivergence
  rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hell : b.dual j (T x) = b.dual j x + inner ℝ (K x) (b.basis j) := by
    rw [hT, map_add, cameronMartinInclusion_dual γ hcenter]
    change _ + inner ℝ (gaussianDualInFirstChaos γ (b.dual j)) (K x) = _
    rw [b.dual_eq, real_inner_comm]
  have hv := DFunLike.congr_fun hBD (b.basis j)
  simp only [ContinuousLinearMap.comp_apply, add_apply,
    ContinuousLinearMap.id_apply, map_add] at hv
  have ht := congrArg (fun v => inner ℝ v (b.basis j)) hv
  simp only [inner_add_left] at ht
  rw [hGT, inner_neg_left, hell]
  nlinarith only [ht]

/-- The two inverse projection divergences have a pointwise sum limit. Neither
individual divergent trace nor a totalized infinite real sum is used. -/
theorem tendsto_projectionDivergence_inverse_add
    (hcenter : ∀ ell : E →L[ℝ] ℝ, (∫ x, ell x ∂γ) = 0)
    (b : RamerProjectionBasis γ)
    {T : E → E} {K G : E → CameronMartinSpace γ}
    {D B : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ)}
    (hT : ∀ x, T x = x + cameronMartinInclusion γ (K x))
    {x : E} (hGT : G (T x) = -K x)
    (hBD : (ContinuousLinearMap.id ℝ (CameronMartinSpace γ) + HilbertSchmidt.toCLM (B (T x))).comp
      (ContinuousLinearMap.id ℝ (CameronMartinSpace γ) + HilbertSchmidt.toCLM (D x)) =
      ContinuousLinearMap.id ℝ (CameronMartinSpace γ)) :
    Tendsto (fun n => projectionDivergence γ b G B n (T x) +
      projectionDivergence γ b K D n x) atTop
      (𝓝 (-‖K x‖ ^ 2 + pairTrace (B (T x)) (D x))) := by
  have hs : HasSum (fun j => inner ℝ (K x) (b.basis j) ^ 2) (‖K x‖ ^ 2) := by
    convert b.basis.hasSum_inner_mul_inner (K x) (K x) using 1
    · funext j
      rw [real_inner_comm (b.basis j) (K x), pow_two]
    · exact (real_inner_self_eq_norm_sq (K x)).symm
  have ht : HasSum (fun j => inner ℝ (HilbertSchmidt.toCLM (B (T x))
      (HilbertSchmidt.toCLM (D x) (b.basis j))) (b.basis j))
      (pairTrace (B (T x)) (D x)) := by
    have hh := HilbertSchmidt.hasSum_inner_basis (HilbertSchmidt.adjoint (B (T x))) (D x) b.basis
    simpa only [pairTrace, HilbertSchmidt.toCLM_adjoint,
      ContinuousLinearMap.adjoint_inner_left, real_inner_comm] using hh
  exact ((hs.comp (b.section_tendsto γ)).neg.add (ht.comp (b.section_tendsto γ))).congr
    (fun n => (projectionDivergence_inverse_add γ hcenter b hT hGT hBD n).symm)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [BorelSpace E] [SecondCountableTopology E] [IsGaussian γ] in
/-- Null-preimage preservation transfers a source a.e. statement to the local
restriction. No nonsingularity theorem is inferred from measurability. -/
theorem ae_restrict_comp_of_preimage_null
    {T : E → E} {U : Set E} (hU : MeasurableSet U)
    (hnull : ∀ N : Set E, γ N = 0 → γ (U ∩ T ⁻¹' N) = 0)
    {P : E → Prop} (hP : ∀ᵐ y ∂γ, P y) :
    ∀ᵐ x ∂γ.restrict U, P (T x) := by
  apply (ae_restrict_iff' hU).mpr
  have hn := measure_eq_zero_iff_ae_notMem.mp (hnull {y | ¬ P y} (ae_iff.mp hP))
  filter_upwards [hn] with x hx hxU
  by_contra h
  exact hx ⟨hxU, h⟩

/-- The exact local projection-limit representatives obey the inverse
Gaussian divergence identity at H-C¹ regularity. Only the original map T is
used; no moving-point convergence along finite transforms is assumed. -/
theorem localGaussianDivergence_inverse_add
    (hcenter : ∀ ell : E →L[ℝ] ℝ, (∫ x, ell x ∂γ) = 0)
    {T : E → E} {K G : E → CameronMartinSpace γ}
    {D B : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ)}
    (hT : ∀ x, T x = x + cameronMartinInclusion γ (K x))
    (hD : ∀ x, HasFDerivAt
      (fun h : CameronMartinSpace γ => K (x + cameronMartinInclusion γ h))
      (HilbertSchmidt.toCLM (D x)) 0)
    (hB : ∀ x, HasFDerivAt
      (fun h : CameronMartinSpace γ => G (x + cameronMartinInclusion γ h))
      (HilbertSchmidt.toCLM (B x)) 0)
    {U : Set E} (hU : IsOpen U) (hGT : ∀ x ∈ U, G (T x) = -K x)
    {d e : E → ℝ}
    (hd : LocalGaussianDivergence γ K D univ d)
    (he : LocalGaussianDivergence γ G B univ e)
    (hnull : ∀ N : Set E, γ N = 0 → γ (U ∩ T ⁻¹' N) = 0) :
    ∀ᵐ x ∂γ.restrict U,
      e (T x) + d x = -‖K x‖ ^ 2 + pairTrace (B (T x)) (D x) := by
  obtain ⟨b⟩ := hd.1
  obtain ⟨ns, hns, hn⟩ := (he.2 univ isOpen_univ Subset.rfl b).2.1
  have hn' : ∀ᵐ y ∂γ, Tendsto (fun k => projectionDivergence γ b G B (ns k) y)
      atTop (𝓝 (e y)) := by
    simpa only [Measure.restrict_univ] using hn
  have hcomp := ae_restrict_comp_of_preimage_null γ hU.measurableSet hnull hn'
  have hsum : ∀ᵐ x ∂γ.restrict U,
      Tendsto (fun k => projectionDivergence γ b G B (ns k) (T x) +
        projectionDivergence γ b K D (ns k) x) atTop
        (𝓝 (-‖K x‖ ^ 2 + pairTrace (B (T x)) (D x))) := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    exact (tendsto_projectionDivergence_inverse_add γ hcenter b hT (hGT x hx)
      (hDerivative_inverse_comp γ hT hD hB hU hGT hx)).comp hns.tendsto_atTop
  have hlim : ∀ᵐ x ∂γ.restrict U,
      Tendsto (fun k => projectionDivergence γ b K D (ns k) x) atTop
        (𝓝 (-‖K x‖ ^ 2 + pairTrace (B (T x)) (D x) - e (T x))) := by
    filter_upwards [hsum, hcomp] with x hx hy
    simpa only [add_sub_cancel_left] using hx.sub hy
  have hc : ∀ᵐ x ∂γ.restrict U, CauchySeq (fun k => projectionDivergence γ b K D (ns k) x) :=
    hlim.mono fun _ hx => hx.cauchySeq
  have hdlim := (hd.2 U hU (subset_univ U) b).2.2 ns hns hc
  filter_upwards [hlim, hdlim] with x hx hy
  have hh := tendsto_nhds_unique hx hy
  linarith only [hh]

/-- Reciprocal Jacobi cancellation for an H-C¹ inverse displacement. These are
supporting local premises, not additional premises of the global Ramer root.
The finite-transform null-preimage premise of the general composition route
is unnecessary for this direct inverse-case calculation. -/
theorem ramer_jacobian_inverse_mul
    (hcenter : ∀ ell : E →L[ℝ] ℝ, (∫ x, ell x ∂γ) = 0)
    {T : E → E} {K G : E → CameronMartinSpace γ}
    {D B : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ)}
    (hT : ∀ x, T x = x + cameronMartinInclusion γ (K x))
    (hD : ∀ x, HasFDerivAt
      (fun h : CameronMartinSpace γ => K (x + cameronMartinInclusion γ h))
      (HilbertSchmidt.toCLM (D x)) 0)
    (hB : ∀ x, HasFDerivAt
      (fun h : CameronMartinSpace γ => G (x + cameronMartinInclusion γ h))
      (HilbertSchmidt.toCLM (B x)) 0)
    {U : Set E} (hU : IsOpen U) (hGT : ∀ x ∈ U, G (T x) = -K x)
    {d e : E → ℝ}
    (hd : LocalGaussianDivergence γ K D univ d)
    (he : LocalGaussianDivergence γ G B univ e)
    (hnull : ∀ N : Set E, γ N = 0 → γ (U ∩ T ⁻¹' N) = 0) :
    ∀ᵐ x ∂γ.restrict U,
      (|det2 (B (T x))| * Real.exp (-e (T x) - cameronMartinNormSq γ (G (T x)) / 2)) *
      (|det2 (D x)| * Real.exp (-d x - cameronMartinNormSq γ (K x) / 2)) = 1 := by
  filter_upwards [localGaussianDivergence_inverse_add γ hcenter hT hD hB hU hGT hd he hnull,
    ae_restrict_mem hU.measurableSet] with x hx hxU
  have hdet := det2_mul_det2_inverse (B (T x)) (D x)
    (hDerivative_inverse_comp γ hT hD hB hU hGT hxU)
  have habs : |det2 (B (T x))| * |det2 (D x)| *
      Real.exp (-pairTrace (B (T x)) (D x)) = 1 := by
    simpa only [abs_mul, abs_of_pos (Real.exp_pos _), abs_one] using congrArg abs hdet
  have hnorm : cameronMartinNormSq γ (G (T x)) = ‖K x‖ ^ 2 := by
    change ‖G (T x)‖ ^ 2 = _
    rw [hGT x hxU, norm_neg]
  have hnormK : cameronMartinNormSq γ (K x) = ‖K x‖ ^ 2 := rfl
  rw [hnorm, hnormK]
  calc
    _ = (|det2 (B (T x))| * |det2 (D x)|) *
        (Real.exp (-e (T x) - ‖K x‖ ^ 2 / 2) *
          Real.exp (-d x - ‖K x‖ ^ 2 / 2)) := by ring
    _ = |det2 (B (T x))| * |det2 (D x)| *
        Real.exp (-pairTrace (B (T x)) (D x)) := by
      rw [← Real.exp_add]
      congr 2
      linarith only [hx]
    _ = 1 := habs

end NlsGge.Probability.RamerJacobiProbe
