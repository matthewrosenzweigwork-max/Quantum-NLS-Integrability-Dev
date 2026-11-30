import NlsGge.Probability.RamerJacobiProjection
import NlsGge.Analysis.RegularizedDeterminant.FiniteSections

/-!
# Comparison of finite dual Cameron--Martin sections

The projections act on the output of the same field and its actual derivative.
All Gaussian pairings are compared through the canonical first-chaos map.
Global square integrability in the later estimates is an intermediate §4.2
condition; it is not a hypothesis added to the local Jacobi theorem.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal RealInnerProductSpace

namespace NlsGge.Probability.RamerJacobiBasis

open NlsGge.Analysis.RegularizedDeterminant RamerJacobiProjection

section LinearAlgebra
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem scalar_trace_product (e f : H) (A : H →L[ℝ] H) :
    inner ℝ e (A f) * inner ℝ e f = inner ℝ (inner ℝ f e • A f) e := by
  rw [real_inner_smul_left, real_inner_comm f, real_inner_comm (A f), mul_comm]

/-- The actual finite orthogonal section as a bounded linear map. -/
def finiteProjection (e : ι → H) : H →L[ℝ] H :=
  (synthesis e).comp (analysis e)

theorem finiteProjection_apply (e : ι → H) (h : H) :
    finiteProjection e h = ∑ i, inner ℝ (e i) h • e i := by
  simp only [finiteProjection, ContinuousLinearMap.comp_apply, RamerJacobiProjection.synthesis_apply, analysis_apply]

theorem inner_finiteProjection (e : ι → H) (x y : H) :
    inner ℝ (finiteProjection e x) y = inner ℝ x (finiteProjection e y) := by
  simp only [finiteProjection_apply, sum_inner, inner_sum, real_inner_smul_left,
    inner_smul_right, real_inner_comm (e _)]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem finiteProjection_basis {e : ι → H} (he : Orthonormal ℝ e) (i : ι) :
    finiteProjection e (e i) = e i := by
  classical
  simp only [finiteProjection_apply, orthonormal_iff_ite.mp he]
  simp

theorem finiteProjection_eq_self {e : ι → H} (he : Orthonormal ℝ e)
    {x : H} (hx : x ∈ Submodule.span ℝ (Set.range e)) : finiteProjection e x = x := by
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact finiteProjection_basis he i
  | zero => exact map_zero _
  | add x y hx hy hpx hpy => simp only [map_add, hpx, hpy]
  | smul a x hx hpx => simp only [map_smul, hpx]

theorem finiteProjection_mem (e : ι → H) (x : H) :
    finiteProjection e x ∈ Submodule.span ℝ (Set.range e) := by
  rw [finiteProjection_apply]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self i))

theorem norm_finiteProjection_sq {e : ι → H} (he : Orthonormal ℝ e) (x : H) :
    ‖finiteProjection e x‖ ^ 2 = ∑ i, inner ℝ (e i) x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_finiteProjection, finiteProjection_eq_self he
    (finiteProjection_mem e x), finiteProjection_apply, inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_smul_right, real_inner_comm x, pow_two]

theorem norm_finiteProjection_le {e : ι → H} (he : Orthonormal ℝ e) (x : H) :
    ‖finiteProjection e x‖ ≤ ‖x‖ := by
  have hs : ‖finiteProjection e x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_finiteProjection_sq he]
    simpa only [Real.norm_eq_abs, sq_abs] using he.sum_inner_products_le (s := Finset.univ) x
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs

theorem norm_residual_le {e : ι → H} (he : Orthonormal ℝ e) (x : H) :
    ‖x - finiteProjection e x‖ ≤ ‖x‖ := by
  have hid : inner ℝ x (finiteProjection e x) = ‖finiteProjection e x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_finiteProjection,
      finiteProjection_eq_self he (finiteProjection_mem e x)]
  have hs := norm_sub_sq_real x (finiteProjection e x)
  rw [hid] at hs
  have hn := sq_nonneg ‖finiteProjection e x‖
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)

theorem norm_residual_op_le {e : ι → H} (he : Orthonormal ℝ e) :
    ‖ContinuousLinearMap.id ℝ H - finiteProjection e‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  simpa only [sub_apply, ContinuousLinearMap.id_apply, one_mul] using
    norm_residual_le he x

/-- Containment of finite spans gives the exact reconstruction needed for
trace comparison. The two families need not be reindexings of one basis. -/
theorem reconstruction_of_mem {f : κ → H} (hf : Orthonormal ℝ f)
    {x : H} (hx : x ∈ Submodule.span ℝ (Set.range f)) :
    (∑ j, inner ℝ (f j) x • f j) = x := by
  rw [← finiteProjection_apply]
  exact finiteProjection_eq_self hf hx

end LinearAlgebra

section Gaussian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] (γ : Measure E) [IsGaussian γ]

local instance cmComplete : CompleteSpace (CameronMartinSpace γ) := by
  change CompleteSpace
    (Submodule.span ℝ (Set.range (gaussianDualToL2 γ))).topologicalClosure
  infer_instance

omit [CompleteSpace E] [SecondCountableTopology E] in
/-- Equality of dual CM vectors means equality of their centered scores.
No injectivity or nondegeneracy of the ambient Gaussian is assumed. -/
theorem dual_ae_eq_of_firstChaos_eq
    (hcenter : ∀ L : E →L[ℝ] ℝ, (∫ x, L x ∂γ) = 0)
    {L M : E →L[ℝ] ℝ} (h : gaussianDualInFirstChaos γ L = gaussianDualInFirstChaos γ M) :
    L =ᵐ[γ] M := by
  have hL2 : gaussianDualToL2 γ L = gaussianDualToL2 γ M := congrArg Subtype.val h
  filter_upwards [gaussianDualToL2_ae γ L, gaussianDualToL2_ae γ M] with x hL hM
  rw [hcenter, sub_zero] at hL hM
  exact hL.symm.trans ((congrArg (fun f : Lp ℝ 2 γ => f x) hL2).trans hM)


variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Literal finite pairing minus trace, without selection of a divergence. -/
def finiteDivergence (e : ι → CameronMartinSpace γ) (ell : ι → E →L[ℝ] ℝ)
    (K : E → CameronMartinSpace γ)
    (D : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ)) : E → ℝ :=
  fun x => ∑ j, (inner ℝ (K x) (e j) * ell j x -
    inner ℝ (HilbertSchmidt.toCLM (D x) (e j)) (e j))

omit [CompleteSpace E] [SecondCountableTopology E] in
/-- The source finite trace is invariant under enlarging the output section
inside another finite orthonormal section. -/
theorem trace_finiteProjection
    {e : ι → CameronMartinSpace γ} {f : κ → CameronMartinSpace γ}
    (hf : Orthonormal ℝ f)
    (hin : ∀ i, e i ∈ Submodule.span ℝ (Set.range f))
    (A : CameronMartinSpace γ →L[ℝ] CameronMartinSpace γ) :
    (∑ j, inner ℝ (finiteProjection e (A (f j))) (f j)) =
      ∑ i, inner ℝ (A (e i)) (e i) := by
  simp only [finiteProjection_apply, sum_inner, real_inner_smul_left]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  calc
    (∑ j, inner ℝ (e i) (A (f j)) * inner ℝ (e i) (f j)) =
        inner ℝ (A (∑ j, inner ℝ (f j) (e i) • f j)) (e i) := by
      simp only [map_sum, sum_inner]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul]
      exact scalar_trace_product (e i) (f j) A
    _ = _ := by rw [reconstruction_of_mem hf (hin i)]

omit [CompleteSpace E] [SecondCountableTopology E] in
/-- The finite dual scores change by the SAME orthogonal coordinates as the
CM vectors. Their possible null-set representatives remain explicit. -/
theorem dual_reconstruction_ae
    (hcenter : ∀ L : E →L[ℝ] ℝ, (∫ x, L x ∂γ) = 0)
    {f : κ → CameronMartinSpace γ} {eta : κ → E →L[ℝ] ℝ}
    (hf : Orthonormal ℝ f) (heta : ∀ j, gaussianDualInFirstChaos γ (eta j) = f j)
    (L : E →L[ℝ] ℝ)
    (hin : gaussianDualInFirstChaos γ L ∈ Submodule.span ℝ (Set.range f)) :
    L =ᵐ[γ] fun x => ∑ j, inner ℝ (f j) (gaussianDualInFirstChaos γ L) * eta j x := by
  let F : (E →L[ℝ] ℝ) →ₗ[ℝ] CameronMartinSpace γ :=
    (gaussianDualToL2Linear γ).codRestrict (gaussianFirstChaos γ)
      (fun M => (gaussianDualInFirstChaos γ M).property)
  have hF (M : E →L[ℝ] ℝ) : F M = gaussianDualInFirstChaos γ M := rfl
  let M : E →L[ℝ] ℝ := ∑ j, inner ℝ (f j) (gaussianDualInFirstChaos γ L) • eta j
  have heq : gaussianDualInFirstChaos γ M = gaussianDualInFirstChaos γ L := by
    rw [← hF]
    dsimp only [M]
    rw [map_sum]
    have hgen (j : κ) : F (eta j) = f j := heta j
    simp only [map_smul, hgen]
    exact reconstruction_of_mem hf hin
  have h := dual_ae_eq_of_firstChaos_eq γ hcenter heq.symm
  filter_upwards [h] with x hx
  rw [hx]
  simp only [M, sum_apply, smul_apply, smul_eq_mul]

omit [CompleteSpace E] [SecondCountableTopology E] in
/-- Different finite dual bases give the same divergence of an output-
projected field whenever the larger family spans the smaller one. -/
theorem finiteDivergence_postcompose_ae
    (hcenter : ∀ L : E →L[ℝ] ℝ, (∫ x, L x ∂γ) = 0)
    {e : ι → CameronMartinSpace γ} {ell : ι → E →L[ℝ] ℝ}
    {f : κ → CameronMartinSpace γ} {eta : κ → E →L[ℝ] ℝ}
    (hell : ∀ i, gaussianDualInFirstChaos γ (ell i) = e i)
    (hf : Orthonormal ℝ f) (heta : ∀ j, gaussianDualInFirstChaos γ (eta j) = f j)
    (hin : ∀ i, e i ∈ Submodule.span ℝ (Set.range f))
    (K : E → CameronMartinSpace γ)
    (D : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ)) :
    finiteDivergence γ f eta (fun x => finiteProjection e (K x))
      (fun x => HilbertSchmidt.postcompose (finiteProjection e) (D x)) =ᵐ[γ]
      finiteDivergence γ e ell K D := by
  have hscore (i : ι) : ell i =ᵐ[γ] fun x => ∑ j, inner ℝ (f j) (e i) * eta j x := by
    simpa only [hell] using dual_reconstruction_ae γ hcenter hf heta (ell i)
      (by simpa only [hell] using hin i)
  filter_upwards [ae_all_iff.mpr hscore] with x hx
  have hpair : (∑ j, inner ℝ (finiteProjection e (K x)) (f j) * eta j x) =
      ∑ i, inner ℝ (K x) (e i) * ell i x := by
    simp only [finiteProjection_apply, sum_inner, real_inner_smul_left, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [hx i, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [real_inner_comm (e i), real_inner_comm (e i) (f j)]
    ring
  simp only [finiteDivergence, HilbertSchmidt.toCLM_postcompose,
    ContinuousLinearMap.comp_apply, Finset.sum_sub_distrib, hpair,
    trace_finiteProjection γ hf hin]

omit [CompleteSpace E] [SecondCountableTopology E] in
/-- Additivity uses the literal pairing and trace, not a closed-operator
characterization or an assumed identification of divergences. -/
theorem finiteDivergence_sub
    (e : ι → CameronMartinSpace γ) (ell : ι → E →L[ℝ] ℝ)
    (K G : E → CameronMartinSpace γ)
    (D A : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ)) :
    finiteDivergence γ e ell (K - G) (D - A) =
      finiteDivergence γ e ell K D - finiteDivergence γ e ell G A := by
  funext x
  simp only [finiteDivergence, Pi.sub_apply, HilbertSchmidt.toCLM_sub,
    sub_apply, inner_sub_left, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring


omit [CompleteSpace E] [SecondCountableTopology E] in
/-- Any two finite families of actual ambient dual CM vectors have a common
finite orthonormal dual extension of their spans. This is not a reindexing. -/
theorem exists_common_finite_dual_family
    (e : ι → CameronMartinSpace γ) (ell : ι → E →L[ℝ] ℝ)
    (f : κ → CameronMartinSpace γ) (eta : κ → E →L[ℝ] ℝ)
    (hell : ∀ i, gaussianDualInFirstChaos γ (ell i) = e i)
    (heta : ∀ j, gaussianDualInFirstChaos γ (eta j) = f j) :
    ∃ (n : ℕ) (u : Fin n → CameronMartinSpace γ) (nu : Fin n → E →L[ℝ] ℝ),
      Orthonormal ℝ u ∧ (∀ j, gaussianDualInFirstChaos γ (nu j) = u j) ∧
      (∀ i, e i ∈ Submodule.span ℝ (Set.range u)) ∧
      (∀ j, f j ∈ Submodule.span ℝ (Set.range u)) := by
  classical
  let V : Submodule ℝ (CameronMartinSpace γ) :=
    Submodule.span ℝ (Set.range e ∪ Set.range f)
  have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ
    ((Set.finite_range e).union (Set.finite_range f))
  let b := stdOrthonormalBasis ℝ V
  let u : Fin (Module.finrank ℝ V) → CameronMartinSpace γ := fun i => b i
  have hu : Orthonormal ℝ u := by
    rw [orthonormal_iff_ite]
    intro i j
    exact orthonormal_iff_ite.mp b.orthonormal i j
  let F : (E →L[ℝ] ℝ) →ₗ[ℝ] CameronMartinSpace γ :=
    (gaussianDualToL2Linear γ).codRestrict (gaussianFirstChaos γ)
      (fun M => (gaussianDualInFirstChaos γ M).property)
  have hVF : V ≤ F.range := by
    apply Submodule.span_le.mpr
    rintro x (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨ell i, hell i⟩
    · exact ⟨eta j, heta j⟩
  have hspan : Submodule.span ℝ (Set.range u) = V := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro x ⟨i, rfl⟩
      exact (b i).property
    · intro x hx
      let z : V := ⟨x, hx⟩
      have hz : (∑ i, b.repr z i • u i) = x := by
        simpa only [Submodule.coe_sum, Submodule.coe_smul] using
          congrArg Subtype.val (b.sum_repr z)
      rw [← hz]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_range_self i))
  choose nu hnu using fun i => hVF (b i).property
  refine ⟨Module.finrank ℝ V, u, nu, hu, hnu, ?_, ?_⟩
  · intro i; rw [hspan]; exact Submodule.subset_span (Or.inl (Set.mem_range_self i))
  · intro j; rw [hspan]; exact Submodule.subset_span (Or.inr (Set.mem_range_self j))

/-- Real-integral version of the existing finite estimate, with integrability
proved first and the full HS norm retained in the upper bound. -/
theorem integral_finiteDivergence_sq_le
    (hcenter : ∀ L : E →L[ℝ] ℝ, (∫ x, L x ∂γ) = 0)
    {e : ι → CameronMartinSpace γ} {ell : ι → E →L[ℝ] ℝ}
    (he : Orthonormal ℝ e) (hell : ∀ i, gaussianDualInFirstChaos γ (ell i) = e i)
    {K : E → CameronMartinSpace γ}
    {D : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ)}
    (hK : Continuous K)
    (hD : ∀ x, HasFDerivAt
      (fun h : CameronMartinSpace γ => K (x + cameronMartinInclusion γ h))
      (HilbertSchmidt.toCLM (D x)) 0) (hDc : Continuous D)
    (hIK : Integrable (fun x => ‖K x‖ ^ 2) γ)
    (hID : Integrable (fun x => ‖D x‖ ^ 2) γ) :
    Integrable (fun x => finiteDivergence γ e ell K D x ^ 2) γ ∧
      (∫ x, finiteDivergence γ e ell K D x ^ 2 ∂γ) ≤
        (∫ x, ‖K x‖ ^ 2 ∂γ) + ∫ x, ‖D x‖ ^ 2 ∂γ := by
  obtain ⟨hi, hb⟩ := integral_finite_divergence_sq_le_columns γ hcenter he hell hK hD hDc hIK hID
  refine ⟨hi, hb.trans (add_le_add ?_ ?_)⟩
  · apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _) hIK
    exact Filter.Eventually.of_forall fun x => norm_analysis_sq_le he (K x)
  · apply integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hID
    exact Filter.Eventually.of_forall fun x => sum_norm_sq_orthonormal_le (D x) e he

/-- A fixed finite output residual is an actual H-C¹ field. -/
theorem hasFDerivAt_postcompose
    (R : CameronMartinSpace γ →L[ℝ] CameronMartinSpace γ)
    {K : E → CameronMartinSpace γ}
    {D : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ)}
    (hD : ∀ x, HasFDerivAt
      (fun h : CameronMartinSpace γ => K (x + cameronMartinInclusion γ h))
      (HilbertSchmidt.toCLM (D x)) 0) (x : E) :
    HasFDerivAt (fun h : CameronMartinSpace γ => R (K (x + cameronMartinInclusion γ h)))
      (HilbertSchmidt.toCLM (HilbertSchmidt.postcompose R (D x))) 0 :=
  R.hasFDerivAt.comp 0 (hD x)


/-- Difference from a smaller output section is controlled by precisely the
remaining CM/HS energies, independently of the larger finite family. -/
theorem integral_finiteDivergence_sub_sq_le
    (hcenter : ∀ L : E →L[ℝ] ℝ, (∫ x, L x ∂γ) = 0)
    {e : ι → CameronMartinSpace γ} {ell : ι → E →L[ℝ] ℝ}
    {f : κ → CameronMartinSpace γ} {eta : κ → E →L[ℝ] ℝ}
    (he : Orthonormal ℝ e) (hell : ∀ i, gaussianDualInFirstChaos γ (ell i) = e i)
    (hf : Orthonormal ℝ f) (heta : ∀ j, gaussianDualInFirstChaos γ (eta j) = f j)
    (hin : ∀ i, e i ∈ Submodule.span ℝ (Set.range f))
    {K : E → CameronMartinSpace γ}
    {D : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ)}
    (hK : Continuous K)
    (hD : ∀ x, HasFDerivAt
      (fun h : CameronMartinSpace γ => K (x + cameronMartinInclusion γ h))
      (HilbertSchmidt.toCLM (D x)) 0) (hDc : Continuous D)
    (hIK : Integrable (fun x => ‖K x‖ ^ 2) γ)
    (hID : Integrable (fun x => ‖D x‖ ^ 2) γ) :
    let R := ContinuousLinearMap.id ℝ (CameronMartinSpace γ) - finiteProjection e
    Integrable (fun x => (finiteDivergence γ f eta K D x -
        finiteDivergence γ e ell K D x) ^ 2) γ ∧
      (∫ x, (finiteDivergence γ f eta K D x - finiteDivergence γ e ell K D x) ^ 2 ∂γ) ≤
        (∫ x, ‖R (K x)‖ ^ 2 ∂γ) + ∫ x, ‖HilbertSchmidt.postcompose R (D x)‖ ^ 2 ∂γ := by
  dsimp only
  let R := ContinuousLinearMap.id ℝ (CameronMartinSpace γ) - finiteProjection e
  have hR : ‖R‖ ≤ 1 := norm_residual_op_le he
  have hRb (x : E) : ‖R (K x)‖ ≤ ‖K x‖ := norm_residual_le he (K x)
  have hRD (x : E) : ‖HilbertSchmidt.postcompose R (D x)‖ ≤ ‖D x‖ := by
    exact (HilbertSchmidt.norm_postcompose_le R (D x)).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hR (norm_nonneg (D x)))
  have hRKc := R.continuous.comp hK
  have hRDc := (HilbertSchmidt.postcomposeContinuous R).continuous.comp hDc
  have hIRK : Integrable (fun x => ‖R (K x)‖ ^ 2) γ := by
    apply hIK.mono' (hRKc.norm.pow 2).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hRb x)
  have hIRD : Integrable (fun x => ‖HilbertSchmidt.postcompose R (D x)‖ ^ 2) γ := by
    apply hID.mono' (hRDc.norm.pow 2).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hRD x)
  obtain ⟨hi, hb⟩ := integral_finiteDivergence_sq_le γ hcenter hf heta hRKc
    (hasFDerivAt_postcompose γ R hD) hRDc hIRK hIRD
  have hsub : finiteDivergence γ f eta (fun x => R (K x))
      (fun x => HilbertSchmidt.postcompose R (D x)) =
      finiteDivergence γ f eta K D -
        finiteDivergence γ f eta (fun x => finiteProjection e (K x))
          (fun x => HilbertSchmidt.postcompose (finiteProjection e) (D x)) := by
    rw [← finiteDivergence_sub]
    congr 1
  have heq : (fun x => finiteDivergence γ f eta (fun x => R (K x))
      (fun x => HilbertSchmidt.postcompose R (D x)) x ^ 2) =ᵐ[γ]
      fun x => (finiteDivergence γ f eta K D x - finiteDivergence γ e ell K D x) ^ 2 := by
    filter_upwards [finiteDivergence_postcompose_ae γ hcenter hell hf heta hin K D] with x hx
    rw [hsub, Pi.sub_apply, hx]
  exact ⟨hi.congr heq, (integral_congr_ae heq).symm.trans_le hb⟩


/-- Any two finite sections are compared through a common finite dual
family, with no assumption that their projections commute. -/
theorem integral_two_finiteDivergence_sub_sq_le
    (hcenter : ∀ L : E →L[ℝ] ℝ, (∫ x, L x ∂γ) = 0)
    {e : ι → CameronMartinSpace γ} {ell : ι → E →L[ℝ] ℝ}
    {f : κ → CameronMartinSpace γ} {eta : κ → E →L[ℝ] ℝ}
    (he : Orthonormal ℝ e) (hell : ∀ i, gaussianDualInFirstChaos γ (ell i) = e i)
    (hf : Orthonormal ℝ f) (heta : ∀ j, gaussianDualInFirstChaos γ (eta j) = f j)
    {K : E → CameronMartinSpace γ}
    {D : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ)}
    (hK : Continuous K)
    (hD : ∀ x, HasFDerivAt
      (fun h : CameronMartinSpace γ => K (x + cameronMartinInclusion γ h))
      (HilbertSchmidt.toCLM (D x)) 0) (hDc : Continuous D)
    (hIK : Integrable (fun x => ‖K x‖ ^ 2) γ)
    (hID : Integrable (fun x => ‖D x‖ ^ 2) γ) :
    let R := ContinuousLinearMap.id ℝ (CameronMartinSpace γ) - finiteProjection e
    let S := ContinuousLinearMap.id ℝ (CameronMartinSpace γ) - finiteProjection f
    Integrable (fun x => (finiteDivergence γ e ell K D x -
        finiteDivergence γ f eta K D x) ^ 2) γ ∧
      (∫ x, (finiteDivergence γ e ell K D x - finiteDivergence γ f eta K D x) ^ 2 ∂γ) ≤
        2 * ((∫ x, ‖R (K x)‖ ^ 2 ∂γ) + ∫ x, ‖HilbertSchmidt.postcompose R (D x)‖ ^ 2 ∂γ) +
        2 * ((∫ x, ‖S (K x)‖ ^ 2 ∂γ) + ∫ x, ‖HilbertSchmidt.postcompose S (D x)‖ ^ 2 ∂γ) := by
  dsimp only
  obtain ⟨n, u, nu, hu, hnu, heu, hfu⟩ := exists_common_finite_dual_family γ e ell f eta hell heta
  obtain ⟨hIe, hBe⟩ := integral_finiteDivergence_sub_sq_le γ hcenter he hell hu hnu heu hK hD hDc hIK hID
  obtain ⟨hIf, hBf⟩ := integral_finiteDivergence_sub_sq_le γ hcenter hf heta hu hnu hfu hK hD hDc hIK hID
  have hbound (x : E) :
      (finiteDivergence γ e ell K D x - finiteDivergence γ f eta K D x) ^ 2 ≤
        2 * (finiteDivergence γ u nu K D x - finiteDivergence γ e ell K D x) ^ 2 +
        2 * (finiteDivergence γ u nu K D x - finiteDivergence γ f eta K D x) ^ 2 := by
    nlinarith only [sq_nonneg (2 * finiteDivergence γ u nu K D x -
      finiteDivergence γ e ell K D x - finiteDivergence γ f eta K D x)]
  have hIbound := (hIe.const_mul 2).add (hIf.const_mul 2)
  have hcont (v : ι → CameronMartinSpace γ) (ell : ι → E →L[ℝ] ℝ) :
      Continuous (finiteDivergence γ v ell K D) := by
    apply continuous_finsetSum
    intro j _
    exact ((hK.inner continuous_const).mul (ell j).continuous).sub
      (((HilbertSchmidt.toCLMContinuous.continuous.comp hDc).clm_apply continuous_const).inner continuous_const)
  have hcontf : Continuous (finiteDivergence γ f eta K D) := by
    apply continuous_finsetSum
    intro j _
    exact ((hK.inner continuous_const).mul (eta j).continuous).sub
      (((HilbertSchmidt.toCLMContinuous.continuous.comp hDc).clm_apply continuous_const).inner continuous_const)
  have hi : Integrable (fun x => (finiteDivergence γ e ell K D x -
      finiteDivergence γ f eta K D x) ^ 2) γ := by
    apply hIbound.mono' (((hcont e ell).sub hcontf).pow 2).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hbound x
  refine ⟨hi, (integral_mono hi hIbound hbound).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (hIe.const_mul 2) (hIf.const_mul 2), integral_const_mul, integral_const_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hBe (by norm_num))
    (mul_le_mul_of_nonneg_left hBf (by norm_num))


/-- Numbered finite sections use exactly the approved subset-of-N indexing. -/
def basisProjection (b : RamerJacobiProbe.RamerProjectionBasis γ) (n : ℕ) :
    CameronMartinSpace γ →L[ℝ] CameronMartinSpace γ :=
  finiteProjection (fun j : b.section γ n => b.basis j.val)

/-- The omitted output section, as an actual contraction on CM space. -/
def basisResidual (b : RamerJacobiProbe.RamerProjectionBasis γ) (n : ℕ) :
    CameronMartinSpace γ →L[ℝ] CameronMartinSpace γ :=
  ContinuousLinearMap.id ℝ _ - basisProjection γ b n

omit [CompleteSpace E] [SecondCountableTopology E] in
theorem basisProjection_apply (b : RamerJacobiProbe.RamerProjectionBasis γ)
    (n : ℕ) (h : CameronMartinSpace γ) :
    basisProjection γ b n h = ∑ j ∈ b.section γ n, b.basis.repr h j • b.basis j := by
  classical
  rw [basisProjection, finiteProjection_apply]
  simp only [HilbertBasis.repr_apply_apply]
  exact Finset.sum_coe_sort (b.section γ n) (fun j => inner ℝ (b.basis j) h • b.basis j)

omit [CompleteSpace E] [SecondCountableTopology E] in
theorem norm_basisResidual_le (b : RamerJacobiProbe.RamerProjectionBasis γ) (n : ℕ) :
    ‖basisResidual γ b n‖ ≤ 1 :=
  norm_residual_op_le (b.basis.orthonormal.comp _ Subtype.val_injective)

omit [CompleteSpace E] [SecondCountableTopology E] in
theorem norm_basisResidual_apply_le (b : RamerJacobiProbe.RamerProjectionBasis γ)
    (n : ℕ) (h : CameronMartinSpace γ) : ‖basisResidual γ b n h‖ ≤ ‖h‖ := by
  exact ((basisResidual γ b n).le_opNorm h).trans
    (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (norm_basisResidual_le γ b n) (norm_nonneg h))

omit [CompleteSpace E] [SecondCountableTopology E] in
theorem tendsto_basisResidual (b : RamerJacobiProbe.RamerProjectionBasis γ)
    (h : CameronMartinSpace γ) :
    Tendsto (fun n => basisResidual γ b n h) atTop (𝓝 0) := by
  have hp : Tendsto (fun n => basisProjection γ b n h) atTop (𝓝 h) := by
    simpa only [basisProjection_apply] using b.tendsto_sum_repr γ h
  simpa only [basisResidual, sub_apply, ContinuousLinearMap.id_apply, sub_self] using
    ((tendsto_const_nhds (x := h)).sub hp)

omit [CompleteSpace E] [SecondCountableTopology E] in
/-- Strong CM convergence upgrades to genuine HS convergence of the output
residuals; no operator-norm convergence of the projections is asserted. -/
theorem tendsto_basisResidual_hs (b : RamerJacobiProbe.RamerProjectionBasis γ)
    (A : HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ)) :
    Tendsto (fun n => HilbertSchmidt.postcompose (basisResidual γ b n) A) atTop (𝓝 0) :=
  HilbertSchmidt.tendsto_postcompose_zero atTop (basisResidual γ b) A 1 zero_le_one
    (Filter.Eventually.of_forall (norm_basisResidual_le γ b)) (tendsto_basisResidual γ b)

omit [CompleteSpace E] [SecondCountableTopology E] in
/-- Domination is by the source field energies. These are integrable before
passing to real integrals or taking the limit. -/
theorem tendsto_integral_basisResidual_energy
    (b : RamerJacobiProbe.RamerProjectionBasis γ)
    {K : E → CameronMartinSpace γ}
    {D : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ)}
    (hK : Continuous K) (hDc : Continuous D)
    (hIK : Integrable (fun x => ‖K x‖ ^ 2) γ)
    (hID : Integrable (fun x => ‖D x‖ ^ 2) γ) :
    Tendsto (fun n => (∫ x, ‖basisResidual γ b n (K x)‖ ^ 2 ∂γ) +
      ∫ x, ‖HilbertSchmidt.postcompose (basisResidual γ b n) (D x)‖ ^ 2 ∂γ)
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => ∫ x, ‖basisResidual γ b n (K x)‖ ^ 2 ∂γ) atTop (𝓝 0) := by
    have ht := tendsto_integral_of_dominated_convergence
      (F := fun n x => ‖basisResidual γ b n (K x)‖ ^ 2) (f := fun _ => (0 : ℝ))
      (fun x => ‖K x‖ ^ 2)
      (fun n => (((basisResidual γ b n).continuous.comp hK).norm.pow 2).aestronglyMeasurable)
      hIK (fun n => Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
          (norm_basisResidual_apply_le γ b n (K x)))
      (Filter.Eventually.of_forall fun x => by
        simpa only [norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using
          ((tendsto_basisResidual γ b (K x)).norm.pow 2))
    simpa only [integral_zero] using ht
  have h2 : Tendsto (fun n => ∫ x,
      ‖HilbertSchmidt.postcompose (basisResidual γ b n) (D x)‖ ^ 2 ∂γ) atTop (𝓝 0) := by
    have ht := tendsto_integral_of_dominated_convergence
      (F := fun n x => ‖HilbertSchmidt.postcompose (basisResidual γ b n) (D x)‖ ^ 2)
      (f := fun _ => (0 : ℝ)) (fun x => ‖D x‖ ^ 2)
      (fun n => (((HilbertSchmidt.postcomposeContinuous (basisResidual γ b n)).continuous.comp hDc).norm.pow 2).aestronglyMeasurable)
      hID (fun n => Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
        exact (HilbertSchmidt.norm_postcompose_le _ _).trans
          (by simpa only [one_mul] using (mul_le_mul_of_nonneg_right
            (norm_basisResidual_le γ b n) (norm_nonneg (D x)))))
      (Filter.Eventually.of_forall fun x => by
        simpa only [norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using
          ((tendsto_basisResidual_hs γ b (D x)).norm.pow 2))
    simpa only [integral_zero] using ht
  simpa only [add_zero] using h1.add h2

/-- Comparison with the approved literal finite sums, including empty sections. -/
theorem projectionDivergence_eq_finiteDivergence
    (b : RamerJacobiProbe.RamerProjectionBasis γ)
    (K : E → CameronMartinSpace γ)
    (D : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ)) (n : ℕ) :
    RamerJacobiProbe.projectionDivergence γ b K D n =
      finiteDivergence γ (fun j : b.section γ n => b.basis j.val)
        (fun j : b.section γ n => b.dual j.val) K D := by
  classical
  funext x
  exact (Finset.sum_coe_sort (b.section γ n) (fun j =>
    inner ℝ (K x) (b.basis j) * b.dual j x -
      inner ℝ (HilbertSchmidt.toCLM (D x) (b.basis j)) (b.basis j))).symm

end Gaussian

section L2
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A scalar square-integral limit gives an L² seminorm limit. Integrability
and measurability are explicit, so totalized real integrals are never used. -/
theorem tendsto_eLpNorm_of_integral_sq_tendsto_zero {a : ℕ → Ω → ℝ}
    (ha : ∀ n, AEStronglyMeasurable (a n) μ)
    (hI : ∀ n, Integrable (fun x => a n x ^ 2) μ)
    (ht : Tendsto (fun n => ∫ x, a n x ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (a n) 2 μ) atTop (𝓝 0) := by
  have hm (n : ℕ) : MemLp (a n) 2 μ := (memLp_two_iff_integrable_sq (ha n)).mpr (hI n)
  let v : ℕ → Lp ℝ 2 μ := fun n => (hm n).toLp (a n)
  have hn (n : ℕ) : ‖v n‖ ^ 2 = ∫ x, a n x ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(hm n).coeFn_toLp] with x hx
    simp only [v, hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have ht' : Tendsto (fun n => ‖v n‖ ^ 2) atTop (𝓝 0) := by simpa only [hn] using ht
  have hnorm : Tendsto (fun n => ‖v n‖) atTop (𝓝 0) := by
    have hs := Real.continuous_sqrt.continuousAt.tendsto.comp ht'
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hs
  have hv : Tendsto v atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  have hLp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' v 0).mp hv
  apply hLp.congr'
  apply Filter.Eventually.of_forall
  intro n
  simpa only [sub_zero, v] using eLpNorm_congr_ae (p := 2)
    ((hm n).coeFn_toLp.sub (Lp.coeFn_zero (E := ℝ) (p := 2) (μ := μ)))

end L2

section Comparison
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] (γ : Measure E) [IsGaussian γ]

local instance cmCompleteComparison : CompleteSpace (CameronMartinSpace γ) := by
  change CompleteSpace
    (Submodule.span ℝ (Set.range (gaussianDualToL2 γ))).topologicalClosure
  infer_instance

/-- Ramer §4.2: arbitrary different dual CM bases yield asymptotically the
same literal projection divergences in L². Neither family is a reindexing
of the other, and no divergence or basis-independence premise is supplied. -/
theorem tendsto_eLpNorm_two_bases_sub
    (hcenter : ∀ L : E →L[ℝ] ℝ, (∫ x, L x ∂γ) = 0)
    (b c : RamerJacobiProbe.RamerProjectionBasis γ)
    {K : E → CameronMartinSpace γ}
    {D : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ)}
    (hK : Continuous K)
    (hD : ∀ x, HasFDerivAt
      (fun h : CameronMartinSpace γ => K (x + cameronMartinInclusion γ h))
      (HilbertSchmidt.toCLM (D x)) 0) (hDc : Continuous D)
    (hIK : Integrable (fun x => ‖K x‖ ^ 2) γ)
    (hID : Integrable (fun x => ‖D x‖ ^ 2) γ) :
    Tendsto (fun n => eLpNorm
      (RamerJacobiProbe.projectionDivergence γ b K D n -
        RamerJacobiProbe.projectionDivergence γ c K D n) 2 γ) atTop (𝓝 0) := by
  have hbound (n : ℕ) := integral_two_finiteDivergence_sub_sq_le γ hcenter
    (b.basis.orthonormal.comp (fun j : b.section γ n => j.val) Subtype.val_injective)
    (fun j : b.section γ n => b.dual_eq j.val)
    (c.basis.orthonormal.comp (fun j : c.section γ n => j.val) Subtype.val_injective)
    (fun j : c.section γ n => c.dual_eq j.val) hK hD hDc hIK hID
  apply tendsto_eLpNorm_of_integral_sq_tendsto_zero
    (fun n => ((RamerJacobiProbe.continuous_projectionDivergence γ b hK hDc n).sub
      (RamerJacobiProbe.continuous_projectionDivergence γ c hK hDc n)).aestronglyMeasurable)
    (fun n => by
      simpa only [projectionDivergence_eq_finiteDivergence, Pi.sub_apply, Function.comp_def] using (hbound n).1)
  apply squeeze_zero (fun n => integral_nonneg fun _ => sq_nonneg _) (fun n => by
    simpa only [projectionDivergence_eq_finiteDivergence, Pi.sub_apply, basisResidual, basisProjection, Function.comp_def] using (hbound n).2)
  have hb := (tendsto_integral_basisResidual_energy γ b hK hDc hIK hID).const_mul 2
  have hc := (tendsto_integral_basisResidual_energy γ c hK hDc hIK hID).const_mul 2
  simpa only [mul_zero, add_zero, basisResidual, basisProjection, Function.comp_def] using hb.add hc

/-- One fixed-basis L² limit is the L² limit for every actual dual CM basis.
The global energy hypotheses belong only to this intermediate theorem. -/
theorem tendsto_eLpNorm_all_bases_of_one
    (hcenter : ∀ L : E →L[ℝ] ℝ, (∫ x, L x ∂γ) = 0)
    (b c : RamerJacobiProbe.RamerProjectionBasis γ)
    {K : E → CameronMartinSpace γ}
    {D : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ)}
    (hK : Continuous K)
    (hD : ∀ x, HasFDerivAt
      (fun h : CameronMartinSpace γ => K (x + cameronMartinInclusion γ h))
      (HilbertSchmidt.toCLM (D x)) 0) (hDc : Continuous D)
    (hIK : Integrable (fun x => ‖K x‖ ^ 2) γ)
    (hID : Integrable (fun x => ‖D x‖ ^ 2) γ)
    {d : E → ℝ}
    (ht : Tendsto (fun n => eLpNorm
      (RamerJacobiProbe.projectionDivergence γ b K D n - d) 2 γ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm
      (RamerJacobiProbe.projectionDivergence γ c K D n - d) 2 γ) atTop (𝓝 0) := by
  have hbc := tendsto_eLpNorm_two_bases_sub γ hcenter c b hK hD hDc hIK hID
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using hbc.add ht)
    (Filter.Eventually.of_forall fun _ => zero_le)
  apply Filter.Eventually.of_forall
  intro n
  have heq : RamerJacobiProbe.projectionDivergence γ c K D n - d =
      (RamerJacobiProbe.projectionDivergence γ c K D n - RamerJacobiProbe.projectionDivergence γ b K D n) +
      (RamerJacobiProbe.projectionDivergence γ b K D n - d) := by abel
  rw [heq]
  exact eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)

/-- A SINGLE representative satisfies all source subsequence clauses on all
open subdomains and for all dual CM bases, under the intermediate global L²
energy assumptions. Localization must still remove these assumptions before
this result can be used to prove the approved global Jacobi theorem. -/
theorem exists_localGaussianDivergence_of_integrable
    (hcenter : ∀ L : E →L[ℝ] ℝ, (∫ x, L x ∂γ) = 0)
    {K : E → CameronMartinSpace γ}
    {D : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ)}
    (hK : Continuous K)
    (hD : ∀ x, HasFDerivAt
      (fun h : CameronMartinSpace γ => K (x + cameronMartinInclusion γ h))
      (HilbertSchmidt.toCLM (D x)) 0) (hDc : Continuous D)
    (hIK : Integrable (fun x => ‖K x‖ ^ 2) γ)
    (hID : Integrable (fun x => ‖D x‖ ^ 2) γ) :
    ∃ d : E → ℝ, MemLp d 2 γ ∧
      (∀ b : RamerJacobiProbe.RamerProjectionBasis γ,
        Tendsto (fun n => eLpNorm
          (RamerJacobiProbe.projectionDivergence γ b K D n - d) 2 γ) atTop (𝓝 0)) ∧
      RamerJacobiProbe.LocalGaussianDivergence γ K D Set.univ d := by
  obtain ⟨b⟩ := RamerJacobiProbe.nonempty_ramerProjectionBasis γ
  obtain ⟨d, hd, ht⟩ := exists_projection_l2_limit γ hcenter b hK hD hDc hIK hID
  have hall (c : RamerJacobiProbe.RamerProjectionBasis γ) :=
    tendsto_eLpNorm_all_bases_of_one γ hcenter b c hK hD hDc hIK hID ht
  refine ⟨d, hd, hall, ⟨⟨b⟩, ?_⟩⟩
  intro U _ _ c
  apply RamerJacobiProbe.ProjectionLimit.of_tendstoInMeasure γ
    (fun n => (RamerJacobiProbe.continuous_projectionDivergence γ c hK hDc n).aestronglyMeasurable)
  apply tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hall c)
    (Filter.Eventually.of_forall fun _ => zero_le)
    (Filter.Eventually.of_forall fun n => eLpNorm_mono_measure
      (RamerJacobiProbe.projectionDivergence γ c K D n - d) Measure.restrict_le_self)

end Comparison
end NlsGge.Probability.RamerJacobiBasis
