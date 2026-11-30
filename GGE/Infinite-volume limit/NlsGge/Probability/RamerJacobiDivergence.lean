import NlsGge.Probability.NoncenteredCameronMartin
import NlsGge.Analysis.RegularizedDeterminant.Det2Product
import Mathlib.Data.Finset.Preimage
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Ramer's local projection divergence

Literal relation bodies approved in CP7 IN-RAMER round 27 (probe SHA-256
77b9ae3df8666c34567f85102a655cdefd10dd50045295548603202faee2db59).
The namespace is retained verbatim to preserve the approved target type.
This module supplies elementary locality and the dual-basis construction;
it does not assert the analytic existence or Jacobi theorem.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

-- Completeness is proved from the admitted closed-subspace definition;
-- it is not an additional theorem hypothesis.
local instance cmComplete
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (γ : Measure E) [IsGaussian γ] :
    CompleteSpace (NlsGge.Probability.CameronMartinSpace γ) := by
  change CompleteSpace
    (Submodule.span ℝ (Set.range (NlsGge.Probability.gaussianDualToL2 γ))).topologicalClosure
  infer_instance

open NlsGge.Analysis.RegularizedDeterminant

namespace NlsGge.Probability.RamerJacobiProbe

open InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] (γ : Measure E) [IsGaussian γ]

/-- A countable real CM orthonormal basis consisting of actual continuous
ambient dual vectors, as in Ramer §4.2. A subset of ℕ permits finite-dimensional
and zero-dimensional spaces without requiring an infinite orthonormal sequence. -/
structure RamerProjectionBasis where
  indices : Set ℕ
  basis : HilbertBasis indices ℝ (CameronMartinSpace γ)
  dual : indices → E →L[ℝ] ℝ
  dual_eq : ∀ j, gaussianDualInFirstChaos γ (dual j) = basis j

/-- The first n members of the numbered basis. This is finite-set indexing,
not a truncation of the target or an extra regularity assumption. -/
def RamerProjectionBasis.section (b : RamerProjectionBasis γ) (n : ℕ) :
    Finset b.indices :=
  (Finset.range n).preimage Subtype.val Subtype.val_injective.injOn

/-- Ramer's projected Gaussian pairing minus the projected H-derivative trace:
`(P_n K(x),x) - tr(P_n D_H K(x))`. Both sums are finite and real. -/
def projectionDivergence (b : RamerProjectionBasis γ)
    (K : E → CameronMartinSpace γ)
    (D : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ))
    (n : ℕ) (x : E) : ℝ :=
  ∑ j ∈ b.section γ n,
    (inner ℝ (K x) (b.basis j) * b.dual j x -
      inner ℝ (HilbertSchmidt.toCLM (D x) (b.basis j)) (b.basis j))

/-- The literal two subsequence clauses of Ramer §4.3(a,b), for a specified
sequence on a specified open localization. It makes no graph-closure assertion.
Existence and independence are conclusions to prove, not theorem hypotheses. -/
def ProjectionLimit (a : ℕ → E → ℝ) (U : Set E) (d : E → ℝ) : Prop :=
  AEStronglyMeasurable d (γ.restrict U) ∧
  (∃ ns : ℕ → ℕ, StrictMono ns ∧
    ∀ᵐ x ∂γ.restrict U, Tendsto (fun k => a (ns k) x) atTop (𝓝 (d x))) ∧
  (∀ ns : ℕ → ℕ, StrictMono ns →
    (∀ᵐ x ∂γ.restrict U, CauchySeq (fun k => a (ns k) x)) →
    ∀ᵐ x ∂γ.restrict U, Tendsto (fun k => a (ns k) x) atTop (𝓝 (d x)))

/-- Ramer's local projection-limit divergence, directly using §4.3(a,b,c).
Every open subdomain uses the same representative and every dual CM basis.
Nonempty basis data are asserted in the conclusion to rule out vacuous universals.
There is no global L² requirement and no comparison to a closed-divergence graph. -/
def LocalGaussianDivergence
    (K : E → CameronMartinSpace γ)
    (D : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ))
    (U : Set E) (d : E → ℝ) : Prop :=
  Nonempty (RamerProjectionBasis γ) ∧
  ∀ V : Set E, IsOpen V → V ⊆ U → ∀ b : RamerProjectionBasis γ,
    ProjectionLimit γ (projectionDivergence γ b K D) V d

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [BorelSpace E] [SecondCountableTopology E] [IsGaussian γ] in
/-- Ordinary uniqueness of the subsequential limit. This is a definition
sanity check, not existence of the stochastic divergence. -/
theorem ProjectionLimit.ae_unique
    {a : ℕ → E → ℝ} {U : Set E} {d e : E → ℝ}
    (hd : ProjectionLimit γ a U d) (he : ProjectionLimit γ a U e) :
    d =ᵐ[γ.restrict U] e := by
  obtain ⟨ns, hns, hlim⟩ := hd.2.1
  have hc : ∀ᵐ x ∂γ.restrict U, CauchySeq (fun k => a (ns k) x) :=
    hlim.mono fun _ hx => hx.cauchySeq
  filter_upwards [hlim, he.2.2 ns hns hc] with x hx hy
  exact tendsto_nhds_unique hx hy

/-- Restricting the domain does not select a new representative or basis. -/
theorem LocalGaussianDivergence.restrict
    {K : E → CameronMartinSpace γ}
    {D : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ)}
    {U V : Set E} {d : E → ℝ}
    (hd : LocalGaussianDivergence γ K D U d) (hVU : V ⊆ U) :
    LocalGaussianDivergence γ K D V d :=
  ⟨hd.1, fun W hW hWV b => hd.2 W hW (hWV.trans hVU) b⟩

/-- Representatives of the same local projection construction agree a.e. -/
theorem LocalGaussianDivergence.ae_unique
    {K : E → CameronMartinSpace γ}
    {D : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ)}
    {U : Set E} {d e : E → ℝ} (hU : IsOpen U)
    (hd : LocalGaussianDivergence γ K D U d)
    (he : LocalGaussianDivergence γ K D U e) :
    d =ᵐ[γ.restrict U] e := by
  obtain ⟨b⟩ := hd.1
  exact (hd.2 U hU Subset.rfl b).ae_unique γ (he.2 U hU Subset.rfl b)

/-- The same source field has a.e.-equal representatives on overlapping opens. -/
theorem LocalGaussianDivergence.overlap
    {K : E → CameronMartinSpace γ}
    {D : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ)}
    {U V : Set E} {d e : E → ℝ} (hU : IsOpen U) (hV : IsOpen V)
    (hd : LocalGaussianDivergence γ K D U d)
    (he : LocalGaussianDivergence γ K D V e) :
    d =ᵐ[γ.restrict (U ∩ V)] e :=
  (hd.restrict γ inter_subset_left).ae_unique γ (hU.inter hV)
    (he.restrict γ inter_subset_right)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [BorelSpace E] [SecondCountableTopology E] [IsGaussian γ] in
/-- Transporting a limit uses a countable intersection of the finite-section
null sets; representatives may change on those null sets. -/
theorem ProjectionLimit.congr
    {a a' : ℕ → E → ℝ} {U : Set E} {d : E → ℝ}
    (hd : ProjectionLimit γ a U d)
    (ha : ∀ n, a n =ᵐ[γ.restrict U] a' n) :
    ProjectionLimit γ a' U d := by
  have hall : ∀ᵐ x ∂γ.restrict U, ∀ n, a n x = a' n x := ae_all_iff.mpr ha
  refine ⟨hd.1, ?_, ?_⟩
  · obtain ⟨ns, hns, hlim⟩ := hd.2.1
    refine ⟨ns, hns, ?_⟩
    filter_upwards [hall, hlim] with x hx hl
    simpa only [hx] using hl
  · intro ns hns hc
    have hc' : ∀ᵐ x ∂γ.restrict U, CauchySeq (fun k => a (ns k) x) := by
      filter_upwards [hall, hc] with x hx hc
      simpa only [hx] using hc
    filter_upwards [hall, hd.2.2 ns hns hc'] with x hx hl
    simpa only [hx] using hl

/-- Equal fields and equal derivative fields have identical projected sums on
an open domain. This is local comparison of the literal sums, not closability. -/
theorem LocalGaussianDivergence.congr
    {K G : E → CameronMartinSpace γ}
    {D A : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ)}
    {U : Set E} {d : E → ℝ}
    (hd : LocalGaussianDivergence γ K D U d)
    (hK : EqOn K G U) (hD : EqOn D A U) :
    LocalGaussianDivergence γ G A U d := by
  refine ⟨hd.1, ?_⟩
  intro V hV hVU b
  apply (hd.2 V hV hVU b).congr γ
  intro n
  filter_upwards [ae_restrict_mem hV.measurableSet] with x hx
  simp only [projectionDivergence, hK (hVU hx), hD (hVU hx)]

/-- Locality of the actual H-Fréchet derivative. Equality of the derivative
fields follows from equality on an open set; it need not be assumed. -/
theorem hDerivative_eqOn
    {K G : E → CameronMartinSpace γ}
    {D A : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ)}
    {U : Set E} (hU : IsOpen U) (hK : EqOn K G U)
    (hD : ∀ x ∈ U, HasFDerivAt
      (fun h : CameronMartinSpace γ => K (x + cameronMartinInclusion γ h))
      (HilbertSchmidt.toCLM (D x)) 0)
    (hA : ∀ x ∈ U, HasFDerivAt
      (fun h : CameronMartinSpace γ => G (x + cameronMartinInclusion γ h))
      (HilbertSchmidt.toCLM (A x)) 0) :
    EqOn D A U := by
  intro x hx
  have hc : Continuous (fun h : CameronMartinSpace γ =>
      x + cameronMartinInclusion γ h) :=
    continuous_const.add (cameronMartinInclusion γ).continuous
  have hx0 : x + cameronMartinInclusion γ (0 : CameronMartinSpace γ) ∈ U := by
    simpa only [map_zero, add_zero] using hx
  have heq : (fun h : CameronMartinSpace γ => K (x + cameronMartinInclusion γ h))
      =ᶠ[𝓝 0] (fun h => G (x + cameronMartinInclusion γ h)) :=
    (hc.continuousAt.eventually (hU.mem_nhds hx0)).mono fun h hh => hK hh
  have he : HilbertSchmidt.toCLM (D x) = HilbertSchmidt.toCLM (A x) :=
    (heq.hasFDerivAt_iff.mp (hD x hx)).unique (hA x hx)
  exact HilbertSchmidt.ext fun h => DFunLike.congr_fun he h

/-- Overlap agreement for different extensions of the same source field.
Only their actual H-derivatives are used; no equality of divergences or
existence of a closed-graph extension appears as an input. -/
theorem LocalGaussianDivergence.overlap_of_eqOn
    {K G : E → CameronMartinSpace γ}
    {D A : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ)}
    {U V : Set E} {d e : E → ℝ} (hU : IsOpen U) (hV : IsOpen V)
    (hd : LocalGaussianDivergence γ K D U d)
    (he : LocalGaussianDivergence γ G A V e)
    (hK : EqOn K G (U ∩ V))
    (hD : ∀ x ∈ U ∩ V, HasFDerivAt
      (fun h : CameronMartinSpace γ => K (x + cameronMartinInclusion γ h))
      (HilbertSchmidt.toCLM (D x)) 0)
    (hA : ∀ x ∈ U ∩ V, HasFDerivAt
      (fun h : CameronMartinSpace γ => G (x + cameronMartinInclusion γ h))
      (HilbertSchmidt.toCLM (A x)) 0) :
    d =ᵐ[γ.restrict (U ∩ V)] e := by
  have hDA := hDerivative_eqOn γ (hU.inter hV) hK hD hA
  exact ((hd.restrict γ inter_subset_left).congr γ hK hDA).ae_unique γ
    (hU.inter hV) (he.restrict γ inter_subset_right)

end NlsGge.Probability.RamerJacobiProbe

namespace NlsGge.Probability.RamerJacobiProbe

open InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] (γ : Measure E) [IsGaussian γ]

omit [CompleteSpace E] [SecondCountableTopology E] in
/-- The ambient continuous dual is dense in the canonical Cameron--Martin
space. This is density in the CM norm, not in the ambient Banach norm. -/
theorem gaussianDualInFirstChaos_denseRange :
    DenseRange (gaussianDualInFirstChaos γ) := by
  intro h
  obtain ⟨L, hL⟩ := gaussianFirstChaos_approximation γ h
  exact mem_closure_of_tendsto (tendsto_subtype_rng.mpr hL)
    (Eventually.of_forall fun n => Set.mem_range_self (L n))

/-- A separable Gaussian Banach space admits a CM Hilbert basis of actual
ambient continuous dual vectors, including finite and zero dimensions.
Gram--Schmidt uses finite linear combinations of dual vectors throughout. -/
theorem nonempty_ramerProjectionBasis : Nonempty (RamerProjectionBasis γ) := by
  classical
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  have : SecondCountableTopology (Lp ℝ 2 γ) := inferInstance
  have : SecondCountableTopology (CameronMartinSpace γ) := inferInstance
  let F : (E →L[ℝ] ℝ) →ₗ[ℝ] CameronMartinSpace γ :=
    (gaussianDualToL2Linear γ).codRestrict (gaussianFirstChaos γ)
      (fun L => (gaussianDualInFirstChaos γ L).property)
  let R : Submodule ℝ (CameronMartinSpace γ) := F.range
  have : SecondCountableTopology R := inferInstance
  have hR : Dense (R : Set (CameronMartinSpace γ)) :=
    gaussianDualInFirstChaos_denseRange γ
  obtain ⟨f, hf⟩ := TopologicalSpace.exists_dense_seq R
  let v : ℕ → CameronMartinSpace γ := fun n => f n
  have hv : DenseRange v :=
    hR.denseRange_val.comp hf continuous_subtype_val
  let g : ℕ → CameronMartinSpace γ := gramSchmidtNormed ℝ v
  let I : Set ℕ := {n | g n ≠ 0}
  let u : I → CameronMartinSpace γ := fun n => g n
  have hu : Orthonormal ℝ u := gramSchmidtNormed_orthonormal' v
  have hspan : Submodule.span ℝ (Set.range u) =
      Submodule.span ℝ (Set.range v) := by
    calc
      Submodule.span ℝ (Set.range u) = Submodule.span ℝ (Set.range g) := by
        apply le_antisymm
        · exact Submodule.span_mono (fun _ ⟨i, hi⟩ => ⟨i.val, hi⟩)
        · refine Submodule.span_le.mpr ?_
          rintro x ⟨n, rfl⟩
          by_cases hn : g n = 0
          · rw [hn]; exact Submodule.zero_mem _
          · exact Submodule.subset_span ⟨⟨n, hn⟩, rfl⟩
      _ = Submodule.span ℝ (Set.range v) :=
        (span_gramSchmidtNormed_range v).trans (span_gramSchmidt ℝ v)
  have htotal : ⊤ ≤ (Submodule.span ℝ (Set.range u)).topologicalClosure := by
    rw [hspan]
    exact (Submodule.dense_iff_topologicalClosure_eq_top.mp
      (hv.mono (fun _ hx => Submodule.subset_span hx))).ge
  have hg : ∀ n, g n ∈ R := by
    intro n
    apply Submodule.smul_mem R
    apply (Submodule.span_le.mpr (show v '' Set.Iic n ⊆ R from ?_))
      (gramSchmidt_mem_span ℝ v (le_refl n))
    rintro x ⟨i, _, rfl⟩
    exact (f i).property
  choose dual hdual using fun i : I => hg i.val
  refine ⟨⟨I, HilbertBasis.mk hu htotal, dual, ?_⟩⟩
  intro i
  change F (dual i) = (HilbertBasis.mk hu htotal) i
  rw [HilbertBasis.coe_mk]
  exact hdual i

omit [CompleteSpace E] [SecondCountableTopology E] in
/-- Numbered sections exhaust the basis, even when its index set is finite. -/
theorem RamerProjectionBasis.section_tendsto (b : RamerProjectionBasis γ) :
    Tendsto (b.section γ) atTop atTop :=
  (tendsto_finset_preimage_atTop_atTop Subtype.val_injective).comp
    tendsto_finset_range

omit [CompleteSpace E] [SecondCountableTopology E] in
/-- Strong convergence of the actual CM orthogonal sections. -/
theorem RamerProjectionBasis.tendsto_sum_repr (b : RamerProjectionBasis γ)
    (h : CameronMartinSpace γ) :
    Tendsto (fun n => ∑ j ∈ b.section γ n, (b.basis.repr h j) • b.basis j)
      atTop (𝓝 h) :=
  (b.basis.hasSum_repr h).comp (b.section_tendsto γ)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [BorelSpace E] [SecondCountableTopology E] [IsGaussian γ] in
/-- Convergence in measure supplies both source subsequence clauses. A Cauchy
subsequence converges to the same limit because it has a further subsequence
converging a.e. to that limit. No pointwise limit is selected by choice. -/
theorem ProjectionLimit.of_tendstoInMeasure
    {a : ℕ → E → ℝ} {U : Set E} {d : E → ℝ}
    (ha : ∀ n, AEStronglyMeasurable (a n) (γ.restrict U))
    (h : TendstoInMeasure (γ.restrict U) a atTop d) :
    ProjectionLimit γ a U d := by
  refine ⟨h.aestronglyMeasurable ha, h.exists_seq_tendsto_ae, ?_⟩
  intro ns hns hc
  obtain ⟨ms, hms, hlim⟩ := (h.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  filter_upwards [hc, hlim] with x hcx hx
  exact tendsto_nhds_of_cauchySeq_of_subseq hcx hms.tendsto_atTop hx

/-- Each finite pairing-minus-trace section is continuous at exactly the
regularity assumed by the source. This does not prove convergence in measure. -/
theorem continuous_projectionDivergence (b : RamerProjectionBasis γ)
    {K : E → CameronMartinSpace γ}
    {D : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ)}
    (hK : Continuous K) (hD : Continuous D) (n : ℕ) :
    Continuous (projectionDivergence γ b K D n) := by
  classical
  unfold projectionDivergence
  apply continuous_finsetSum
  intro j _
  apply Continuous.sub
  · exact (hK.inner continuous_const).mul (b.dual j).continuous
  · exact (((HilbertSchmidt.toCLMContinuous.continuous.comp hD).clm_apply
      continuous_const).inner continuous_const)

/-- The approved derivative-at-zero assumption determines the derivative at
every point of an affine CM fiber by translation of its base point. -/
theorem hasFDerivAt_cm_fiber
    {K : E → CameronMartinSpace γ}
    {D : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ)}
    (hD : ∀ x, HasFDerivAt
      (fun h : CameronMartinSpace γ => K (x + cameronMartinInclusion γ h))
      (HilbertSchmidt.toCLM (D x)) 0)
    (x : E) (h : CameronMartinSpace γ) :
    HasFDerivAt (fun k : CameronMartinSpace γ => K (x + cameronMartinInclusion γ k))
      (HilbertSchmidt.toCLM (D (x + cameronMartinInclusion γ h))) h := by
  have hbase : HasFDerivAt
      (fun k : CameronMartinSpace γ =>
        K ((x + cameronMartinInclusion γ h) + cameronMartinInclusion γ k))
      (HilbertSchmidt.toCLM (D (x + cameronMartinInclusion γ h))) (h - h) := by
    simpa only [sub_self] using hD (x + cameronMartinInclusion γ h)
  have hc := hbase.comp (f := fun k : CameronMartinSpace γ => k - h) h
    ((hasFDerivAt_id h).sub_const h)
  have he : (fun k : CameronMartinSpace γ =>
      K ((x + cameronMartinInclusion γ h) + cameronMartinInclusion γ (k - h))) =
      (fun k : CameronMartinSpace γ => K (x + cameronMartinInclusion γ k)) := by
    funext k
    congr 1
    rw [map_sub]
    abel
  simpa only [Function.comp_def, ContinuousLinearMap.comp_id, he] using hc

/-- H-C¹ gives ordinary C¹ on every affine CM fiber. It does not imply ambient
C¹ on the Banach space, nor ambient C² as required by the legacy theorem. -/
theorem contDiff_one_cm_fiber
    {K : E → CameronMartinSpace γ}
    {D : E → HilbertSchmidt (CameronMartinSpace γ) (CameronMartinSpace γ)}
    (hD : ∀ x, HasFDerivAt
      (fun h : CameronMartinSpace γ => K (x + cameronMartinInclusion γ h))
      (HilbertSchmidt.toCLM (D x)) 0)
    (hDc : Continuous D) (x : E) :
    ContDiff ℝ 1 (fun h : CameronMartinSpace γ => K (x + cameronMartinInclusion γ h)) := by
  refine contDiff_one_iff_hasFDerivAt.mpr ⟨
    (fun h => HilbertSchmidt.toCLM (D (x + cameronMartinInclusion γ h))), ?_, ?_⟩
  · exact HilbertSchmidt.toCLMContinuous.continuous.comp
      (hDc.comp (continuous_const.add (cameronMartinInclusion γ).continuous))
  · exact hasFDerivAt_cm_fiber γ hD x

end NlsGge.Probability.RamerJacobiProbe
