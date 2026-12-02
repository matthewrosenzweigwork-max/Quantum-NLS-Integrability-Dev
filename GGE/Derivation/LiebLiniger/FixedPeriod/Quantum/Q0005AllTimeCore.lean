import LiebLiniger.FixedPeriod.Quantum.Q0005FiniteCoherentSpan

set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory
open scoped ComplexConjugate

namespace LiebLiniger.FixedPeriod.Quantum

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]
local notation "H" => Lp ℂ 2 μ

/-- The exact additive parameter law of the original Fock Weyl group. -/
theorem weylOperator_parameter_add (f : H) (s t : ℝ) :
    weylOperator μ s f * weylOperator μ t f =
      weylOperator μ (s + t) f := by
  calc
    weylOperator μ s f * weylOperator μ t f =
        weylOperator μ 1 ((s : ℂ) • f) *
          weylOperator μ 1 ((t : ℂ) • f) := by
          rw [weylOperator_realParameter_eq μ f s,
            weylOperator_realParameter_eq μ f t]
    _ = weylOperator μ 1 (((s + t : ℝ) : ℂ) • f) :=
        weylOperator_realParameter_mul μ f s t
    _ = weylOperator μ (s + t) f :=
        weylOperator_realParameter_eq μ f (s + t)

/-- The actual Weyl group's strong derivative domain is invariant under
the full group. No abstract Stone operator is introduced or assumed. -/
theorem weylOrbit_strong_derivative_transport
    (f : H) (v w : FockSpace μ)
    (hw : Tendsto
      (fun t : ℝ => (t⁻¹ : ℝ) • (weylOperator μ t f v - v))
      (𝓝[≠] (0 : ℝ)) (𝓝 w))
    (s : ℝ) :
    Tendsto
      (fun t : ℝ => (t⁻¹ : ℝ) •
        (weylOperator μ (s + t) f v - weylOperator μ s f v))
      (𝓝[≠] (0 : ℝ))
      (𝓝 (weylOperator μ s f w)) := by
  have hc : Continuous (fun v : FockSpace μ => weylOperator μ s f v) :=
    (weylOperator μ s f).continuous
  have htransport : Tendsto
      (fun t : ℝ => weylOperator μ s f
        ((t⁻¹ : ℝ) • (weylOperator μ t f v - v)))
      (𝓝[≠] (0 : ℝ))
      (𝓝 (weylOperator μ s f w)) :=
    (hc.tendsto w).comp hw
  apply htransport.congr'
  filter_upwards [] with t
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul, map_sub]
  congr 1
  have hg := congrArg (fun U : FockSpace μ →L[ℂ] FockSpace μ => U v)
    (weylOperator_parameter_add μ f s t)
  exact congrArg (fun u : FockSpace μ => u - weylOperator μ s f v)
    (by simpa only [ContinuousLinearMap.mul_apply] using hg)

/-- All-time strong differentiability for every coherent vector on the
original infinite-dimensional Fock carrier. -/
theorem coherentWeyl_strong_derivative_at_all_times
    (f g : H) (s : ℝ) :
    ∃ w : FockSpace μ,
      Tendsto
        (fun t : ℝ => (t⁻¹ : ℝ) •
          (weylOperator μ (s + t) f (exponentialVector μ g) -
            weylOperator μ s f (exponentialVector μ g)))
        (𝓝[≠] (0 : ℝ)) (𝓝 w) := by
  obtain ⟨w, hw⟩ := coherentOrbitQuotient_strong_limit μ f g
  exact ⟨weylOperator μ s f w,
    weylOrbit_strong_derivative_transport μ f _ w hw s⟩

/-- Strong differentiability of the Weyl orbit at every real time on
every finite complex-linear combination of actual exponential vectors. -/
theorem finiteCoherentSpan_weyl_strong_derivative_at_all_times
    {ι : Type*} (S : Finset ι) (f : H) (g : ι → H) (c : ι → ℂ)
    (s : ℝ) :
    ∃ w : FockSpace μ,
      Tendsto
        (fun t : ℝ => (t⁻¹ : ℝ) •
          (weylOperator μ (s + t) f
            (∑ i ∈ S, c i • exponentialVector μ (g i)) -
           weylOperator μ s f
            (∑ i ∈ S, c i • exponentialVector μ (g i))))
        (𝓝[≠] (0 : ℝ)) (𝓝 w) := by
  obtain ⟨w, hw⟩ := finiteCoherentSpan_weyl_strong_limit μ S f g c
  exact ⟨weylOperator μ s f w,
    weylOrbit_strong_derivative_transport μ f _ w hw s⟩

/-- The actual Weyl action preserves the finite coherent span, including
its exact Gaussian multiplier and physical field shift. -/
theorem weylOperator_finiteCoherentCombination
    {ι : Type*} (S : Finset ι) (f : H) (g : ι → H) (c : ι → ℂ)
    (s : ℝ) :
    weylOperator μ s f (∑ i ∈ S, c i • exponentialVector μ (g i)) =
      ∑ i ∈ S, (c i * Complex.exp
        (LLFPWeylCandidate.exponent s f (g i))) •
          exponentialVector μ (LLFPWeylCandidate.shift s f (g i)) := by
  simp only [map_sum, map_smul, weylOperator_exponentialVector]
  unfold weylImage
  simp only [smul_smul]

/-- The dense complex linear span of coherent vectors is invariant under
every member of the original strongly continuous Fock Weyl group. -/
theorem weylOperator_mem_coherentSpan
    (f : H) (s : ℝ) (v : FockSpace μ)
    (hv : v ∈ Submodule.span ℂ (Set.range (exponentialVector μ))) :
    weylOperator μ s f v ∈
      Submodule.span ℂ (Set.range (exponentialVector μ)) := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
      obtain ⟨g, rfl⟩ := hv
      rw [weylOperator_exponentialVector]
      unfold weylImage
      exact Submodule.smul_mem _ _
        (Submodule.subset_span ⟨LLFPWeylCandidate.shift s f g, rfl⟩)
  | zero =>
      simp
  | add v w hv hw ihv ihw =>
      rw [map_add]
      exact Submodule.add_mem _ ihv ihw
  | smul c v hv ih =>
      rw [map_smul]
      exact Submodule.smul_mem _ _ ih

/-- The original invariant coherent span is norm dense in full Fock space;
this is the dense, group-invariant differentiability domain needed for
the Stone-generator core argument. -/
theorem dense_invariant_coherentSpan (f : H) :
    Dense (Submodule.span ℂ (Set.range (exponentialVector μ)) : Set (FockSpace μ)) ∧
    ∀ (s : ℝ) (v : FockSpace μ),
      v ∈ Submodule.span ℂ (Set.range (exponentialVector μ)) →
      weylOperator μ s f v ∈
        Submodule.span ℂ (Set.range (exponentialVector μ)) :=
  ⟨Submodule.dense_iff_topologicalClosure_eq_top.mpr
      (exponentialVector_total μ),
    fun s v hv => weylOperator_mem_coherentSpan μ f s v hv⟩

end LiebLiniger.FixedPeriod.Quantum
