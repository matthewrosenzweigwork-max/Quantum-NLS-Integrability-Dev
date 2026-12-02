import LiebLiniger.FixedPeriod.Quantum.Q0005ResolventCoercivity

set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory
open scoped ComplexConjugate

namespace LiebLiniger.FixedPeriod.Quantum

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]
local notation "H" => Lp ℂ 2 μ

/-- For either real unit shift, convergence of the shifted generator
images forces simultaneous graph convergence of inputs and their
actual infinitesimal Weyl actions. -/
theorem coherentSpanGenerator_shift_cauchy_graph_abs_one
    (f : H) (a : ℝ) (ha : |a| = 1)
    (u : ℕ → (Finsupp.linearCombination ℂ (exponentialVector μ)).range)
    (h : CauchySeq
      (fun n => coherentSpanGeneratorShift μ f a (u n))) :
    CauchySeq (fun n => (u n : FockSpace μ)) ∧
      CauchySeq (fun n => coherentSpanGenerator μ f (u n)) := by
  constructor
  · apply cauchySeq_of_norm_difference_bound
      (fun n => (u n : FockSpace μ))
      (fun n => coherentSpanGeneratorShift μ f a (u n))
    · intro m n
      have hl := coherentSpanGenerator_shift_norm_lower μ f a (u m - u n)
      simpa only [ha, one_mul, Submodule.coe_sub, map_sub] using hl
    · exact h
  · apply cauchySeq_of_norm_difference_bound
      (fun n => coherentSpanGenerator μ f (u n))
      (fun n => coherentSpanGeneratorShift μ f a (u n))
    · intro m n
      exact coherentSpanGenerator_shift_generator_difference_bound
        μ f a (u m) (u n)
    · exact h

/-- The already proved genuine dense shifted range gives a sequential
approximation of every Fock vector for every nonzero real shift. -/
theorem coherentSpanGenerator_shift_approximate_nonzero
    (f : H) (a : ℝ) (ha : a ≠ 0) (w : FockSpace μ) :
    ∃ u : ℕ → (Finsupp.linearCombination ℂ (exponentialVector μ)).range,
      Tendsto (fun n => coherentSpanGeneratorShift μ f a (u n))
        atTop (𝓝 w) := by
  let T := coherentSpanGeneratorShift μ f a
  have hDense : Dense (T.range : Set (FockSpace μ)) :=
    coherentSpanGenerator_shift_dense_range μ f a ha
  have hmem : w ∈ closure (T.range : Set (FockSpace μ)) := by
    rw [hDense.closure_eq]
    trivial
  obtain ⟨q, hq, hqt⟩ := mem_closure_iff_seq_limit.mp hmem
  have hqexists : ∀ n : ℕ, ∃ z : (Finsupp.linearCombination ℂ
      (exponentialVector μ)).range, T z = q n := by
    intro n
    exact hq n
  choose u hu using hqexists
  refine ⟨u, ?_⟩
  change Tendsto (fun n : ℕ => T (u n)) atTop (𝓝 w)
  convert hqt using 1
  funext n
  exact hu n

/-- Complete the actual coherent-domain graph from a norm-convergent
sequence of either shifted images. The output equation uses the same
real shift as the original physical operator. -/
theorem coherentSpanGenerator_shift_graph_limit_abs_one
    (f : H) (a : ℝ) (ha : |a| = 1) (w : FockSpace μ)
    (u : ℕ → (Finsupp.linearCombination ℂ (exponentialVector μ)).range)
    (ht : Tendsto (fun n => coherentSpanGeneratorShift μ f a (u n))
      atTop (𝓝 w)) :
    ∃ v Av : FockSpace μ,
      Tendsto (fun n => (u n : FockSpace μ)) atTop (𝓝 v) ∧
      Tendsto (fun n => coherentSpanGenerator μ f (u n)) atTop (𝓝 Av) ∧
      Av - a • v = w := by
  have hc : CauchySeq
      (fun n : ℕ => coherentSpanGeneratorShift μ f a (u n)) :=
    ht.cauchySeq
  obtain ⟨hv, hAv⟩ :=
    coherentSpanGenerator_shift_cauchy_graph_abs_one μ f a ha u hc
  obtain ⟨v, hvt⟩ := cauchySeq_tendsto_of_complete hv
  obtain ⟨Av, hAt⟩ := cauchySeq_tendsto_of_complete hAv
  refine ⟨v, Av, hvt, hAt, ?_⟩
  have hsm : Tendsto (fun n : ℕ => a • (u n : FockSpace μ))
      atTop (𝓝 (a • v)) := hvt.const_smul a
  have hsub : Tendsto
      (fun n : ℕ => coherentSpanGenerator μ f (u n) -
        a • (u n : FockSpace μ))
      atTop (𝓝 (Av - a • v)) := hAt.sub hsm
  have heq (n : ℕ) :
      coherentSpanGeneratorShift μ f a (u n) =
      coherentSpanGenerator μ f (u n) -
        a • (u n : FockSpace μ) := by
    exact coherentSpanGeneratorShift_apply μ f a (u n)
  have hsub' : Tendsto
      (fun n : ℕ => coherentSpanGeneratorShift μ f a (u n))
      atTop (𝓝 (Av - a • v)) := by
    apply hsub.congr'
    filter_upwards [] with n
    exact (heq n).symm
  exact tendsto_nhds_unique hsub' ht

/-- The complete resolvent-range criterion, witnessed at graph level
for BOTH real unit shifts, is proved for the original infinite bosonic
Fock Hilbert space, not an abstract substitute operator. -/
theorem coherentSpanGenerator_shift_graph_surjective_abs_one
    (f : H) (a : ℝ) (ha : |a| = 1) (w : FockSpace μ) :
    ∃ v Av : FockSpace μ,
      ∃ u : ℕ → (Finsupp.linearCombination ℂ (exponentialVector μ)).range,
        Tendsto (fun n => (u n : FockSpace μ)) atTop (𝓝 v) ∧
        Tendsto (fun n => coherentSpanGenerator μ f (u n)) atTop (𝓝 Av) ∧
        Av - a • v = w := by
  have hne : a ≠ 0 := by
    intro hz
    simp only [hz, abs_zero] at ha
    norm_num at ha
  obtain ⟨u, hu⟩ :=
    coherentSpanGenerator_shift_approximate_nonzero μ f a hne w
  obtain ⟨v, Av, hv, hAv, heq⟩ :=
    coherentSpanGenerator_shift_graph_limit_abs_one μ f a ha w u hu
  exact ⟨v, Av, u, hv, hAv, heq⟩

/-- Both real-unit resolvent conditions simultaneously, with actual
graph-convergent physical coherent vectors witnessing each equation. -/
theorem coherentSpanGenerator_two_graph_surjective
    (f : H) (w : FockSpace μ) :
    (∃ v Av : FockSpace μ,
      ∃ u : ℕ → (Finsupp.linearCombination ℂ (exponentialVector μ)).range,
        Tendsto (fun n => (u n : FockSpace μ)) atTop (𝓝 v) ∧
        Tendsto (fun n => coherentSpanGenerator μ f (u n)) atTop (𝓝 Av) ∧
        Av - v = w) ∧
    (∃ v Av : FockSpace μ,
      ∃ u : ℕ → (Finsupp.linearCombination ℂ (exponentialVector μ)).range,
        Tendsto (fun n => (u n : FockSpace μ)) atTop (𝓝 v) ∧
        Tendsto (fun n => coherentSpanGenerator μ f (u n)) atTop (𝓝 Av) ∧
        Av + v = w) := by
  constructor
  · exact coherentSpanGenerator_shift_graph_surjective μ f w
  · obtain ⟨v, Av, u, hvt, hAt, heq⟩ :=
      coherentSpanGenerator_shift_graph_surjective_abs_one
        μ f (-1 : ℝ) (by norm_num) w
    refine ⟨v, Av, u, hvt, hAt, ?_⟩
    simpa only [neg_one_smul, sub_neg_eq_add] using heq

/-- Both witnessed real-unit graph resolvents on the physical period-L
circle, with its original unnormalized spatial measure. -/
theorem physicalCircle_coherentSpanGenerator_two_graph_surjective
    (L : ℝ) [Fact (0 < L)]
    (f : Lp ℂ 2 (volume : Measure (AddCircle L)))
    (w : FockSpace (volume : Measure (AddCircle L))) :
    (∃ v Av : FockSpace (volume : Measure (AddCircle L)),
      ∃ u : ℕ → (Finsupp.linearCombination ℂ
        (exponentialVector (volume : Measure (AddCircle L)))).range,
        Tendsto (fun n => (u n : FockSpace (volume : Measure (AddCircle L))))
          atTop (𝓝 v) ∧
        Tendsto (fun n => coherentSpanGenerator
          (volume : Measure (AddCircle L)) f (u n)) atTop (𝓝 Av) ∧
        Av - v = w) ∧
    (∃ v Av : FockSpace (volume : Measure (AddCircle L)),
      ∃ u : ℕ → (Finsupp.linearCombination ℂ
        (exponentialVector (volume : Measure (AddCircle L)))).range,
        Tendsto (fun n => (u n : FockSpace (volume : Measure (AddCircle L))))
          atTop (𝓝 v) ∧
        Tendsto (fun n => coherentSpanGenerator
          (volume : Measure (AddCircle L)) f (u n)) atTop (𝓝 Av) ∧
        Av + v = w) :=
  coherentSpanGenerator_two_graph_surjective
    (volume : Measure (AddCircle L)) f w

end LiebLiniger.FixedPeriod.Quantum
