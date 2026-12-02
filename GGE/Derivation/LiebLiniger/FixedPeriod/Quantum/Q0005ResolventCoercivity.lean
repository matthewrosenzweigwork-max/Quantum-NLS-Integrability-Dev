import LiebLiniger.FixedPeriod.Quantum.Q0005Deficiency

set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory
open scoped ComplexConjugate

namespace LiebLiniger.FixedPeriod.Quantum

/-- The elementary real-resolvent graph identity for a skew-symmetric pair
in a complex Hilbert space, without any unbounded-operator assumptions. -/
theorem skew_pair_real_shift_norm_sq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x y : E) (h : inner ℂ x y = -inner ℂ y x) (a : ℝ) :
    ‖x - (a : ℂ) • y‖ ^ 2 = ‖x‖ ^ 2 + a ^ 2 * ‖y‖ ^ 2 := by
  have hsym : (inner ℂ y x).re = (inner ℂ x y).re := by
    simpa only [RCLike.re_eq_complex_re] using
      (inner_re_symm (𝕜 := ℂ) y x)
  have hz : RCLike.re (inner ℂ x y) = 0 := by
    have hh := congrArg Complex.re h
    simp only [Complex.neg_re] at hh
    rw [hsym] at hh
    have hh' : (inner ℂ x y).re = 0 := by linarith only [hh]
    simpa only [RCLike.re_eq_complex_re] using hh'
  have hnorm : ‖(a : ℂ) • y‖ ^ 2 = a ^ 2 * ‖y‖ ^ 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hxy : inner ℂ x ((a : ℂ) • y) = a • inner ℂ x y :=
    inner_smul_real_right x y a
  have hr : RCLike.re (inner ℂ x ((a : ℂ) • y)) =
      a * RCLike.re (inner ℂ x y) := by
    rw [hxy, RCLike.smul_re]
  rw [norm_sub_sq (𝕜 := ℂ), hnorm, hr, hz]
  ring

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]
local notation "H" => Lp ℂ 2 μ

/-- Exact physical real-resolvent estimate on the dense coherent span. -/
theorem coherentSpanGenerator_shift_norm_sq
    (f : H) (a : ℝ)
    (v : (Finsupp.linearCombination ℂ (exponentialVector μ)).range) :
    ‖coherentSpanGeneratorShift μ f a v‖ ^ 2 =
      ‖coherentSpanGenerator μ f v‖ ^ 2 +
        a ^ 2 * ‖(v : FockSpace μ)‖ ^ 2 := by
  rw [coherentSpanGeneratorShift_apply]
  convert skew_pair_real_shift_norm_sq
    (coherentSpanGenerator μ f v) (v : FockSpace μ)
    (coherentSpanGenerator_skew_pair μ f v v) a using 1
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ) a (v : FockSpace μ)]
  congr 1

/-- A nonzero real spectral shift controls the norm of the original
coherent-domain input, with the exact constant |a|. -/
theorem coherentSpanGenerator_shift_norm_lower
    (f : H) (a : ℝ)
    (v : (Finsupp.linearCombination ℂ (exponentialVector μ)).range) :
    |a| * ‖(v : FockSpace μ)‖ ≤
      ‖coherentSpanGeneratorShift μ f a v‖ := by
  have h := coherentSpanGenerator_shift_norm_sq μ f a v
  have hs : (|a| * ‖(v : FockSpace μ)‖) ^ 2 ≤
      ‖coherentSpanGeneratorShift μ f a v‖ ^ 2 := by
    rw [mul_pow, sq_abs]
    nlinarith only [h, sq_nonneg (‖coherentSpanGenerator μ f v‖)]
  nlinarith only [hs, mul_nonneg (abs_nonneg a) (norm_nonneg (v : FockSpace μ)),
    norm_nonneg (coherentSpanGeneratorShift μ f a v)]

/-- The same exact identity controls the infinitesimal field action by
the shifted operator, with constant one for every real spectral shift. -/
theorem coherentSpanGenerator_generator_norm_upper
    (f : H) (a : ℝ)
    (v : (Finsupp.linearCombination ℂ (exponentialVector μ)).range) :
    ‖coherentSpanGenerator μ f v‖ ≤
      ‖coherentSpanGeneratorShift μ f a v‖ := by
  have h := coherentSpanGenerator_shift_norm_sq μ f a v
  have hp : 0 ≤ a ^ 2 * ‖(v : FockSpace μ)‖ ^ 2 :=
    mul_nonneg (sq_nonneg a) (sq_nonneg _)
  nlinarith only [h, hp, norm_nonneg (coherentSpanGenerator μ f v),
    norm_nonneg (coherentSpanGeneratorShift μ f a v)]

/-- The two resolvent graph estimates control differences of physical
Fock vectors without changing the coherent domain. -/
theorem coherentSpanGenerator_shift_one_difference_bound
    (f : H)
    (v w : (Finsupp.linearCombination ℂ (exponentialVector μ)).range) :
    ‖(v : FockSpace μ) - (w : FockSpace μ)‖ ≤
      ‖coherentSpanGeneratorShift μ f 1 v -
        coherentSpanGeneratorShift μ f 1 w‖ := by
  have h := coherentSpanGenerator_shift_norm_lower μ f (1 : ℝ) (v - w)
  simpa only [abs_one, one_mul, Submodule.coe_sub, map_sub] using h

/-- Differences of the true infinitesimal Weyl action are also bounded
by differences of the shifted action. -/
theorem coherentSpanGenerator_shift_generator_difference_bound
    (f : H) (a : ℝ)
    (v w : (Finsupp.linearCombination ℂ (exponentialVector μ)).range) :
    ‖coherentSpanGenerator μ f v - coherentSpanGenerator μ f w‖ ≤
      ‖coherentSpanGeneratorShift μ f a v -
        coherentSpanGeneratorShift μ f a w‖ := by
  have h := coherentSpanGenerator_generator_norm_upper μ f a (v - w)
  simpa only [map_sub] using h

/-- A metric-space Cauchy comparison for normed additive groups. -/
theorem cauchySeq_of_norm_difference_bound
    {E : Type*} [NormedAddCommGroup E] (u w : ℕ → E)
    (h : ∀ m n : ℕ, ‖u m - u n‖ ≤ ‖w m - w n‖)
    (hw : CauchySeq w) : CauchySeq u := by
  rw [Metric.cauchySeq_iff] at hw ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hw ε hε
  refine ⟨N, ?_⟩
  intro m hm n hn
  have hdist : dist (u m) (u n) ≤ dist (w m) (w n) := by
    simpa only [dist_eq_norm] using h m n
  exact lt_of_le_of_lt hdist (hN m hm n hn)

/-- For the genuine physical Fock Weyl generator, Cauchy convergence
of its shifted images forces simultaneous Cauchy convergence of both
the inputs and their unbounded generator images. -/
theorem coherentSpanGenerator_shift_cauchy_graph
    (f : H)
    (v : ℕ → (Finsupp.linearCombination ℂ (exponentialVector μ)).range)
    (h : CauchySeq (fun n => coherentSpanGeneratorShift μ f 1 (v n))) :
    CauchySeq (fun n => (v n : FockSpace μ)) ∧
      CauchySeq (fun n => coherentSpanGenerator μ f (v n)) := by
  constructor
  · apply cauchySeq_of_norm_difference_bound
      (fun n => (v n : FockSpace μ))
      (fun n => coherentSpanGeneratorShift μ f 1 (v n))
    · intro m n
      exact coherentSpanGenerator_shift_one_difference_bound μ f (v m) (v n)
    · exact h
  · apply cauchySeq_of_norm_difference_bound
      (fun n => coherentSpanGenerator μ f (v n))
      (fun n => coherentSpanGeneratorShift μ f 1 (v n))
    · intro m n
      exact coherentSpanGenerator_shift_generator_difference_bound
        μ f 1 (v m) (v n)
    · exact h

/-- The physical shift by a nonzero real parameter is injective on
the same dense coherent span used to construct it. -/
theorem coherentSpanGenerator_shift_injective
    (f : H) (a : ℝ) (ha : a ≠ 0) :
    Function.Injective (coherentSpanGeneratorShift μ f a) := by
  intro v w hvw
  have hzero : coherentSpanGeneratorShift μ f a (v - w) = 0 := by
    simp only [map_sub, hvw, sub_self]
  have h := coherentSpanGenerator_shift_norm_lower μ f a (v - w)
  rw [hzero, norm_zero] at h
  have ha' : 0 < |a| := abs_pos.mpr ha
  have hv' : ‖((v - w : (Finsupp.linearCombination ℂ
      (exponentialVector μ)).range) : FockSpace μ)‖ = 0 := by
    nlinarith only [h, ha', norm_nonneg
      (((v - w : (Finsupp.linearCombination ℂ
        (exponentialVector μ)).range) : FockSpace μ))]
  have hzw : ((v - w : (Finsupp.linearCombination ℂ
      (exponentialVector μ)).range) : FockSpace μ) = 0 :=
    norm_eq_zero.mp hv'
  apply Subtype.ext
  exact sub_eq_zero.mp (by simpa only [Submodule.coe_sub] using hzw)

/-- The graph resolvent estimates also hold on the original period-L
circle with its unnormalized length measure. -/
theorem physicalCircle_coherentSpanGenerator_shift_norm_sq
    (L : ℝ) [Fact (0 < L)]
    (f : Lp ℂ 2 (volume : Measure (AddCircle L)))
    (a : ℝ)
    (v : (Finsupp.linearCombination ℂ
      (exponentialVector (volume : Measure (AddCircle L)))).range) :
    ‖coherentSpanGeneratorShift
      (volume : Measure (AddCircle L)) f a v‖ ^ 2 =
      ‖coherentSpanGenerator
        (volume : Measure (AddCircle L)) f v‖ ^ 2 +
      a ^ 2 * ‖(v : FockSpace (volume : Measure (AddCircle L)))‖ ^ 2 :=
  coherentSpanGenerator_shift_norm_sq
    (volume : Measure (AddCircle L)) f a v

/-- The actual real-resolvent range density supplies a sequence
of genuine coherent-domain inputs whose images approximate any Fock vector. -/
theorem coherentSpanGenerator_shift_approximate
    (f : H) (w : FockSpace μ) :
    ∃ u : ℕ → (Finsupp.linearCombination ℂ (exponentialVector μ)).range,
      Tendsto (fun n => coherentSpanGeneratorShift μ f 1 (u n))
        atTop (𝓝 w) := by
  let T := coherentSpanGeneratorShift μ f (1 : ℝ)
  have hDense : Dense (T.range : Set (FockSpace μ)) :=
    coherentSpanGenerator_shift_dense_range μ f 1 one_ne_zero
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

/-- If the shifted genuine Weyl generator converges on a sequence of
coherent inputs, then BOTH the inputs and their unbounded field actions
converge in the original complete Fock Hilbert space. Their limits satisfy
the exact shifted equation. -/
theorem coherentSpanGenerator_shift_graph_limit
    (f : H) (w : FockSpace μ)
    (u : ℕ → (Finsupp.linearCombination ℂ (exponentialVector μ)).range)
    (ht : Tendsto (fun n => coherentSpanGeneratorShift μ f 1 (u n))
      atTop (𝓝 w)) :
    ∃ v Av : FockSpace μ,
      Tendsto (fun n => (u n : FockSpace μ)) atTop (𝓝 v) ∧
      Tendsto (fun n => coherentSpanGenerator μ f (u n)) atTop (𝓝 Av) ∧
      Av - v = w := by
  have hc : CauchySeq
      (fun n : ℕ => coherentSpanGeneratorShift μ f 1 (u n)) :=
    ht.cauchySeq
  obtain ⟨hv, hAv⟩ := coherentSpanGenerator_shift_cauchy_graph μ f u hc
  obtain ⟨v, hvt⟩ := cauchySeq_tendsto_of_complete hv
  obtain ⟨Av, hAt⟩ := cauchySeq_tendsto_of_complete hAv
  refine ⟨v, Av, hvt, hAt, ?_⟩
  have hsub : Tendsto
      (fun n : ℕ => coherentSpanGenerator μ f (u n) - (u n : FockSpace μ))
      atTop (𝓝 (Av - v)) := hAt.sub hvt
  have heq (n : ℕ) :
      coherentSpanGeneratorShift μ f 1 (u n) =
      coherentSpanGenerator μ f (u n) - (u n : FockSpace μ) := by
    simp only [coherentSpanGeneratorShift_apply, one_smul]
  have hsub' : Tendsto
      (fun n : ℕ => coherentSpanGeneratorShift μ f 1 (u n))
      atTop (𝓝 (Av - v)) := by
    apply hsub.congr'
    filter_upwards [] with n
    exact (heq n).symm
  exact tendsto_nhds_unique hsub' ht

/-- Every physical Fock vector lies in the real resolvent range of the
graph closure of the actual coherent-span Weyl infinitesimal operator.
The graph convergence and limiting action are both explicitly witnessed. -/
theorem coherentSpanGenerator_shift_graph_surjective
    (f : H) (w : FockSpace μ) :
    ∃ v Av : FockSpace μ,
      ∃ u : ℕ → (Finsupp.linearCombination ℂ (exponentialVector μ)).range,
        Tendsto (fun n => (u n : FockSpace μ)) atTop (𝓝 v) ∧
        Tendsto (fun n => coherentSpanGenerator μ f (u n)) atTop (𝓝 Av) ∧
        Av - v = w := by
  obtain ⟨u, hu⟩ := coherentSpanGenerator_shift_approximate μ f w
  obtain ⟨v, Av, hv, hAv, heq⟩ :=
    coherentSpanGenerator_shift_graph_limit μ f w u hu
  exact ⟨v, Av, u, hv, hAv, heq⟩

/-- Graph-closure range surjectivity for the actual positive-length
physical circle. The entire graph approximating sequence consists of
coherent vectors in the original infinite-dimensional bosonic Fock space. -/
theorem physicalCircle_coherentSpanGenerator_shift_graph_surjective
    (L : ℝ) [Fact (0 < L)]
    (f : Lp ℂ 2 (volume : Measure (AddCircle L)))
    (w : FockSpace (volume : Measure (AddCircle L))) :
    ∃ v Av : FockSpace (volume : Measure (AddCircle L)),
      ∃ u : ℕ → (Finsupp.linearCombination ℂ
        (exponentialVector (volume : Measure (AddCircle L)))).range,
        Tendsto (fun n => (u n : FockSpace
          (volume : Measure (AddCircle L)))) atTop (𝓝 v) ∧
        Tendsto (fun n => coherentSpanGenerator
          (volume : Measure (AddCircle L)) f (u n)) atTop (𝓝 Av) ∧
        Av - v = w :=
  coherentSpanGenerator_shift_graph_surjective
    (volume : Measure (AddCircle L)) f w

end LiebLiniger.FixedPeriod.Quantum
