import LiebLiniger.FixedPeriod.Quantum.Q0005CoherentSpanOperator

set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory
open scoped ComplexConjugate

namespace LiebLiniger.FixedPeriod.Quantum

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]
local notation "H" => Lp ℂ 2 μ

/-- Every member of the actual Fock Weyl group preserves the complex inner
product, with no bounded-generator hypothesis. -/
theorem weylOperator_preserves_inner
    (f : H) (t : ℝ) (v w : FockSpace μ) :
    inner ℂ (weylOperator μ t f v) (weylOperator μ t f w) = inner ℂ v w := by
  simpa only [weylUnitary_apply] using
    (weylUnitary μ t f).inner_map_map v w

/-- The exact Fock Weyl action is strongly continuous in the real group
parameter at zero, on every vector of the full physical Fock Hilbert space. -/
theorem weylOperator_strong_tendsto_zero
    (f : H) (w : FockSpace μ) :
    Tendsto (fun t : ℝ => weylOperator μ t f w)
      (𝓝[≠] (0 : ℝ)) (𝓝 w) := by
  have h : Tendsto
      (fun t : ℝ => weylOperator μ 1 ((t : ℂ) • f) w)
      (𝓝[≠] (0 : ℝ))
      (𝓝 (weylOperator μ 1 (((0 : ℝ) : ℂ) • f) w)) :=
    (((continuous_weylOperator_realParameter μ f w).continuousAt
      (x := (0 : ℝ))).tendsto).mono_left
      (show 𝓝[≠] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from nhdsWithin_le_nhds)
  simpa only [weylOperator_realParameter_eq,
    weylOperator_realParameter_zero, one_apply_eq_self] using h

/-- Strong differentiation of any two orbits of the actual Fock Weyl group
forces the infinitesimal action to be skew-symmetric. This theorem assumes
only two *already established* strong limits, not a generator or core. -/
theorem weylStrongDerivative_skew_pair
    (f : H) (v w Av Aw : FockSpace μ)
    (hv : Tendsto
      (fun t : ℝ => (t⁻¹ : ℝ) • (weylOperator μ t f v - v))
      (𝓝[≠] (0 : ℝ)) (𝓝 Av))
    (hw : Tendsto
      (fun t : ℝ => (t⁻¹ : ℝ) • (weylOperator μ t f w - w))
      (𝓝[≠] (0 : ℝ)) (𝓝 Aw)) :
    inner ℂ Av w = -inner ℂ v Aw := by
  have hU := weylOperator_strong_tendsto_zero μ f w
  have hlim : Tendsto
      (fun t : ℝ =>
        inner ℂ ((t⁻¹ : ℝ) • (weylOperator μ t f v - v))
          (weylOperator μ t f w) +
        inner ℂ v ((t⁻¹ : ℝ) • (weylOperator μ t f w - w)))
      (𝓝[≠] (0 : ℝ))
      (𝓝 (inner ℂ Av w + inner ℂ v Aw)) :=
    (hv.inner hU).add (tendsto_const_nhds.inner hw)
  have hident (t : ℝ) :
      inner ℂ ((t⁻¹ : ℝ) • (weylOperator μ t f v - v))
          (weylOperator μ t f w) +
        inner ℂ v ((t⁻¹ : ℝ) • (weylOperator μ t f w - w)) = 0 := by
    simp only [RCLike.real_smul_eq_coe_smul (K := ℂ),
      inner_smul_real_left, inner_smul_real_right,
      inner_sub_left, inner_sub_right, smul_eq_mul]
    rw [weylOperator_preserves_inner μ f t v w]
    ring
  have hz : Tendsto
      (fun t : ℝ =>
        inner ℂ ((t⁻¹ : ℝ) • (weylOperator μ t f v - v))
          (weylOperator μ t f w) +
        inner ℂ v ((t⁻¹ : ℝ) • (weylOperator μ t f w - w)))
      (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
    convert (tendsto_const_nhds :
      Tendsto (fun _ : ℝ => (0 : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℂ))) using 1
    funext t
    exact hident t
  exact add_eq_zero_iff_eq_neg.mp (tendsto_nhds_unique hlim hz)

/-- The genuine complex-linear strong derivative on the dense invariant
coherent span is skew-symmetric. This concerns its actual Fock inner
product and operator domain. -/
theorem coherentSpanGenerator_skew_pair
    (f : H)
    (v w : (Finsupp.linearCombination ℂ (exponentialVector μ)).range) :
    inner ℂ (coherentSpanGenerator μ f v) (w : FockSpace μ) =
      - inner ℂ (v : FockSpace μ) (coherentSpanGenerator μ f w) :=
  weylStrongDerivative_skew_pair μ f v w
    (coherentSpanGenerator μ f v) (coherentSpanGenerator μ f w)
    (coherentSpanGenerator_strong_derivative μ f v)
    (coherentSpanGenerator_strong_derivative μ f w)

/-- The operator `-i` times the real-parameter Weyl
derivative is symmetric on the dense invariant coherent span. Equality
with the original finite-particle creation-plus-annihilation field remains
a separate substantive obligation. -/
theorem coherentSpanWeylField_symmetric_pair
    (f : H)
    (v w : (Finsupp.linearCombination ℂ (exponentialVector μ)).range) :
    inner ℂ ((-Complex.I) • coherentSpanGenerator μ f v) (w : FockSpace μ) =
      inner ℂ (v : FockSpace μ) ((-Complex.I) • coherentSpanGenerator μ f w) := by
  rw [inner_smul_left, inner_smul_right,
    coherentSpanGenerator_skew_pair μ f v w]
  simp only [map_neg, Complex.conj_I]
  ring

/-- Physical-circle specialization with the original (unnormalized)
length measure for every strictly positive period. -/
theorem physicalCircle_coherentSpanWeylField_symmetric_pair
    (L : ℝ) [Fact (0 < L)]
    (f : Lp ℂ 2 (volume : Measure (AddCircle L)))
    (v w : (Finsupp.linearCombination ℂ
      (exponentialVector (volume : Measure (AddCircle L)))).range) :
    inner ℂ
      ((-Complex.I) • coherentSpanGenerator
        (volume : Measure (AddCircle L)) f v)
      (w : FockSpace (volume : Measure (AddCircle L))) =
    inner ℂ (v : FockSpace (volume : Measure (AddCircle L)))
      ((-Complex.I) • coherentSpanGenerator
        (volume : Measure (AddCircle L)) f w) :=
  coherentSpanWeylField_symmetric_pair
    (volume : Measure (AddCircle L)) f v w


/-- The actual norm limit of the Weyl difference quotient has precisely the
second Gaussian spectral moment; this is a graph-norm identity, not an
estimate inferred from a formal generator. -/
theorem coherentWeylDerivative_norm_sq (f g : H) :
    ‖coherentWeylDerivative μ f g‖^2 =
      Real.exp (‖g‖^2) *
        (‖f‖^2 + 4 * (inner ℂ f g).re^2) := by
  have hlim : Tendsto
      (fun t : ℝ => ‖coherentOrbitQuotient μ f g t‖^2)
      (𝓝[≠] (0 : ℝ))
      (𝓝 (‖coherentWeylDerivative μ f g‖^2)) :=
    ((coherentWeylDerivative_tendsto μ f g).norm).pow 2
  have hmoment : Tendsto
      (fun t : ℝ => ‖coherentOrbitQuotient μ f g t‖^2)
      (𝓝[≠] (0 : ℝ))
      (𝓝 (Real.exp (‖g‖^2) *
        (‖f‖^2 + 4 * (inner ℂ f g).re^2))) := by
    simpa only [coherentOrbitQuotient] using
      (coherentWeylQuotient_norm_sq_tendsto μ f g)
  exact tendsto_nhds_unique hlim hmoment

/-- The canonical element of the dense coherent span corresponding to an
actual unnormalized exponential vector. -/
def coherentVectorInSpan (g : H) :
    (Finsupp.linearCombination ℂ (exponentialVector μ)).range :=
  ⟨exponentialVector μ g, by
    rw [Finsupp.range_linearCombination]
    exact Submodule.subset_span ⟨g, rfl⟩⟩

/-- On a coherent vector, the already constructed densely defined linear
operator equals its proven strong Weyl derivative, including its full
Fock-space norm. -/
theorem coherentSpanGenerator_coherentVector (f g : H) :
    coherentSpanGenerator μ f (coherentVectorInSpan μ g) =
      coherentWeylDerivative μ f g := by
  have hG := coherentSpanGenerator_strong_derivative μ f (coherentVectorInSpan μ g)
  change Tendsto (coherentOrbitQuotient μ f g)
    (𝓝[≠] (0 : ℝ))
    (𝓝 (coherentSpanGenerator μ f (coherentVectorInSpan μ g))) at hG
  exact tendsto_nhds_unique hG (coherentWeylDerivative_tendsto μ f g)

/-- Exact graph norm of the actual coherent-span infinitesimal operator. -/
theorem coherentSpanGenerator_coherentVector_norm_sq (f g : H) :
    ‖coherentSpanGenerator μ f (coherentVectorInSpan μ g)‖^2 =
      Real.exp (‖g‖^2) *
        (‖f‖^2 + 4 * (inner ℂ f g).re^2) := by
  rw [coherentSpanGenerator_coherentVector μ f g]
  exact coherentWeylDerivative_norm_sq μ f g

/-- Explicit matrix elements of the genuine coherent-span infinitesimal
operator against every exponential test vector. -/
theorem coherentSpanGenerator_coherentVector_matrix (f g h : H) :
    inner ℂ (exponentialVector μ h)
      (coherentSpanGenerator μ f (coherentVectorInSpan μ g)) =
        Complex.exp (inner ℂ h g) *
          (Complex.I * (inner ℂ f g + inner ℂ h f)) := by
  rw [coherentSpanGenerator_coherentVector]
  exact coherentWeylDerivative_matrix μ f g h


/-- Sequential closability of the *actual* densely defined Fock Weyl
infinitesimal operator. In particular, no nonzero vector is a limit of
its values along domain vectors tending to zero. The argument uses
unitarity, the proved strong derivative and the totality of the
unnormalized coherent vectors; no abstract closed-generator premise. -/
theorem coherentSpanGenerator_sequential_graph_at_zero
    (f : H)
    (u : ℕ → (Finsupp.linearCombination ℂ (exponentialVector μ)).range)
    (w : FockSpace μ)
    (hu : Tendsto (fun n => (u n : FockSpace μ)) atTop
      (𝓝 (0 : FockSpace μ)))
    (hGu : Tendsto (fun n => coherentSpanGenerator μ f (u n))
      atTop (𝓝 w)) : w = 0 := by
  have hzero (g : H) : inner ℂ w (exponentialVector μ g) = 0 := by
    let z := coherentVectorInSpan μ g
    have hleft : Tendsto
        (fun n => inner ℂ (coherentSpanGenerator μ f (u n))
          (exponentialVector μ g)) atTop
        (𝓝 (inner ℂ w (exponentialVector μ g))) :=
      hGu.inner tendsto_const_nhds
    have hright : Tendsto
        (fun n => -inner ℂ (u n : FockSpace μ)
          (coherentSpanGenerator μ f z)) atTop (𝓝 (0 : ℂ)) := by
      have hinner : Tendsto
          (fun n => inner ℂ (u n : FockSpace μ)
            (coherentSpanGenerator μ f z)) atTop
          (𝓝 (inner ℂ (0 : FockSpace μ)
            (coherentSpanGenerator μ f z))) :=
        hu.inner (tendsto_const_nhds
          (x := coherentSpanGenerator μ f z) (f := atTop))
      simpa only [inner_zero_left, neg_zero] using hinner.neg
    have hright' : Tendsto
        (fun n => inner ℂ (coherentSpanGenerator μ f (u n))
          (exponentialVector μ g)) atTop (𝓝 (0 : ℂ)) := by
      apply hright.congr'
      filter_upwards [] with n
      exact (coherentSpanGenerator_skew_pair μ f (u n) z).symm
    exact tendsto_nhds_unique hleft hright'
  have hfun : (innerSL ℂ w : FockSpace μ →L[ℂ] ℂ) = 0 := by
    apply ContinuousLinearMap.ext_on
      (Submodule.dense_iff_topologicalClosure_eq_top.mpr
        (exponentialVector_total μ))
    rintro _ ⟨g, rfl⟩
    simpa only [innerSL_apply_apply, zero_apply] using hzero g
  have hww : inner ℂ w w = 0 := by
    have hh := congrArg (fun T : FockSpace μ →L[ℂ] ℂ => T w) hfun
    simpa only [innerSL_apply_apply, zero_apply] using hh
  exact inner_self_eq_zero.mp hww

/-- The same graph-closability assertion on the physical period-L circle,
with the unnormalized physical volume. -/
theorem physicalCircle_coherentSpanGenerator_sequential_graph_at_zero
    (L : ℝ) [Fact (0 < L)]
    (f : Lp ℂ 2 (volume : Measure (AddCircle L)))
    (u : ℕ → (Finsupp.linearCombination ℂ
      (exponentialVector (volume : Measure (AddCircle L)))).range)
    (w : FockSpace (volume : Measure (AddCircle L)))
    (hu : Tendsto
      (fun n => (u n : FockSpace (volume : Measure (AddCircle L))))
      atTop (𝓝 (0 : FockSpace (volume : Measure (AddCircle L)))))
    (hGu : Tendsto (fun n => coherentSpanGenerator
      (volume : Measure (AddCircle L)) f (u n)) atTop (𝓝 w)) : w = 0 :=
  coherentSpanGenerator_sequential_graph_at_zero
    (volume : Measure (AddCircle L)) f u w hu hGu

end LiebLiniger.FixedPeriod.Quantum
