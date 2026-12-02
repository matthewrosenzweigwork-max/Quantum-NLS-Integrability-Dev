import LiebLiniger.FixedPeriod.Quantum.Q0005CoherentSpanGenerator

set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory
open scoped ComplexConjugate

namespace LiebLiniger.FixedPeriod.Quantum

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]
local notation "H" => Lp ℂ 2 μ

/-- The only relation needed to descend the concrete strong derivative
from formal finite coherent combinations to their actual Fock vectors. -/
theorem coherentDerivative_ker_le_ker (f : H) :
    (Finsupp.linearCombination ℂ (exponentialVector μ)).ker ≤
      (Finsupp.linearCombination ℂ (coherentWeylDerivative μ f)).ker := by
  classical
  intro c hc
  rw [LinearMap.mem_ker] at hc ⊢
  have hzero :
      (∑ g ∈ c.support, c g • exponentialVector μ g) =
        (0 : FockSpace μ) := by
    simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using hc
  have hh := finiteCoherentDerivative_respects_relations μ
    c.support f (fun g : H => g) (fun g : H => c g) hzero
  simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using hh

/-- A genuine, representation-independent complex-linear infinitesimal
Weyl operator on the exact dense linear span of actual Fock coherent
vectors. Its domain is the range of finite coherent combinations, equal
to their ordinary complex span by Finsupp.range_linearCombination. -/
def coherentSpanGenerator (f : H) :
    (Finsupp.linearCombination ℂ (exponentialVector μ)).range
      →ₗ[ℂ] FockSpace μ :=
  (((Finsupp.linearCombination ℂ (exponentialVector μ)).ker).liftQ
    (Finsupp.linearCombination ℂ (coherentWeylDerivative μ f))
    (coherentDerivative_ker_le_ker μ f)).comp
    ((Finsupp.linearCombination ℂ (exponentialVector μ)).quotKerEquivRange.symm.toLinearMap)

/-- On every genuine finite coherent combination, the constructed linear
operator returns exactly the norm-limit of the Weyl difference quotients. -/
theorem coherentSpanGenerator_finiteCombination (f : H) (c : H →₀ ℂ) :
    coherentSpanGenerator μ f
      ⟨(Finsupp.linearCombination ℂ (exponentialVector μ)) c,
        ⟨c, rfl⟩⟩ =
      (Finsupp.linearCombination ℂ (coherentWeylDerivative μ f)) c := by
  let E := Finsupp.linearCombination ℂ (exponentialVector μ)
  let D := Finsupp.linearCombination ℂ (coherentWeylDerivative μ f)
  have hq : E.quotKerEquivRange.symm
      (⟨E c, ⟨c, rfl⟩⟩ : E.range) =
        (Submodule.Quotient.mk c : (H →₀ ℂ) ⧸ E.ker) := by
    apply E.quotKerEquivRange.injective
    apply Subtype.ext
    simpa only [LinearEquiv.apply_symm_apply] using
      (LinearMap.quotKerEquivRange_apply_mk E c).symm
  change (E.ker.liftQ D (coherentDerivative_ker_le_ker μ f))
    (E.quotKerEquivRange.symm ⟨E c, ⟨c, rfl⟩⟩) = D c
  rw [hq]
  exact Submodule.liftQ_apply E.ker D c

/-- Every vector in the *actual dense coherent linear span* belongs to
the norm-derivative domain of the original strongly continuous Weyl group.
The derivative equals the genuine linear operator constructed above. -/
theorem coherentSpanGenerator_strong_derivative
    (f : H)
    (v : (Finsupp.linearCombination ℂ (exponentialVector μ)).range) :
    Tendsto
      (fun t : ℝ => (t⁻¹ : ℝ) •
        (weylOperator μ t f (v : FockSpace μ) - (v : FockSpace μ)))
      (𝓝[≠] (0 : ℝ))
      (𝓝 (coherentSpanGenerator μ f v)) := by
  rcases v with ⟨v, hv⟩
  obtain ⟨c, rfl⟩ := LinearMap.mem_range.mp hv
  rw [coherentSpanGenerator_finiteCombination μ f c]
  have h := finiteCoherentDerivative_tendsto μ c.support f
    (fun g : H => g) (fun g : H => c g)
  simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using h

/-- The strong derivative at every real time follows on the same dense
coherent span, with no Stone-generator domain hypothesis. -/
theorem coherentSpanGenerator_all_times
    (f : H)
    (v : (Finsupp.linearCombination ℂ (exponentialVector μ)).range)
    (s : ℝ) :
    Tendsto
      (fun t : ℝ => (t⁻¹ : ℝ) •
        (weylOperator μ (s + t) f (v : FockSpace μ) -
          weylOperator μ s f (v : FockSpace μ)))
      (𝓝[≠] (0 : ℝ))
      (𝓝 (weylOperator μ s f (coherentSpanGenerator μ f v))) :=
  weylOrbit_strong_derivative_transport μ f (v : FockSpace μ)
    (coherentSpanGenerator μ f v)
    (coherentSpanGenerator_strong_derivative μ f v) s

/-- The genuine dense-domain generator commutes with the original Weyl
group. This is an operator identity on the invariant coherent span, not
an assumption about a Stone generator or its closure. -/
theorem coherentSpanGenerator_weyl_commute
    (f : H) (s : ℝ)
    (v : (Finsupp.linearCombination ℂ (exponentialVector μ)).range) :
    ∃ w : (Finsupp.linearCombination ℂ (exponentialVector μ)).range,
      (w : FockSpace μ) = weylOperator μ s f (v : FockSpace μ) ∧
      coherentSpanGenerator μ f w =
        weylOperator μ s f (coherentSpanGenerator μ f v) := by
  have hv : (v : FockSpace μ) ∈
      Submodule.span ℂ (Set.range (exponentialVector μ)) := by
    simpa only [Finsupp.range_linearCombination] using v.property
  have hmem : weylOperator μ s f (v : FockSpace μ) ∈
      (Finsupp.linearCombination ℂ (exponentialVector μ)).range := by
    have hsp := weylOperator_mem_coherentSpan μ f s (v : FockSpace μ) hv
    simpa only [Finsupp.range_linearCombination] using hsp
  let w : (Finsupp.linearCombination ℂ (exponentialVector μ)).range :=
    ⟨weylOperator μ s f (v : FockSpace μ), hmem⟩
  refine ⟨w, rfl, ?_⟩
  have hl := coherentSpanGenerator_strong_derivative μ f w
  have hr := coherentSpanGenerator_all_times μ f v s
  have heq (t : ℝ) :
      (t⁻¹ : ℝ) •
        (weylOperator μ t f (w : FockSpace μ) - (w : FockSpace μ)) =
      (t⁻¹ : ℝ) •
        (weylOperator μ (s + t) f (v : FockSpace μ) -
          weylOperator μ s f (v : FockSpace μ)) := by
    have hh := congrArg
      (fun U : FockSpace μ →L[ℂ] FockSpace μ => U (v : FockSpace μ))
      (weylOperator_parameter_add μ f t s)
    have hh' : weylOperator μ t f (weylOperator μ s f (v : FockSpace μ)) =
        weylOperator μ (s + t) f (v : FockSpace μ) := by
      simpa only [ContinuousLinearMap.mul_apply, add_comm t s] using hh
    exact congrArg (fun u : FockSpace μ =>
      (t⁻¹ : ℝ) • (u - weylOperator μ s f (v : FockSpace μ))) hh'
  have hr' : Tendsto
      (fun t : ℝ => (t⁻¹ : ℝ) •
        (weylOperator μ t f (w : FockSpace μ) - (w : FockSpace μ)))
      (𝓝[≠] (0 : ℝ))
      (𝓝 (weylOperator μ s f (coherentSpanGenerator μ f v))) := by
    apply hr.congr'
    filter_upwards [] with t
    exact (heq t).symm
  exact tendsto_nhds_unique hl hr'

end LiebLiniger.FixedPeriod.Quantum
