import LiebLiniger.FixedPeriod.Quantum.Q0005ClosedDomainStrongDerivative

set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory
namespace LiebLiniger.FixedPeriod.Quantum

variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]
local notation "H" => Lp ℂ 2 μ

/-- The genuine strong difference quotient of the original Weyl unitary group. -/
def weylDifferenceQuotient (f : H) (t : ℝ) (v : FockSpace μ) : FockSpace μ :=
  (t⁻¹ : ℝ) • (weylOperator μ t f v - v)

/-- The source graph closure is linear, so the difference between an
arbitrary graph pair and a coherent-span pair remains in the genuine graph. -/
theorem coherentSpanGeneratorClosedGraph_sub_original
    (f : H) (v Av : FockSpace μ)
    (hv : (v, Av) ∈ coherentSpanGeneratorClosedGraph μ f)
    (u : (Finsupp.linearCombination ℂ (exponentialVector μ)).range) :
    (v - (u : FockSpace μ), Av - coherentSpanGenerator μ f u) ∈
      coherentSpanGeneratorClosedGraph μ f := by
  exact (coherentSpanGeneratorClosedGraph μ f).sub_mem hv
    (coherentSpanGeneratorClosedGraph_original μ f u)

/-- Exact linear-algebra identity between two genuine Weyl difference
quotients; it holds in the original complete Fock Hilbert space. -/
theorem weylOperator_quotient_sub
    (f : H) (v w : FockSpace μ) (t : ℝ) :
    (t⁻¹ : ℝ) • (weylOperator μ t f v - v) -
      (t⁻¹ : ℝ) • (weylOperator μ t f w - w) =
    (t⁻¹ : ℝ) •
      (weylOperator μ t f (v - w) - (v - w)) := by
  calc
    _ = (t⁻¹ : ℝ) •
          ((weylOperator μ t f v - v) - (weylOperator μ t f w - w)) :=
        (smul_sub (t⁻¹ : ℝ) (weylOperator μ t f v - v)
          (weylOperator μ t f w - w)).symm
    _ = (t⁻¹ : ℝ) •
          (weylOperator μ t f (v - w) - (v - w)) := by
        congr 1
        rw [map_sub]
        abel

/-- The norm of the difference of two Weyl quotients equals the quotient
norm of the difference vector. This uses the original Weyl action. -/
theorem weylDifferenceQuotient_sub_norm_eq
    (f : H) (v w : FockSpace μ) (t : ℝ) :
    ‖weylDifferenceQuotient μ f t v -
      weylDifferenceQuotient μ f t w‖ =
    ‖(t⁻¹ : ℝ) • (weylOperator μ t f (v - w) - (v - w))‖ := by
  exact congrArg norm (weylOperator_quotient_sub μ f v w t)

end LiebLiniger.FixedPeriod.Quantum
