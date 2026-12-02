import LiebLiniger.FixedPeriod.Atomic.G.LLFP_G_006

 


set_option autoImplicit false
noncomputable section

open MeasureTheory Filter NlsGge
open LiebLiniger.FixedPeriod.Conditional LiebLiniger.FixedPeriod.Conditional.Nls004
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.S5003
open scoped Topology

namespace LiebLiniger.FixedPeriod.Discharged

@[instance_reducible] private def physicalMeasurable (L : ℝ) [Fact (0 < L)] :
    MeasurableSpace (LLFPPeriodPhysicalL2 L) := borel _
attribute [local instance] physicalMeasurable

/-- For every full-class weight, positive period and fixed finite ordered
family of physical test fields, the exact GGE Weyl-product trace converges to
the product characteristic integral under the unchanged physical Gibbs law.
There is no remaining Birkhoff or Wigner hypothesis. -/
theorem LLFPG006_discharged {c : ℕ → ℝ} (cb : CoefficientBounds c)
    (L : ℝ) [Fact (0 < L)] (r : ℕ)
    (f : Fin r → Lp ℂ 2 (volume : Measure (AddCircle L)))
    {ι : Type*} (b : HilbertBasis ι ℂ (FockSpace (volume : Measure (AddCircle L)))) :
    Tendsto (fun ε : ℝ => if hε : 0 < ε then
      TraceCompression.diagonalTrace b
        (gge L ε hε c cb *
          (List.ofFn fun a => exponentialWeyl (volume : Measure (AddCircle L)) ε (f a)).prod)
      else 0) (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (∫ u, ∏ a, Complex.exp
        (2 * Complex.I * (((inner ℂ (f a) u).re : ℝ) : ℂ)) ∂g30TargetLaw L c)) := by
  exact G006.gge_finite_weyl_product_tendsto cb L r f b

end LiebLiniger.FixedPeriod.Discharged
