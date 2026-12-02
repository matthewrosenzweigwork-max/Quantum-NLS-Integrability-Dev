import LiebLiniger.FixedPeriod.Discharged.G004Discharged
import LiebLiniger.FixedPeriod.Atomic.G.LLFP_G_005

/-!
# LLFP-G-006: finite Weyl-product GGE convergence

The consolidated manuscript, SHA-256
`25a483881c26ee04fa800ee5334abf5af5af5accd89bdc1f84459e09cafd36fd561`,
lines 1226–1230. We follow its proof: apply the exact ordered Weyl-product
identity G-005, let its scalar phase tend to one, and apply the concrete
single-Weyl limit G-004 to the sum of the test fields. Additivity in the first
inner-product slot identifies the classical product, retaining the factor 2.

A finite list is indexed by `Fin r`, exactly as in G-005; `r = 0` is included.
The physical measure is the existing `g30TargetLaw`, with its concrete
`Phi_actual` identification inherited from G-004. Trace class is established
before the scalar trace identity, and classical integrability is proved before
using the characteristic integral. No Birkhoff or Wigner premise is added.

This is an author proof, with no independent review or acceptance claimed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter NlsGge
open scoped Topology

namespace LiebLiniger.FixedPeriod.G006

open Conditional Conditional.Nls004 Quantum S5003

@[instance_reducible] private def physicalMeasurable (L : ℝ) [Fact (0 < L)] :
    MeasurableSpace (LLFPPeriodPhysicalL2 L) := borel _
attribute [local instance] physicalMeasurable

private theorem classical_product (L : ℝ) [Fact (0 < L)] (r : ℕ)
    (f : Fin r → Lp ℂ 2 (volume : Measure (AddCircle L)))
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    Complex.exp (2 * Complex.I * (((inner ℂ (∑ a, f a) u).re : ℝ) : ℂ)) =
      ∏ a, Complex.exp (2 * Complex.I * (((inner ℂ (f a) u).re : ℝ) : ℂ)) := by
  rw [sum_inner, Complex.re_sum, Complex.ofReal_sum, Finset.mul_sum,
    Complex.exp_sum]

private theorem scalar_trace {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (b : HilbertBasis ι ℂ H)
    (z : ℂ) (A : H →L[ℂ] H) (hA : TraceCompression.IsTraceClass b A) :
    TraceCompression.IsTraceClass b (z • A) ∧
      TraceCompression.diagonalTrace b (z • A) =
        z * TraceCompression.diagonalTrace b A := by
  obtain ⟨T, hT, _⟩ := LLFPB6_exists_preimage_of_isTraceClass b A hA
  have he : LLFPB6_toOperator (z • T) = z • A := by rw [map_smul, hT]
  have ht := LLFPB6_toOperator_isTraceClass b (z • T)
  rw [he] at ht
  refine ⟨ht, ?_⟩
  rw [← he, LLFPB6_diagonalTrace_toOperator, map_smul,
    ← LLFPB6_diagonalTrace_toOperator b T, hT, smul_eq_mul]

private theorem finite_trace_identity {c : ℕ → ℝ} (cb : CoefficientBounds c)
    (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε) (r : ℕ)
    (f : Fin r → Lp ℂ 2 (volume : Measure (AddCircle L)))
    {ι : Type*} (b : HilbertBasis ι ℂ (FockSpace (volume : Measure (AddCircle L)))) :
    TraceCompression.IsTraceClass b
        (gge L ε hε c cb *
          (List.ofFn fun a => exponentialWeyl (volume : Measure (AddCircle L)) ε (f a)).prod) ∧
      TraceCompression.diagonalTrace b
        (gge L ε hε c cb *
          (List.ofFn fun a => exponentialWeyl (volume : Measure (AddCircle L)) ε (f a)).prod) =
        Complex.exp (-Complex.I * (ε : ℂ) * ((∑ a : Fin r, ∑ b : Fin r,
          if a < b then (inner ℂ (f a) (f b)).im else 0 : ℝ) : ℂ)) *
          TraceCompression.diagonalTrace b
            (gge L ε hε c cb *
              exponentialWeyl (volume : Measure (AddCircle L)) ε (∑ a, f a)) := by
  have ht := (G004.weyl_trace_identity cb L ε hε (∑ a, f a) b).2.1
  rw [llfpG005_physicalCircle_list L ε hε.le r f,
    llfpG005_mul_smul_comm]
  exact scalar_trace b _ _ ht

/-- The exact GGE paired with any fixed finite ordered Weyl product is trace
class, for every positive coupling and every Hilbert basis. -/
theorem gge_finite_weyl_product_trace_class {c : ℕ → ℝ} (cb : CoefficientBounds c)
    (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε) (r : ℕ)
    (f : Fin r → Lp ℂ 2 (volume : Measure (AddCircle L)))
    {ι : Type*} (b : HilbertBasis ι ℂ (FockSpace (volume : Measure (AddCircle L)))) :
    TraceCompression.IsTraceClass b
      (gge L ε hε c cb *
        (List.ofFn fun a => exponentialWeyl (volume : Measure (AddCircle L)) ε (f a)).prod) :=
  (finite_trace_identity cb L ε hε r f b).1

/-- The classical finite product is integrable under the retained physical
Gibbs law for the full original coefficient class. -/
theorem gge_finite_weyl_product_integrable {c : ℕ → ℝ} (cb : CoefficientBounds c)
    (L : ℝ) [Fact (0 < L)] (r : ℕ)
    (f : Fin r → Lp ℂ 2 (volume : Measure (AddCircle L))) :
    Integrable (fun u => ∏ a, Complex.exp
      (2 * Complex.I * (((inner ℂ (f a) u).re : ℝ) : ℂ))) (g30TargetLaw L c) := by
  exact (G004.classical_weyl_mixture cb L (∑ a, f a)).1.congr
    (Eventually.of_forall (classical_product L r f))

/-- Every fixed finite ordered product of physical Weyl operators has the
corresponding classical product limit for the concrete NLS GGE. All source
data are arbitrary; the right-hand epsilon limit keeps the period fixed. -/
theorem gge_finite_weyl_product_tendsto {c : ℕ → ℝ} (cb : CoefficientBounds c)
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
  have hphase : Tendsto (fun ε : ℝ =>
      Complex.exp (-Complex.I * (ε : ℂ) * ((∑ a : Fin r, ∑ b : Fin r,
        if a < b then (inner ℂ (f a) (f b)).im else 0 : ℝ) : ℂ)))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
    have hc : Continuous (fun ε : ℝ =>
        Complex.exp (-Complex.I * (ε : ℂ) * ((∑ a : Fin r, ∑ b : Fin r,
          if a < b then (inner ℂ (f a) (f b)).im else 0 : ℝ) : ℂ))) := by fun_prop
    simpa only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero] using
      (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hlimit := hphase.mul (Discharged.LLFPG004_discharged cb L (∑ a, f a) b)
  rw [one_mul, integral_congr_ae (Eventually.of_forall (classical_product L r f))] at hlimit
  apply hlimit.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  simp only [dite_eq_left hε]
  exact (finite_trace_identity cb L ε hε r f b).2.symm

end LiebLiniger.FixedPeriod.G006
