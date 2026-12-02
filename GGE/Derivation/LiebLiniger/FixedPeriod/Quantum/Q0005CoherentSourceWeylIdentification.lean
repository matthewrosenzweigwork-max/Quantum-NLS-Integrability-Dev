import LiebLiniger.FixedPeriod.Quantum.Q0005CoherentFieldMatrix
import LiebLiniger.FixedPeriod.Quantum.Q0005SourceFieldGraphClosure
import LiebLiniger.FixedPeriod.Quantum.Q0005FiniteFieldWeakCriterion

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped BigOperators ComplexConjugate
namespace LiebLiniger.FixedPeriod.Quantum

variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]
local notation "H" => Lp ℂ 2 μ

/-- The concrete infinitesimal Fock Weyl group on EVERY coherent vector
equals i times the graph limit of the ORIGINAL creation-plus-annihilation
field. This identifies the actual full Hilbert vectors, not only
expectations, and is proved without assuming any Stone generator. -/
theorem coherentWeylDerivative_eq_sourceCoherentFieldLimit (f g : H) :
    coherentWeylDerivative μ f g =
      Complex.I • sourceCoherentFieldLimit μ f g := by
  let d : FockSpace μ := coherentWeylDerivative μ f g -
    Complex.I • sourceCoherentFieldLimit μ f g
  have htest (h : H) : inner ℂ (exponentialVector μ h) d = 0 := by
    dsimp [d]
    rw [inner_sub_right, inner_smul_right,
      coherentWeylDerivative_matrix, sourceCoherentFieldLimit_matrix]
    ring
  have hrev (h : H) : inner ℂ d (exponentialVector μ h) = 0 := by
    rw [← inner_conj_symm]
    rw [htest h]
    simp
  have hfun : (innerSL ℂ d : FockSpace μ →L[ℂ] ℂ) = 0 := by
    apply ContinuousLinearMap.ext_on
      (Submodule.dense_iff_topologicalClosure_eq_top.mpr (exponentialVector_total μ))
    rintro _ ⟨h, rfl⟩
    simpa only [innerSL_apply_apply, zero_apply] using hrev h
  have hd : d = 0 := by
    have hdd : inner ℂ d d = 0 := by
      have hh := congrArg (fun T : FockSpace μ →L[ℂ] ℂ => T d) hfun
      simpa only [innerSL_apply_apply, zero_apply] using hh
    exact inner_self_eq_zero.mp hdd
  exact sub_eq_zero.mp hd

/-- The ORIGINAL source field's graph closure contains every coherent
vector with the EXACT Weyl infinitesimal action (including the i factor).
There is no abstract field surrogate or domain postulate. -/
theorem sourceFiniteParticleFieldClosedGraph_coherentWeylDerivative
    (f g : H) :
    (exponentialVector μ g,
      (-Complex.I) • coherentWeylDerivative μ f g) ∈
        sourceFiniteParticleFieldClosedGraph μ f := by
  have h := sourceFiniteParticleFieldClosedGraph_exponential μ f g
  rw [coherentWeylDerivative_eq_sourceCoherentFieldLimit] 
  -- the real source-field value is (-i) times the Weyl derivative
  simpa only [smul_smul, neg_mul, Complex.I_mul_I,
    neg_neg, one_smul] using h

end LiebLiniger.FixedPeriod.Quantum
