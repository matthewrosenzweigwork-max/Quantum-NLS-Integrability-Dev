import LiebLiniger.FixedPeriod.Quantum.Q0005ClosedOperator

set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory
open scoped ComplexConjugate

namespace LiebLiniger.FixedPeriod.Quantum

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]
local notation "H" => Lp ℂ 2 μ

/-- Skew-symmetry extends to BOTH arguments of the actual graph closure
by strong norm limits, with no assumption of an external Stone generator. -/
theorem coherentSpanGeneratorClosedGraph_skew_pair
    (f : H) (v Av w Aw : FockSpace μ)
    (hv : (v, Av) ∈ coherentSpanGeneratorClosedGraph μ f)
    (hw : (w, Aw) ∈ coherentSpanGeneratorClosedGraph μ f) :
    inner ℂ Av w = -inner ℂ v Aw := by
  obtain ⟨u, hu, hAu⟩ :=
    (coherentSpanGeneratorClosedGraph_mem_iff μ f v Av).mp hv
  obtain ⟨z, hz, hAz⟩ :=
    (coherentSpanGeneratorClosedGraph_mem_iff μ f w Aw).mp hw
  have hleft : Tendsto
      (fun n => inner ℂ (coherentSpanGenerator μ f (u n))
        (z n : FockSpace μ))
      atTop (𝓝 (inner ℂ Av w)) := hAu.inner hz
  have hright : Tendsto
      (fun n => -inner ℂ (u n : FockSpace μ)
        (coherentSpanGenerator μ f (z n)))
      atTop (𝓝 (-inner ℂ v Aw)) := (hu.inner hAz).neg
  have hright' : Tendsto
      (fun n => inner ℂ (coherentSpanGenerator μ f (u n))
        (z n : FockSpace μ))
      atTop (𝓝 (-inner ℂ v Aw)) := by
    apply hright.congr'
    filter_upwards [] with n
    exact (coherentSpanGenerator_skew_pair μ f (u n) (z n)).symm
  exact tendsto_nhds_unique hleft hright'

/-- The actual completed operator is skew-symmetric on its entire
closed-graph domain (not merely on coherent vectors). -/
theorem coherentSpanGeneratorClosedOperator_skew_pair
    (f : H)
    (v w : coherentSpanGeneratorClosedDomain μ f) :
    inner ℂ (coherentSpanGeneratorClosedOperator μ f v)
      (w : FockSpace μ) =
    -inner ℂ (v : FockSpace μ)
      (coherentSpanGeneratorClosedOperator μ f w) :=
  coherentSpanGeneratorClosedGraph_skew_pair μ f _ _ _ _
    (coherentSpanGeneratorClosedOperator_graph μ f v)
    (coherentSpanGeneratorClosedOperator_graph μ f w)

/-- Exact real resolvent identity on the full closed operator domain.
In particular the two real unit resolvents are norm-coercive. -/
theorem coherentSpanGeneratorClosedOperator_shift_norm_sq
    (f : H) (a : ℝ)
    (v : coherentSpanGeneratorClosedDomain μ f) :
    ‖coherentSpanGeneratorClosedOperator μ f v -
        a • (v : FockSpace μ)‖ ^ 2 =
      ‖coherentSpanGeneratorClosedOperator μ f v‖ ^ 2 +
        a ^ 2 * ‖(v : FockSpace μ)‖ ^ 2 := by
  convert skew_pair_real_shift_norm_sq
    (coherentSpanGeneratorClosedOperator μ f v)
    (v : FockSpace μ)
    (coherentSpanGeneratorClosedOperator_skew_pair μ f v v)
    a using 1
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ) a (v : FockSpace μ)]
  congr 1

/-- The real resolvent shift of the closed physical generator is
injective for EVERY nonzero real spectral parameter. -/
theorem coherentSpanGeneratorClosedOperator_shift_injective
    (f : H) (a : ℝ) (ha : a ≠ 0) :
    Function.Injective
      (fun v : coherentSpanGeneratorClosedDomain μ f =>
        coherentSpanGeneratorClosedOperator μ f v -
          a • (v : FockSpace μ)) := by
  intro v w heq
  have hzero :
      coherentSpanGeneratorClosedOperator μ f (v - w) -
          a • ((v - w : coherentSpanGeneratorClosedDomain μ f) : FockSpace μ)
        = 0 := by
    rw [map_sub, Submodule.coe_sub, smul_sub]
    have hh : coherentSpanGeneratorClosedOperator μ f v -
        a • (v : FockSpace μ) =
      coherentSpanGeneratorClosedOperator μ f w -
        a • (w : FockSpace μ) := heq
    calc
      _ = (coherentSpanGeneratorClosedOperator μ f v -
        a • (v : FockSpace μ)) -
          (coherentSpanGeneratorClosedOperator μ f w -
            a • (w : FockSpace μ)) := by abel
      _ = 0 := sub_eq_zero.mpr hh
  have hnorm := coherentSpanGeneratorClosedOperator_shift_norm_sq
    μ f a (v - w)
  have hzero_sq : ‖coherentSpanGeneratorClosedOperator μ f (v - w) -
      a • ((v - w : coherentSpanGeneratorClosedDomain μ f) :
        FockSpace μ)‖ ^ 2 = 0 := by
    calc
      _ = ‖(0 : FockSpace μ)‖ ^ 2 := congrArg (fun x : FockSpace μ => ‖x‖ ^ 2) hzero
      _ = 0 := by simp
  have hsum := hnorm.symm.trans hzero_sq
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have hn : ‖((v - w : coherentSpanGeneratorClosedDomain μ f) :
      FockSpace μ)‖ = 0 := by
    have hmul : a ^ 2 *
        ‖((v - w : coherentSpanGeneratorClosedDomain μ f) :
          FockSpace μ)‖ ^ 2 = 0 := by
      nlinarith only [hsum,
        sq_nonneg ‖coherentSpanGeneratorClosedOperator μ f (v - w)‖,
        mul_nonneg (sq_nonneg a) (sq_nonneg
          ‖((v - w : coherentSpanGeneratorClosedDomain μ f) :
            FockSpace μ)‖)]
    have hsq : ‖((v - w : coherentSpanGeneratorClosedDomain μ f) :
        FockSpace μ)‖ ^ 2 = 0 :=
      (mul_eq_zero.mp hmul).resolve_left (ne_of_gt ha2)
    nlinarith only [hsq, norm_nonneg
      ((v - w : coherentSpanGeneratorClosedDomain μ f) : FockSpace μ)]
  have hz : ((v - w : coherentSpanGeneratorClosedDomain μ f) :
      FockSpace μ) = 0 := norm_eq_zero.mp hn
  apply Subtype.ext
  exact sub_eq_zero.mp (by simpa only [Submodule.coe_sub] using hz)

/-- The true closed generator has a topologically closed graph as an
unbounded operator on the original physical Fock Hilbert space. -/
theorem coherentSpanGeneratorClosedOperator_isClosedGraph
    (f : H) :
    IsClosed (Set.range
      (fun v : coherentSpanGeneratorClosedDomain μ f =>
        ((v : FockSpace μ), coherentSpanGeneratorClosedOperator μ f v))) := by
  have heq : Set.range
      (fun v : coherentSpanGeneratorClosedDomain μ f =>
        ((v : FockSpace μ), coherentSpanGeneratorClosedOperator μ f v)) =
      (coherentSpanGeneratorClosedGraph μ f :
        Set (FockSpace μ × FockSpace μ)) := by
    ext p
    constructor
    · rintro ⟨v, rfl⟩
      exact coherentSpanGeneratorClosedOperator_graph μ f v
    · intro hp
      rcases p with ⟨v, Av⟩
      have hv : v ∈ coherentSpanGeneratorClosedDomain μ f :=
        (coherentSpanGeneratorClosedDomain_mem_iff μ f v).mpr ⟨Av, hp⟩
      let u : coherentSpanGeneratorClosedDomain μ f := ⟨v, hv⟩
      have he := coherentSpanGeneratorClosedGraph_unique μ f v
        (coherentSpanGeneratorClosedOperator μ f u) Av
        (coherentSpanGeneratorClosedOperator_graph μ f u) hp
      refine ⟨u, ?_⟩
      apply Prod.ext
      · rfl
      · exact he
  rw [heq]
  exact coherentSpanGeneratorClosedGraph_isClosed μ f

/-- The closed generator is densely defined on the original Fock
Hilbert space. The density is inherited from the actual exponential
vectors, and does not change the physical carrier. -/
theorem coherentSpanGeneratorClosedDomain_dense (f : H) :
    Dense (coherentSpanGeneratorClosedDomain μ f : Set (FockSpace μ)) := by
  have hspan :
      Dense ((Finsupp.linearCombination ℂ (exponentialVector μ)).range :
        Set (FockSpace μ)) := by
    rw [Finsupp.range_linearCombination]
    exact Submodule.dense_iff_topologicalClosure_eq_top.mpr
      (exponentialVector_total μ)
  apply hspan.mono
  intro v hv
  let u : (Finsupp.linearCombination ℂ (exponentialVector μ)).range :=
    ⟨v, hv⟩
  exact (coherentSpanGeneratorClosedDomain_mem_iff μ f v).mpr
    ⟨coherentSpanGenerator μ f u,
      coherentSpanGeneratorClosedGraph_original μ f u⟩

/-- The closed, densely defined, skew-symmetric physical Weyl
generator has both real unit shifts onto the whole physical Fock space.
These are the exact hypotheses of the standard maximal-skew-adjointness
resolvent criterion, not merely formal infinite-dimensional identities. -/
theorem physicalCircle_coherentSpanGeneratorClosedOperator_resolvents
    (L : ℝ) [Fact (0 < L)]
    (f : Lp ℂ 2 (volume : Measure (AddCircle L)))
    (w : FockSpace (volume : Measure (AddCircle L))) :
    (∃ v : coherentSpanGeneratorClosedDomain
        (volume : Measure (AddCircle L)) f,
      coherentSpanGeneratorClosedOperator
        (volume : Measure (AddCircle L)) f v -
      (v : FockSpace (volume : Measure (AddCircle L))) = w) ∧
    (∃ v : coherentSpanGeneratorClosedDomain
        (volume : Measure (AddCircle L)) f,
      coherentSpanGeneratorClosedOperator
        (volume : Measure (AddCircle L)) f v +
      (v : FockSpace (volume : Measure (AddCircle L))) = w) :=
  coherentSpanGeneratorClosedOperator_two_surjective
    (volume : Measure (AddCircle L)) f w

end LiebLiniger.FixedPeriod.Quantum
