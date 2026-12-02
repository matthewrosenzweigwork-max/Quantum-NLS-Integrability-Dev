import LiebLiniger.FixedPeriod.Quantum.Q0005ClosedSkew

set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory
open scoped ComplexConjugate

namespace LiebLiniger.FixedPeriod.Quantum

/-- The elementary maximal-skew-adjointness criterion in weak-adjoint
form, proved by both real resolvents. In particular no Stone generator
or pre-existing self-adjoint extension is assumed. -/
theorem skewLinearOperator_weakAdjoint_of_two_resolvents
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (D : Submodule ℂ E) (A : D →ₗ[ℂ] E)
    (hskew : ∀ u v : D, inner ℂ (A u) (v : E) =
      -inner ℂ (u : E) (A v))
    (hplus : ∀ w : E, ∃ u : D, A u + (u : E) = w)
    (hminus : ∀ w : E, ∃ u : D, A u - (u : E) = w)
    (w z : E)
    (hadj : ∀ u : D, inner ℂ (A u) w = inner ℂ (u : E) z) :
    ∃ v : D, (v : E) = w ∧ A v = -z := by
  obtain ⟨v, hv⟩ := hplus (w - z)
  have hW (u : D) :
      inner ℂ (A u - (u : E)) w =
        inner ℂ (u : E) (z - w) := by
    rw [inner_sub_left, hadj u, inner_sub_right]
  have hV (u : D) :
      inner ℂ (A u - (u : E)) (v : E) =
        inner ℂ (u : E) (z - w) := by
    calc
      _ = -inner ℂ (u : E) (A v) -
          inner ℂ (u : E) (v : E) := by
            rw [inner_sub_left, hskew u v]
      _ = -inner ℂ (u : E) (A v + (v : E)) := by
            rw [inner_add_right]
            ring
      _ = -inner ℂ (u : E) (w - z) :=
        congrArg (fun x : E => -inner ℂ (u : E) x) hv
      _ = inner ℂ (u : E) (z - w) := by
            simp only [inner_sub_right]
            ring
  have horth (u : D) :
      inner ℂ (A u - (u : E)) (w - (v : E)) = 0 := by
    calc
      _ = inner ℂ (A u - (u : E)) w -
        inner ℂ (A u - (u : E)) (v : E) := by
          rw [inner_sub_right]
      _ = inner ℂ (u : E) (z - w) -
        inner ℂ (u : E) (z - w) := by
          rw [hW u, hV u]
      _ = 0 := sub_self _
  obtain ⟨u, hu⟩ := hminus (w - (v : E))
  have hself : inner ℂ (w - (v : E)) (w - (v : E)) = 0 := by
    calc
      _ = inner ℂ (A u - (u : E)) (w - (v : E)) :=
        congrArg (fun x : E => inner ℂ x (w - (v : E))) hu.symm
      _ = 0 := horth u
  have heq : (v : E) = w :=
    (sub_eq_zero.mp (inner_self_eq_zero.mp hself)).symm
  refine ⟨v, heq, ?_⟩
  have hh := hv
  rw [heq] at hh
  calc
    A v = (A v + w) - w := by abel
    _ = (w - z) - w := by rw [hh]
    _ = -z := by abel

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]
local notation "H" => Lp ℂ 2 μ

/-- Maximal skew-adjointness of the *actual closed physical Weyl
infinitesimal operator*: every Hilbert adjoint-domain vector already
lies in the previously constructed genuine Fock graph domain, and
the adjoint action is exactly minus the physical strong derivative.
No external generator or self-adjointness assumption is introduced. -/
theorem coherentSpanGeneratorClosedOperator_weakAdjoint
    (f : H) (w z : FockSpace μ)
    (hadj : ∀ u : coherentSpanGeneratorClosedDomain μ f,
      inner ℂ (coherentSpanGeneratorClosedOperator μ f u) w =
        inner ℂ (u : FockSpace μ) z) :
    ∃ v : coherentSpanGeneratorClosedDomain μ f,
      (v : FockSpace μ) = w ∧
      coherentSpanGeneratorClosedOperator μ f v = -z := by
  apply skewLinearOperator_weakAdjoint_of_two_resolvents
    (coherentSpanGeneratorClosedDomain μ f)
    (coherentSpanGeneratorClosedOperator μ f)
    (coherentSpanGeneratorClosedOperator_skew_pair μ f)
    (fun q => (coherentSpanGeneratorClosedOperator_two_surjective μ f q).2)
    (fun q => (coherentSpanGeneratorClosedOperator_two_surjective μ f q).1)
    w z hadj

/-- Physical-period specialization, retaining the original
unnormalized circle volume and the actual bosonic Fock carrier. -/
theorem physicalCircle_coherentSpanGeneratorClosedOperator_weakAdjoint
    (L : ℝ) [Fact (0 < L)]
    (f : Lp ℂ 2 (volume : Measure (AddCircle L)))
    (w z : FockSpace (volume : Measure (AddCircle L)))
    (hadj : ∀ u : coherentSpanGeneratorClosedDomain
        (volume : Measure (AddCircle L)) f,
      inner ℂ (coherentSpanGeneratorClosedOperator
        (volume : Measure (AddCircle L)) f u) w =
        inner ℂ (u : FockSpace (volume : Measure (AddCircle L))) z) :
    ∃ v : coherentSpanGeneratorClosedDomain
        (volume : Measure (AddCircle L)) f,
      (v : FockSpace (volume : Measure (AddCircle L))) = w ∧
      coherentSpanGeneratorClosedOperator
        (volume : Measure (AddCircle L)) f v = -z :=
  coherentSpanGeneratorClosedOperator_weakAdjoint
    (volume : Measure (AddCircle L)) f w z hadj

end LiebLiniger.FixedPeriod.Quantum
