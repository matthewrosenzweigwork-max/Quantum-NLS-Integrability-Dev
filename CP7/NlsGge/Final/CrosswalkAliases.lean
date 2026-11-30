import NlsGge.InfiniteVolume.Specification.SP05GrandAssembly
import NlsGge.Final.Spine
import NlsGge.Final.HI.Final

/-! # Crosswalk-name aliases (N-13), module `NlsGge.Final.CrosswalkAliases`

Each alias is a one-line `theorem <crosswalk name> : <type> := <root>`, where `<type>` is the root's own type, written
out exactly as in the root's header (fully qualified), and `<root>` is the root of `ROOT_HOMES_rev2.tsv`.  Every alias is
followed by a type-identity pin `example : type_of% @alias = type_of% @root := rfl`.  No statement, hypothesis or binder
is added or changed.  The crosswalk names come from `spec/LEAN_CROSSWALK.csv` (column `lean_name`).

Written here: SP-01, SP-02, SP-05, SP-06, IN-HIERARCHY-PERIODIC.
NOT written: ST-01 `NlsGge.Thermodynamic.canonical_tightness` (name already declared in the Spine as the hypothesis-carrying
conditional ST-01 theorem; see NOTES.md, unresolved item U1).  No `NlsGge.Pressure.large_mass_anchor` alias (N-04 default). -/

section CrosswalkAliasesSP
set_option autoImplicit false

/-- SP-01 (crosswalk `NlsGge.Specification.common_physical_collar_kernels`); root `SP05Grand.sp01_holds`. -/
theorem NlsGge.Specification.common_physical_collar_kernels : NlsGge.Specification.SP01R4.SP01Full :=
  NlsGge.Specification.SP05Grand.sp01_holds

example : type_of% @NlsGge.Specification.common_physical_collar_kernels =
    type_of% @NlsGge.Specification.SP05Grand.sp01_holds := rfl

/-- SP-02 (crosswalk `NlsGge.Specification.unique_in_expected_cell_class`); root `SP02Grand.sp02_unconditional`. -/
theorem NlsGge.Specification.unique_in_expected_cell_class :
    NlsGge.Specification.SP02GrandPin.sp02ApprovedStatement :=
  NlsGge.Specification.SP02Grand.sp02_unconditional

example : type_of% @NlsGge.Specification.unique_in_expected_cell_class =
    type_of% @NlsGge.Specification.SP02Grand.sp02_unconditional := rfl

/-- SP-05 (crosswalk `NlsGge.Specification.normalized_actual_exterior_comparison`); root `SP05Grand.sp05_unconditional`. -/
theorem NlsGge.Specification.normalized_actual_exterior_comparison : NlsGge.Specification.SP05Cond.SP05Statement :=
  NlsGge.Specification.SP05Grand.sp05_unconditional

example : type_of% @NlsGge.Specification.normalized_actual_exterior_comparison =
    type_of% @NlsGge.Specification.SP05Grand.sp05_unconditional := rfl

/-- SP-06 (crosswalk `NlsGge.Specification.weak_limit_in_specification_class`); root `P1SP06f.sp06_holds`. -/
theorem NlsGge.Specification.weak_limit_in_specification_class : NlsGge.Specification.SP06R4.SP06Statement :=
  NlsGge.Specification.P1SP06f.sp06_holds

example : type_of% @NlsGge.Specification.weak_limit_in_specification_class =
    type_of% @NlsGge.Specification.P1SP06f.sp06_holds := rfl

end CrosswalkAliasesSP

/-! IN-HIERARCHY-PERIODIC.  Crosswalk name `NlsGge.InfiniteVolume.Hierarchy.actual_periodic_joint_solution_invariant`.
The type is the body of the APPROVED statement `hc_r97_statement.lean` (sha af159f34, `periodic_hierarchy_construction`,
lines 662-685), whose body does not mention `hIN`; it is the body of the exported hIN-free root
`periodic_hierarchy_construction_concrete` (P9Final eb8178a9, lines 45621-45644), verified identical line by line.
The root is the `_concrete` form (the exported final root, N-20), under the root's own `open` lines. -/
section CrosswalkAliasesINHP
set_option autoImplicit false
noncomputable section
namespace NlsGge.InfiniteVolume.Hierarchy.CP7HierarchyPeriodicR97

open MeasureTheory NlsGge.Signed.Periodic NlsGge.InfiniteVolume NlsGge.InfiniteVolume.Hierarchy
open NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsR96 NlsGge.Signed.Periodic.CP7FP01Probe
open scoped NNReal

/-- IN-HIERARCHY-PERIODIC (crosswalk `actual_periodic_joint_solution_invariant`); root
`CP7HierarchyPeriodicR97.periodic_hierarchy_construction_concrete`. -/
theorem _root_.NlsGge.InfiniteVolume.Hierarchy.actual_periodic_joint_solution_invariant :
    ∀ (c : ℕ → ℝ≥0) (cminus cplus : ℝ), 0 < cminus → (∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) →
    ∀ (L : ℝ) (hL : 0 < L), ∃ Ψ : SmoothPeriodic L → CompatiblePath, ∃ hper : ∀ u, Ψ u ∈ periodicPathSet L,
      -- Borel on smooth periodic fields (equivalently levelwise, `measurable_compatiblePath_iff`)
      Measurable Ψ ∧
      -- packaging of the APPROVED raw stage: the slices of `Ψ u` are smooth `L`-periodic representatives of the
      -- raw `L²` path, at every level and every time (this fixes `Ψ` uniquely: `rawOfPeriodicPath_injective`)
      (∀ u : SmoothPeriodic L, rawOfPeriodicPath L ⟨Ψ u, hper u⟩ = fun n t => rawPathL2 L n u t) ∧
      -- one initial sample
      (∀ u : SmoothPeriodic L, evaluateZero (Ψ u) = u.val) ∧
      -- global joint smooth solutions of all normalized component equations
      (∀ u : SmoothPeriodic L, IsComponentSolution (Ψ u)) ∧
      -- joint-time flows (finite compositions agree independently of order)
      (∀ (u : SmoothPeriodic L) (h : FiniteTimes), ∃ w : SmoothPeriodic L,
        w.val = evaluateZero (shift h 0 (Ψ u)) ∧ shift h 0 (Ψ u) = Ψ w) ∧
      -- the law, for the positive factorial-four canonical law characterized by FP-01
      (∀ μ : Measure (SmoothPeriodic L), IsProbabilityMeasure μ →
        IsFourierCanonicalLimit (positiveFactorialFour c) L hL μ →
          IsProbabilityMeasure (μ.map Ψ) ∧
          (∀ (h : FiniteTimes) (y : ℝ), (μ.map Ψ).map (shift h y) = μ.map Ψ) ∧
          (∀ h : FiniteTimes, (μ.map Ψ).map (fun f => evaluateZero (shift h 0 f)) = μ.map (fun u => u.val)) ∧
          -- Π_L, read on the periodic paths, has the APPROVED raw joint law as its raw image
          @Measure.map _ _ _ rawPathFamilyMeasurable (rawOfPeriodicPath L)
              (μ.map (fun u => (⟨Ψ u, hper u⟩ : PeriodicCompatiblePath L))) = rawPathLaw L μ) :=
  periodic_hierarchy_construction_concrete

example : type_of% @NlsGge.InfiniteVolume.Hierarchy.actual_periodic_joint_solution_invariant =
    type_of% @NlsGge.InfiniteVolume.Hierarchy.CP7HierarchyPeriodicR97.periodic_hierarchy_construction_concrete := rfl

end NlsGge.InfiniteVolume.Hierarchy.CP7HierarchyPeriodicR97
end
end CrosswalkAliasesINHP
