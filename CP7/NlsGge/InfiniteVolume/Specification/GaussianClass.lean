import NlsGge.Signed.PeriodicGaussian
import NlsGge.InfiniteVolume.Fields.SmoothTopology

/-!
# DEF-GAUSSIAN-CLASS: the actual local Gaussian measure class

Registry: `spec/DEFINITION_REGISTRY.md` "## DEF-GAUSSIAN-CLASS".  For a bounded open patch `U` and
an auxiliary period `T` with `closure U ⊆ (-T/2, T/2)` (strictly inside the cell), the reference is
the restriction to `U` of the actual proper-complex physical Gaussian law of the convex auxiliary
series `S = sc` (`physicalGaussianLaw`, admitted DEF-GAUSSIAN).  A Borel law `P` on `SmoothLocal` is
one-sided locally Gaussian-absolutely-continuous if `P|U ≪` that reference on every bounded patch.
The choice of `S` and of the torus radius stays explicit.  Independence of the auxiliary torus is
SP-03, not asserted here.
-/

noncomputable section
open MeasureTheory

namespace NlsGge.Specification

open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Signed.Periodic

/-- The patch is strictly inside the cell `(-T/2, T/2)` of the auxiliary torus of length `T`. -/
def PatchInCell (U : TopologicalSpace.Opens ℝ) (T : ℝ) : Prop :=
  closure (U : Set ℝ) ⊆ Set.Ioo (-(T / 2)) (T / 2)

/-- `LocalGaussianReference S U T`: image of the physical Gaussian on the torus of length `T`
under restriction (of the periodic field, viewed on the line) to the patch `U`. -/
def LocalGaussianReference (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (sc : ℕ → ℝ)
    (hsc : IsConvexReference p b sc) (U : TopologicalSpace.Opens ℝ) (T : ℝ) (hT : 0 < T) :
    Measure (SmoothField U) :=
  (physicalGaussianLaw p b hp hb sc hsc T hT).map
    (fun u : SmoothPeriodic T => SmoothField.restrict (le_top : U ≤ ⊤) u.1)

/-- Restriction `P|U` of a Borel law on `SmoothLocal` to the patch `U`. -/
def patchRestriction (P : Measure SmoothLocal) (U : TopologicalSpace.Opens ℝ) :
    Measure (SmoothField U) :=
  P.map (SmoothField.restrict (le_top : U ≤ ⊤))

/-- The explicit fixed auxiliary period chosen for the patch `U` (source: "choose a fixed auxiliary
circle whose period cell contains `closure U` in its interior"): twice one more than the supremum
of `|y|` over `U`.  Any other admissible choice is related by SP-03, which is not used here. -/
def canonicalPatchPeriod (U : TopologicalSpace.Opens ℝ) : ℝ :=
  2 * (sSup ((fun y : ℝ => |y|) '' (U : Set ℝ)) + 1)

theorem canonicalPatchPeriod_pos (U : TopologicalSpace.Opens ℝ) : 0 < canonicalPatchPeriod U := by
  have h : 0 ≤ sSup ((fun y : ℝ => |y|) '' (U : Set ℝ)) :=
    Real.sSup_nonneg (by rintro _ ⟨y, _, rfl⟩; exact abs_nonneg y)
  unfold canonicalPatchPeriod; linarith

theorem patchInCell_canonicalPatchPeriod (U : TopologicalSpace.Opens ℝ)
    (hU : Bornology.IsBounded (U : Set ℝ)) : PatchInCell U (canonicalPatchPeriod U) := by
  obtain ⟨C, hC⟩ := (isBounded_iff_forall_norm_le).mp hU
  set s := sSup ((fun y : ℝ => |y|) '' (U : Set ℝ)) with hs
  have hbdd : BddAbove ((fun y : ℝ => |y|) '' (U : Set ℝ)) :=
    ⟨C, by rintro _ ⟨y, hy, rfl⟩; exact hC y hy⟩
  have hUs : (U : Set ℝ) ⊆ Set.Icc (-s) s := fun y hy => by
    have : |y| ≤ s := le_csSup hbdd ⟨y, hy, rfl⟩
    exact abs_le.mp this
  have hcl : closure (U : Set ℝ) ⊆ Set.Icc (-s) s := closure_minimal hUs isClosed_Icc
  intro y hy
  have h := hcl hy
  have hT : canonicalPatchPeriod U / 2 = s + 1 := by unfold canonicalPatchPeriod; ring
  rw [hT]
  constructor <;> linarith [h.1, h.2]

/-- One-sided local Gaussian absolute continuity: for every bounded open patch `U`, `P|U ≪` the
reference restricted from the physical Gaussian of the fixed chosen auxiliary circle
`canonicalPatchPeriod U`.  No every-circle quantifier is imposed. -/
def LocallyGaussianAC (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (sc : ℕ → ℝ)
    (hsc : IsConvexReference p b sc) (P : Measure SmoothLocal) : Prop :=
  ∀ U : TopologicalSpace.Opens ℝ, Bornology.IsBounded (U : Set ℝ) →
    patchRestriction P U ≪ LocalGaussianReference p b hp hb sc hsc U
      (canonicalPatchPeriod U) (canonicalPatchPeriod_pos U)

/-- Sanity: the restriction map defining the reference is Borel, so the pushforward is the genuine
image measure and not the junk value `0`. -/
theorem measurable_periodicPatchRestriction (U : TopologicalSpace.Opens ℝ) (T : ℝ) :
    Measurable (fun u : SmoothPeriodic T => SmoothField.restrict (le_top : U ≤ ⊤) u.1) :=
  (smooth_structure_maps_measurable.1 (le_top : U ≤ ⊤)).comp measurable_subtype_coe

end NlsGge.Specification
