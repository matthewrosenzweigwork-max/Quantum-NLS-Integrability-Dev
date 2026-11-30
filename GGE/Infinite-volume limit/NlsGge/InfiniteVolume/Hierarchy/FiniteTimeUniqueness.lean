import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Order.Interval.Set.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import NlsGge.InfiniteVolume.Hierarchy.FiniteTimeUniquenessChain
import NlsGge.InfiniteVolume.Hierarchy.UniquenessSkeletonA
import NlsGge.InfiniteVolume.Hierarchy.GeneratorsVariationalLocal


/-!
Generic calculus and interval facts for coordinate-line restrictions.
These lemmas use no hierarchy predicate and do not assert HI-08.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff

namespace NlsGge.InfiniteVolume.Hierarchy.FiniteTimeUniqueness

/-- Restricting a smooth map to one time coordinate preserves joint smoothness. -/
theorem contDiff_coordinate_slice {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u : (ι → ℝ) → ℝ → ℂ}
    (hu : ContDiff ℝ ∞ (fun z : (ι → ℝ) × ℝ => u z.1 z.2))
    (t : ι → ℝ) (j : ι) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ => u (Function.update t j z.1) z.2) := by
  exact hu.comp (((contDiff_update ∞ t j).comp contDiff_fst).prodMk contDiff_snd)

/-- Pure spatial derivatives of a smooth joint map are its Fréchet derivatives
in the repeated spatial unit direction, including derivative order zero. -/
theorem iteratedDeriv_spatial_slice {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E × ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (m : ℕ) (t : E) (x : ℝ) :
    iteratedDeriv m (fun y => f (t, y)) x =
      iteratedFDeriv ℝ m f (t, x) (fun _ : Fin m => (0, 1)) := by
  let l : ℝ →L[ℝ] E × ℝ :=
    (0 : ℝ →L[ℝ] E).prod (ContinuousLinearMap.id ℝ ℝ)
  have hshift : ContDiff ℝ ∞ (fun z : E × ℝ => f ((t, 0) + z)) :=
    hf.comp (contDiff_const.add contDiff_id)
  have h := congrArg (fun A => A (fun _ : Fin m => (1 : ℝ)))
    (l.iteratedFDeriv_comp_right hshift x (i := m) (by simp))
  simpa [l, Function.comp_def, iteratedFDeriv_comp_add_left,
    ← iteratedDeriv_eq_iteratedFDeriv] using h

/-- A compact coordinate segment lies in the box with the same updated endpoints. -/
theorem coordinate_mem_box {ι : Type*} [DecidableEq ι]
    (t : ι → ℝ) (j : ι) {a b s : ℝ} (hs : s ∈ Icc a b) :
    Function.update t j s ∈ Icc (Function.update t j a) (Function.update t j b) := by
  rw [← image_update_Icc]
  exact mem_image_of_mem _ hs

/-- The coordinate box endpoints are ordered whenever the scalar endpoints are. -/
theorem coordinate_box_order {ι : Type*} [DecidableEq ι]
    (t : ι → ℝ) (j : ι) {a b : ℝ} (hab : a ≤ b) :
    Function.update t j a ≤ Function.update t j b := by
  exact (coordinate_mem_box t j (left_mem_Icc.mpr hab)).2

/-- A bound for the joint spatial differential on a box restricts to the
ordinary spatial derivative on each coordinate segment. The bounding function
is arbitrary; no growth class is built into this generic lemma. -/
theorem spatial_slice_bound_of_box_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) × ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (m : ℕ) (t : ι → ℝ) (j : ι) (a b : ℝ) (g : ℝ → ℝ)
    (hbound : ∀ z ∈ Icc (Function.update t j a) (Function.update t j b), ∀ x : ℝ,
      ‖iteratedFDeriv ℝ m f (z, x) (fun _ : Fin m => (0, 1))‖ ≤ g x) :
    ∀ s ∈ Icc a b, ∀ x : ℝ,
      ‖iteratedDeriv m (fun y => f (Function.update t j s, y)) x‖ ≤ g x := by
  intro s hs x
  rw [iteratedDeriv_spatial_slice hf]
  exact hbound _ (coordinate_mem_box t j hs) x

end NlsGge.InfiniteVolume.Hierarchy.FiniteTimeUniqueness


/-!
Generic integration of a uniform spatial-window bound along a compact time
interval. No hierarchy predicate or unproved hierarchy theorem is used.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace NlsGge.InfiniteVolume.Hierarchy.FiniteTimeUniqueness

/-- Integrating two measurable spatial energy densities bounded uniformly in
time at radius `3 * L` preserves the power of `L`. The coefficient precedes `L`
when the two supplied uniform bounds do. No finiteness conversion is used. -/
theorem lintegral_pair_scaled_power_le
    (F G : ℝ → ℝ → ℝ≥0∞) (hF : ∀ t, Measurable (F t))
    (Cu Cv a b L q : ℝ) (hCu : 0 ≤ Cu) (hCv : 0 ≤ Cv)
    (hab : a ≤ b) (hL : 0 ≤ L)
    (hFu : ∀ t ∈ Icc a b,
      (∫⁻ x in Icc (-3 * L) (3 * L), F t x) ≤ ENNReal.ofReal (Cu * (3 * L) ^ q))
    (hGv : ∀ t ∈ Icc a b,
      (∫⁻ x in Icc (-3 * L) (3 * L), G t x) ≤ ENNReal.ofReal (Cv * (3 * L) ^ q)) :
    (∫⁻ t in Icc a b, ∫⁻ x in Icc (-3 * L) (3 * L), F t x + G t x) ≤
      ENNReal.ofReal (((Cu + Cv) * (3 : ℝ) ^ q * (b - a)) * L ^ q) := by
  have hp : 0 ≤ (3 * L) ^ q := Real.rpow_nonneg (mul_nonneg (by norm_num) hL) q
  calc
    (∫⁻ t in Icc a b, ∫⁻ x in Icc (-3 * L) (3 * L), F t x + G t x) ≤
        ∫⁻ _t in Icc a b,
          ENNReal.ofReal (Cu * (3 * L) ^ q) + ENNReal.ofReal (Cv * (3 * L) ^ q) := by
      apply setLIntegral_mono' measurableSet_Icc
      intro t ht
      rw [lintegral_add_left (hF t)]
      exact add_le_add (hFu t ht) (hGv t ht)
    _ = ENNReal.ofReal (((Cu + Cv) * (3 : ℝ) ^ q * (b - a)) * L ^ q) := by
      rw [← ENNReal.ofReal_add (mul_nonneg hCu hp) (mul_nonneg hCv hp),
        lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc,
        ← ENNReal.ofReal_mul' (sub_nonneg.mpr hab),
        ← add_mul, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hL]
      congr 1
      ring

end NlsGge.InfiniteVolume.Hierarchy.FiniteTimeUniqueness


/-!
HI-08 coordinate-line reduction, conditional on the EXACT approved HI01Statement.
The six literal predicates below are copied verbatim from the independently
approved HI-08 statement packet (Terra round 62). The unconditional source
root is not asserted here. HI-01 remains an explicit undischarged input.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal ContDiff

namespace NlsGge.InfiniteVolume.Hierarchy.CP7HI08Probe

/-- Literal time-coordinate basis vectors, and the spatial direction `none`. -/
def coordinateDirection {ι : Type} [Fintype ι] [DecidableEq ι]
    (i : Option ι) : (ι → ℝ) × ℝ :=
  match i with
  | some j => (Pi.single j 1, 0)
  | none => (0, 1)

/-- An ordered mixed partial, including order zero. Smoothness is a theorem premise. -/
def mixedJet {ι : Type} [Fintype ι] [DecidableEq ι]
    (u : (ι → ℝ) → ℝ → ℂ) {k : ℕ} (α : Fin k → Option ι)
    (t : ι → ℝ) (x : ℝ) : ℂ :=
  iteratedFDeriv ℝ k (fun z : (ι → ℝ) × ℝ => u z.1 z.2) (t, x)
    (fun i => coordinateDirection (α i))

/-- Smooth joint solutions for exactly the generators selected by `g`. -/
def IsJointSolution {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : ι → ℕ) (u : (ι → ℝ) → ℝ → ℂ) : Prop :=
  ContDiff ℝ ∞ (fun z : (ι → ℝ) × ℝ => u z.1 z.2) ∧
    ∀ (j : ι) (t : ι → ℝ) (x : ℝ),
      HasDerivAt (fun s => u (Function.update t j s) x)
        (hiGenerator (g j) (u t) x) (t j)

/-- Every mixed partial is subpolynomial in space on every compact time box. -/
def MixedSubpolynomial {ι : Type} [Fintype ι] [DecidableEq ι]
    (u : (ι → ℝ) → ℝ → ℂ) : Prop :=
  ∀ (k : ℕ) (α : Fin k → Option ι) (a b : ι → ℝ), a ≤ b →
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x : ℝ,
      ‖mixedJet u α t x‖ ≤ C * (1 + x ^ 2) ^ (ε / 2)

/-- Spatial energy with the exact closed spatial window; it may be infinite. -/
def spatialEnergy {ι : Type} [Fintype ι] (c : ℕ → ℝ≥0) (aH rH : ℝ)
    (u : (ι → ℝ) → ℝ → ℂ) (t : ι → ℝ) (L : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Icc (-L) L, positiveEnergy c aH rH (u t) x

/-- Complete-lattice supremum over ALL real times in the box. -/
def boxEnergy {ι : Type} [Fintype ι] (c : ℕ → ℝ≥0) (aH rH : ℝ)
    (u : (ι → ℝ) → ℝ → ℂ) (a b : ι → ℝ) (L : ℝ) : ℝ≥0∞ :=
  ⨆ t ∈ Icc a b, spatialEnergy c aH rH u t L

end NlsGge.InfiniteVolume.Hierarchy.CP7HI08Probe

namespace NlsGge.InfiniteVolume.Hierarchy.FiniteTimeUniqueness
open CP7HI08Probe UniquenessSkeleton

/-- Each coordinate restriction solves the same selected generator equation. -/
theorem coordinate_solution {ι : Type} [Fintype ι] [DecidableEq ι]
    {g : ι → ℕ} {u : (ι → ℝ) → ℝ → ℂ} (hu : IsJointSolution g u)
    (t : ι → ℝ) (j : ι) :
    hi01IsHierarchySolution (g j) (fun s x => u (Function.update t j s) x) := by
  refine ⟨contDiff_coordinate_slice hu.1 t j, ?_⟩
  intro s x
  simpa only [Function.update_self, Function.update_idem] using
    hu.2 j (Function.update t j s) x

/-- The full mixed-jet assumption supplies every spatial growth order on a line. -/
theorem coordinate_growth {ι : Type} [Fintype ι] [DecidableEq ι]
    {u : (ι → ℝ) → ℝ → ℂ}
    (hu : ContDiff ℝ ∞ (fun z : (ι → ℝ) × ℝ => u z.1 z.2))
    (hg : MixedSubpolynomial u) (t : ι → ℝ) (j : ι) (m : ℕ) :
    hi01SubpolynomialGrowth (fun s x => u (Function.update t j s) x) m := by
  intro T hT ε hε
  obtain ⟨C, hC⟩ := hg m (fun _ => none)
    (Function.update t j (-T)) (Function.update t j T)
    (coordinate_box_order t j (by linarith)) ε hε
  refine ⟨C, fun s x hs => ?_⟩
  rw [iteratedDeriv_spatial_slice hu]
  exact hC _ (coordinate_mem_box t j (abs_le.mp hs)) x

/-- A smooth spatial field has a measurable extended positive energy density.
The density continuity comes from the certified generator/density closure. -/
theorem measurable_positiveEnergy_of_smooth (c : ℕ → ℝ≥0) (aH rH : ℝ)
    {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) :
    Measurable (positiveEnergy c aH rH u) := by
  unfold positiveEnergy
  exact Measurable.tsum fun k => ENNReal.measurable_ofReal.comp
    (measurable_const.mul (continuous_density hu k).measurable)

/-- The box bound at epsilon=1/2 gives HI-01's integrated comparison condition
with the SAME radius and q=3/2, chosen before every compact interval. -/
theorem coordinate_comparisonEnergy {ι : Type} [Fintype ι] [DecidableEq ι]
    (c : ℕ → ℝ≥0) (aH : ℝ) {u v : (ι → ℝ) → ℝ → ℂ}
    (hu : ContDiff ℝ ∞ (fun z : (ι → ℝ) × ℝ => u z.1 z.2))
    (hbox : ∃ rH : ℝ, 0 < rH ∧
      ∀ a b : ι → ℝ, a ≤ b → ∀ ε : ℝ, 0 < ε →
        ∃ Cu Cv : ℝ, ∀ L : ℝ, 1 ≤ L →
          boxEnergy c aH rH u a b L ≤ ENNReal.ofReal (Cu * L ^ (1 + ε)) ∧
          boxEnergy c aH rH v a b L ≤ ENNReal.ofReal (Cv * L ^ (1 + ε)))
    (t : ι → ℝ) (j : ι) :
    hi01ComparisonEnergy c aH (fun s x => u (Function.update t j s) x)
      (fun s x => v (Function.update t j s) x) := by
  obtain ⟨rH, hrH, hbox⟩ := hbox
  refine ⟨rH, hrH, 3 / 2, by norm_num, ?_⟩
  intro a b hab
  obtain ⟨Cu, Cv, hB⟩ := hbox (Function.update t j a) (Function.update t j b)
    (coordinate_box_order t j hab) (1 / 2) (by norm_num)
  rw [show (1 + (1 / 2 : ℝ)) = 3 / 2 by norm_num] at hB
  refine ⟨(max Cu 0 + max Cv 0) * (3 : ℝ) ^ (3 / 2 : ℝ) * (b - a), 1, ?_⟩
  intro L hL
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hR : 1 ≤ 3 * (L : ℝ) := by linarith
  have hpow : 0 ≤ (3 * (L : ℝ)) ^ (3 / 2 : ℝ) :=
    Real.rpow_nonneg (by linarith) _
  have hFu (s : ℝ) (hs : s ∈ Icc a b) :
      (∫⁻ x in Icc (-3 * (L : ℝ)) (3 * (L : ℝ)),
        positiveEnergy c aH rH (u (Function.update t j s)) x) ≤
      ENNReal.ofReal (max Cu 0 * (3 * (L : ℝ)) ^ (3 / 2 : ℝ)) := by
    have he : spatialEnergy c aH rH u (Function.update t j s) (3 * (L : ℝ)) ≤
        boxEnergy c aH rH u (Function.update t j a) (Function.update t j b) (3 * (L : ℝ)) :=
      le_iSup_of_le _ (le_iSup_of_le (coordinate_mem_box t j hs) le_rfl)
    have hb := he.trans ((hB _ hR).1.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left Cu 0) hpow)))
    simpa only [spatialEnergy, neg_mul] using hb
  have hGv (s : ℝ) (hs : s ∈ Icc a b) :
      (∫⁻ x in Icc (-3 * (L : ℝ)) (3 * (L : ℝ)),
        positiveEnergy c aH rH (v (Function.update t j s)) x) ≤
      ENNReal.ofReal (max Cv 0 * (3 * (L : ℝ)) ^ (3 / 2 : ℝ)) := by
    have he : spatialEnergy c aH rH v (Function.update t j s) (3 * (L : ℝ)) ≤
        boxEnergy c aH rH v (Function.update t j a) (Function.update t j b) (3 * (L : ℝ)) :=
      le_iSup_of_le _ (le_iSup_of_le (coordinate_mem_box t j hs) le_rfl)
    have hb := he.trans ((hB _ hR).2.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left Cv 0) hpow)))
    simpa only [spatialEnergy, neg_mul] using hb
  exact lintegral_pair_scaled_power_le
    (fun s => positiveEnergy c aH rH (u (Function.update t j s)))
    (fun s => positiveEnergy c aH rH (v (Function.update t j s)))
    (fun s => measurable_positiveEnergy_of_smooth c aH rH
      (hu.comp (contDiff_const.prodMk contDiff_id)))
    (max Cu 0) (max Cv 0) a b L (3 / 2)
    (le_max_right _ _) (le_max_right _ _) hab (by positivity) hFu hGv

end NlsGge.InfiniteVolume.Hierarchy.FiniteTimeUniqueness

namespace NlsGge.InfiniteVolume.Hierarchy
open CP7HI08Probe UniquenessSkeleton FiniteTimeUniqueness

/-- The EXACT HI-08 conclusion and source premises, conditional only on the
EXACT approved HI-01 Prop. This does not discharge HI-01. -/
theorem eq_of_same_zero_finite_times_of_HI01 (hHI01 : HI01Statement) :
    ∀ (c : ℕ → ℝ≥0) (cminus cplus : ℝ),
      0 < cminus → (∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) →
    ∀ aH : ℝ, 2 < aH →
    ∀ (J : Finset ℕ) (u v : (J → ℝ) → ℝ → ℂ),
      IsJointSolution (fun j : J => j.val) u →
      IsJointSolution (fun j : J => j.val) v →
      MixedSubpolynomial u → MixedSubpolynomial v →
      (∃ rH : ℝ, 0 < rH ∧
        ∀ a b : J → ℝ, a ≤ b → ∀ ε : ℝ, 0 < ε →
          ∃ Cu Cv : ℝ, ∀ L : ℝ, 1 ≤ L →
            boxEnergy c aH rH u a b L ≤ ENNReal.ofReal (Cu * L ^ (1 + ε)) ∧
            boxEnergy c aH rH v a b L ≤ ENNReal.ofReal (Cv * L ^ (1 + ε))) →
      (∀ x : ℝ, u 0 x = v 0 x) →
      ∀ (t : J → ℝ) (x : ℝ), u t x = v t x := by
  intro c cminus cplus hcm hc aH haH J u v hu hv hgu hgv hbox hzero
  have hbase : u 0 = v 0 := funext hzero
  have hline (t : J → ℝ) (j : J) (heq : u t = v t) (s : ℝ) :
      u (Function.update t j s) = v (Function.update t j s) := by
    apply funext
    intro x
    have hinit : (fun x => u (Function.update t j (t j)) x) =
        (fun x => v (Function.update t j (t j)) x) := by
      simpa only [Function.update_eq_self] using heq
    exact hHI01 c cminus cplus hcm hc aH haH j.val
      (fun s x => u (Function.update t j s) x)
      (fun s x => v (Function.update t j s) x)
      (coordinate_solution hu t j) (coordinate_solution hv t j)
      (Or.inl (fun m => ⟨coordinate_growth hu.1 hgu t j m,
        coordinate_growth hv.1 hgv t j m⟩))
      (coordinate_comparisonEnergy c aH hu.1 hbox t j) (t j) hinit s x
  intro t x
  exact congrFun (eq_of_coordinate_propagation u v 0 hbase hline t) x

end NlsGge.InfiniteVolume.Hierarchy
