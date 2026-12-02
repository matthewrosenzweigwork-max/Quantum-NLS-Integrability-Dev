import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_011
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! LLFP-Q2-013 (part 1): `ℓ²` as a measurable subset of `ℂ^ℕ` and agreement of the coordinate
(product) σ-algebra with the Hilbert Borel σ-algebra on `ℓ²(ℕ, ℂ)`.

Source (frozen TeX line 1021): "The product and Hilbert Borel structures agree on `ℓ²`: the coordinate
maps are continuous, while balls for a countable norm-dense set of centers are measurable by the series
for the squared norm."

Objects.
* `Ell2 := lp (fun _ : ℕ => ℂ) 2` is the Mathlib Hilbert space `ℓ²(ℕ, ℂ)` with its norm topology.
* `sqSummableSet := {u : ℕ → ℂ | Summable fun j => ‖u j‖ ^ 2}` is the square-summable coordinate subset
  of `ℂ^ℕ`; its image identification is `range_coe_ell2`.
* `coordSigma` is the coordinate σ-algebra on `Ell2`, i.e. the pull-back of the product σ-algebra of
  `ℕ → ℂ` along the inclusion `x ↦ (x j)_j`. This is the "subspace product Borel σ-algebra".
* The Hilbert Borel σ-algebra on `Ell2` is `borel Ell2`; it is installed as the `MeasurableSpace`
  instance on `Ell2` (as the repository does for `PhysicalL2`).

Route as in the source. (1) `sqSummableSet = ⋃_K ⋂_d {∑_{j<d} ‖u j‖² ≤ K}`. (2) The inclusion is
norm-continuous, so `coordSigma ≤ borel`. (3) For every centre `c ∈ ℓ²` the squared distance
`‖x - c‖² = ∑' j, ‖x j - c j‖²` is the pointwise limit of coordinate partial sums, hence a
`coordSigma`-measurable function, so every open ball is `coordSigma`-measurable. (4) `ℓ²` is separable,
so it is second countable and each open set is a countable union of balls (Lindelöf, no choice of
dense centres is needed beyond this); hence `borel ≤ coordSigma`.

No Kolmogorov extension is used here and no topology other than the Hilbert norm topology on `ℓ²` and
the product topology on `ℂ^ℕ` appears. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace LiebLiniger.FixedPeriod.Quantum

namespace LLFPQ2013

/-- The Hilbert space `ℓ²(ℕ, ℂ)`. -/
abbrev Ell2 : Type := lp (fun _ : ℕ => ℂ) 2

/-- The square-summable coordinate subset of `ℂ^ℕ`. -/
def sqSummableSet : Set (ℕ → ℂ) := {u | Summable fun j => ‖u j‖ ^ 2}

/-- `∑_j ‖u j‖² < ∞` iff the partial sums are bounded by some natural number. -/
theorem sqSummableSet_eq_iUnion_iInter :
    sqSummableSet = ⋃ K : ℕ, ⋂ d : ℕ, {u : ℕ → ℂ | ∑ j ∈ Finset.range d, ‖u j‖ ^ 2 ≤ K} := by
  ext u
  simp only [sqSummableSet, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
  constructor
  · intro h
    obtain ⟨K, hK⟩ := exists_nat_ge (∑' j, ‖u j‖ ^ 2)
    exact ⟨K, fun d => (h.sum_le_tsum _ (fun j _ => sq_nonneg _)).trans hK⟩
  · rintro ⟨K, hK⟩
    exact summable_of_sum_range_le (fun j => sq_nonneg _) hK

/-- **(a)** The square-summable coordinate subset of `ℂ^ℕ` is product measurable. -/
theorem measurableSet_sqSummable :
    MeasurableSet {u : ℕ → ℂ | Summable fun j => ‖u j‖ ^ 2} := by
  change MeasurableSet sqSummableSet
  rw [sqSummableSet_eq_iUnion_iInter]
  refine MeasurableSet.iUnion fun K => MeasurableSet.iInter fun d => ?_
  refine measurableSet_le ?_ measurable_const
  exact Finset.measurable_sum _ fun j _ => ((measurable_pi_apply j).norm).pow_const 2

/-- The image of the inclusion `ℓ² → ℂ^ℕ` is the square-summable set. -/
theorem range_coe_ell2 : Set.range (fun x : Ell2 => (x : ℕ → ℂ)) = sqSummableSet := by
  ext u
  constructor
  · rintro ⟨x, rfl⟩
    have h := (memℓp_gen_iff (p := (2 : ℝ≥0∞)) (by norm_num)).1 x.2
    simpa only [sqSummableSet, Set.mem_ofPred_eq, ENNReal.toReal_ofNat, Real.rpow_two] using h
  · intro hu
    have h : Memℓp u (2 : ℝ≥0∞) := by
      refine (memℓp_gen_iff (p := (2 : ℝ≥0∞)) (by norm_num)).2 ?_
      have hu' : Summable fun j => ‖u j‖ ^ 2 := hu
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hu'
    exact ⟨⟨u, h⟩, rfl⟩

/-- The Hilbert-norm series for the squared norm. -/
theorem hasSum_sq_ell2 (x : Ell2) : HasSum (fun j => ‖x j‖ ^ 2) (‖x‖ ^ 2) := by
  have h := lp.hasSum_norm (p := (2 : ℝ≥0∞)) (E := fun _ : ℕ => ℂ) (by norm_num) x
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h

/-- Coordinates are norm continuous (1-Lipschitz). -/
theorem continuous_coord_ell2 (j : ℕ) : Continuous (fun x : Ell2 => x j) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε, hε, fun y hy => ?_⟩
  rw [dist_eq_norm] at hy ⊢
  have h := lp.norm_apply_le_norm (p := (2 : ℝ≥0∞)) (E := fun _ : ℕ => ℂ) (by norm_num) (y - x) j
  rw [lp.coeFn_sub, Pi.sub_apply] at h
  exact lt_of_le_of_lt h hy

theorem continuous_coe_ell2 : Continuous (fun x : Ell2 => (x : ℕ → ℂ)) :=
  continuous_pi continuous_coord_ell2

/-- `ℓ²` is separable: finite combinations of the unit vectors are dense. -/
instance separableSpace_ell2 : TopologicalSpace.SeparableSpace Ell2 := by
  let S : Submodule ℂ Ell2 := Submodule.span ℂ (Set.range fun i : ℕ => lp.single (E := fun _ : ℕ => ℂ) 2 i (1 : ℂ))
  have hsep : TopologicalSpace.IsSeparable (S : Set Ell2) :=
    ((Set.countable_range _).isSeparable).span
  have hdense : Dense (S : Set Ell2) := by
    intro f
    have hsum := lp.hasSum_single (p := (2 : ℝ≥0∞)) (E := fun _ : ℕ => ℂ) (by simp) f
    refine mem_closure_of_tendsto hsum (Eventually.of_forall fun s => ?_)
    refine S.sum_mem fun i _ => ?_
    have : lp.single (E := fun _ : ℕ => ℂ) 2 i (f i) =
        f i • lp.single (E := fun _ : ℕ => ℂ) 2 i (1 : ℂ) := by
      rw [← lp.single_smul, smul_eq_mul, mul_one]
    rw [this]
    exact S.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
  refine TopologicalSpace.isSeparable_univ_iff.1 ?_
  have := hsep.closure
  rwa [hdense.closure_eq] at this

/-- The coordinate σ-algebra on `ℓ²`: the pull-back of the product σ-algebra of `ℕ → ℂ` under the
inclusion. -/
@[instance_reducible] def coordSigma : MeasurableSpace Ell2 :=
  MeasurableSpace.comap (fun x : Ell2 => (x : ℕ → ℂ)) MeasurableSpace.pi

/-- The Hilbert Borel σ-algebra on `ℓ²`. -/
instance ell2MeasurableSpace : MeasurableSpace Ell2 := borel Ell2

instance ell2BorelSpace : BorelSpace Ell2 := ⟨rfl⟩

theorem measurable_coe_ell2 : Measurable (fun x : Ell2 => (x : ℕ → ℂ)) :=
  continuous_coe_ell2.measurable

/-- The coordinate σ-algebra is contained in the Hilbert Borel σ-algebra (continuity of the
coordinates). -/
theorem coordSigma_le_borel : coordSigma ≤ borel Ell2 :=
  MeasurableSpace.comap_le_iff_le_map.2 measurable_coe_ell2

/-- For every centre `c`, the squared distance `x ↦ ‖x - c‖²` is a monotone (pointwise) limit of
coordinate partial sums, hence measurable for the coordinate σ-algebra. -/
theorem measurable_sqDist_coordSigma (c : Ell2) :
    Measurable[coordSigma] (fun x : Ell2 => ‖x - c‖ ^ 2) := by
  let _ : MeasurableSpace Ell2 := coordSigma
  have hcoord : ∀ j, Measurable (fun x : Ell2 => x j) := fun j =>
    (measurable_pi_apply j).comp (comap_measurable (fun x : Ell2 => (x : ℕ → ℂ)))
  refine measurable_of_tendsto_metrizable
    (f := fun d (x : Ell2) => ∑ j ∈ Finset.range d, ‖x j - c j‖ ^ 2) ?_ ?_
  · intro d
    exact Finset.measurable_sum _ fun j _ => ((hcoord j).sub_const (c j)).norm.pow_const 2
  · refine tendsto_pi_nhds.2 fun x => ?_
    have h := (hasSum_sq_ell2 (x - c)).tendsto_sum_nat
    simpa only [lp.coeFn_sub, Pi.sub_apply] using h

/-- Open balls are measurable for the coordinate σ-algebra. -/
theorem measurableSet_ball_coordSigma (c : Ell2) (r : ℝ) :
    MeasurableSet[coordSigma] (Metric.ball c r) := by
  let _ : MeasurableSpace Ell2 := coordSigma
  have hn : Measurable (fun x : Ell2 => ‖x - c‖) := by
    have h := (measurable_sqDist_coordSigma c).sqrt
    simpa only [Real.sqrt_sq (norm_nonneg _)] using h
  have : Metric.ball c r = (fun x : Ell2 => ‖x - c‖) ⁻¹' Set.Iio r := by
    ext x
    simp only [Metric.mem_ball, dist_eq_norm, Set.mem_preimage, Set.mem_Iio]
  rw [this]
  exact hn measurableSet_Iio

/-- Every open subset of `ℓ²` is a countable union of balls, hence coordinate measurable. -/
theorem measurableSet_isOpen_coordSigma {U : Set Ell2} (hU : IsOpen U) :
    MeasurableSet[coordSigma] U := by
  let ι : Type := {p : Ell2 × ℝ // Metric.ball p.1 p.2 ⊆ U}
  obtain ⟨T, hTc, hT⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun p : ι => Metric.ball p.1.1 p.1.2) (fun p => Metric.isOpen_ball)
  have hUeq : U = ⋃ i ∈ T, Metric.ball i.1.1 i.1.2 := by
    rw [hT]
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · intro hx
      obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU x hx
      exact ⟨⟨(x, ε), hεU⟩, Metric.mem_ball_self hε⟩
    · rintro ⟨i, hi⟩
      exact i.2 hi
  rw [hUeq]
  exact MeasurableSet.biUnion hTc fun i _ => measurableSet_ball_coordSigma _ _

/-- **(b)** On `ℓ²`, the coordinate (subspace product Borel) σ-algebra equals the Hilbert Borel
σ-algebra. -/
theorem coordSigma_eq_borel : coordSigma = borel Ell2 := by
  refine le_antisymm coordSigma_le_borel ?_
  refine MeasurableSpace.generateFrom_le fun U hU => ?_
  exact measurableSet_isOpen_coordSigma hU

/-- Restated with the `Ell2` measurable-space instance: the Borel sets of `ℓ²` are exactly the
preimages of product-measurable sets under the inclusion. -/
theorem measurableSet_ell2_iff {s : Set Ell2} :
    MeasurableSet s ↔ ∃ t : Set (ℕ → ℂ), MeasurableSet t ∧ (fun x : Ell2 => (x : ℕ → ℂ)) ⁻¹' t = s := by
  change MeasurableSet[borel Ell2] s ↔ _
  rw [← coordSigma_eq_borel]
  exact MeasurableSpace.measurableSet_comap

/-- The inclusion `ℓ² → ℂ^ℕ` is a measurable embedding (Borel on `ℓ²`, product on `ℂ^ℕ`): it is
injective, measurable, and maps Borel sets to product-measurable sets. -/
theorem measurableEmbedding_coe_ell2 :
    MeasurableEmbedding (fun x : Ell2 => (x : ℕ → ℂ)) where
  injective := fun x y h => lp.ext h
  measurable := measurable_coe_ell2
  measurableSet_image' := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := measurableSet_ell2_iff.1 hs
    rw [Set.image_preimage_eq_inter_range, range_coe_ell2]
    exact ht.inter measurableSet_sqSummable

end LLFPQ2013

end LiebLiniger.FixedPeriod.Quantum
