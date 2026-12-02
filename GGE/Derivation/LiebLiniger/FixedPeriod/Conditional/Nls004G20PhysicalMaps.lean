import LiebLiniger.FixedPeriod.Conditional.Nls004G20Laws

/-! G20 A: genuine L² synthesis and measure pushforward binding. Support only. -/
set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional.Nls004
open NlsGge.Pilot MeasureTheory LiebLiniger.FixedPeriod.Quantum AddCircle
variable {lo up : ℝ}
local instance g20PhysicalMapsUnitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance g20PhysicalMapsTopology (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ) :
    TopologicalSpace (PhysicalGeomE b d s) := physicalGeomTopology b d s
local instance g20PhysicalMapsMeasurableSpace (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ) :
    MeasurableSpace (PhysicalGeomE b d s) := borel _
local instance g20PhysicalMapsBorelSpace (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ) :
    BorelSpace (PhysicalGeomE b d s) := ⟨rfl⟩
local instance g20PhysicalMapsHrMeasurableSpace (r : ℝ) : MeasurableSpace (PhysicalHr 1 r) := borel _
local instance g20PhysicalMapsHrBorelSpace (r : ℝ) : BorelSpace (PhysicalHr 1 r) := ⟨rfl⟩

/-- The frozen synthesis is continuous: the physical multiplier is at least one. -/
theorem continuous_physicalHrSynthesis_one (r : ℝ) (hr : 0 ≤ r) :
    Continuous (physicalHrSynthesis 1 r hr) := by
  have hbound (x : PhysicalHr 1 r) (n : ℤ) :
      ‖(x : ℤ → ℂ) n‖ ≤
        ‖weightedCoordinates (physicalHrWeight 1 r) (x : ℤ → ℂ) n‖ := by
    change ‖(x : ℤ → ℂ) n‖ ≤
      ‖(Real.sqrt (physicalHrWeight 1 r n) : ℂ) * (x : ℤ → ℂ) n‖
    rw [physicalHrWeight, Real.sqrt_sq (sobolevWeight_pos 1 r n).le,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sobolevWeight_pos 1 r n)]
    have hw : 1 ≤ LLFPQ3009SobolevWeight 1 r n :=
      Real.one_le_rpow (le_add_of_nonneg_right (sq_nonneg _))
        (div_nonneg hr (by norm_num))
    exact le_mul_of_one_le_left (norm_nonneg _) hw
  have hmem (x : PhysicalHr 1 r) : Memℓp (fun n => (x : ℤ → ℂ) n) 2 :=
    (show WeightedHilbert (physicalHrWeight 1 r) from x).property.mono' (hbound x)
  let f : PhysicalHr 1 r →ₗ[ℝ] lp (fun _ : ℤ => ℂ) 2 :=
    { toFun := fun x => ⟨fun n => (x : ℤ → ℂ) n, hmem x⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf (x : PhysicalHr 1 r) : ‖f x‖ ≤ 1 * ‖x‖ := by
    rw [one_mul]
    change ‖f x‖ ≤ ‖weightedLinearMap (physicalHrWeight 1 r) x‖
    exact lp.norm_mono (by norm_num) (hbound x)
  let fc : PhysicalHr 1 r →L[ℝ] lp (fun _ : ℤ => ℂ) 2 := f.mkContinuous 1 hf
  have hc : Continuous (fun x => (physicalHaarL2Equiv 1).symm
      ((fourierBasis (T := (1 : ℝ))).repr.symm (fc x))) :=
    (physicalHaarL2Equiv 1).symm.continuous.comp
      ((fourierBasis (T := (1 : ℝ))).repr.symm.continuous.comp fc.continuous)
  exact hc

private theorem continuous_cast_lp {A : Type*} [MeasurableSpace A]
    {μ ν : Measure A} (h : μ = ν) : Continuous (fun u : Lp ℂ 2 μ => (h ▸ u : Lp ℂ 2 ν)) := by
  subst ν
  exact continuous_id

/-- The actual NLS physical synthesis includes the explicit period-one measure cast. -/
theorem continuous_geomHrPhysicalSynthesis (r : ℝ) (hr : 0 ≤ r) :
    Continuous (geomHrPhysicalSynthesis r hr) :=
  (continuous_cast_lp periodOne_volume_eq_haar).comp (continuous_physicalHrSynthesis_one r hr)

/-- The physical inclusion is continuous for G13's transported topology. -/
theorem continuous_physicalGeom_val (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) :
    Continuous (fun u : PhysicalGeomE b d s => u.val) := by
  have h := (continuous_geomHrPhysicalSynthesis 0 le_rfl).comp
    (continuous_embedEToHr b hb d s 0)
  simpa only [Function.comp_def, physicalHrSynthesis_embedEToHr] using h

/-- The lifted finite Sobolev laws give exactly the original physical plane laws. -/
theorem geomFourierLawHr_map_L2 (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) (hs : 1 / 2 < s)
    (r : ℝ) (hr : 0 ≤ r) (N : ℕ) :
    ((geomFourierLawPhysical b hb d s hs N).map (embedEToHr b hb d s r)).map
      (geomHrPhysicalSynthesis r hr) = (nuN b d.val N).map (planeL2 N) := by
  rw [Measure.map_map (continuous_geomHrPhysicalSynthesis r hr).measurable
    (measurable_embedEToHr b hb d s r)]
  have heq : geomHrPhysicalSynthesis r hr ∘ embedEToHr b hb d s r =
      (fun u : PhysicalGeomE b d s => u.val) :=
    funext (physicalHrSynthesis_embedEToHr b hb d s r hr)
  rw [heq, geomFourierLawPhysical, Measure.map_map
    (continuous_physicalGeom_val b hb d s).measurable
    (continuous_geomFinitePhysicalLift b hb d s hs N).measurable]
  congr 1
  funext z
  exact geomFinitePhysicalLift_val b hb d s hs N z

/-- The candidate Sobolev law has the same candidate physical L² pushforward. -/
theorem geomCandidateLawHr_map_L2 (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s r : ℝ) (hr : 0 ≤ r) :
    ((geomCandidateLaw b hb d s).map (embedEToHr b hb d s r)).map
      (geomHrPhysicalSynthesis r hr) =
        (geomCandidateLaw b hb d s).map (fun u : PhysicalGeomE b d s => u.val) := by
  rw [Measure.map_map (continuous_geomHrPhysicalSynthesis r hr).measurable
    (measurable_embedEToHr b hb d s r)]
  congr 1
  exact funext (physicalHrSynthesis_embedEToHr b hb d s r hr)

end LiebLiniger.FixedPeriod.Conditional.Nls004
