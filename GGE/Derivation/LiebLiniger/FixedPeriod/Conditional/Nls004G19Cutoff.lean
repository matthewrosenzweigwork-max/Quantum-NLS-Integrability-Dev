import LiebLiniger.FixedPeriod.Conditional.Nls004G16
import NlsGge.Birkhoff.F09Limit38f

/-!
G19 cutoff removal on the actual geometric physical carrier. Support only.
The scale b is positive; d is the bounded positive base sequence, and 1/2<s<3/4.
No bound on the geometric numerators and no convergence hypothesis is assumed.
The proof follows v2: N tends to infinity at fixed R, then R tends to infinity.
Reuse: owner NLS pin 5f82a1b1c9ff8f6569756bbc4e8d9dca0a573775,
F09Limit38b/d/e/f (no public redistribution license inferred); pinned Mathlib
Apache-2.0 d13f23b723b8a846827a245b89c10fc7d3f11612.
-/
set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional.Nls004
open NlsGge NlsGge.Pilot NlsGge.Birkhoff NlsGge.Weights NlsGge.Sobolev38
open NlsGge.ThirdConsultation.Common NlsGge.Ramer NlsGge.HierarchyRiccati.Core
open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction
variable {lo up : ℝ}
local instance (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ) :
    TopologicalSpace (PhysicalGeomE b d s) := physicalGeomTopology b d s
local instance (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ) :
    MeasurableSpace (PhysicalGeomE b d s) := borel _
local instance (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ) :
    BorelSpace (PhysicalGeomE b d s) := ⟨rfl⟩

/-- The finite section has exactly the original Fourier-plane H2 norm. -/
theorem geom_norm_iota_projection (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) (N : ℕ) (x : GeomE b d s) :
    ‖geomIota b hb d s 2 (geomProjection b d s N x)‖ =
      planeH2Norm38 N (planeOfSeq38 N (geomCoordinates b d s x)) := by
  have h := carrier_hasSum_norm_sq38 2 (geomIota b hb d s 2 (geomProjection b d s N x))
  simp only [geomIota_coordinates, geomProjection_apply] at h
  let f : ℤ → ℝ := fun n => sobolevModeWeight 2 n *
    ‖if n ∈ symmetricModes N then geomCoordinates b d s x n else 0‖ ^ 2
  have h2 : HasSum f (∑ n ∈ symmetricModes N, f n) :=
    hasSum_sum_of_ne_finset_zero (fun n hn => by simp [f, hn])
  have he : ‖geomIota b hb d s 2 (geomProjection b d s N x)‖ ^ 2 =
      planeH2NormSq38 N (planeOfSeq38 N (geomCoordinates b d s x)) := by
    rw [h.unique h2]
    unfold planeH2NormSq38
    rw [sum_plane_even_eq38 N (fun n => (1 + (n : ℝ) ^ 2) ^ 2)
      (fun n => by simp) (geomCoordinates b d s x)]
    exact Finset.sum_congr rfl fun n hn => by
      simp only [f, hn, ite_true]
      congr 1
      convert sobolevModeWeight_two38 n using 1
  unfold planeH2Norm38
  rw [← he, Real.sqrt_sq (norm_nonneg _)]

/-- G18 transferred through the exact finite marginal, with the same constants. -/
theorem geom_tail_on_E (b : ℝ) (hb : 0 < b) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧ ∀ (d : BoundedCoefficients lo up) (s : ℝ),
      1 / 2 < s → ∀ (N : ℕ) (R : ℝ), 0 ≤ R →
      Integrable (({x : GeomE b d s |
        R < ‖geomIota b hb d s 2 (geomProjection b d s N x)‖}).indicator
          (geomDensityOnE b d s N)) (gamma b d s) ∧
      (∫ x, ({y : GeomE b d s |
        R < ‖geomIota b hb d s 2 (geomProjection b d s N y)‖}).indicator
          (geomDensityOnE b d s N) x ∂gamma b d s) ≤ C * Real.exp (-η * R ^ 2) := by
  by_cases hd : Nonempty (BoundedCoefficients lo up)
  · obtain ⟨d0⟩ := hd
    obtain ⟨η, C, hη, hC, ht⟩ := geom_G18 b lo up hb d0.property.1 d0.property.2.1
    refine ⟨η, C, hη, hC, fun d s hs N R hR => ?_⟩
    have hm : Measurable (fun x : GeomE b d s =>
        planeOfSeq38 N (geomCoordinates b d s x)) :=
      (measurable_planeOfSeq38 N).comp (measurable_geomCoordinates b d s)
    have hmp : MeasurePreserving (fun x : GeomE b d s =>
        planeOfSeq38 N (geomCoordinates b d s x)) (gamma b d s) (gammaN b d N) :=
      ⟨hm, gamma_planeOfSeq b d s hs N⟩
    have hset : MeasurableSet {z : FourierPlane N | R < planeH2Norm38 N z} :=
      (isOpen_lt continuous_const
        (Real.continuous_sqrt.comp (continuous_planeH2NormSq38 N))).measurableSet
    have he : (fun z : FourierPlane N => geomFourierDensity b d.val N z *
        Set.indicator {w | R < planeH2Norm38 N w} (fun _ => (1 : ℝ)) z) =
        Set.indicator {w | R < planeH2Norm38 N w} (geomFourierDensity b d.val N) := by
      funext z
      by_cases hz : R < planeH2Norm38 N z <;> simp [Set.indicator, hz]
    obtain ⟨hi, hbound⟩ := (ht d N).2 R hR
    rw [he] at hi hbound
    have hfun : ({x : GeomE b d s |
        R < ‖geomIota b hb d s 2 (geomProjection b d s N x)‖}).indicator
          (geomDensityOnE b d s N) =
        (fun x => ({z : FourierPlane N | R < planeH2Norm38 N z}.indicator
          (geomFourierDensity b d.val N)) (planeOfSeq38 N (geomCoordinates b d s x))) := by
      funext x
      simp only [geom_norm_iota_projection, geomDensityOnE, Set.indicator_apply,
        Set.mem_ofPred_eq]
    rw [hfun]
    refine ⟨(hmp.integrable_comp hi.aestronglyMeasurable).mpr hi, ?_⟩
    have hg : AEStronglyMeasurable
        ({z : FourierPlane N | R < planeH2Norm38 N z}.indicator (geomFourierDensity b d.val N))
        ((gamma b d s).map (fun x => planeOfSeq38 N (geomCoordinates b d s x))) := by
      rw [gamma_planeOfSeq b d s hs N]
      exact hi.aestronglyMeasurable
    have hmap := integral_map hm.aemeasurable hg
    rw [gamma_planeOfSeq b d s hs N] at hmap
    exact hmap.symm.trans_le hbound
  · exact ⟨1, 1, one_pos, one_pos, fun d => (hd ⟨d⟩).elim⟩

/-- Every unlocalized bounded continuous numerator is integrable. -/
theorem integrable_geom_unlocalized (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) (hs : 1 / 2 < s)
    (F : PhysicalGeomE b d s →ᵇ ℝ) (N : ℕ) :
    Integrable (fun x => F (geomPhysicalLift b hb d s (geomProjection b d s N x)) *
      geomDensityOnE b d s N x) (gamma b d s) := by
  exact Integrable.bdd_mul (c := ‖F‖) (geomDensityOnE_integral b hb d s hs N).1
    (F.continuous.comp ((continuous_geomPhysicalLift b hb d s).comp
      (geomProjection b d s N).continuous)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => F.norm_coe_le_norm _)

/-- Removing a cutoff costs at most the test norm times the unnormalized H2 tail. -/
theorem geom_unloc_sub_loc (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up)
    (s : ℝ) (hs : 1 / 2 < s) (chi : ℝ → ℝ) (hchi : CutoffProfile38 chi)
    (R : ℝ) (hR : 0 < R) (F : PhysicalGeomE b d s →ᵇ ℝ) (N : ℕ) :
    |(∫ x, F (geomPhysicalLift b hb d s (geomProjection b d s N x)) *
        geomDensityOnE b d s N x ∂gamma b d s) -
      ∫ x, F (geomPhysicalLift b hb d s (geomProjection b d s N x)) *
        geomChiR b hb d s chi R (geomPhysicalLift b hb d s (geomProjection b d s N x)) *
        geomDensityOnE b d s N x ∂gamma b d s| ≤
      ‖F‖ * ∫ x, ({y : GeomE b d s |
        R < ‖geomIota b hb d s 2 (geomProjection b d s N y)‖}).indicator
          (geomDensityOnE b d s N) x ∂gamma b d s := by
  let A := {y : GeomE b d s | R < ‖geomIota b hb d s 2 (geomProjection b d s N y)‖}
  have hA : MeasurableSet A :=
    (isOpen_lt continuous_const
      ((continuous_geomIota b hb d s 2).comp (geomProjection b d s N).continuous).norm).measurableSet
  have hI1 := integrable_geom_unlocalized b hb d s hs F N
  have hI2 := integrable_geomLocalized b hb d s hs chi hchi R hR F N
  have hIt := ((geomDensityOnE_integral b hb d s hs N).1.indicator hA).const_mul ‖F‖
  rw [← integral_sub hI1 hI2, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun x => abs_nonneg _) hIt
    (Filter.Eventually.of_forall fun x => ?_))
  let u := geomPhysicalLift b hb d s (geomProjection b d s N x)
  have hf0 : 0 ≤ geomDensityOnE b d s N x := (Real.exp_pos _).le
  have hc := geomChiR_mem_Icc b hb d s chi hchi R hR u
  have hF : |F u| ≤ ‖F‖ := by simpa only [Real.norm_eq_abs] using F.norm_coe_le_norm u
  have he : F u * geomDensityOnE b d s N x -
      F u * geomChiR b hb d s chi R u * geomDensityOnE b d s N x =
      F u * (1 - geomChiR b hb d s chi R u) * geomDensityOnE b d s N x := by ring
  change |F u * geomDensityOnE b d s N x -
      F u * geomChiR b hb d s chi R u * geomDensityOnE b d s N x| ≤
      ‖F‖ * A.indicator (geomDensityOnE b d s N) x
  rw [he]
  by_cases hx : x ∈ A
  · rw [Set.indicator_of_mem hx, abs_mul, abs_mul, abs_of_nonneg hf0,
      abs_of_nonneg (sub_nonneg.mpr hc.2)]
    have h1 : 1 - geomChiR b hb d s chi R u ≤ 1 := by linarith only [hc.1]
    calc |F u| * (1 - geomChiR b hb d s chi R u) * geomDensityOnE b d s N x
        ≤ ‖F‖ * 1 * geomDensityOnE b d s N x :=
          mul_le_mul_of_nonneg_right (mul_le_mul hF h1 (sub_nonneg.mpr hc.2)
            (norm_nonneg F)) hf0
      _ = _ := by rw [mul_one]
  · have hu : ‖geomIota b hb d s 2 (physicalGeomToE b d s u)‖ ≤ R := by
      rw [physicalGeomToE_geomPhysicalLift]
      exact not_lt.mp hx
    rw [geomChiR_eq_one b hb d s chi hchi R hR u hu, Set.indicator_of_notMem hx]
    simp only [sub_self, mul_zero, zero_mul, abs_zero, le_refl]

/-- Bounded convergence for the candidate law as the radius tends to infinity. -/
theorem geom_candidate_cutoff_limit (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up)
    (s : ℝ) (hs' : s < 3 / 4) (chi : ℝ → ℝ) (hchi : CutoffProfile38 chi)
    (F : PhysicalGeomE b d s →ᵇ ℝ) :
    Tendsto (fun R : ℝ => ∫ u, F u * geomChiR b hb d s chi R u
      ∂geomCandidateLaw b hb d s) atTop (𝓝 (∫ u, F u ∂geomCandidateLaw b hb d s)) := by
  have := geomCandidateLaw_probability b hb d s hs'
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => ‖F‖)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact (F.continuous.mul (continuous_geomChiR b hb d s chi hchi R hR)).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact Filter.Eventually.of_forall fun u => by
      rw [norm_mul, Real.norm_eq_abs (geomChiR b hb d s chi R u)]
      exact (mul_le_mul (F.norm_coe_le_norm u)
        (abs_geomChiR_le_one b hb d s chi hchi R hR u)
        (abs_nonneg _) (norm_nonneg F)).trans_eq (mul_one _)
  · exact integrable_const _
  · exact Filter.Eventually.of_forall fun u => by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop
        (‖geomIota b hb d s 2 (physicalGeomToE b d s u)‖),
        eventually_gt_atTop (0 : ℝ)] with R hR hR0
      rw [geomChiR_eq_one b hb d s chi hchi R hR0 u hR, mul_one]

/-- Unlocalized unnormalized convergence, obtained by the two successive limits. -/
theorem geom_unnormalized_test_limit (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up)
    (s : ℝ) (hs : 1 / 2 < s) (hs' : s < 3 / 4) (F : PhysicalGeomE b d s →ᵇ ℝ) :
    Tendsto (fun N : ℕ => ∫ x, F (geomPhysicalLift b hb d s (geomProjection b d s N x)) *
      geomDensityOnE b d s N x ∂gamma b d s) atTop
      (𝓝 (geomCandidateZ b hb d s * ∫ u, F u ∂geomCandidateLaw b hb d s)) := by
  obtain ⟨chi, hchi⟩ := exists_cutoffProfile38
  obtain ⟨η, C, hη, hC, ht⟩ := geom_tail_on_E (lo := lo) (up := up) b hb
  refine double_limit38 _ (fun R N => ∫ x,
    F (geomPhysicalLift b hb d s (geomProjection b d s N x)) *
      geomChiR b hb d s chi R (geomPhysicalLift b hb d s (geomProjection b d s N x)) *
      geomDensityOnE b d s N x ∂gamma b d s)
    (fun R => geomCandidateZ b hb d s * ∫ u, F u * geomChiR b hb d s chi R u
      ∂geomCandidateLaw b hb d s)
    (fun R => ‖F‖ * (C * Real.exp (-η * R ^ 2))) _ ?_ ?_ ?_ ?_
  · intro R hR
    exact geom_G16 b hb d s hs hs' chi hchi R hR F
  · intro R hR N
    exact (geom_unloc_sub_loc b hb d s hs chi hchi R hR F N).trans
      (mul_le_mul_of_nonneg_left (ht d s hs N R hR.le).2 (norm_nonneg F))
  · have h1 : Tendsto (fun R : ℝ => η * R ^ 2) atTop atTop :=
      Tendsto.const_mul_atTop hη (tendsto_pow_atTop two_ne_zero)
    have h2 := Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
    simpa only [Function.comp_apply, neg_mul, mul_zero] using (h2.const_mul C).const_mul ‖F‖
  · exact (geom_candidate_cutoff_limit b hb d s hs' chi hchi F).const_mul _

/-- Positive normalizer, original relative-partition convergence and every-N lower bound. -/
theorem geom_G19_normalizers (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up)
    (s : ℝ) (hs : 1 / 2 < s) (hs' : s < 3 / 4) :
    0 < geomCandidateZ b hb d s ∧
    Tendsto (relativeZ b d.val) atTop (𝓝 (geomCandidateZ b hb d s)) ∧
    ∃ zmin : ℝ, 0 < zmin ∧ ∀ N : ℕ, zmin ≤ relativeZ b d.val N := by
  have hZ := geomCandidateZ_pos b hb d s hs'
  have := geomCandidateLaw_probability b hb d s hs'
  have ht := geom_unnormalized_test_limit b hb d s hs hs'
    (1 : PhysicalGeomE b d s →ᵇ ℝ)
  simp only [BoundedContinuousFunction.coe_one, Pi.one_apply, one_mul, integral_const, probReal_univ,
    smul_eq_mul, mul_one] at ht
  have hlim : Tendsto (relativeZ b d.val) atTop (𝓝 (geomCandidateZ b hb d s)) :=
    ht.congr (fun N => (geomDensityOnE_integral b hb d s hs N).2)
  refine ⟨hZ, hlim, exists_pos_lower_of_tendsto38 _ _ hZ (fun N => ?_) hlim⟩
  exact div_pos (rawZ_pos lo up b hb d.property.1 d.property.2.1 d N)
    (freeZ_pos b lo up d.property.1 d.property.2.1 d N)
end LiebLiniger.FixedPeriod.Conditional.Nls004
