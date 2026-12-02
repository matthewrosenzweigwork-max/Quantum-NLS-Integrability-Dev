import LiebLiniger.FixedPeriod.Conditional.Nls004G13a

/-! G13 P2: same-map finite-gap convexity and the finite-energy identity.
The energy is the full nonnegative charge series; conversion to a real is
performed only under a proved finiteness condition. Support only.
-/
set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional.Nls004
open NlsGge NlsGge.Pilot NlsGge.Sobolev38 NlsGge.Birkhoff NlsGge.Weights
open NlsGge.SpectralFoundations NlsGge.ThirdConsultation.PDE NlsGge.ThirdConsultation.Common
open MeasureTheory Filter Topology
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open LiebLiniger.FixedPeriod.Conditional.F0007Chain
open scoped ENNReal
variable {lo up : ℝ}
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- The original full charge series on the actual physical field. -/
def geomEnergyENN (b : ℝ) (c : ℕ → ℝ) (u : PhysicalL2) : ℝ≥0∞ :=
  ∑' j : ℕ, ENNReal.ofReal (alpha b c j) * QENN 1 j ((physicalHaarL2Equiv 1).symm u)

theorem geomGapDifference_eq_remainderSummand (b : ℝ) (d : BoundedCoefficients lo up)
    (u : PhysicalL2) (n : ℤ) :
    geomGapDifference b d.val u n = remainderSummand38 (geom b d.val) u n := by
  have hW : Continuous (weight (geom b d.val)) := by
    rw [geomWeight_eq_V]; exact geomV_continuous b d
  rw [remainderSummand38_eq_gapRemainderTerm _ hW, geomGapDifference_eq]
  simp only [geomWeight_eq_V]

theorem geomRemainder_eq_remainder (b : ℝ) (d : BoundedCoefficients lo up) (u : PhysicalL2) :
    geomRemainder b d.val u = remainder38 (geom b d.val) u :=
  tsum_congr (geomGapDifference_eq_remainderSummand b d u)

/-- The source convex spectral inequality for the same full geometric symbol. -/
theorem geomRemainder_finiteGap_nonneg (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up)
    (u : PhysicalL2) (hu : SobolevSquareSummable 1 (physicalFourier u))
    (hfin : {n : ℤ | actualGapLowerAllE02_38 u n < actualGapUpperAllE02_38 u n}.Finite) :
    0 ≤ geomRemainder b d.val u := by
  have hW : Continuous (weight (geom b d.val)) := by
    rw [geomWeight_eq_V]; exact geomV_continuous b d
  have hC2 : ContDiff ℝ 2 (weight (geom b d.val)) := by
    simp only [geomWeight_eq_V]
    exact (weight_contDiff38 d.property.1 (fun j => (d.property.2.2 j).1)
      (fun j => (d.property.2.2 j).2)).comp (contDiff_const.mul contDiff_id)
  have hconv : ConvexOn ℝ Set.univ (weight (geom b d.val)) := by
    simpa only [geomWeight_eq_V] using V_convexOn lo up b d.property.1 d.property.2.1 d hb
  obtain ⟨_, hsumA, hle⟩ := actualConvexMoment_E02_38 u hu hfin _ hC2 hconv
  have hG0 : ∀ n ∉ hfin.toFinset, gapIntegral38 (geom b d.val) u n = 0 := by
    intro n hn
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_lt] at hn
    have he := le_antisymm (actualGapLower_le_upper38' u n) hn
    simp only [gapIntegral38, he, intervalIntegral.integral_same, mul_zero]
  have hGs : Summable (fun n : ℤ => gapIntegral38 (geom b d.val) u n) :=
    summable_of_ne_finset_zero hG0
  rw [geomRemainder_eq_remainder]
  unfold remainder38 remainderSummand38 NlsGge.Measure.fullWeightRate
  rw [hGs.tsum_sub hsumA, tsum_eq_sum hG0, sum_gapIntegral_eq_energy38 _ hW u hfin]
  exact sub_nonneg.mpr hle

/-- Same-map finite-gap approximation in geometric Fourier coordinates. -/
def geomFiniteGapApprox (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up)
    (s : ℝ) (x : GeomE b d s) (N : ℕ) : GeomE b d s :=
  (geomWeightedHomeo b hb d s).symm (geomProjection b d s N (geomWeightedHomeo b hb d s x))

theorem geomFiniteGapApprox_tendsto (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up)
    (s : ℝ) (x : GeomE b d s) :
    Tendsto (geomFiniteGapApprox b hb d s x) atTop (𝓝 x) := by
  have h := ((geomWeightedHomeo b hb d s).symm.continuous.tendsto (geomWeightedHomeo b hb d s x)).comp
    (geomProjection_tendsto b d s (geomWeightedHomeo b hb d s x))
  rw [Homeomorph.symm_apply_apply] at h
  exact h.congr (fun N => rfl)

theorem geomFiniteGapApprox_same_inverse (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up)
    (s : ℝ) (x : GeomE b d s) (N : ℕ) :
    geomPhys b hb d s (geomFiniteGapApprox b hb d s x N) =
      actualBirkhoffInput38.cleanΦinv
        (projFin38 (symmetricModes N) (geomCoordinates b d s (geomWeightedHomeo b hb d s x))) := by
  apply fourierSeq38_injective
  rw [geomPhys_fourier, geomFiniteGapApprox, geomWeightedHomeo_symm_coordinates,
    actualBirkhoffInput38.fourierSeq38_cleanΦinv _ (finiteSupport_mem_seqSobolev38 0 _
      (finite_support_projFin38 _ _))]
  congr 1
  funext n
  exact geomProjection_apply b d s N _ n

/-- Nonnegativity is obtained by finite-gap convexity and the P1 continuity. -/
theorem geomRemainder_nonneg (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up)
    (s : ℝ) (hs : s < 3 / 4) (x : GeomE b d s) :
    0 ≤ geomRemainder b d.val (geomPhys b hb d s x) := by
  have hlim := ((continuous_geomRemainder_geomPhys b hb d s hs).tendsto x).comp
    (geomFiniteGapApprox_tendsto b hb d s x)
  apply ge_of_tendsto' hlim
  intro N
  change 0 ≤ geomRemainder b d.val (geomPhys b hb d s (geomFiniteGapApprox b hb d s x N))
  rw [geomFiniteGapApprox_same_inverse]
  obtain ⟨hS, hfin, _⟩ := actualBirkhoffInput38.finiteGap_structure38 (symmetricModes N)
    (geomCoordinates b d s (geomWeightedHomeo b hb d s x))
  exact geomRemainder_finiteGap_nonneg b hb d _ hS hfin

theorem geomSpectralEnergy_eq_tsum (b : ℝ) (d : BoundedCoefficients lo up) (u : PhysicalL2) :
    spectralEnergyW38 (geom b d.val) u = ∑' n : ℤ, ENNReal.ofReal (gapIntegral38 (geom b d.val) u n) := by
  have hW : Continuous (weight (geom b d.val)) := by
    rw [geomWeight_eq_V]; exact geomV_continuous b d
  have hv : Continuous (actualGapHeightE02_38 u) := continuous_actualGapHeightE02_38 u
  set f : ℝ → ℝ := fun l => weight (geom b d.val) (2 * l) * actualGapHeightE02_38 u l with hf
  have hfc : Continuous f := (hW.comp (continuous_const.mul continuous_id)).mul hv
  have hf0 : ∀ l, 0 ≤ f l := fun l =>
    mul_nonneg (show 0 < weight (geom b d.val) (2 * l) by
      rw [geomWeight_eq_V]; exact V_pos lo up b d.property.1 d.property.2.1 d _).le (actualGapHeightE02_38_nonneg u l)
  set G : ℤ → Set ℝ := fun n => Set.Ioo (actualGapLowerAllE02_38 u n)
    (actualGapUpperAllE02_38 u n) with hG
  have hlev : ∀ n : ℤ, ∀ x ∈ Set.Icc (actualGapLowerAllE02_38 u n) (actualGapUpperAllE02_38 u n),
      actualQuasimomentumRealPartE02_38 u x = (n : ℝ) * Real.pi := by
    intro n x hx
    have := (actualGapLevelSet_eq_Icc_E02_38 u n).2
    rw [← this] at hx
    exact hx
  have hdisj : Pairwise (Function.onFun Disjoint G) := by
    intro n m hnm
    refine Set.disjoint_left.2 (fun l hn hm => hnm ?_)
    have h1 := hlev n l ⟨hn.1.le, hn.2.le⟩
    have h2 := hlev m l ⟨hm.1.le, hm.2.le⟩
    have : (n : ℝ) = m := mul_right_cancel₀ Real.pi_ne_zero (h1.symm.trans h2)
    exact_mod_cast this
  have hsupp : (fun l => ENNReal.ofReal (f l)).support ⊆ ⋃ n, G n := by
    intro l hl
    have hne : f l ≠ 0 := by
      intro h0; apply hl; simp [h0]
    have hv0 : actualGapHeightE02_38 u l ≠ 0 := fun h0 => hne (by simp [hf, h0])
    obtain ⟨n, hn⟩ := actualGapHeight_mem_gap_of_ne_zero_E02_38 u l hv0
    exact Set.mem_iUnion.2 ⟨n, hn⟩
  have h1 : ∫⁻ l, ENNReal.ofReal (f l) = ∑' n, ∫⁻ l in G n, ENNReal.ofReal (f l) := by
    rw [← setLIntegral_eq_of_support_subset hsupp,
      lintegral_iUnion (fun n => measurableSet_Ioo) hdisj]
  have h2 : ∀ n, ENNReal.ofReal (2 / Real.pi) * ∫⁻ l in G n, ENNReal.ofReal (f l) =
      ENNReal.ofReal (gapIntegral38 (geom b d.val) u n) := by
    intro n
    have hab := actualGapLower_le_upper38' u n
    have hint : Integrable f (volume.restrict (G n)) :=
      (hfc.continuousOn.integrableOn_Icc (a := actualGapLowerAllE02_38 u n)
        (b := actualGapUpperAllE02_38 u n)).mono_set Set.Ioo_subset_Icc_self
    have h3 : ∫⁻ l in G n, ENNReal.ofReal (f l) = ENNReal.ofReal (∫ l in G n, f l) :=
      (ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hf0)).symm
    have h4 : ∫ l in G n, f l = ∫ l in (actualGapLowerAllE02_38 u n)..(actualGapUpperAllE02_38 u n),
        f l := by
      rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
    rw [h3, h4, ← ENNReal.ofReal_mul (by positivity)]
    rfl
  unfold spectralEnergyW38
  show ENNReal.ofReal (2 / Real.pi) * ∫⁻ l, ENNReal.ofReal (f l) = _
  rw [h1, ← ENNReal.tsum_mul_left]
  exact tsum_congr h2


/-- Tonelli identifies the full charge series with the actual spectral energy.
This equality is in ENNReal and requires no finite-energy assumption. -/
theorem geomEnergyENN_eq_spectral (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up)
    (u : PhysicalL2) : geomEnergyENN b d.val u = spectralEnergyW38 (geom b d.val) u := by
  let f : ℕ → ℝ → ℝ := fun j t =>
    (alpha b d.val j * (2 * t) ^ (2 * j)) * ((2 / Real.pi) * actualGapHeightE02_38 u t)
  have ha (j : ℕ) : 0 ≤ alpha b d.val j := by
    exact div_nonneg (mul_nonneg (d.property.1.le.trans (d.property.2.2 j).1)
      (pow_nonneg hb.le _)) (pow_nonneg (Nat.cast_nonneg _) _)
  have hf (j : ℕ) (t : ℝ) : 0 ≤ f j t :=
    mul_nonneg (mul_nonneg (ha j) (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _))
      (mul_nonneg (by positivity) (actualGapHeightE02_38_nonneg u t))
  have hq (j : ℕ) : QENN 1 j ((physicalHaarL2Equiv 1).symm u) =
      ∫⁻ t : ℝ, ENNReal.ofReal ((2 / Real.pi) * ((2 * t) ^ (2 * j) * actualGapHeightE02_38 u t)) := by
    simp only [QENN, rescaledPeriodHeight_eq_unit, G25_periodRescaled_one,
      one_mul, mul_one, div_one]
    exact congrArg (fun v : PhysicalL2 => ∫⁻ t : ℝ,
      ENNReal.ofReal ((2 / Real.pi) * ((2 * t) ^ (2 * j) * actualGapHeightE02_38 v t)))
      ((physicalHaarL2Equiv 1).apply_symm_apply u)
  have hterm (j : ℕ) : ENNReal.ofReal (alpha b d.val j) *
      QENN 1 j ((physicalHaarL2Equiv 1).symm u) = ∫⁻ t : ℝ, ENNReal.ofReal (f j t) := by
    rw [hq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro t
    rw [← ENNReal.ofReal_mul (ha j)]
    congr 1
    dsimp only [f]
    ring
  have hmeas (j : ℕ) : AEMeasurable (fun t : ℝ => ENNReal.ofReal (f j t)) volume := by
    have hv := (continuous_actualGapHeightE02_38 u).measurable
    apply Measurable.aemeasurable
    dsimp only [f]
    fun_prop
  have hsum (t : ℝ) : HasSum (fun j => f j t)
      (V b d.val (2 * t) * ((2 / Real.pi) * actualGapHeightE02_38 u t)) :=
    (V_hasSum_geometric lo up b d.property.1 d.property.2.1 d (2 * t)).mul_right _
  rw [geomEnergyENN, tsum_congr hterm, ← lintegral_tsum hmeas,
    spectralEnergyW38, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro t
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => hf j t) (hsum t).summable,
    (hsum t).tsum_eq, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 / Real.pi),
    geomWeight_eq_V]
  congr 1
  ring

/-- Finite energy first gives summability; only then is the real identity used. -/
theorem geomEnergy_identity (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up)
    (s : ℝ) (hs : s < 3 / 4) (x : GeomE b d s)
    (hfin : geomEnergyENN b d.val (geomPhys b hb d s x) ≠ ⊤) :
    Summable (fun n : ℤ => rate b d.val n * ‖actualPhi (geomPhys b hb d s x) n‖ ^ 2) ∧
      (geomEnergyENN b d.val (geomPhys b hb d s x)).toReal =
        (∑' n : ℤ, rate b d.val n * ‖actualPhi (geomPhys b hb d s x) n‖ ^ 2) +
          geomRemainder b d.val (geomPhys b hb d s x) := by
  let u := geomPhys b hb d s x
  have hr := (geomGapDifference_summable b hb d s hs.le x).of_abs
  have hI (n : ℤ) : actualGapActionAllE02_38 u n = ‖actualPhi u n‖ ^ 2 := by
    have h := actualT38_action u n
    rw [actualT38_fourierSeq38] at h
    exact h.symm
  let g : ℤ → ℝ := fun n => gapIntegral38 (geom b d.val) u n
  let A : ℤ → ℝ := fun n => rate b d.val n * ‖actualPhi u n‖ ^ 2
  have hgA (n : ℤ) : g n = A n + geomGapDifference b d.val u n := by
    rw [geomGapDifference_eq_remainderSummand]
    change gapIntegral38 (geom b d.val) u n =
      rate b d.val n * ‖actualPhi u n‖ ^ 2 +
        (gapIntegral38 (geom b d.val) u n - NlsGge.Measure.fullWeightRate (geom b d.val) n *
          actualGapActionAllE02_38 u n)
    have hrate : NlsGge.Measure.fullWeightRate (geom b d.val) n = rate b d.val n :=
      weight_geom_eq_dilated b d.val _
    rw [hrate, hI]
    ring
  have hg0 (n : ℤ) : 0 ≤ g n := by
    apply mul_nonneg (by positivity : (0 : ℝ) ≤ 2 / Real.pi)
    apply intervalIntegral.integral_nonneg (actualGapLower_le_upper38' u n)
    intro t ht
    exact mul_nonneg (by rw [geomWeight_eq_V]; exact (V_pos lo up b d.property.1 d.property.2.1 d _).le)
      (actualGapHeightE02_38_nonneg u t)
  have hE : geomEnergyENN b d.val u = ∑' n, ENNReal.ofReal (g n) :=
    (geomEnergyENN_eq_spectral b hb d u).trans (geomSpectralEnergy_eq_tsum b d u)
  have hgs : Summable g := by
    have hh : (∑' n, ENNReal.ofReal (g n)) ≠ ⊤ := by rw [← hE]; exact hfin
    exact (ENNReal.summable_toReal hh).congr (fun n => ENNReal.toReal_ofReal (hg0 n))
  have hAs : Summable A := (hgs.sub hr).congr (fun n => by rw [hgA]; ring)
  refine ⟨hAs, ?_⟩
  rw [hE, ← ENNReal.ofReal_tsum_of_nonneg hg0 hgs,
    ENNReal.toReal_ofReal (tsum_nonneg hg0)]
  change (∑' n, g n) = (∑' n, A n) + ∑' n, geomGapDifference b d.val u n
  rw [← hAs.tsum_add hr]
  exact tsum_congr hgA

/-- All frozen G13 conclusions, on the actual physical image carrier. -/
theorem G13 (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up)
    (s : ℝ) (hs0 : 1 / 2 < s) (hs : s < 3 / 4) :
    (∀ u : PhysicalGeomE b d s,
      Summable (fun n : ℤ => |geomGapDifference b d.val u.val n|) ∧ 0 ≤ geomRemainder b d.val u.val) ∧
    @Continuous (PhysicalGeomE b d s) ℝ (physicalGeomTopology b d s) _
      (fun u => geomRemainder b d.val u.val) ∧
    (∀ u : PhysicalGeomE b d s, geomEnergyENN b d.val u.val ≠ ⊤ →
      Summable (fun n : ℤ => rate b d.val n * ‖actualPhi u.val n‖ ^ 2) ∧
      (geomEnergyENN b d.val u.val).toReal =
        (∑' n : ℤ, rate b d.val n * ‖actualPhi u.val n‖ ^ 2) + geomRemainder b d.val u.val) := by
  refine ⟨fun u => ⟨(G13_P1 b hb d s hs0 hs).1 u, ?_⟩, (G13_P1 b hb d s hs0 hs).2, ?_⟩
  · have h := geomRemainder_nonneg b hb d s hs (physicalGeomToE b d s u)
    rwa [geomPhys_physicalGeomToE] at h
  · intro u hfin
    have hf : geomEnergyENN b d.val (geomPhys b hb d s (physicalGeomToE b d s u)) ≠ ⊤ := by
      rwa [geomPhys_physicalGeomToE]
    have h := geomEnergy_identity b hb d s hs (physicalGeomToE b d s u) hf
    simpa only [geomPhys_physicalGeomToE] using h

/-- The actual reflected actions satisfy G23's literal admissibility condition. -/
theorem geomActions_admissible (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up)
    (s : ℝ) (hs : s ≤ 3 / 4) (x : GeomE b d s) :
    Admissible b d.val (fun m : ℤ => ‖actualPhi (geomPhys b hb d s x) (-m)‖ ^ 2) := by
  let z := geomWeightedHomeo b hb d s x
  have ht : Summable (fun n : ℤ => rate b d.val n * ‖geomCoordinates b d s z n‖ ^ 2 *
      jn n ^ (-(3 / 2 : ℝ))) := by
    apply (geomE_hasSum b d s z).summable.of_nonneg_of_le
      (fun n => mul_nonneg (mul_nonneg (geomRate_pos b d n).le (sq_nonneg _))
        (Real.rpow_nonneg (japaneseBracket_pos n).le _))
    intro n
    have hp : jn n ^ (-(3 / 2 : ℝ)) ≤ jn n ^ (-2 * s) :=
      Real.rpow_le_rpow_of_exponent_le (japaneseBracket_one_le n) (by linarith)
    calc rate b d.val n * ‖geomCoordinates b d s z n‖ ^ 2 * jn n ^ (-(3 / 2 : ℝ))
        ≤ rate b d.val n * ‖geomCoordinates b d s z n‖ ^ 2 * jn n ^ (-2 * s) :=
          mul_le_mul_of_nonneg_left hp (mul_nonneg (geomRate_pos b d n).le (sq_nonneg _))
      _ = geomModeWeight b d s n * ‖geomCoordinates b d s z n‖ ^ 2 := by
        dsimp only [geomModeWeight]; ring
  have ht' := ht.comp_injective (Equiv.neg ℤ).injective
  have hr (n : ℤ) : rate b d.val (-n) = rate b d.val n := by
    simp only [rate, V, Int.cast_neg, mul_neg, weight_even]
  have hj (n : ℤ) : jn (-n) = jn n := by simp only [jn, Int.cast_neg, neg_sq]
  refine ⟨fun m => sq_nonneg _, ?_⟩
  simpa only [Function.comp_def, Equiv.neg_apply, hr, hj, z,
    geomWeightedHomeo_actualPhi, geomPhys] using ht'

/-- The literal G23 remainder agrees with the physical sum, on every physical E_s field. -/
theorem geomRemainder_eq_Rcl (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up)
    (s : ℝ) (hs : s < 3 / 4) (x : GeomE b d s) :
    geomRemainder b d.val (geomPhys b hb d s x) =
      Rcl b d.val (fun m : ℤ => ‖actualPhi (geomPhys b hb d s x) (-m)‖ ^ 2) := by
  let u := geomPhys b hb d s x
  have hrec : inverseActionAngle (NlsTwo.reflectedActionAngles (actualPhi u)) = u := by
    have h := NlsTwo.inverseReflectedPolar_actionAngles (actualPhi u)
    change inverseActionAngle (NlsTwo.reflectedActionAngles (actualPhi u)) = _ at h
    rw [NlsUnit.unit_inverse_on_L2] at h
    exact h.trans (NlsGge.GKDefinitionDesign.G6013.2.2.2.2.1 u)
  have hsum := ((G23_iii b hb d).2 _ (geomActions_admissible b hb d s hs.le x)).2 (fun m =>
    Circle.exp (Complex.arg (actualPhi u (-m))))
  have hsum' := hsum.tsum_eq
  change (∑' m : ℤ, reflectedGapDifference (V b d.val)
    (inverseActionAngle (NlsTwo.reflectedActionAngles (actualPhi u))) m) = _ at hsum'
  rw [hrec] at hsum'
  exact (Equiv.tsum_eq (Equiv.neg ℤ) (fun m => reflectedGapDifference (V b d.val) u m)).trans hsum'

end LiebLiniger.FixedPeriod.Conditional.Nls004
