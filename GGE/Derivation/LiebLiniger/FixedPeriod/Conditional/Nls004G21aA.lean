import LiebLiniger.FixedPeriod.Conditional.Nls004G04b
import LiebLiniger.FixedPeriod.Conditional.Nls004G04c
import LiebLiniger.FixedPeriod.Conditional.Nls004G12
import NlsGge.Ramer.General.RamerSetting
import NlsGge.Ramer.General.HypothesisBridgeG

/-!
NLS-004 G21a(A), support only. The generic core is `RamerSetting.ramer_general`:
positive rates and summable trace/rate define its setting; its remaining inputs
are a homeomorphism and C2 forward/inverse differences into H. This file constructs
those inputs for the actual geometric map. No bound on `geom b d` is used.
The auxiliary range `s ≤ 1` contains the packet range `1/2 < s < 3/4`.
The CM norm retains its factor 2. Local closed divergence is supplied by the core,
not replaced by an infinite pointwise trace.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace LiebLiniger.FixedPeriod.Conditional.Nls004
open NlsGge.Pilot NlsGge.Ramer.General
variable {lo up : ℝ}

/-- The coordinate inclusion from the gain-one space to the literal CM space. -/
def geomGainToCM (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ) (hs1 : s ≤ 1) :
    GeomE b d (s - 1) →L[ℝ] GeomCM b d :=
  weightedRealComparisonContinuous (geomModeWeight b d (s - 1)) (geomCMWeight b d)
    2 (by norm_num) (fun n => by
      have hp : 1 ≤ jn n ^ (-2 * (s - 1)) :=
        Real.one_le_rpow (by
          unfold jn
          exact Real.one_le_sqrt.2 (by nlinarith [sq_nonneg (n : ℝ)])) (by linarith)
      unfold geomCMWeight geomModeWeight
      nlinarith [geomRate_pos b d n])

/-- The same forward difference, now with CM codomain. -/
def geomKCM (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up) (s : ℝ)
    (hs1 : s ≤ 1) : GeomE b d s → GeomCM b d :=
  fun x => geomGainToCM b d s hs1 (geomK b hb d s x)

/-- The same inverse difference, now with CM codomain. -/
def geomKinvCM (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up) (s : ℝ)
    (hs1 : s ≤ 1) : GeomE b d s → GeomCM b d :=
  fun x => geomGainToCM b d s hs1 (geomKinv b hb d s x)

/-- All analytic and same-map hypotheses on the original geometric carrier. -/
theorem geomCM_analytic_and_inverse (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) (hs : (1 : ℝ) / 2 < s) (hs1 : s ≤ 1) :
    AnalyticOnNhd ℝ (geomKCM b hb d s hs1) Set.univ ∧
    AnalyticOnNhd ℝ (geomKinvCM b hb d s hs1) Set.univ ∧
    (∀ x, geomWeightedHomeo b hb d s x =
      x + geomCMToGeomE b d s hs (geomKCM b hb d s hs1 x)) ∧
    (∀ x, (geomWeightedHomeo b hb d s).symm x =
      x + geomCMToGeomE b d s hs (geomKinvCM b hb d s hs1 x)) := by
  refine ⟨((geomGainToCM b d s hs1).analyticOnNhd _).comp
    (analytic_geomK b hb d s) (fun _ _ => Set.mem_univ _),
    ((geomGainToCM b d s hs1).analyticOnNhd _).comp
    (analytic_geomKinv b hb d s) (fun _ _ => Set.mem_univ _), ?_, ?_⟩
  · intro x
    apply Subtype.ext
    change geomCoordinates b d s (geomWeightedHomeo b hb d s x) = _
    rw [geomWeightedHomeo_coordinates]
    funext n
    change _ = geomCoordinates b d s x n + geomCoordinates b d (s - 1) (geomK b hb d s x) n
    rw [geomK_coordinates]
    simp only [Pi.sub_apply]
    ring
  · intro x
    apply Subtype.ext
    change geomCoordinates b d s ((geomWeightedHomeo b hb d s).symm x) = _
    rw [geomWeightedHomeo_symm_coordinates]
    funext n
    change _ = geomCoordinates b d s x n + geomCoordinates b d (s - 1) (geomKinv b hb d s x) n
    rw [geomKinv_coordinates]
    simp only [Pi.sub_apply]
    ring

private theorem geomRamer_summable (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ)
    (hs : (1 : ℝ) / 2 < s) :
    Summable (fun n => geomModeWeight b d s n / rate b d.val n) := by
  simp only [geomModeWeight_div_rate]
  exact NlsGge.Measure.summable_japaneseBracket_sobolev_decay s hs

/-- The coefficient-free Ramer setting for the literal geometric rates. -/
def geomRamerSetting (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ)
    (hs : (1 : ℝ) / 2 < s) : RamerSetting :=
  RamerSetting.ofWeights (rate b d.val) (geomModeWeight b d s)
    (geomRate_pos b d) (geomModeWeight_pos b d s) (geomRamer_summable b d s hs)

/-- Coordinate-preserving isometry into the generic core's carrier. -/
def geomRamerEquiv (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ)
    (hs : (1 : ℝ) / 2 < s) : GeomE b d s ≃ₗᵢ[ℝ] (geomRamerSetting b d s hs).E :=
  RamerSetting.ofWeightsEquiv (rate b d.val) (geomModeWeight b d s)
    (geomRate_pos b d) (geomRamer_summable b d s hs)

/-- Exact coordinate identity; no rescaling of the Gaussian variables. -/
theorem geomRamerEquiv_coord (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ)
    (hs : (1 : ℝ) / 2 < s) (x : GeomE b d s) (n : ℤ) :
    (geomRamerSetting b d s hs).coord n (geomRamerEquiv b d s hs x) =
      geomCoordinates b d s x n :=
  RamerSetting.coord_ofWeightsEquiv _ _ _ _ x n

/-- Same actual homeomorphism transported to the generic carrier. -/
def geomRamerHomeo (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up) (s : ℝ)
    (hs : (1 : ℝ) / 2 < s) :
    (geomRamerSetting b d s hs).E ≃ₜ (geomRamerSetting b d s hs).E :=
  (geomRamerEquiv b d s hs).toHomeomorph.symm.trans
    ((geomWeightedHomeo b hb d s).trans (geomRamerEquiv b d s hs).toHomeomorph)

/-- CM forward field on the generic carrier. -/
def geomRamerK (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up) (s : ℝ)
    (hs : (1 : ℝ) / 2 < s) (hs1 : s ≤ 1) :
    (geomRamerSetting b d s hs).E → (geomRamerSetting b d s hs).H :=
  fun y => geomKCM b hb d s hs1 ((geomRamerEquiv b d s hs).symm y)

/-- CM inverse field on the generic carrier. -/
def geomRamerKinv (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up) (s : ℝ)
    (hs : (1 : ℝ) / 2 < s) (hs1 : s ≤ 1) :
    (geomRamerSetting b d s hs).E → (geomRamerSetting b d s hs).H :=
  fun y => geomKinvCM b hb d s hs1 ((geomRamerEquiv b d s hs).symm y)

/-- Complete input list of `ramer_general_analytic`, discharged for the geometric map. -/
theorem geomRamer_core_hypotheses (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) (hs : (1 : ℝ) / 2 < s) (hs1 : s ≤ 1) :
    let S := geomRamerSetting b d s hs
    let T := geomRamerHomeo b hb d s hs
    let K := geomRamerK b hb d s hs hs1
    let K' := geomRamerKinv b hb d s hs hs1
    (∀ x, T x = x + S.incl (K x)) ∧
    (∀ x, T.symm x = x + S.incl (K' x)) ∧
    AnalyticOnNhd ℝ K Set.univ ∧ AnalyticOnNhd ℝ K' Set.univ := by
  dsimp only
  obtain ⟨hK, hKi, hT, hTi⟩ := geomCM_analytic_and_inverse b hb d s hs hs1
  have hi (h : GeomCM b d) :
      geomRamerEquiv b d s hs (geomCMToGeomE b d s hs h) =
        (geomRamerSetting b d s hs).incl h := by
    apply (geomRamerSetting b d s hs).E_ext
    intro n
    rw [geomRamerEquiv_coord]
    exact ((geomRamerSetting b d s hs).coord_incl h n).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    change geomRamerEquiv b d s hs
      (geomWeightedHomeo b hb d s ((geomRamerEquiv b d s hs).symm x)) = _
    rw [hT, map_add, LinearIsometryEquiv.apply_symm_apply, hi]
    rfl
  · intro x
    change geomRamerEquiv b d s hs
      ((geomWeightedHomeo b hb d s).symm ((geomRamerEquiv b d s hs).symm x)) = _
    rw [hTi, map_add, LinearIsometryEquiv.apply_symm_apply, hi]
    rfl
  · exact hK.comp ((geomRamerEquiv b d s hs).symm.toContinuousLinearEquiv.analyticOnNhd _)
      (fun _ _ => Set.mem_univ _)
  · exact hKi.comp ((geomRamerEquiv b d s hs).symm.toContinuousLinearEquiv.analyticOnNhd _)
      (fun _ _ => Set.mem_univ _)

/-- CM directional derivative, Hilbert--Schmidt continuity, and the actual inverse
of identity plus that derivative, for every Hilbert basis of the concrete CM space. -/
theorem geomRamer_derivative_hypotheses (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) (hs : (1 : ℝ) / 2 < s) (hs1 : s ≤ 1)
    {ι : Type*} (basis : HilbertBasis ι ℝ (geomRamerSetting b d s hs).H) :
    let S := geomRamerSetting b d s hs
    let T := geomRamerHomeo b hb d s hs
    let K := geomRamerK b hb d s hs hs1
    let K' := geomRamerKinv b hb d s hs hs1
    Continuous K ∧
    (∀ x, HasFDerivAt (fun h => K (x + S.incl h)) ((fderiv ℝ K x).comp S.incl) 0) ∧
    (∀ x, Summable (fun n => ‖fderiv ℝ K x (S.incl (basis n))‖ ^ 2)) ∧
    (∀ x y, Summable (fun n =>
      ‖fderiv ℝ K y (S.incl (basis n)) - fderiv ℝ K x (S.incl (basis n))‖ ^ 2)) ∧
    (∀ x, Tendsto (fun y => ∑' n,
      ‖fderiv ℝ K y (S.incl (basis n)) - fderiv ℝ K x (S.incl (basis n))‖ ^ 2)
      (𝓝 x) (𝓝 0)) ∧
    (∀ x, ∃ L : S.H ≃L[ℝ] S.H,
      (∀ h, L h = h + fderiv ℝ K x (S.incl h)) ∧
      (∀ h, L.symm h = h + fderiv ℝ K' (T x) (S.incl h))) := by
  obtain ⟨hT, hTi, hK, hKi⟩ := geomRamer_core_hypotheses b hb d s hs hs1
  exact (geomRamerSetting b d s hs).actual_ramer_hypotheses_of_v2 basis
    (geomRamerHomeo b hb d s hs) (geomRamerK b hb d s hs hs1)
    (geomRamerKinv b hb d s hs hs1) hT hTi hK.contDiff hKi.contDiff

end LiebLiniger.FixedPeriod.Conditional.Nls004
