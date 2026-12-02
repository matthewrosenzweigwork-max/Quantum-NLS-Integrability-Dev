import LiebLiniger.FixedPeriod.Conditional.Nls004G12Tinv

/-!
G12 assembly: the actual NLS change of coordinates is an analytic homeomorphism
on every geometric E_s, with both differences analytic into E_(s-1).
All coefficients agree with the pinned actual maps; no weighted bounded-on-bounded
hypothesis or alternative map is introduced. Source route: W04, paper/v2.tex
1482–1498, transported by the G11 geometric orbit norm. Support only.
-/
set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional.Nls004
open NlsGge.Pilot NlsGge.Sobolev38 NlsGge.Birkhoff
open NlsGge.ThirdConsultation.PDE NlsGge.ThirdConsultation.Common
variable {lo up : ℝ}

private def geomGainIncl (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ) :
    GeomE b d (s - 1) →L[ℝ] GeomE b d s :=
  weightedRealComparisonContinuous (geomModeWeight b d (s - 1)) (geomModeWeight b d s)
    1 (by norm_num) (fun n => by
      rw [one_mul]
      apply mul_le_mul_of_nonneg_left _ (geomRate_pos b d n).le
      exact Real.rpow_le_rpow_of_exponent_le (japaneseBracket_one_le n) (by linarith))

private def geomTMap (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up) (s : ℝ)
    (x : GeomE b d s) : GeomE b d s := x + geomGainIncl b d s (geomK b hb d s x)

private def geomTinvMap (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up) (s : ℝ)
    (x : GeomE b d s) : GeomE b d s := x + geomGainIncl b d s (geomKinv b hb d s x)

private theorem geomTMap_coordinates (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up)
    (s : ℝ) (x : GeomE b d s) :
    geomCoordinates b d s (geomTMap b hb d s x) = actualBirkhoffInput38.T (geomCoordinates b d s x) := by
  funext n
  change geomCoordinates b d s x n + geomCoordinates b d (s - 1) (geomK b hb d s x) n = _
  rw [geomK_coordinates]
  simp only [Pi.sub_apply]
  ring

private theorem geomTinvMap_coordinates (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up)
    (s : ℝ) (x : GeomE b d s) :
    geomCoordinates b d s (geomTinvMap b hb d s x) = actualBirkhoffInput38.Tinv (geomCoordinates b d s x) := by
  funext n
  change geomCoordinates b d s x n + geomCoordinates b d (s - 1) (geomKinv b hb d s x) n = _
  rw [geomKinv_coordinates]
  simp only [Pi.sub_apply]
  ring

private theorem analytic_geomTMap (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up) (s : ℝ) :
    AnalyticOnNhd ℝ (geomTMap b hb d s) Set.univ :=
  analyticOnNhd_id.add (((geomGainIncl b d s).analyticOnNhd Set.univ).comp
    (analytic_geomK b hb d s) (fun _ _ => Set.mem_univ _))

private theorem analytic_geomTinvMap (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up) (s : ℝ) :
    AnalyticOnNhd ℝ (geomTinvMap b hb d s) Set.univ :=
  analyticOnNhd_id.add (((geomGainIncl b d s).analyticOnNhd Set.univ).comp
    (analytic_geomKinv b hb d s) (fun _ _ => Set.mem_univ _))

/-- The same actual NLS map and inverse, restricted to the geometric carrier. -/
def geomWeightedHomeo (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up) (s : ℝ) :
    GeomE b d s ≃ₜ GeomE b d s where
  toFun := geomTMap b hb d s
  invFun := geomTinvMap b hb d s
  left_inv := fun x => Subtype.ext (by
    change geomCoordinates b d s (geomTinvMap b hb d s (geomTMap b hb d s x)) = geomCoordinates b d s x
    rw [geomTinvMap_coordinates, geomTMap_coordinates]
    exact actualBirkhoffInput38.left_inv _ (geomCoordinates_mem_sobolev b hb d s 0 x))
  right_inv := fun x => Subtype.ext (by
    change geomCoordinates b d s (geomTMap b hb d s (geomTinvMap b hb d s x)) = geomCoordinates b d s x
    rw [geomTMap_coordinates, geomTinvMap_coordinates]
    exact actualBirkhoffInput38.right_inv _ (geomCoordinates_mem_sobolev b hb d s 0 x))
  continuous_toFun := (analytic_geomTMap b hb d s).continuous
  continuous_invFun := (analytic_geomTinvMap b hb d s).continuous

theorem geomWeightedHomeo_coordinates (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) (x : GeomE b d s) :
    geomCoordinates b d s (geomWeightedHomeo b hb d s x) =
      actualBirkhoffInput38.T (geomCoordinates b d s x) := geomTMap_coordinates b hb d s x

theorem geomWeightedHomeo_symm_coordinates (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) (x : GeomE b d s) :
    geomCoordinates b d s ((geomWeightedHomeo b hb d s).symm x) =
      actualBirkhoffInput38.Tinv (geomCoordinates b d s x) := geomTinvMap_coordinates b hb d s x

theorem analytic_geomWeightedHomeo (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) :
    AnalyticOnNhd ℝ (geomWeightedHomeo b hb d s) Set.univ := analytic_geomTMap b hb d s

theorem analytic_geomWeightedHomeo_symm (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) :
    AnalyticOnNhd ℝ (geomWeightedHomeo b hb d s).symm Set.univ := analytic_geomTinvMap b hb d s

theorem geomWeightedHomeo_left_inv (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) (x : GeomE b d s) :
    (geomWeightedHomeo b hb d s).symm (geomWeightedHomeo b hb d s x) = x :=
  (geomWeightedHomeo b hb d s).symm_apply_apply x

theorem geomWeightedHomeo_right_inv (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) (x : GeomE b d s) :
    geomWeightedHomeo b hb d s ((geomWeightedHomeo b hb d s).symm x) = x :=
  (geomWeightedHomeo b hb d s).apply_symm_apply x

/-- Literal Phi composed with the inverse minus-reflected Fourier transform. -/
theorem geomWeightedHomeo_actualPhi (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) (x : GeomE b d s) :
    geomCoordinates b d s (geomWeightedHomeo b hb d s x) =
      (actualPhi (physInv38 (geomCoordinates b d s x)
        (geomCoordinates_mem_sobolev b hb d s 0 x)) : ℤ → ℂ) := by
  rw [geomWeightedHomeo_coordinates]
  change actualT38 (geomCoordinates b d s x) = _
  rw [actualT38, dif_pos (geomCoordinates_mem_sobolev b hb d s 0 x)]

/-- Literal minus-reflected Fourier transform composed with the same Phi inverse. -/
theorem geomWeightedHomeo_symm_actualPhiInv (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) (x : GeomE b d s) :
    geomCoordinates b d s ((geomWeightedHomeo b hb d s).symm x) =
      fourierSeq38 (actualPhiInv (seqToLp38 (geomCoordinates b d s x)
        (geomCoordinates_mem_sobolev b hb d s 0 x))) := by
  rw [geomWeightedHomeo_symm_coordinates]
  exact actualTinv38_of_mem _ (geomCoordinates_mem_sobolev b hb d s 0 x)

/-- Both actual differences are analytic into E_(s-1), for every real s. -/
theorem geom_weighted_smoothing (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up) :
    ∀ s : ℝ, AnalyticOnNhd ℝ (geomK b hb d s) Set.univ ∧
      AnalyticOnNhd ℝ (geomKinv b hb d s) Set.univ :=
  fun s => ⟨analytic_geomK b hb d s, analytic_geomKinv b hb d s⟩

end LiebLiniger.FixedPeriod.Conditional.Nls004
