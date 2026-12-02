import LiebLiniger.FixedPeriod.Conditional.Nls004G21aA
import LiebLiniger.FixedPeriod.Conditional.Nls004G13a
import NlsGge.Birkhoff.W07Probability38c
import NlsGge.Birkhoff.W08Compact38b

/-! NLS-004 G21a determinant support. Same-map finite-head conjugacy and
coefficient-free determinant limit. Independent review required. -/
set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional.Nls004
open NlsGge.Pilot NlsGge.Sobolev38 NlsGge.Birkhoff NlsGge.Ramer
open NlsGge.ThirdConsultation.PDE MeasureTheory Filter
open scoped Topology
variable {lo up : ℝ}

/-- Coordinate identification with the actual Sobolev finite head. The auxiliary
bounded-weight head is used only as a finite-dimensional coordinate carrier. -/
def geomRamerHeadEquiv (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ)
    (hs : (1 : ℝ) / 2 < s) (N : ℕ) :
    (geomRamerSetting b d s hs).head N ≃L[ℝ] (cp38 N).V :=
  (((geomRamerSetting b d s hs).headCoord N).trans
    ((actualCMHeadCoord d N).symm.trans (headEquiv d s N))).toContinuousLinearEquiv

theorem geomRamerHeadEquiv_coord (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ)
    (hs : (1 : ℝ) / 2 < s) (N : ℕ)
    (v : (geomRamerSetting b d s hs).head N) (n : ℤ) :
    carrierCoe38 ((0 : ℕ) : ℝ) ((geomRamerHeadEquiv b d s hs N v : (cp38 N).V) : H0_38) n =
      (geomRamerSetting b d s hs).hcoord v n := by
  let S := geomRamerSetting b d s hs
  change carrierCoe38 ((0 : ℕ) : ℝ) ((headEquiv d s N
    ((actualCMHeadCoord d N).symm (S.headCoord N v)) : (cp38 N).V) : H0_38) n = _
  rw [headEquiv_coord]
  by_cases hn : n ∈ symmetricModes N
  · rw [symmetricModes_eq_image] at hn
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hn
    exact congrFun ((actualCMHeadCoord d N).apply_symm_apply (S.headCoord N v)) i
  · rw [((actualCMHeadCoord d N).symm (S.headCoord N v)).2 n hn, v.2 n hn]

/-- The finite maps themselves are conjugate, with the SAME actual Birkhoff map. -/
theorem geomRamer_head_conjugacy (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) (hs : (1 : ℝ) / 2 < s) (hs1 : s ≤ 1)
    (N : ℕ) (v : (geomRamerSetting b d s hs).head N) :
    geomRamerHeadEquiv b d s hs N
      (v + (geomRamerSetting b d s hs).truncField (geomRamerK b hb d s hs hs1) N v) =
    actualBirkhoffInput38.TN N (geomRamerHeadEquiv b d s hs N v) := by
  let S := geomRamerSetting b d s hs
  let e := geomRamerEquiv b d s hs
  let K := geomRamerK b hb d s hs hs1
  let w := e.symm (S.headToE N v)
  have hw : geomCoordinates b d s w = S.hcoord (v : S.H) := by
    funext n
    rw [← geomRamerEquiv_coord b d s hs w n]
    change S.coord n (e (e.symm (S.headToE N v))) = _
    rw [LinearIsometryEquiv.apply_symm_apply, S.headToE_coord]
  have hK (n : ℤ) : S.hcoord (K (S.headToE N v)) n =
      actualBirkhoffInput38.T (S.hcoord (v : S.H)) n - S.hcoord (v : S.H) n := by
    have h := congrFun (geomK_coordinates b hb d s w) n
    rw [hw] at h
    exact h
  apply Subtype.ext
  apply carrierExt38
  funext n
  rw [geomRamerHeadEquiv_coord, actualBirkhoffInput38.TN_coe, carrierCoe38_projC38]
  have hcoords : carrierCoe38 ((0 : ℕ) : ℝ)
      ((geomRamerHeadEquiv b d s hs N v : (cp38 N).V) : H0_38) = S.hcoord v :=
    funext (geomRamerHeadEquiv_coord b d s hs N v)
  change S.hcoord ((v : S.H) + ((S.cmTrunc N (K (S.headToE N v)) : S.head N) : S.H)) n =
    if n ∈ symmetricModes N then actualBirkhoffInput38.T
      (carrierCoe38 ((0 : ℕ) : ℝ) ((geomRamerHeadEquiv b d s hs N v : (cp38 N).V) : H0_38)) n else 0
  rw [S.hcoord_add, S.hcoord_cmTrunc, hK, hcoords]
  by_cases hn : n ∈ symmetricModes N
  · simp only [hn, ↓reduceIte]; ring
  · simp only [hn, ↓reduceIte, add_zero]
    exact v.2 n hn

/-- Real derivative conjugacy between the generic CM head and the actual
Sobolev finite-section derivative. -/
theorem geomRamer_derivative_conjugacy (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) (hs : (1 : ℝ) / 2 < s) (hs1 : s ≤ 1)
    (N : ℕ) (v : (geomRamerSetting b d s hs).head N) :
    let S := geomRamerSetting b d s hs
    let K := geomRamerK b hb d s hs hs1
    let e : S.head N ≃L[ℝ] (cp38 N).V :=
      ((S.headCoord N).trans
        ((actualCMHeadCoord d N).symm.trans (headEquiv d s N))).toContinuousLinearEquiv
    fderiv ℝ (fun w : S.head N => w + S.truncField K N w) v =
      e.symm.toContinuousLinearMap.comp
        ((actualBirkhoffInput38.DTN N (e v)).comp e.toContinuousLinearMap) := by
  let S := geomRamerSetting b d s hs
  let K := geomRamerK b hb d s hs hs1
  let e := geomRamerHeadEquiv b d s hs N
  change fderiv ℝ (fun w : S.head N => w + S.truncField K N w) v =
    e.symm.toContinuousLinearMap.comp
      ((actualBirkhoffInput38.DTN N (e v)).comp e.toContinuousLinearMap)
  have hf : (fun w : S.head N => w + S.truncField K N w) =
      fun w => e.symm (actualBirkhoffInput38.TN N (e w)) := by
    funext w
    apply e.injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact geomRamer_head_conjugacy b hb d s hs hs1 N w
  rw [hf]
  exact (e.symm.hasFDerivAt.comp v
    ((actualBirkhoffInput38.hasFDerivAt_TN N (e v)).comp v e.hasFDerivAt)).fderiv

/-- The ordinary real determinant is exactly the coefficient-free `detLN`. -/
theorem geomRamer_det_eq_detLN (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) (hs : (1 : ℝ) / 2 < s) (hs1 : s ≤ 1)
    (N : ℕ) (x : GeomE b d s) :
    let S := geomRamerSetting b d s hs
    let K := geomRamerK b hb d s hs hs1
    (fderiv ℝ (fun v : S.head N => v + S.truncField K N v)
      (S.headPt N (geomCoordinates b d s x))).det =
      actualBirkhoffInput38.detLN (geomIota b hb d s ((1 : ℕ) : ℝ) x) N := by
  dsimp only
  let S := geomRamerSetting b d s hs
  let e := geomRamerHeadEquiv b d s hs N
  let v := S.headPt N (geomCoordinates b d s x)
  let y1 := geomIota b hb d s ((1 : ℕ) : ℝ) x
  let x1 := projC38 ((1 : ℕ) : ℝ) N y1
  have hx1 : projC38 ((1 : ℕ) : ℝ) N x1 = x1 := projC38_idem _ N y1
  have hp : ((e v : (cp38 N).V) : H0_38) = i10_38 x1 := by
    apply carrierExt38
    funext n
    rw [geomRamerHeadEquiv_coord, carrierCoe38_i10, carrierCoe38_projC38,
      S.hcoord_headPt, geomIota_coordinates]
  have h1 := actualBirkhoffInput38.detTN_eq_detLN N x1 hx1 (e v) hp
  have h2 : actualBirkhoffInput38.detLN x1 N = actualBirkhoffInput38.detLN y1 N := by
    have hbase : baseN38 x1 N = baseN38 y1 N := by
      unfold baseN38
      rw [hx1]
    have hL : actualBirkhoffInput38.LxN x1 N = actualBirkhoffInput38.LxN y1 N := by
      unfold BirkhoffInput38.LxN
      rw [hbase]
    simp only [BirkhoffInput38.detLN, BirkhoffInput38.LNmap, hL]
  rw [geomRamer_derivative_conjugacy]
  have hdet := LinearMap.det_conj
    (actualBirkhoffInput38.DTN N (e v)).toLinearMap e.symm.toLinearEquiv
  change LinearMap.det (e.symm.toLinearEquiv.toLinearMap ∘ₗ
    (actualBirkhoffInput38.DTN N (e v)).toLinearMap ∘ₗ e.toLinearEquiv.toLinearMap) = _
  calc
    _ = LinearMap.det (actualBirkhoffInput38.DTN N (e v)).toLinearMap := by
      simpa only [ContinuousLinearEquiv.toLinearEquiv_symm, LinearEquiv.symm_symm] using hdet
    _ = actualBirkhoffInput38.detLN y1 N :=
      (show _ = actualBirkhoffInput38.detTN N (e v) by
        rw [BirkhoffInput38.detTN, actualBirkhoffInput38.fderiv_TN]).trans (h1.trans h2)

/-- The same generic-head determinant tends to one in absolute value. -/
theorem geomRamer_det_tendsto (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) (hs : (1 : ℝ) / 2 < s) (hs1 : s ≤ 1)
    (x : GeomE b d s) :
    let S := geomRamerSetting b d s hs
    let K := geomRamerK b hb d s hs hs1
    Tendsto (fun N : ℕ =>
      |(fderiv ℝ (fun v : S.head N => v + S.truncField K N v)
        (S.headPt N (geomCoordinates b d s x))).det|) atTop (𝓝 1) := by
  have h := actualBirkhoffInput38.tendsto_sq_detLN actualOneSmoothingInput38
    (geomIota b hb d s ((1 : ℕ) : ℝ) x)
  have h2 := (Real.continuous_sqrt.tendsto 1).comp h
  rw [Real.sqrt_one] at h2
  refine h2.congr (fun N => ?_)
  rw [Function.comp_apply, geomRamer_det_eq_detLN]
  exact Real.sqrt_sq (abs_nonneg _)

end LiebLiniger.FixedPeriod.Conditional.Nls004
