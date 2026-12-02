import LiebLiniger.FixedPeriod.Conditional.Nls004G21aA
import LiebLiniger.FixedPeriod.Conditional.Nls004G13b
import LiebLiniger.FixedPeriod.Conditional.Nls004G05Spectral
import NlsGge.Birkhoff.W07Probability38
import NlsGge.Ramer.General.CylindricalDensityConvergenceG

 

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional.Nls004
open NlsGge.Pilot MeasureTheory Filter
open scoped Topology ENNReal
variable {lo up : ℝ}

open NlsGge NlsGge.Birkhoff NlsGge.Sobolev38 NlsGge.SpectralFoundations
open NlsGge.ThirdConsultation.PDE NlsGge.ThirdConsultation.Common

/-- The physical cutoff uses the literal minus-reflected Fourier-plane coordinates. -/
theorem geomPhys_projection_plane (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) (N : ℕ) (x : GeomE b d s) :
    geomPhys b hb d s (geomProjection b d s N x) =
      planeL2 N (fun i => -geomCoordinates b d s x (-modeIndex N i)) := by
  have hp : (fun i => -geomCoordinates b d s x (-modeIndex N i)) =
      planeOfSeq38 N (geomCoordinates b d s x) := by
    funext i
    simp only [planeOfSeq38, reflectPlane, modeIndex_reflect]
  rw [hp]
  apply fourierSeq38_injective
  funext n
  rw [geomPhys_fourier, fourierSeq38_planeOfSeq38]
  exact geomProjection_apply b d s N x n

/-- The extended full charge energy of a plane field is finite and is the
`ofReal` of its full real geometric energy. -/
theorem geomEnergyENN_plane (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (N : ℕ) (z : FourierPlane N) :
    geomEnergyENN b d.val (planeL2 N z) = ENNReal.ofReal (geomEnergy b d.val N z) := by
  rw [geomEnergyENN_eq_spectral b hb d]
  obtain ⟨hint, heq⟩ := geomEnergy_eq_spectral lo up b hb d.property.1 d.property.2.1 d N z
  unfold spectralEnergyW38
  simp only [geomWeight_eq_V]
  rw [heq, ENNReal.ofReal_mul (by positivity),
    ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun t =>
      mul_nonneg (V_pos lo up b d.property.1 d.property.2.1 d _).le
        (actualGapHeightE02_38_nonneg _ t))]

/-- Literal full-energy splitting in the generic geometric CM head. Finiteness
is established before applying the real energy identity. -/
theorem geomRamer_energy_decomposition (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) (hs : (1 : ℝ) / 2 < s)
    (hs1 : s ≤ 1) (hs' : s < 3 / 4) (N : ℕ) (x : GeomE b d s) :
    let S := geomRamerSetting b d s hs
    let v := S.headPt N (geomCoordinates b d s x)
    let y : S.H := geomKCM b hb d s hs1 (geomProjection b d s N x)
    geomEnergy b d.val N (fun i => -geomCoordinates b d s x (-modeIndex N i)) =
      ‖(v : S.H) + ((S.cmTrunc N y : S.head N) : S.H)‖ ^ 2 / 2 +
      ‖y - ((S.cmTrunc N y : S.head N) : S.H)‖ ^ 2 / 2 +
      geomRemainder b d.val (geomPhys b hb d s (geomProjection b d s N x)) := by
  let S := geomRamerSetting b d s hs
  let v := S.headPt N (geomCoordinates b d s x)
  let y : S.H := geomKCM b hb d s hs1 (geomProjection b d s N x)
  let u := geomPhys b hb d s (geomProjection b d s N x)
  have hE : geomEnergyENN b d.val u = ENNReal.ofReal
      (geomEnergy b d.val N (fun i => -geomCoordinates b d s x (-modeIndex N i))) := by
    rw [show u = _ from geomPhys_projection_plane b hb d s N x]
    exact geomEnergyENN_plane b hb d N _
  have hfin : geomEnergyENN b d.val u ≠ ⊤ := by
    rw [hE]; exact ENNReal.ofReal_ne_top
  obtain ⟨hsum, hid⟩ := geomEnergy_identity b hb d s hs' (geomProjection b d s N x) hfin
  change (geomEnergyENN b d.val u).toReal = _ at hid
  rw [hE, ENNReal.toReal_ofReal (geomEnergy_nonneg lo up b hb
    d.property.1 d.property.2.1 d N _)] at hid
  have hy (n : ℤ) : S.hcoord y n =
      actualBirkhoffInput38.T (geomCoordinates b d s (geomProjection b d s N x)) n -
        geomCoordinates b d s (geomProjection b d s N x) n := by
    exact congrFun (geomK_coordinates b hb d s (geomProjection b d s N x)) n
  have hc (n : ℤ) : S.hcoord ((v : S.H) + y) n = actualPhi u n := by
    rw [S.hcoord_add, S.hcoord_headPt, hy, geomProjection_apply]
    have hphi := congrFun (geomWeightedHomeo_actualPhi b hb d s
      (geomProjection b d s N x)) n
    rw [geomWeightedHomeo_coordinates] at hphi
    change actualBirkhoffInput38.T (geomCoordinates b d s (geomProjection b d s N x)) n =
      actualPhi u n at hphi
    rw [← hphi]
    ring
  have hn : ‖(v : S.H) + y‖ ^ 2 =
      2 * ∑' n : ℤ, rate b d.val n * ‖actualPhi u n‖ ^ 2 := by
    rw [S.hnorm_sq, ← tsum_mul_left]
    apply tsum_congr
    intro n
    rw [hc]
    change 2 * rate b d.val n * ‖actualPhi u n‖ ^ 2 = _
    ring
  have hp : ((S.cmTrunc N ((v : S.H) + y) : S.head N) : S.H) =
      (v : S.H) + ((S.cmTrunc N y : S.head N) : S.H) := by
    change S.headProj N ((v : S.H) + y) = (v : S.H) + S.headProj N y
    rw [map_add, S.headProj_eq_self_of_mem_head]
  have ht : (v : S.H) + y - ((v : S.H) + ((S.cmTrunc N y : S.head N) : S.H)) =
      y - ((S.cmTrunc N y : S.head N) : S.H) := by abel
  have hsplit := (S.head N).norm_sq_eq_add_norm_sq_starProjection ((v : S.H) + y)
  rw [(S.head N).starProjection_orthogonal_val, S.starProjection_head, hp, ht] at hsplit
  change geomEnergy b d.val N _ = _
  rw [hid]
  change (∑' n : ℤ, rate b d.val n * ‖actualPhi u n‖ ^ 2) + _ = _
  linarith

end LiebLiniger.FixedPeriod.Conditional.Nls004
