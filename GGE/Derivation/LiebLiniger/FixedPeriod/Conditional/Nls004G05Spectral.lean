import LiebLiniger.FixedPeriod.Conditional.Nls004G05Majorant
import LiebLiniger.FixedPeriod.Conditional.Nls004G01
import NlsGge.Hierarchy.FullEnergySpectralIdentification38

/-!
# NLS-004 G05 P3: spectral form of the geometric energy (SUPPORT-ONLY, author Nls004G05Impl)

`E_V(z) = (2/π) ∫ V(2t) v(t) dt` on the finite plane, where `V b d r = weight d (b * r)` and
`v = actualGapHeightE02_38 (planeL2 N z)`. This is the bounded-class twin
`fullEnergy38_eq_spectral` with `V_hasSum_geometric` (Nls004G01) in place of
`weightTerm_summable`. No hypothesis is added; `N = 0` is covered.
-/

set_option autoImplicit false
noncomputable section

namespace LiebLiniger.FixedPeriod.Conditional.Nls004

open NlsGge NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.HierarchyRiccati.Core MeasureTheory

/-- Integrability and the spectral formula for the geometric energy on the finite plane. -/
theorem geomEnergy_eq_spectral (lo up b : ℝ) (hb : 0 < b) (hlo : 0 < lo) (hlu : lo ≤ up)
    (d : BoundedCoefficients lo up) (N : ℕ) (z : FourierPlane N) :
    Integrable (fun t : ℝ => V b d.val (2 * t) * actualGapHeightE02_38 (planeL2 N z) t) ∧
    geomEnergy b d.val N z = (2 / Real.pi) * ∫ t : ℝ, V b d.val (2 * t) *
      actualGapHeightE02_38 (planeL2 N z) t := by
  set F : ℕ → ℝ → ℝ := fun j t =>
    alpha b d.val j * ((2 * t) ^ (2 * j) * actualGapHeightE02_38 (planeL2 N z) t) with hF
  have hint : ∀ j, Integrable (F j) := fun j => (plane_trace38 N z j).1.const_mul _
  have h0 : ∀ j t, 0 ≤ F j t := fun j t =>
    mul_nonneg (alpha_nonneg lo up b hb hlo hlu d j) (plane_integrand_nonneg38 N z j t)
  have hIj : ∀ j, ∫ t, F j t = (Real.pi / 2) *
      (alpha b d.val j * localCharge38 (planeReal N z) j) := by
    intro j
    simp only [hF]
    rw [integral_const_mul, (plane_trace38 N z j).2]
    field_simp
  have hI : Summable fun j => ∫ t, F j t := by
    simp_rw [hIj]; exact (geomEnergy_summable lo up b hb hlo hlu d N z).mul_left _
  have hpt : ∀ t, HasSum (fun j => F j t)
      (V b d.val (2 * t) * actualGapHeightE02_38 (planeL2 N z) t) := by
    intro t
    have := (V_hasSum_geometric lo up b hlo hlu d (2 * t)).mul_right
      (actualGapHeightE02_38 (planeL2 N z) t)
    have hfun : (fun j => F j t) = fun j => alpha b d.val j * (2 * t) ^ (2 * j) *
        actualGapHeightE02_38 (planeL2 N z) t := by
      funext j; simp only [hF]; ring
    rw [hfun]
    exact this
  have hsum : ∀ t, Summable fun j => F j t := fun t => (hpt t).summable
  have hint' : Integrable (fun t => ∑' j, F j t) := integrable_tsum_nonneg38 hint h0 hsum hI
  have heq : (fun t => ∑' j, F j t) = fun t => V b d.val (2 * t) *
      actualGapHeightE02_38 (planeL2 N z) t := funext fun t => (hpt t).tsum_eq
  rw [heq] at hint'
  refine ⟨hint', ?_⟩
  have hn : ∀ j, ∫ t, ‖F j t‖ = ∫ t, F j t := fun j => by
    congr 1; funext t; exact Real.norm_of_nonneg (h0 j t)
  have hnS : Summable fun i => ∫ a, ‖F i a‖ := by
    rw [show (fun i => ∫ a, ‖F i a‖) = fun i => ∫ t, F i t from funext hn]; exact hI
  have hs := hasSum_integral_of_summable_integral_norm hint hnS
  rw [heq] at hs
  simp_rw [hIj] at hs
  have h2 : geomEnergy b d.val N z = ∑' j, alpha b d.val j *
      localCharge38 (planeReal N z) j := rfl
  have h3 := (hs.mul_left (2 / Real.pi))
  have hz : ∀ j, 2 / Real.pi * (Real.pi / 2 * (alpha b d.val j *
      localCharge38 (planeReal N z) j)) =
      alpha b d.val j * localCharge38 (planeReal N z) j := fun j => by
    field_simp
  simp_rw [hz] at h3
  rw [h2, h3.tsum_eq]

end LiebLiniger.FixedPeriod.Conditional.Nls004

end
