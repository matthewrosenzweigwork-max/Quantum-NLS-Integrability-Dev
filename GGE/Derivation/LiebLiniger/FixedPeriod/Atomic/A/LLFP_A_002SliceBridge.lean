import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_002Operator
import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_009WeakPartials

/-! LLFP-A-002, slice bridge.  For a continuous periodic two-particle function `u` the sector
coefficients `coef u (M-n,n)` are the `[0,L]` Fourier coefficients of the `x₁`-Fourier slice
`β_M(r) = ∫₀^L e^{-iK_M x} u(x, x+r) dx` on the chamber.  This justifies the reading of
`ChamberData.coeff` in the README (it is proved here for continuous `u`). -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory Set intervalIntegral AddCircle
open scoped InnerProductSpace ComplexConjugate Real

namespace LiebLiniger.FixedPeriod.A002
open LLFP.A009Reuse LiebLiniger.FixedPeriod.A009

variable (L : ℝ) [Fact (0 < L)]

/-- The `x₁`-Fourier slice of a continuous two-particle function on the chamber `r ∈ (0,L)`. -/
def sliceOf (u : C(AddCircle L × AddCircle L, ℂ)) (M : ℤ) (r : ℝ) : ℂ :=
  ∫ x in (0 : ℝ)..L, emode L (-M) x * u ((x : AddCircle L), (x : AddCircle L) + (r : AddCircle L))

theorem fourier_add_circle (m : ℤ) (a b : AddCircle L) :
    fourier m (a + b) = fourier m a * fourier m b := by
  simp only [fourier_apply, zsmul_add, toCircle_add, Circle.coe_mul]

theorem conj_test_pt (M n : ℤ) (x r : ℝ) :
    conj (physicalFourierTest L (M - n, n)
        ((x : AddCircle L), (x : AddCircle L) + (r : AddCircle L))) =
      (1 / (L : ℂ)) * (emode L (-M) x * emode L (-n) r) := by
  simp only [physicalFourierTest, ContinuousMap.smul_apply, smul_eq_mul, physicalProductCharacter,
    ContinuousMap.coe_mk, map_mul, fourier_add_circle]
  have hc : conj (1 / (L : ℂ)) = 1 / (L : ℂ) := by simp
  rw [hc, ← fourier_neg, ← fourier_neg, ← fourier_neg]
  rw [emode_eq_fourier rfl, emode_eq_fourier rfl]
  have : fourier (-(M - n)) (x : AddCircle L) * fourier (-n) (x : AddCircle L) =
      fourier (-M) (x : AddCircle L) := by
    rw [← fourier_add]; congr 1; ring
  rw [← this]; ring_nf

theorem coef_toLp_eq_sc_slice (u : C(AddCircle L × AddCircle L, ℂ)) (M n : ℤ) :
    coef L (ContinuousMap.toLp 2 (volume : Measure (AddCircle L × AddCircle L)) ℂ u) (M - n, n) =
      sc L (sliceOf L u M) n := by
  have hL : 0 < L := Fact.out
  set G : AddCircle L × AddCircle L → ℂ :=
    fun z => conj (physicalFourierTest L (M - n, n) z) * u z with hG
  have h1 : coef L (ContinuousMap.toLp 2 (volume : Measure (AddCircle L × AddCircle L)) ℂ u)
      (M - n, n) = ∫ z : AddCircle L × AddCircle L, G z ∂volume.prod volume := by
    unfold coef
    rw [physicalFourier_inner_eq_test]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2)
      (volume : Measure (AddCircle L × AddCircle L)) (𝕜 := ℂ) u] with z hz
    simp only [hG, hz]
  have hcont : Continuous G := by
    have h0 : Continuous (physicalFourierTest L (M - n, n)) :=
      ((1 / (L : ℂ)) • physicalProductCharacter L (M - n, n)).continuous
    simp only [hG]
    exact (Complex.continuous_conj.comp h0).mul u.continuous
  have hint : Integrable G (volume.prod volume) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [h1, integral_prod _ hint]
  have hin : ∀ x : AddCircle L, ∫ y : AddCircle L, G (x, y) = ∫ r : AddCircle L, G (x, x + r) :=
    fun x => (integral_add_left_eq_self (fun y => G (x, y)) x).symm
  simp_rw [hin]
  have hinner : ∀ x : ℝ, ∫ r : AddCircle L, G ((x : AddCircle L), (x : AddCircle L) + r) =
      ∫ r in (0 : ℝ)..L, G ((x : AddCircle L), (x : AddCircle L) + (r : AddCircle L)) := by
    intro x
    have := AddCircle.intervalIntegral_preimage L 0
      (fun r : AddCircle L => G ((x : AddCircle L), (x : AddCircle L) + r))
    rw [zero_add] at this
    exact this.symm
  have houter := AddCircle.intervalIntegral_preimage L 0
    (fun a : AddCircle L => ∫ r : AddCircle L, G (a, a + r))
  rw [zero_add] at houter
  rw [← houter]
  simp only [hinner]
  have hpt : ∀ x r : ℝ, G ((x : AddCircle L), (x : AddCircle L) + (r : AddCircle L)) =
      (1 / (L : ℂ)) * (emode L (-M) x * (emode L (-n) r *
        u ((x : AddCircle L), (x : AddCircle L) + (r : AddCircle L)))) := by
    intro x r
    simp only [hG]
    rw [conj_test_pt]; ring
  simp_rw [hpt]
  have hF : Continuous (fun q : ℝ × ℝ => emode L (-M) q.1 * (emode L (-n) q.2 *
      u ((q.1 : AddCircle L), (q.1 : AddCircle L) + (q.2 : AddCircle L)))) := by
    have hm1 := emode_continuous (L := L) (-M)
    have hm2 := emode_continuous (L := L) (-n)
    have hc1 : Continuous (fun q : ℝ × ℝ => (q.1 : AddCircle L)) :=
      (AddCircle.continuous_mk' L).comp continuous_fst
    have hc2 : Continuous (fun q : ℝ × ℝ => (q.2 : AddCircle L)) :=
      (AddCircle.continuous_mk' L).comp continuous_snd
    have hu : Continuous (fun q : ℝ × ℝ =>
        u ((q.1 : AddCircle L), (q.1 : AddCircle L) + (q.2 : AddCircle L))) :=
      u.continuous.comp (hc1.prodMk (hc1.add hc2))
    exact (hm1.comp continuous_fst).mul ((hm2.comp continuous_snd).mul hu)
  have hFint : IntegrableOn (Function.uncurry fun x r : ℝ => emode L (-M) x * (emode L (-n) r *
      u ((x : AddCircle L), (x : AddCircle L) + (r : AddCircle L))))
      (uIoc (0 : ℝ) L ×ˢ uIoc (0 : ℝ) L) := by
    have : Function.uncurry (fun x r : ℝ => emode L (-M) x * (emode L (-n) r *
        u ((x : AddCircle L), (x : AddCircle L) + (r : AddCircle L)))) =
        fun q : ℝ × ℝ => emode L (-M) q.1 * (emode L (-n) q.2 *
          u ((q.1 : AddCircle L), (q.1 : AddCircle L) + (q.2 : AddCircle L))) := rfl
    rw [this]
    rw [uIoc_of_le hL.le]
    exact (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hswap := intervalIntegral_intervalIntegral_swap hFint
  have e1 : ∀ x : ℝ, ∫ r in (0 : ℝ)..L, emode L (-M) x * (emode L (-n) r *
      u ((x : AddCircle L), (x : AddCircle L) + (r : AddCircle L))) =
      emode L (-M) x * ∫ r in (0 : ℝ)..L, emode L (-n) r *
        u ((x : AddCircle L), (x : AddCircle L) + (r : AddCircle L)) := fun x =>
    intervalIntegral.integral_const_mul _ _
  have e2 : ∀ r : ℝ, ∫ x in (0 : ℝ)..L, emode L (-M) x * (emode L (-n) r *
      u ((x : AddCircle L), (x : AddCircle L) + (r : AddCircle L))) =
      emode L (-n) r * ∫ x in (0 : ℝ)..L, emode L (-M) x *
        u ((x : AddCircle L), (x : AddCircle L) + (r : AddCircle L)) := by
    intro r
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ => by ring
  simp only [e1, e2] at hswap
  unfold sc sliceOf
  simp only [intervalIntegral.integral_const_mul]
  rw [hswap]

end LiebLiniger.FixedPeriod.A002
