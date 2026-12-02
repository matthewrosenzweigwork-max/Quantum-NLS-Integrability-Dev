import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_007FixedSector
import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_002BetheCheck
import LiebLiniger.FixedPeriod.Atomic.EXT.LLFP_EXT_BETHE

/-! LLFP-A-008 support: the explicit two-root Bethe wave (roots `-k, k`, `h = i ε`) is a positive
multiple of the cosine contact profile, on the chambers `x 0 ≤ x 1` and `x 1 < x 0`; hence the
normalized circle Bethe vector with roots `-k, k` is exactly the normalized contact wave. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate Real
namespace LiebLiniger.FixedPeriod.A008
open LiebLiniger.FixedPeriod.Quantum

/-- The root tuple `(-k, k)` as a complex tuple. -/
def rootsC (k : ℝ) : Fin 2 → ℂ := fun a => ((![-k, k] a : ℝ) : ℂ)

theorem perm_two_univ :
    (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
  decide +revert

theorem wave_two_mono (k ε : ℝ) (x : Fin 2 → ℝ) (hx : x 0 ≤ x 1) :
    LLFPB4_wave (Complex.I * (ε : ℂ)) (rootsC k) x =
      ((4 * k * Real.cos (k * (x 1 - x 0)) + 2 * ε * Real.sin (k * (x 1 - x 0)) : ℝ) : ℂ) := by
  have hmono : Monotone x := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  have hs : Tuple.sort x = Equiv.refl _ := Tuple.sort_eq_refl_iff_monotone.2 hmono
  unfold LLFPB4_wave LLFPB4_sort
  rw [hs]
  unfold LLFPB4_chi
  rw [perm_two_univ, Finset.sum_pair (by decide)]
  have hf : ∀ (t : ℝ), Complex.exp (Complex.I * (t : ℂ)) =
      ((Real.cos t : ℝ) : ℂ) + ((Real.sin t : ℝ) : ℂ) * Complex.I := by
    intro t
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hA : (Finset.univ.filter (fun b : Fin 2 => (0 : Fin 2) < b)) = {1} := by decide
  have hB : (Finset.univ.filter (fun b : Fin 2 => (1 : Fin 2) < b)) = ∅ := by decide
  have hsw : Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) = -1 :=
    Equiv.Perm.sign_swap (by decide)
  simp only [LLFPB4_amp, Fin.prod_univ_two, Function.comp_apply, Equiv.refl_apply, hA, hB, Finset.prod_singleton, Finset.prod_empty, mul_one, hsw,
    Equiv.Perm.sign_one, Equiv.Perm.coe_one, id_eq, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Fin.sum_univ_two, rootsC, Matrix.cons_val_zero, Matrix.cons_val_one]
  have e1 := hf (k * (x 1 - x 0))
  have e2 := hf (-(k * (x 1 - x 0)))
  rw [Real.cos_neg, Real.sin_neg] at e2
  have h1 : Complex.I * (((-k : ℝ) : ℂ) * (x 0 : ℂ) + ((k : ℝ) : ℂ) * (x 1 : ℂ)) =
      Complex.I * ((k * (x 1 - x 0) : ℝ) : ℂ) := by push_cast; ring
  have h2 : Complex.I * (((k : ℝ) : ℂ) * (x 0 : ℂ) + ((-k : ℝ) : ℂ) * (x 1 : ℂ)) =
      Complex.I * ((-(k * (x 1 - x 0)) : ℝ) : ℂ) := by push_cast; ring
  rw [h1, h2, e1, e2]
  push_cast
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination (-2 * (ε : ℂ) * Complex.sin ((k : ℂ) * ((x 1 : ℂ) - (x 0 : ℂ)))) * hI

theorem wave_two_swap (k ε : ℝ) (x : Fin 2 → ℝ) (hx : x 1 ≤ x 0) :
    LLFPB4_wave (Complex.I * (ε : ℂ)) (rootsC k) x =
      ((4 * k * Real.cos (k * (x 0 - x 1)) + 2 * ε * Real.sin (k * (x 0 - x 1)) : ℝ) : ℂ) := by
  have h := (LLFPB4_wave_continuous_symmetric (Complex.I * (ε : ℂ)) (rootsC k)).2
    (Equiv.swap 0 1) x
  rw [← h]
  have := wave_two_mono k ε (x ∘ Equiv.swap 0 1) (by simpa using hx)
  simpa using this

theorem trig_id (k L d C ε : ℝ) (hroot : 2 * k * Real.tan (k * L / 2) = ε)
    (hcos : Real.cos (k * L / 2) ≠ 0) (hC : C ≠ 0) :
    4 * k * Real.cos (k * d) + 2 * ε * Real.sin (k * d) =
      4 * k / (C * Real.cos (k * L / 2)) * (C * Real.cos (k * (d - L / 2))) := by
  have hk : k * (d - L / 2) = k * d - k * L / 2 := by ring
  rw [hk, Real.cos_sub, ← hroot, Real.tan_eq_sin_div_cos]
  field_simp
  ring

theorem cos_half_pos (L : ℝ) [Fact (0 < L)] (k : ℝ) (hk : k ∈ Set.Ioo 0 (Real.pi / L)) :
    0 < Real.cos (k * L / 2) := by
  have hL : 0 < L := Fact.out
  have htpi : k * L / 2 < Real.pi / 2 := by
    have h := (lt_div_iff₀ hL).mp hk.2
    nlinarith
  exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos, hk.1, hL], htpi⟩

theorem wave_eq_circle (L : ℝ) [Fact (0 < L)] (ε k C : ℝ)
    (hroot : 2 * k * Real.tan (k * L / 2) = ε) (hcos : Real.cos (k * L / 2) ≠ 0) (hC : C ≠ 0)
    (x : Fin 2 → ℝ) (hx : ∀ i, x i ∈ Icc (-L / 2) (L / 2)) :
    LLFPB4_wave (Complex.I * (ε : ℂ)) (rootsC k) x =
      ((4 * k / (C * Real.cos (k * L / 2)) : ℝ) : ℂ) *
        contactTwoParticleWave L k C ((x 0 : AddCircle L), (x 1 : AddCircle L)) := by
  have hL : 0 < L := Fact.out
  have h0 := hx 0
  have h1 := hx 1
  unfold contactTwoParticleWave
  rcases le_total (x 0) (x 1) with h | h
  · rw [wave_two_mono k ε x h]
    have hr : x 1 - x 0 ∈ Icc (0 : ℝ) L := ⟨by linarith, by linarith [h0.1, h1.2]⟩
    have hp := A002.bethe_profile_apply L k C hr
    rw [← AddCircle.coe_sub, hp, ← Complex.ofReal_mul]
    congr 1
    rw [trig_id k L (x 1 - x 0) C ε hroot hcos hC]
    rfl
  · rw [wave_two_swap k ε x h]
    have hr : x 1 - x 0 + L ∈ Icc (0 : ℝ) L := ⟨by linarith [h0.2, h1.1], by linarith⟩
    have hp := A002.bethe_profile_apply L k C hr
    have hc : ((x 1 : ℝ) : AddCircle L) - ((x 0 : ℝ) : AddCircle L) =
        ((x 1 - x 0 + L : ℝ) : AddCircle L) := by
      rw [AddCircle.coe_add, AddCircle.coe_sub, AddCircle.coe_period, add_zero]
    rw [hc, hp, ← Complex.ofReal_mul]
    congr 1
    rw [trig_id k L (x 0 - x 1) C ε hroot hcos hC]
    unfold contactCosineProfile
    have : k * (x 0 - x 1 - L / 2) = -(k * (x 1 - x 0 + L - L / 2)) := by ring
    rw [this, Real.cos_neg]

theorem intervalChi_eq_smul (L : ℝ) [Fact (0 < L)] (ε k C : ℝ)
    (hroot : 2 * k * Real.tan (k * L / 2) = ε) (hcos : Real.cos (k * L / 2) ≠ 0) (hC : C ≠ 0) :
    LLFPB4_intervalChi L (Complex.I * (ε : ℂ)) (rootsC k) =
      ((4 * k / (C * Real.cos (k * L / 2)) : ℝ) : ℂ) •
        circleIntervalSymmetricSectorEquiv L 2 (contactSymmetricSector L k C) := by
  apply Subtype.ext
  apply Lp.ext
  have hcube : ∀ᵐ x ∂transferCoordinateMeasure L 2, ∀ i, x i ∈ Icc (-L / 2) (L / 2) := by
    rw [transferCoordinateMeasure_eq_restrict_closedCube]
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi
      (fun _ : Fin 2 => (measurableSet_Icc : MeasurableSet (Icc (-L / 2) (L / 2)))))] with x hx
    exact fun i => hx i (mem_univ i)
  have hc := ContinuousMap.coeFn_toLp (p := 2)
    (Measure.pi fun _ : Fin 2 => (volume : Measure (AddCircle L))) (𝕜 := ℂ)
    (contactFinTwoContinuous L k C)
  have hq := (intervalToCircleCoordinates_measurePreserving L 2).quasiMeasurePreserving.ae_eq_comp hc
  have hI := LLFPB4_intervalChi_coeFn L (Complex.I * (ε : ℂ)) (rootsC k)
  have hT := circleToIntervalProductL2_coeFn L 2 (contactFinTwoDirectLp L k C)
  have hS := Lp.coeFn_smul (((4 * k / (C * Real.cos (k * L / 2)) : ℝ) : ℂ))
    (circleToIntervalProductL2 L 2 (contactFinTwoDirectLp L k C))
  filter_upwards [hI, hT, hq, hcube, hS] with x h1 h2 h3 h4 h5
  rw [Submodule.coe_smul]
  refine h1.trans ((wave_eq_circle L ε k C hroot hcos hC x h4).trans ?_)
  refine Eq.trans ?_ h5.symm
  simp only [Pi.smul_apply, smul_eq_mul]
  congr 1
  refine Eq.trans ?_ h2.symm
  exact h3.symm

theorem betheVec_eq_contact (L : ℝ) [Fact (0 < L)] (ε k C : ℝ)
    (hk : k ∈ Set.Ioo 0 (Real.pi / L)) (hroot : 2 * k * Real.tan (k * L / 2) = ε) (hC : 0 < C)
    (hnorm : ‖contactSymmetricSector L k C‖ = 1) :
    LLFPB4_betheVec L ε (rootsC k) = contactSymmetricSector L k C := by
  have hcp := cos_half_pos L k hk
  have ha : 0 < 4 * k / (C * Real.cos (k * L / 2)) :=
    div_pos (by linarith [hk.1]) (mul_pos hC hcp)
  unfold LLFPB4_betheVec LLFPB4_circleChi
  rw [intervalChi_eq_smul L ε k C hroot hcp.ne' hC.ne', map_smul,
    LinearIsometryEquiv.symm_apply_apply, norm_smul, hnorm, Complex.norm_real,
    Real.norm_of_nonneg ha.le, mul_one, smul_smul]
  have : ((4 * k / (C * Real.cos (k * L / 2)) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [inv_mul_cancel₀ (by exact_mod_cast this), one_smul]

end LiebLiniger.FixedPeriod.A008
end
