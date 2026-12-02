import LiebLiniger.FixedPeriod.Conditional.Nls004G08PerGap
import LiebLiniger.FixedPeriod.Conditional.Nls004G08HighEnergy
import LiebLiniger.FixedPeriod.Conditional.Nls004G08LowProduct
import LiebLiniger.FixedPeriod.Conditional.Nls004G01
import NlsGge.Schur.ActualSchurBallIntegral38V1

/-!
# NLS-004 G08 P6: geometric conditional Schur-ball integral

Port of `NlsGge.Schur.actualSchurBallIntegral_conditional38` with the literal
geometric symbol. The coefficient-free Schur map, real Jacobian, change of
variables, ratio identity and high-mode loss product are reused unchanged.
The per-gap and low-product bounds are the geometric P2 and P5 lemmas.

Support only: the energy domination hypothesis is retained exactly as in the
assigned P6 statement; its specialization to the full energy belongs to P7.
The copied prerequisite pins and this result require independent review.
-/

set_option autoImplicit false
noncomputable section

namespace LiebLiniger.FixedPeriod.Conditional.Nls004

open NlsGge NlsGge.Weights NlsGge.Pilot NlsGge.Schur
open NlsGge.Analysis NlsGge.SpectralFoundations NlsGge.Measure

/-- For fixed positive scale and coefficient bounds, choose `C > 0` and
`K ≥ K0` uniformly over the bounded base sequence, radius and Fourier cutoff.
Every nonnegative measurable energy dominating the finite high-gap actions
on the open H¹ ball satisfies the geometric Gaussian-normalized ball bound. -/
theorem geom_schurBallIntegral_conditional (b lo up : ℝ) (hb : 0 < b)
    (hlo : 0 < lo) (hlu : lo ≤ up)
    (K0 : ℝ) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ K0 ≤ K ∧
    ∀ d : BoundedCoefficients lo up,
    ∀ R : ℝ, 1 ≤ R → ∀ N : ℕ, ∀ E : FourierPlane N → ℝ, Measurable E → (∀ z, 0 ≤ E z) →
    (∀ z, planeH1Norm38 N z < R → ∀ S : Finset ℤ,
      (∀ n ∈ S, K * R ^ 3 ≤ |(n : ℝ)| ∧ |n| ≤ N) →
      ∑ n ∈ S, planeGapActionV b d.val N z n ≤ E z) →
    ∫⁻ z in {z | planeH1Norm38 N z < R}, ENNReal.ofReal (Real.exp (-E z)) ∂planeVolume N ≤
      (∏ i : Fin (2 * N + 1), ENNReal.ofReal (Real.pi / rate b d.val (modeIndex N i))) *
        ENNReal.ofReal (Real.exp (C * (1 + R) ^ 9)) := by
  obtain ⟨Kb, Cb, hKb, hCb, hgb⟩ := geom_schurGapEnergyLower b lo up hb hlo hlu
  set Aj := actualSchurJacobianMConstant38 with hAj
  have hAj1 : 1 ≤ Aj := actualSchurJacobianMConstant38_ge_one
  have hT0 : 0 ≤ actualSchurCenterThresholdConstant38 :=
    (actualSchurShiftedRootsConstant38_ge).2.2.2
  set A : ℝ := Aj + 64 * actualSchurCenterThresholdConstant38 + Kb + |K0| + 1 with hA
  have hK0 : 0 ≤ |K0| := abs_nonneg K0
  have hA1 : 1 ≤ A := by linarith
  set L : ℝ := geomLowConstant b A up with hL
  have hL0 : 0 ≤ L := geomLowConstant_nonneg b A up hA1
  refine ⟨L + 8 * Cb + 1, A, by positivity, by linarith, by linarith [le_abs_self K0], ?_⟩
  intro d R hR N E hEm hE0 hgap
  have hR0 : 0 < R := by linarith
  have hR6 : 1 ≤ R ^ 6 := one_le_pow₀ hR
  have hR36 : R ^ 3 ≤ R ^ 6 := pow_le_pow_right₀ hR (by norm_num)
  set M : ℕ := ⌈A * R ^ 6⌉₊ with hMdef
  have hMge : A * R ^ 6 ≤ (M : ℝ) := Nat.le_ceil _
  have hMle : (M : ℝ) ≤ A * R ^ 6 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hM1 : 1 ≤ M := by
    have : (1 : ℝ) ≤ M := le_trans (by nlinarith) hMge
    exact_mod_cast this
  have hR9 : (1 : ℝ) ≤ (1 + R) ^ 9 := one_le_pow₀ (by linarith)
  set B := {z : FourierPlane N | planeH1Norm38 N z < R} with hB
  have hBm : MeasurableSet B := (isOpen_planeH1Ball38 N R).measurableSet
  set a : Fin (2 * N + 1) → ℝ := fun i => rate b d.val (modeIndex N i) with ha
  have hapos : ∀ i, 0 < a i := fun i =>
    V_pos lo up b hlo hlu d _
  have hcoord : ∀ z ∈ B, ∀ i, ‖z i‖ < R := fun z hz i =>
    lt_of_le_of_lt (plane_coord_le_H1Norm38 N z i) hz
  -- the low product bound, for any family of at most 2M+1 modes with |n| ≤ M
  have hlow : ∀ t : Finset (Fin (2 * N + 1)), (∀ i ∈ t, |modeIndex N i| ≤ (M : ℤ)) →
      ∏ i ∈ t, R ^ 2 * a i ≤ Real.exp (L * (1 + R) ^ 9) := by
    intro t ht
    have hcard : (t.card : ℝ) ≤ 2 * M + 1 := by
      have hsub : t.image (modeIndex N) ⊆ Finset.Icc (-(M : ℤ)) M := by
        intro n hn
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
        exact Finset.mem_Icc.mpr (abs_le.mp (ht i hi))
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (modeIndex_injective N), Int.card_Icc] at h1
      have h2 : ((M : ℤ) + 1 - -(M : ℤ)).toNat = 2 * M + 1 := by omega
      rw [h2] at h1
      exact_mod_cast h1
    have := geom_ballLowProduct_le b lo up hb hlo hlu d A R hA1 hR M hMle t
      (modeIndex N) (fun i hi => ht i hi) hcard
    simpa only [ha] using this
  have hPall0 : 0 ≤ ∏ i, Real.pi / a i := Finset.prod_nonneg fun i _ => by
    have := hapos i; positivity
  have hRHS : (∏ i : Fin (2 * N + 1), ENNReal.ofReal (Real.pi / rate b d.val (modeIndex N i))) *
      ENNReal.ofReal (Real.exp ((L + 8 * Cb + 1) * (1 + R) ^ 9)) =
      ENNReal.ofReal ((∏ i, Real.pi / a i) * Real.exp ((L + 8 * Cb + 1) * (1 + R) ^ 9)) := by
    rw [ENNReal.ofReal_mul hPall0, ENNReal.ofReal_prod_of_nonneg (fun i _ => by
      have := hapos i; positivity)]
  rw [hRHS]
  by_cases hNM : N ≤ M
  · -- no coordinate change
    have hv := ballVolumeBound38 N B hBm E hE0 R hR0 hcoord
    refine le_trans hv ?_
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hall : ∀ i : Fin (2 * N + 1), |modeIndex N i| ≤ (M : ℤ) := by
      intro i
      have := modeIndex_bounds N i
      exact abs_le.mpr ⟨by omega, by omega⟩
    have hprod := hlow Finset.univ (fun i _ => hall i)
    have hid : ∏ _i : Fin (2 * N + 1), Real.pi * R ^ 2 =
        (∏ i, Real.pi / a i) * ∏ i, R ^ 2 * a i := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      field_simp [(hapos i).ne']
    rw [hid]
    apply mul_le_mul_of_nonneg_left _ hPall0
    refine le_trans hprod (Real.exp_le_exp.mpr ?_)
    nlinarith [hCb]
  · -- coordinate change by the Schur map
    have hNM : M < N := Nat.lt_of_not_le hNM
    have hK4 : actualSchurCenterThresholdConstant38 * (4 * R) ^ 3 ≤ (M : ℝ) := by
      have : actualSchurCenterThresholdConstant38 * (4 * R) ^ 3 =
          64 * actualSchurCenterThresholdConstant38 * R ^ 3 := by ring
      rw [this]
      nlinarith
    have hAjM : Aj * R ^ 6 ≤ (M : ℝ) := by nlinarith
    set ρ : Fin (2 * N + 1) → ℝ := fun i => actualSchurRho38 Cb R (modeIndex N i) with hρdef
    have hρpos : ∀ i, 0 < ρ i := fun i => Real.exp_pos _
    have hρ1 : ∀ i, ρ i ≤ 1 := by
      intro i
      simp only [hρdef, actualSchurRho38]
      rw [Real.exp_le_one_iff]
      have : 0 ≤ R ^ 3 * |((modeIndex N i : ℤ) : ℝ)| ^ (-(3 / 2) : ℝ) +
          R ^ 4 / ((modeIndex N i : ℤ) : ℝ) ^ 2 := by positivity
      nlinarith
    have hMK : ∀ n : ℤ, ¬ n.natAbs ≤ M →
        Kb * R ^ 3 ≤ |(n : ℝ)| ∧ actualSchurCenterThresholdConstant38 * R ^ 3 ≤ |(n : ℝ)| ∧
          A * R ^ 3 ≤ |(n : ℝ)| := by
      intro n hn
      have h1 := natAbs_gt_abs38 M n hn
      have hAR : A * R ^ 3 ≤ |(n : ℝ)| := by nlinarith
      refine ⟨by nlinarith, by nlinarith, hAR⟩
    have hE : ∀ z ∈ B, ∑ i ∈ Finset.univ.filter (fun i => (M : ℤ) < |modeIndex N i|),
        ρ i * a i * ‖actualSchurBallMap38 N M z i‖ ^ 2 ≤ E z := by
      intro z hz
      have := geom_ball_highEnergy b lo up Kb Cb hgb d R hR N M A hMK E hgap z hz
      simpa only [hρdef, ha] using this
    have hlowΨ : ∀ z ∈ B, ∀ i, |modeIndex N i| ≤ (M : ℤ) →
        actualSchurBallMap38 N M z i = z i ∧ ‖z i‖ < R := by
      intro z hz i hi
      exact ⟨actualSchurBallMap38_low N M z i ((natAbs_le_iff_abs_le38 _ _).mpr hi),
        hcoord z hz i⟩
    have hcv := ballChangeOfVariables38 N M hNM.le B hBm (actualSchurBallMap38 N M)
      (fun z => fderiv ℝ (actualSchurBallMap38 N M) z) a ρ hapos hρpos hρ1 E hEm hE0 R hR0
      (actualSchurBallMap38_injOn N M R hR hAjM hK4)
      (fun z hz => actualSchurBallMap38_hasFDerivWithinAt N M R hR hK4 z hz)
      (fun z hz => actualSchurBallMap38_abs_det_ge N M R hR hAjM hK4 z hz)
      hlowΨ hE
    refine le_trans hcv ?_
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => by positivity),
      ← ENNReal.ofReal_prod_of_nonneg (fun i _ => by
        have := hapos i; have := hρpos i; positivity),
      ← ENNReal.ofReal_mul (by positivity),
      show (2 : ENNReal) = ENNReal.ofReal 2 by simp,
      ← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    rw [ball_ratio_identity38 N M R a ρ hapos hρpos]
    have hlowP := hlow (Finset.univ.filter (fun i => |modeIndex N i| ≤ (M : ℤ)))
      (fun i hi => (Finset.mem_filter.mp hi).2)
    have hhighP := high_rho_inv_prod_le38 N M hM1 Cb R hCb.le hR (by nlinarith)
    have hlowP0 : 0 ≤ ∏ i ∈ Finset.univ.filter (fun i => |modeIndex N i| ≤ (M : ℤ)),
        R ^ 2 * a i := Finset.prod_nonneg fun i _ => by have := hapos i; positivity
    have h2 : (2 : ℝ) ≤ Real.exp ((1 + R) ^ 9) := by
      have := Real.add_one_le_exp ((1 + R) ^ 9); linarith
    have hP2 : (∏ i ∈ Finset.univ.filter (fun i => |modeIndex N i| ≤ (M : ℤ)), R ^ 2 * a i) *
        ∏ i ∈ Finset.univ.filter (fun i => (M : ℤ) < |modeIndex N i|), (ρ i)⁻¹ ≤
        Real.exp (L * (1 + R) ^ 9) * Real.exp (8 * Cb) :=
      mul_le_mul hlowP hhighP
        (Finset.prod_nonneg fun i _ => by have := hρpos i; positivity) (Real.exp_pos _).le
    have hP20 : 0 ≤ (∏ i ∈ Finset.univ.filter (fun i => |modeIndex N i| ≤ (M : ℤ)), R ^ 2 * a i) *
        ∏ i ∈ Finset.univ.filter (fun i => (M : ℤ) < |modeIndex N i|), (ρ i)⁻¹ :=
      mul_nonneg hlowP0 (Finset.prod_nonneg fun i _ => by have := hρpos i; positivity)
    have hexp : Real.exp ((1 + R) ^ 9) * (Real.exp (L * (1 + R) ^ 9) * Real.exp (8 * Cb)) ≤
        Real.exp ((L + 8 * Cb + 1) * (1 + R) ^ 9) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have : 8 * Cb ≤ 8 * Cb * (1 + R) ^ 9 := by nlinarith
      nlinarith
    calc 2 * ((∏ i, Real.pi / a i) *
          ((∏ i ∈ Finset.univ.filter (fun i => |modeIndex N i| ≤ (M : ℤ)), R ^ 2 * a i) *
            ∏ i ∈ Finset.univ.filter (fun i => (M : ℤ) < |modeIndex N i|), (ρ i)⁻¹))
        ≤ Real.exp ((1 + R) ^ 9) * ((∏ i, Real.pi / a i) *
            (Real.exp (L * (1 + R) ^ 9) * Real.exp (8 * Cb))) :=
          mul_le_mul h2 (mul_le_mul_of_nonneg_left hP2 hPall0) (mul_nonneg hPall0 hP20)
            (Real.exp_pos _).le
      _ = (∏ i, Real.pi / a i) *
          (Real.exp ((1 + R) ^ 9) * (Real.exp (L * (1 + R) ^ 9) * Real.exp (8 * Cb))) := by ring
      _ ≤ (∏ i, Real.pi / a i) * Real.exp ((L + 8 * Cb + 1) * (1 + R) ^ 9) :=
          mul_le_mul_of_nonneg_left hexp hPall0

end LiebLiniger.FixedPeriod.Conditional.Nls004
