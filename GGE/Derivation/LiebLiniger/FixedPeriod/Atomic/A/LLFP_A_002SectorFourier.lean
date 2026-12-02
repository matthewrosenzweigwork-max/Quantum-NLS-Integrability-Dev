import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_002SectorCalc
import Mathlib.Analysis.Fourier.AddCircle

/-! LLFP-A-002, sector Fourier analysis.  The coefficient `sc` of the sector calculus
is Mathlib's `fourierCoeffOn` on `[0,L]`; this module records Parseval, Riesz–Fischer
(every square summable coefficient family is the coefficient family of an `L²(0,L)` function)
and pointwise Fourier inversion for continuous periodic functions with summable coefficients. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set intervalIntegral AddCircle
open scoped Real ENNReal

namespace LiebLiniger.FixedPeriod.A002

variable {L : ℝ}

theorem emode_eq_fourier {T : ℝ} (hT : T = L) (n : ℤ) (x : ℝ) :
    emode L n x = fourier n (x : AddCircle T) := by
  subst hT
  rw [fourier_coe_apply]
  unfold emode freq
  congr 1
  push_cast
  ring

theorem sc_eq_fourierCoeffOn (hL : 0 < L) (β : ℝ → ℂ) (n : ℤ) :
    sc L β n = fourierCoeffOn hL β n := by
  rw [fourierCoeffOn_eq_integral]
  unfold sc
  rw [Complex.real_smul]
  have hL0 : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have : ∀ x ∈ uIcc (0 : ℝ) L, emode L (-n) x * β x =
      fourier (-n) (x : AddCircle (L - 0)) • β x := by
    intro x _
    rw [emode_eq_fourier (sub_zero L) (-n) x, smul_eq_mul]
  rw [intervalIntegral.integral_congr this]
  simp

/-- Parseval on `[0,L]`. -/
theorem sc_hasSum_sq (hL : 0 < L) {β : ℝ → ℂ} (hβ : MemLp β 2 (volume.restrict (Ioc 0 L))) :
    HasSum (fun n => ‖sc L β n‖ ^ 2) (L⁻¹ * ∫ x in (0 : ℝ)..L, ‖β x‖ ^ 2) := by
  have := hasSum_sq_fourierCoeffOn hL hβ
  simp only [sub_zero, smul_eq_mul] at this
  simpa only [sc_eq_fourierCoeffOn hL] using this

/-- Riesz–Fischer on `[0,L]`. -/
theorem exists_sc_eq (hL : 0 < L) {c : ℤ → ℂ} (hc : Summable fun n => ‖c n‖ ^ 2) :
    ∃ h : ℝ → ℂ, MemLp h 2 (volume.restrict (Ioc 0 L)) ∧ ∀ n, sc L h n = c n := by
  have : Fact (0 < L) := ⟨hL⟩
  have hmem : Memℓp c 2 := by
    rw [memℓp_gen_iff (by norm_num)]
    simpa using hc
  let F : Lp ℂ 2 (haarAddCircle (T := L)) := (fourierBasis (T := L)).repr.symm ⟨c, hmem⟩
  have hF : ∀ n, fourierCoeff F n = c n := by
    intro n
    rw [← fourierBasis_repr]
    simp [F]
  refine ⟨fun x => F (x : AddCircle L), ?_, ?_⟩
  · have h1 : MemLp (F : AddCircle L → ℂ) 2 haarAddCircle := Lp.memLp F
    have h2 : MemLp (F : AddCircle L → ℂ) 2 volume := memLp_haarAddCircle_iff.mp h1
    have h3 := h2.comp_measurePreserving (AddCircle.measurePreserving_mk L 0)
    simpa [Function.comp_def] using h3
  · intro n
    rw [← hF n, fourierCoeff_eq_intervalIntegral F n 0]
    unfold sc
    rw [Complex.real_smul]
    simp only [zero_add, smul_eq_mul]
    have : ∀ x ∈ uIcc (0 : ℝ) L, emode L (-n) x * F (x : AddCircle L) =
        fourier (-n) (x : AddCircle L) * F (x : AddCircle L) := by
      intro x _
      rw [emode_eq_fourier rfl]
    rw [intervalIntegral.integral_congr this]
    simp

theorem liftIoc_apply_of_mem_Icc [hT : Fact (0 < L)] {β : ℝ → ℂ} (hb : β 0 = β L) {y : ℝ}
    (hy : y ∈ Icc 0 L) : liftIoc L 0 β (y : AddCircle L) = β y := by
  by_cases h0 : y = 0
  · subst h0
    have h1 : ((0 : ℝ) : AddCircle L) = ((L : ℝ) : AddCircle L) := by
      rw [AddCircle.coe_period]; simp
    have hmem : L ∈ Ioc (0 : ℝ) (0 + L) := by rw [zero_add]; exact ⟨hT.out, le_rfl⟩
    rw [h1, liftIoc_coe_apply hmem, hb]
  · have hmem : y ∈ Ioc (0 : ℝ) (0 + L) := by
      rw [zero_add]; exact ⟨lt_of_le_of_ne hy.1 (Ne.symm h0), hy.2⟩
    exact liftIoc_coe_apply hmem

/-- Pointwise Fourier inversion for a continuous function on `[0,L]` with equal endpoint
values and summable Fourier coefficients. -/
theorem sc_pointwise (hL : 0 < L) {β : ℝ → ℂ} (hc : ContinuousOn β (Icc 0 L))
    (hb : β 0 = β L) (hs : Summable fun n => ‖sc L β n‖) {x : ℝ} (hx : x ∈ Icc 0 L) :
    HasSum (fun n => sc L β n * emode L n x) (β x) := by
  have : Fact (0 < L) := ⟨hL⟩
  let f : C(AddCircle L, ℂ) := ⟨liftIoc L 0 β, liftIoc_zero_continuous hb hc⟩
  have hcoef : ∀ n, fourierCoeff f n = sc L β n := by
    intro n
    show fourierCoeff (liftIoc L 0 β) n = _
    rw [fourierCoeff_eq_intervalIntegral _ n 0]
    unfold sc
    rw [Complex.real_smul]
    simp only [zero_add, smul_eq_mul]
    have : ∀ y ∈ uIcc (0 : ℝ) L, fourier (-n) (y : AddCircle L) * liftIoc L 0 β (y : AddCircle L) =
        emode L (-n) y * β y := by
      intro y hy
      rw [uIcc_of_le hL.le] at hy
      rw [liftIoc_apply_of_mem_Icc hb hy, emode_eq_fourier rfl]
    rw [intervalIntegral.integral_congr this]
    simp
  have hsum : Summable (fourierCoeff f) := by
    have hfun : fourierCoeff f = sc L β := funext hcoef
    rw [hfun]
    exact hs.of_norm
  have h := has_pointwise_sum_fourier_series_of_summable hsum (x : AddCircle L)
  have hfx : f (x : AddCircle L) = β x := liftIoc_apply_of_mem_Icc hb hx
  simp only [hcoef, hfx, smul_eq_mul] at h
  convert h using 2 with n
  rw [emode_eq_fourier rfl]

end LiebLiniger.FixedPeriod.A002
