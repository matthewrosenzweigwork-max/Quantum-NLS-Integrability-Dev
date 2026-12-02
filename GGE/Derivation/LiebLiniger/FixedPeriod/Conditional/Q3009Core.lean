/-
`LLFP-Q3-009` conditional (support-only, no ledger credit): provider-free analysis core.

Frozen source `handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex` l.128-129
("Under (sp:eq:S) it is also compact in every fixed Sobolev space, by the corresponding Birkhoff regularity").

Nothing in this module mentions a Birkhoff map.  It contains

* the coordinate isometry `J_r : h^r -> l^2`, `(J_r x)_n = <n>^r x_n` (the repo's `weightedIsometry` for the
  Sobolev weight), and the compactness of every weighted action fiber `{x in h^r : <n>^(2r) |x_n|^2 = I_n}`
  for summable `I` (the weighted-torus compactness; it is the exact `LLFP-F0-018` fiber compactness
  `actionFiber_compact` transported by the isometry);
* the bounded reflected diagonal operator `z |-> (d_n z_{-n})_n` on `l^2`, used to pass from the integer-level
  Sobolev carrier to the real-order coordinates of `H^s(T_L)`.

Aux names `LLFPCond_aux_Q3009_*`.
-/
import NlsGge.Birkhoff.BirkhoffAPI38
import LiebLiniger.FixedPeriod.Spectral.ActionTorus

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open NlsGge.Pilot NlsGge.Sobolev38 NlsGge.Birkhoff
open LiebLiniger.FixedPeriod.FiniteRotations
open scoped ENNReal

/-! ### The coordinate isometry `h^r -> l^2` -/

/-- `J_r x = (<n>^r x_n)_n`, the `l^2` coordinates of the Sobolev carrier `h^r`
(`weightedIsometry` for the weight `sobolevModeWeight r n = <n>^(2r)`). -/
def LLFPCond_aux_Q3009_J (r : ℝ) (x : SobolevCarrier38 r) : lp (fun _ : ℤ => ℂ) 2 :=
  weightedIsometry (sobolevModeWeight r) (show WeightedHilbert (sobolevModeWeight r) from x)

theorem LLFPCond_aux_Q3009_J_apply (r : ℝ) (x : SobolevCarrier38 r) (n : ℤ) :
    LLFPCond_aux_Q3009_J r x n = (Real.sqrt (sobolevModeWeight r n) : ℂ) * carrierCoe38 r x n := rfl

theorem LLFPCond_aux_Q3009_J_norm_sq (r : ℝ) (x : SobolevCarrier38 r) (n : ℤ) :
    ‖LLFPCond_aux_Q3009_J r x n‖ ^ 2 = sobolevModeWeight r n * ‖carrierCoe38 r x n‖ ^ 2 := by
  rw [LLFPCond_aux_Q3009_J_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt ((sobolevModeWeightPositive r).out n).le]

theorem LLFPCond_aux_Q3009_J_norm (r : ℝ) (x : SobolevCarrier38 r) :
    ‖LLFPCond_aux_Q3009_J r x‖ = ‖x‖ :=
  (weightedIsometry (sobolevModeWeight r)).norm_map (show WeightedHilbert (sobolevModeWeight r) from x)

theorem LLFPCond_aux_Q3009_J_isometry (r : ℝ) : Isometry (LLFPCond_aux_Q3009_J r) := by
  refine Isometry.of_dist_eq (fun x y => ?_)
  rw [dist_eq_norm, dist_eq_norm]
  have h : LLFPCond_aux_Q3009_J r x - LLFPCond_aux_Q3009_J r y = LLFPCond_aux_Q3009_J r (x - y) :=
    ((weightedIsometry (sobolevModeWeight r)).map_sub _ _).symm
  rw [h, LLFPCond_aux_Q3009_J_norm]

/-- Every weighted action fiber of `h^r` is compact: the image of `{x | <n>^(2r)|x_n|^2 = I_n}` under the
isometry `J_r` is the `l^2` action fiber `{z | |z_n|^2 = I_n}`, compact by `LLFP-F0-018`. -/
theorem LLFPCond_aux_Q3009_fiber_compact (r : ℝ) (I : ℤ → ℝ) (hI : Summable I) :
    IsCompact {x : SobolevCarrier38 r |
      ∀ n, sobolevModeWeight r n * ‖carrierCoe38 r x n‖ ^ 2 = I n} := by
  have hJ := LLFPCond_aux_Q3009_J_isometry r
  rw [hJ.isEmbedding.toIsInducing.isCompact_iff]
  have himg : LLFPCond_aux_Q3009_J r '' {x : SobolevCarrier38 r |
      ∀ n, sobolevModeWeight r n * ‖carrierCoe38 r x n‖ ^ 2 = I n} =
      {z : RotationL2 | actionFiber I z} := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩ n
      rw [LLFPCond_aux_Q3009_J_norm_sq]
      exact hx n
    · intro hz
      refine ⟨(weightedIsometry (sobolevModeWeight r)).symm z, ?_, ?_⟩
      · intro n
        have h1 : LLFPCond_aux_Q3009_J r ((weightedIsometry (sobolevModeWeight r)).symm z) = z :=
          (weightedIsometry (sobolevModeWeight r)).apply_symm_apply z
        have h2 := LLFPCond_aux_Q3009_J_norm_sq r ((weightedIsometry (sobolevModeWeight r)).symm z) n
        rw [h1, hz n] at h2
        exact h2.symm
      · exact (weightedIsometry (sobolevModeWeight r)).apply_symm_apply z
  rw [himg]
  exact actionFiber_compact I hI

/-! ### The bounded reflected diagonal operator on `l^2` -/

/-- `(z_n) |-> (d_n z_{-n})`. -/
def LLFPCond_aux_Q3009_diagReflFun (d : ℤ → ℂ) (z : lp (fun _ : ℤ => ℂ) 2) : ℤ → ℂ :=
  fun n => d n * z (-n)

theorem LLFPCond_aux_Q3009_hasSum_neg (z : lp (fun _ : ℤ => ℂ) 2) :
    HasSum (fun n : ℤ => ‖z (-n)‖ ^ 2) (‖z‖ ^ 2) := by
  have h := lp.hasSum_norm (p := (2 : ℝ≥0∞)) (by norm_num) z
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  exact (Equiv.neg ℤ).hasSum_iff.2 h

theorem LLFPCond_aux_Q3009_diagRefl_mem (d : ℤ → ℂ) (C : ℝ) (hd : ∀ n, ‖d n‖ ≤ C)
    (z : lp (fun _ : ℤ => ℂ) 2) : Memℓp (LLFPCond_aux_Q3009_diagReflFun d z) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    ((LLFPCond_aux_Q3009_hasSum_neg z).summable.mul_left (C ^ 2))
  simp only [LLFPCond_aux_Q3009_diagReflFun, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hd n) 2) (sq_nonneg _)

theorem LLFPCond_aux_Q3009_diagRefl_norm_le (d : ℤ → ℂ) (C : ℝ) (hC : 0 ≤ C) (hd : ∀ n, ‖d n‖ ≤ C)
    (z : lp (fun _ : ℤ => ℂ) 2) :
    ‖(⟨LLFPCond_aux_Q3009_diagReflFun d z, LLFPCond_aux_Q3009_diagRefl_mem d C hd z⟩ :
        lp (fun _ : ℤ => ℂ) 2)‖ ≤ C * ‖z‖ := by
  set w : lp (fun _ : ℤ => ℂ) 2 :=
    ⟨LLFPCond_aux_Q3009_diagReflFun d z, LLFPCond_aux_Q3009_diagRefl_mem d C hd z⟩ with hw
  have h1 := lp.hasSum_norm (p := (2 : ℝ≥0∞)) (by norm_num) w
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1
  have h2 := (LLFPCond_aux_Q3009_hasSum_neg z).mul_left (C ^ 2)
  have hle : ‖w‖ ^ 2 ≤ C ^ 2 * ‖z‖ ^ 2 := by
    refine hasSum_le (fun n => ?_) h1 h2
    simp only [hw, LLFPCond_aux_Q3009_diagReflFun, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hd n) 2) (sq_nonneg _)
  have hle' : ‖w‖ ^ 2 ≤ (C * ‖z‖) ^ 2 := by rw [mul_pow]; exact hle
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).1 hle'

/-- The bounded operator `z |-> (d_n z_{-n})_n` on `l^2` (`|d_n| <= C`). -/
def LLFPCond_aux_Q3009_diagRefl (d : ℤ → ℂ) (C : ℝ) (hC : 0 ≤ C) (hd : ∀ n, ‖d n‖ ≤ C) :
    lp (fun _ : ℤ => ℂ) 2 →L[ℂ] lp (fun _ : ℤ => ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun z => ⟨LLFPCond_aux_Q3009_diagReflFun d z, LLFPCond_aux_Q3009_diagRefl_mem d C hd z⟩
      map_add' := fun z w => by
        apply lp.ext
        funext n
        simp only [LLFPCond_aux_Q3009_diagReflFun, lp.coeFn_add, Pi.add_apply, mul_add]
      map_smul' := fun c z => by
        apply lp.ext
        funext n
        simp only [LLFPCond_aux_Q3009_diagReflFun, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        ring }
    C (fun z => LLFPCond_aux_Q3009_diagRefl_norm_le d C hC hd z)

theorem LLFPCond_aux_Q3009_diagRefl_apply (d : ℤ → ℂ) (C : ℝ) (hC : 0 ≤ C) (hd : ∀ n, ‖d n‖ ≤ C)
    (z : lp (fun _ : ℤ => ℂ) 2) (n : ℤ) :
    LLFPCond_aux_Q3009_diagRefl d C hC hd z n = d n * z (-n) := rfl

end LiebLiniger.FixedPeriod.Conditional
