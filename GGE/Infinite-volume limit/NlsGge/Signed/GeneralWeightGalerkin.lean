import NlsGge.Signed.GeneralWeightSmoothing
import NlsGge.Birkhoff.W09Approx38b

/-! # General-weight Galerkin argument (W09 over `RateData`), IN-LOCAL-GALERKIN (II)/(III)


projection and tail factor on `E_s`) and `W09Approx38b` (`exists_galerkin_branch38`,
`W09_localGalerkinInverse(_ball)`) from `c : BoundedCoefficients` to `R : RateData`.  The abstract
Newton step `galerkin_newton_W09`, `GalerkinSol38` and the `h²` uniqueness `galerkinSol_unique_W09`
are reused unchanged.  Route departures of W09 (W09_GAP.md) are inherited unchanged:
frozen derivative at x; compactness only as tail estimate; branch = GalerkinSol38; uniqueness via W08.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

namespace NlsGge.Birkhoff

open NlsGge.Pilot NlsGge.Sobolev38 NlsGge.Composition
open Filter Topology Metric
open scoped NNReal

section EProj

variable (R : RateData)

/-- `(P_N x)_n = x_n` for `|n| ≤ N` and `0` otherwise, on `E_σ`. -/
def PmapEG38 (σ : ℝ) (N : ℕ) (x : ECarrierG38 R σ) : ECarrierG38 R σ :=
  eMkG38 R σ (fun n => if n ∈ symmetricModes N then eCoeG38 R σ x n else 0) (by
    rw [mem_seqEG38_iff]
    refine Summable.of_nonneg_of_le
      (fun n => mul_nonneg (rateWeight_pos R σ n).le (sq_nonneg _)) (fun n => ?_)
      ((mem_seqEG38_iff R σ _).1 (eCoeG38_mem R σ x))
    split_ifs
    · exact le_rfl
    · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      exact mul_nonneg (rateWeight_pos R σ n).le (sq_nonneg _))

@[simp] theorem eCoe38_PmapEG38 (σ : ℝ) (N : ℕ) (x : ECarrierG38 R σ) (n : ℤ) :
    eCoeG38 R σ (PmapEG38 R σ N x) n = if n ∈ symmetricModes N then eCoeG38 R σ x n else 0 := rfl

theorem norm_PmapEG38_le (σ : ℝ) (N : ℕ) (x : ECarrierG38 R σ) : ‖PmapEG38 R σ N x‖ ≤ ‖x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_sq_eCarrierG38, norm_sq_eCarrierG38]
  have hs : ∀ y : ECarrierG38 R σ,
      Summable fun n : ℤ => rateWeight R σ n * ‖eCoeG38 R σ y n‖ ^ 2 :=
    fun y => (mem_seqEG38_iff R σ _).1 (eCoeG38_mem R σ y)
  refine Summable.tsum_le_tsum (fun n => ?_) (hs _) (hs _)
  rw [eCoe38_PmapEG38]
  split_ifs
  · exact le_rfl
  · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    exact mul_nonneg (rateWeight_pos R σ n).le (sq_nonneg _)

/-- `P_N` as a real-linear map on `E_σ`. -/
def projLinEG38 (σ : ℝ) (N : ℕ) : ECarrierG38 R σ →ₗ[ℝ] ECarrierG38 R σ where
  toFun := PmapEG38 R σ N
  map_add' x y := eExtG38 R σ (funext fun n => by
    show (if n ∈ symmetricModes N then eCoeG38 R σ (x + y) n else 0) =
      eCoeG38 R σ (PmapEG38 R σ N x) n + eCoeG38 R σ (PmapEG38 R σ N y) n
    simp only [eAdd_applyG38, eCoe38_PmapEG38]
    split_ifs <;> simp)
  map_smul' a x := eExtG38 R σ (funext fun n => by
    show (if n ∈ symmetricModes N then eCoeG38 R σ (a • x) n else 0) =
      eCoeG38 R σ (a • PmapEG38 R σ N x) n
    simp only [eSmul_applyG38, eCoe38_PmapEG38]
    split_ifs <;> simp)

/-- The Fourier projection `P_N` on `E_σ` as a continuous real-linear map. -/
def projEG38 (σ : ℝ) (N : ℕ) : ECarrierG38 R σ →L[ℝ] ECarrierG38 R σ :=
  (projLinEG38 R σ N).mkContinuous 1 (fun x => by rw [one_mul]; exact norm_PmapEG38_le R σ N x)

@[simp] theorem eCoe38_projEG38 (σ : ℝ) (N : ℕ) (x : ECarrierG38 R σ) (n : ℤ) :
    eCoeG38 R σ (projEG38 R σ N x) n = if n ∈ symmetricModes N then eCoeG38 R σ x n else 0 := rfl

theorem norm_projEG38_le (σ : ℝ) (N : ℕ) : ‖projEG38 R σ N‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by
    rw [one_mul]; exact norm_PmapEG38_le R σ N x)

theorem projEG38_idem (σ : ℝ) (N : ℕ) (x : ECarrierG38 R σ) :
    projEG38 R σ N (projEG38 R σ N x) = projEG38 R σ N x := by
  refine eExtG38 R σ (funext fun n => ?_)
  simp only [eCoe38_projEG38]
  split_ifs <;> rfl

/-- `P_N x → x` in `E_σ`. -/
theorem tendsto_projEG38 (σ : ℝ) (x : ECarrierG38 R σ) :
    Tendsto (fun N : ℕ => projEG38 R σ N x) atTop (𝓝 x) := by
  have h := weightedProjection_tendsto (rateWeight R σ)
    (show WeightedHilbert (rateWeight R σ) from x)
  have e : ∀ N : ℕ, projEG38 R σ N x =
      (show ECarrierG38 R σ from
        (show WeightedHilbert (rateWeight R σ) from
          weightedProjection (rateWeight R σ) (symmetricModes N)
            (show WeightedHilbert (rateWeight R σ) from x))) := fun N =>
    eExtG38 R σ (funext fun n => by
      rw [eCoe38_projEG38]
      exact (weightedProjection_apply _ _ _ n).symm)
  simp only [e]
  exact h

/-! ### The tail factor of the inclusion `E_{σ-1} ↪ E_σ` -/

theorem fullModeWeight_predG38 (σ : ℝ) (n : ℤ) :
    rateWeight R σ n = rateWeight R (σ - 1) n * (1 + (n : ℝ) ^ 2)⁻¹ := by
  unfold rateWeight
  have hj : 0 < japaneseBracket n := japaneseBracket_pos n
  have h1 : Real.rpow (japaneseBracket n) (-2 * σ) =
      Real.rpow (japaneseBracket n) (-2 * (σ - 1)) * (1 + (n : ℝ) ^ 2)⁻¹ := by
    have : (-2 * σ) = (-2 * (σ - 1)) + (-2 : ℝ) := by ring
    show japaneseBracket n ^ (-2 * σ) = japaneseBracket n ^ (-2 * (σ - 1)) * (1 + (n : ℝ) ^ 2)⁻¹
    rw [this, Real.rpow_add hj, Real.rpow_neg hj.le, Real.rpow_two, japaneseBracket_sq38]
  rw [h1]; ring

/-- `‖(1 - P_N) ι y‖_{E_σ} ≤ ⟨N⟩⁻¹ ‖y‖_{E_{σ-1}}` for the inclusion `ι : E_{σ-1} ↪ E_σ`
(the `E`-version of W08's tail factor; v2: `DK(x)` is compact "by its factorization through
`E_{s-1}`"). -/
theorem norm_tail_eIncl_leG38 (σ : ℝ) (N : ℕ) :
    ‖eInclCLMG38 R (by linarith : σ - 1 ≤ σ) -
        (projEG38 R σ N).comp (eInclCLMG38 R (by linarith : σ - 1 ≤ σ))‖ ≤ tailFactor38 N := by
  refine ContinuousLinearMap.opNorm_le_bound _ (tailFactor38_nonneg N) (fun y => ?_)
  set a := (eInclCLMG38 R (by linarith : σ - 1 ≤ σ) -
        (projEG38 R σ N).comp (eInclCLMG38 R (by linarith : σ - 1 ≤ σ))) y with ha
  have hB : (japaneseBracket (N : ℤ)) ^ 2 = 1 + (N : ℝ) ^ 2 := by
    rw [japaneseBracket_sq38]; push_cast; ring
  have hcoe : ∀ n, eCoeG38 R σ a n =
      if n ∈ symmetricModes N then 0 else eCoeG38 R (σ - 1) y n := by
    intro n
    have e1 : eCoeG38 R σ a n = eCoeG38 R σ (eInclCLMG38 R (by linarith : σ - 1 ≤ σ) y) n -
        eCoeG38 R σ (projEG38 R σ N (eInclCLMG38 R (by linarith : σ - 1 ≤ σ) y)) n := rfl
    rw [e1, eCoe38_projEG38, eCoe38_eInclCLMG38]
    split_ifs <;> simp
  have hsy : Summable fun n : ℤ => rateWeight R (σ - 1) n * ‖eCoeG38 R (σ - 1) y n‖ ^ 2 :=
    (mem_seqEG38_iff R (σ - 1) _).1 (eCoeG38_mem R (σ - 1) y)
  have hsa : Summable fun n : ℤ => rateWeight R σ n * ‖eCoeG38 R σ a n‖ ^ 2 :=
    (mem_seqEG38_iff R σ _).1 (eCoeG38_mem R σ a)
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (tailFactor38_nonneg N) (norm_nonneg _))).1 ?_
  rw [norm_sq_eCarrierG38, mul_pow, norm_sq_eCarrierG38 R (σ - 1) y]
  have hsum : Summable fun n : ℤ => tailFactor38 N ^ 2 *
      (rateWeight R (σ - 1) n * ‖eCoeG38 R (σ - 1) y n‖ ^ 2) := hsy.mul_left _
  rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun n => ?_) hsa hsum
  rw [hcoe n]
  split_ifs with hn
  · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (rateWeight_pos R _ n).le (sq_nonneg _))
  · rw [fullModeWeight_predG38 R σ n]
    have hn' : (N : ℝ) + 1 ≤ |(n : ℝ)| := by
      have : (N : ℤ) + 1 ≤ |n| := by
        unfold symmetricModes at hn
        rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn
        rcases hn with h | h
        · rw [abs_of_neg (by omega)]; omega
        · rw [abs_of_pos (by omega)]; omega
      exact_mod_cast this
    have hsq : 1 + (N : ℝ) ^ 2 ≤ 1 + (n : ℝ) ^ 2 := by
      have : (N : ℝ) ^ 2 ≤ |(n : ℝ)| ^ 2 := by nlinarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]
      rw [sq_abs] at this
      linarith
    have hinv : (1 + (n : ℝ) ^ 2)⁻¹ ≤ tailFactor38 N ^ 2 := by
      have : tailFactor38 N ^ 2 = (1 + (N : ℝ) ^ 2)⁻¹ := by
        unfold tailFactor38; rw [inv_pow, hB]
      rw [this]
      exact inv_anti₀ (by positivity) hsq
    have ht : 0 ≤ rateWeight R (σ - 1) n * ‖eCoeG38 R (σ - 1) y n‖ ^ 2 :=
      mul_nonneg (rateWeight_pos R _ n).le (sq_nonneg _)
    calc rateWeight R (σ - 1) n * (1 + (n : ℝ) ^ 2)⁻¹ * ‖eCoeG38 R (σ - 1) y n‖ ^ 2
        = (1 + (n : ℝ) ^ 2)⁻¹ * (rateWeight R (σ - 1) n * ‖eCoeG38 R (σ - 1) y n‖ ^ 2) := by ring
      _ ≤ tailFactor38 N ^ 2 * (rateWeight R (σ - 1) n * ‖eCoeG38 R (σ - 1) y n‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hinv ht


end EProj

/-- The embedding `E_s ↪ h^r` (every `E_s` embeds in every `h^r`, W04.01). -/
def eToSobG38 (R : RateData) (s r : ℝ) :
    ECarrierG38 R s → SobolevCarrier38 r :=
  fun y => carrierMk38 r (eCoeG38 R s y) (seqE38_subset_seqSobolevG38 R s r (eCoeG38_mem R s y))

theorem carrierCoe_eToSobG38 (R : RateData)
    (s r : ℝ) (y : ECarrierG38 R s) :
    carrierCoe38 r (eToSobG38 R s r y) = eCoeG38 R s y :=
  carrierCoe38_mk r _ _

theorem continuous_eToSobG38 (R : RateData) (s r : ℝ) :
    Continuous (eToSobG38 R s r) :=
  (continuous_toCarrier38 r).comp
    (weightedRealComparisonContinuous (rateWeight R s) (sobolevModeWeight r)
      (R.growth r s).choose (R.growth r s).choose_spec.1 (R.growth r s).choose_spec.2).continuous

namespace BirkhoffInput38

variable (B : BirkhoffInput38) (O : OneSmoothingInput38 B) (R : RateData) (s : ℝ)

/-- `K = T - Id : E_s → E_{s-1}` (W04), as a map of the carrier `E_s`:
`K_E = ι ∘ K'` with `ι : E_{s-1} ↪ E_s`.  This is the factorization through `E_{s-1}` of v2. -/
def KEG38 : ECarrierG38 R s → ECarrierG38 R s :=
  fun y => eInclCLMG38 R (by linarith : s - 1 ≤ s)
    (eMapG38 R s (s - 1) (fun z => B.T z - z) (B.K_mem_EG38 O R s) y)

theorem eCoe_KEG38 (y : ECarrierG38 R s) (n : ℤ) :
    eCoeG38 R s (B.KEG38 O R s y) n = B.T (eCoeG38 R s y) n - eCoeG38 R s y n := by
  unfold KEG38
  rw [eCoe38_eInclCLMG38, eCoe38_eMapG38]
  rfl

theorem analytic_KEG38 : AnalyticOnNhd ℝ (B.KEG38 O R s) Set.univ :=
  ((eInclCLMG38 R (by linarith : s - 1 ≤ s)).analyticOnNhd _).comp (B.analytic_K_EG38 O R s)
    (fun _ _ => Set.mem_univ _)

theorem differentiableAt_KEG38 (y : ECarrierG38 R s) : DifferentiableAt ℝ (B.KEG38 O R s) y :=
  (B.analytic_KEG38 O R s y trivial).differentiableAt

theorem continuousAt_fderiv_KEG38 (y : ECarrierG38 R s) :
    ContinuousAt (fun z => fderiv ℝ (B.KEG38 O R s) z) y := by
  have hcd : ContDiff ℝ 1 (B.KEG38 O R s) :=
    contDiff_iff_contDiffAt.2 (fun x => (B.analytic_KEG38 O R s x trivial).contDiffAt)
  exact (hcd.continuous_fderiv one_ne_zero).continuousAt

theorem fderiv_KEG38 (y : ECarrierG38 R s) :
    fderiv ℝ (B.KEG38 O R s) y = (eInclCLMG38 R (by linarith : s - 1 ≤ s)).comp
      (fderiv ℝ (eMapG38 R s (s - 1) (fun z => B.T z - z) (B.K_mem_EG38 O R s)) y) := by
  have hd : DifferentiableAt ℝ (eMapG38 R s (s - 1) (fun z => B.T z - z) (B.K_mem_EG38 O R s)) y :=
    (B.analytic_K_EG38 O R s y trivial).differentiableAt
  exact ((eInclCLMG38 R (by linarith : s - 1 ≤ s)).hasFDerivAt.comp y hd.hasFDerivAt).fderiv

/-- **W09.01-W09.02.**  `‖DK(x) - P_N DK(x)‖ → 0` in operator norm on `E_s`: `DK(x)` factors through
`E_{s-1}`, and the inclusion `E_{s-1} ↪ E_s` has tail factor `⟨N⟩⁻¹`. -/
theorem tendsto_tail_DKEG38 (x : ECarrierG38 R s) :
    Tendsto (fun N : ℕ => ‖fderiv ℝ (B.KEG38 O R s) x -
      (projEG38 R s N).comp (fderiv ℝ (B.KEG38 O R s) x)‖) atTop (𝓝 0) := by
  set D := fderiv ℝ (eMapG38 R s (s - 1) (fun z => B.T z - z) (B.K_mem_EG38 O R s)) x with hD
  have hlim : Tendsto (fun N : ℕ => tailFactor38 N * ‖D‖) atTop (𝓝 0) := by
    simpa using tendsto_tailFactor38.mul_const ‖D‖
  refine squeeze_zero (fun N => norm_nonneg _) (fun N => ?_) hlim
  have e : fderiv ℝ (B.KEG38 O R s) x - (projEG38 R s N).comp (fderiv ℝ (B.KEG38 O R s) x) =
      (eInclCLMG38 R (by linarith : s - 1 ≤ s) -
        (projEG38 R s N).comp (eInclCLMG38 R (by linarith : s - 1 ≤ s))).comp D := by
    rw [B.fderiv_KEG38 O R s x]
    ext v; simp [hD]
  rw [e]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (norm_tail_eIncl_leG38 R s N) (norm_nonneg _))

/-- `T = Id + K_E` on `E_s`. -/
theorem weightedHomeoEG38_eq_add_KE (y : ECarrierG38 R s) :
    B.weightedHomeoEG38 O R s y = y + B.KEG38 O R s y := by
  have h := congrFun (B.eMap_T_eqG38 O R s) y
  exact h

/-- **W09.02-W09.03 (derivative invertible).**  `DT(x) = Id + DK(x)` is invertible on `E_s`
(`T` is an analytic diffeomorphism of `E_s`, W04). -/
theorem exists_equiv_DTG38 (x : ECarrierG38 R s) :
    ∃ e : ECarrierG38 R s ≃L[ℝ] ECarrierG38 R s,
      (e : ECarrierG38 R s →L[ℝ] ECarrierG38 R s) = 1 + fderiv ℝ (B.KEG38 O R s) x := by
  set H := B.weightedHomeoEG38 O R s with hH
  have hTfun : (H : ECarrierG38 R s → ECarrierG38 R s) = fun y => y + B.KEG38 O R s y :=
    funext (B.weightedHomeoEG38_eq_add_KE O R s)
  have hT : ∀ y, HasFDerivAt (H : ECarrierG38 R s → ECarrierG38 R s)
      (1 + fderiv ℝ (B.KEG38 O R s) y) y := by
    intro y
    rw [hTfun]
    exact (hasFDerivAt_id y).add (B.differentiableAt_KEG38 O R s y).hasFDerivAt
  have hS : ∀ y, HasFDerivAt (H.symm : ECarrierG38 R s → ECarrierG38 R s)
      (fderiv ℝ (H.symm : ECarrierG38 R s → ECarrierG38 R s) y) y := fun y =>
    ((B.analytic_weightedHomeoEG38_symm O R s y trivial).differentiableAt).hasFDerivAt
  set g := fderiv ℝ (H.symm : ECarrierG38 R s → ECarrierG38 R s) (H x) with hg
  have hSx : H.symm (H x) = x := H.symm_apply_apply x
  have h1 : HasFDerivAt ((H.symm : ECarrierG38 R s → ECarrierG38 R s) ∘ (H : ECarrierG38 R s → ECarrierG38 R s))
      (g.comp (1 + fderiv ℝ (B.KEG38 O R s) x)) x :=
    (hS (H x)).comp x (hT x)
  have h1' : (H.symm : ECarrierG38 R s → ECarrierG38 R s) ∘ (H : ECarrierG38 R s → ECarrierG38 R s) = id :=
    funext H.symm_apply_apply
  rw [h1'] at h1
  have hl : g.comp (1 + fderiv ℝ (B.KEG38 O R s) x) = ContinuousLinearMap.id ℝ _ :=
    h1.unique (hasFDerivAt_id x)
  have h2 : HasFDerivAt ((H : ECarrierG38 R s → ECarrierG38 R s) ∘ (H.symm : ECarrierG38 R s → ECarrierG38 R s))
      ((1 + fderiv ℝ (B.KEG38 O R s) x).comp g) (H x) := by
    have hT' : HasFDerivAt (H : ECarrierG38 R s → ECarrierG38 R s)
        (1 + fderiv ℝ (B.KEG38 O R s) x) (H.symm (H x)) := by rw [hSx]; exact hT x
    exact hT'.comp (H x) (hS (H x))
  have h2' : (H : ECarrierG38 R s → ECarrierG38 R s) ∘ (H.symm : ECarrierG38 R s → ECarrierG38 R s) = id :=
    funext H.apply_symm_apply
  rw [h2'] at h2
  have hr : (1 + fderiv ℝ (B.KEG38 O R s) x).comp g = ContinuousLinearMap.id ℝ _ :=
    h2.unique (hasFDerivAt_id _)
  exact ⟨ContinuousLinearEquiv.equivOfInverse (1 + fderiv ℝ (B.KEG38 O R s) x) g
    (fun v => by simpa using congrArg (fun L => L v) hl)
    (fun v => by simpa using congrArg (fun L => L v) hr), rfl⟩

/-- **W09.01-W09.05 (existence and convergence).** For `z ∈ E_s` and `x = T⁻¹ z`, there are
`x_N ∈ P_N E_s` with `P_N T(x_N) = P_N z` for all large `N`, and `x_N → x` in `E_s`. -/
theorem exists_galerkin_branchG38 (z : ECarrierG38 R s) :
    ∃ xN : ℕ → ECarrierG38 R s,
      Tendsto xN atTop (𝓝 ((B.weightedHomeoEG38 O R s).symm z)) ∧
      ∀ᶠ N in atTop, B.GalerkinSol38 N (eCoeG38 R s z) (eCoeG38 R s (xN N)) := by
  set H := B.weightedHomeoEG38 O R s with hH
  set x := H.symm z with hx
  obtain ⟨e, he⟩ := B.exists_equiv_DTG38 O R s x
  have hz : x + B.KEG38 O R s x = z := by
    rw [← B.weightedHomeoEG38_eq_add_KE O R s x]
    exact H.apply_symm_apply z
  obtain ⟨xN, hlim, hsol⟩ := galerkin_newton_W09 (projEG38 R s) (norm_projEG38_le R s)
    (projEG38_idem R s) (B.KEG38 O R s) (B.differentiableAt_KEG38 O R s) x
    (B.continuousAt_fderiv_KEG38 O R s x) e he (tendsto_projEG38 R s x)
    (B.tendsto_tail_DKEG38 O R s x)
  refine ⟨xN, hlim, ?_⟩
  filter_upwards [hsol] with N ⟨hP, hE⟩
  rw [hz] at hE
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · have := congrArg (fun w => eCoeG38 R s w n) hP
    simp only [eCoe38_projEG38, hn, ite_false] at this
    exact this.symm
  · have := congrArg (fun w => eCoeG38 R s w n) hE
    simp only [eAdd_applyG38, eCoe38_projEG38, hn, ite_true, eCoe_KEG38] at this
    have h2 : eCoeG38 R s (xN N) n + (B.T (eCoeG38 R s (xN N)) n - eCoeG38 R s (xN N) n) =
        eCoeG38 R s z n := this
    rw [add_sub_cancel] at h2
    exact h2

/-- **W09 (`D:lem:localinverse`), conditional on `B`, `O`.**  For `z ∈ E_s` (`x = T⁻¹ z`):
(1) there are `x_N ∈ P_N E_s` with `P_N T(x_N) = P_N z` for all large `N` and `x_N → x` in `E_s`;
(2) for every `Rad` there is `N₀` such that for `N ≥ N₀` any solution `y ∈ P_N h⁰` of
`P_N T(y) = P_N z` of `h²`-norm `≤ Rad` agrees with `x_N`, whenever `x_N` also lies in that `h²`
ball (`x_N = ι w` for some `w ∈ h²`, `‖w‖ ≤ Rad`). -/
theorem W09_localGalerkinInverseG (z : ECarrierG38 R s) :
    ∃ xN : ℕ → ECarrierG38 R s,
      Tendsto xN atTop (𝓝 ((B.weightedHomeoEG38 O R s).symm z)) ∧
      (∀ᶠ N in atTop, B.GalerkinSol38 N (eCoeG38 R s z) (eCoeG38 R s (xN N))) ∧
      ∀ Rad : ℝ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ y w : H2_38, ‖y‖ ≤ Rad → ‖w‖ ≤ Rad →
        B.GalerkinSol38 N (eCoeG38 R s z) (carrierCoe38 (((1 + 1 : ℕ)) : ℝ) y) →
        carrierCoe38 (((1 + 1 : ℕ)) : ℝ) w = eCoeG38 R s (xN N) →
        B.GalerkinSol38 N (eCoeG38 R s z) (eCoeG38 R s (xN N)) →
        carrierCoe38 (((1 + 1 : ℕ)) : ℝ) y = eCoeG38 R s (xN N) := by
  obtain ⟨xN, hlim, hsol⟩ := B.exists_galerkin_branchG38 O R s z
  refine ⟨xN, hlim, hsol, fun Rad => ?_⟩
  obtain ⟨N₀, hN₀⟩ := B.galerkinSol_unique_W09 O Rad
  refine ⟨N₀, fun N hN y w hy hw hsy hwe hsx => ?_⟩
  rw [← hwe] at hsx ⊢
  exact hN₀ N hN _ y w hy hw hsy hsx

include O in
/-- **W09 (`D:lem:localinverse`), final form, conditional on `B`, `O`.**  For `z ∈ E_s` and
`x = T⁻¹ z`: there are `x_N ∈ P_N E_s` such that
(1) `P_N T(x_N) = P_N z` for all large `N`;
(2) `x_N → x` in `E_s`;
(3) for every `Rad` larger than the `h²`-norm of `x`, for all large `N` every solution
`y ∈ P_N h⁰` of `P_N T(y) = P_N z` with `‖y‖_{h²} ≤ Rad` equals `x_N`.
(`x_N → x` in `E_s` implies `‖x_N‖_{h²} < Rad` eventually, so the "common ball" of v2 is automatic.) -/
theorem W09_localGalerkinInverse_ballG (z : ECarrierG38 R s) :
    ∃ xN : ℕ → ECarrierG38 R s,
      Tendsto xN atTop (𝓝 ((B.weightedHomeoEG38 O R s).symm z)) ∧
      (∀ᶠ N in atTop, B.GalerkinSol38 N (eCoeG38 R s z) (eCoeG38 R s (xN N))) ∧
      ∀ Rad : ℝ, ‖eToSobG38 R s (((1 + 1 : ℕ)) : ℝ) ((B.weightedHomeoEG38 O R s).symm z)‖ < Rad →
        ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ y : H2_38, ‖y‖ ≤ Rad →
          B.GalerkinSol38 N (eCoeG38 R s z) (carrierCoe38 (((1 + 1 : ℕ)) : ℝ) y) →
          carrierCoe38 (((1 + 1 : ℕ)) : ℝ) y = eCoeG38 R s (xN N) := by
  obtain ⟨xN, hlim, hsol, huniq⟩ := B.W09_localGalerkinInverseG O R s z
  refine ⟨xN, hlim, hsol, fun Rad hR => ?_⟩
  have hc : Tendsto (fun N => eToSobG38 R s (((1 + 1 : ℕ)) : ℝ) (xN N)) atTop
      (𝓝 (eToSobG38 R s (((1 + 1 : ℕ)) : ℝ) ((B.weightedHomeoEG38 O R s).symm z))) :=
    ((continuous_eToSobG38 R s (((1 + 1 : ℕ)) : ℝ)).tendsto _).comp hlim
  have hnorm : ∀ᶠ N in atTop, ‖eToSobG38 R s (((1 + 1 : ℕ)) : ℝ) (xN N)‖ < Rad :=
    (continuous_norm.tendsto _ |>.comp hc).eventually (gt_mem_nhds hR)
  obtain ⟨N₀, hN₀⟩ := huniq Rad
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hnorm.and hsol)
  refine ⟨max N₀ N₁, fun N hN y hy hsy => ?_⟩
  obtain ⟨hw, hsx⟩ := hN₁ N (le_trans (le_max_right _ _) hN)
  exact hN₀ N (le_trans (le_max_left _ _) hN) y (eToSobG38 R s (((1 + 1 : ℕ)) : ℝ) (xN N)) hy hw.le hsy
    (carrierCoe_eToSobG38 R s _ _) hsx


end BirkhoffInput38

end NlsGge.Birkhoff
