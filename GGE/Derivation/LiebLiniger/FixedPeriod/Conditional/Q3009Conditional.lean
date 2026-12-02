/-
CONDITIONAL `LLFP-Q3-009` (support-only, not rooted, no ledger credit): "Admissible actions give compact support in
fixed Sobolev topology".  Frozen source `handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex`
l.119-129: "Compactness in H follows from sum E_m<infty, ... Under (sp:eq:S) it is also compact in every fixed Sobolev
space, by the corresponding Birkhoff regularity."

Statement (node record): for each fixed `s >= 0`, if `E` satisfies the frozen admissibility condition
(`sum_m W(2 pi m/L) E_m/<m>^(3/2) < infty`, the Q1-023 form `E in admissibleActionSet c L` over
`CoefficientBounds c`), then `K_E = {Phi_L^{-1} z : |z_{-m}|^2 = E_m}` is contained and compact in `H^s(T_L)`.

`H^s(T_L)` is the space of `u in L^2(T_L)` whose orthonormal period-`L` Fourier coefficients
(`periodFourierCoefficient`, F0-020; `sum |u^_n|^2 = ||u||^2`) satisfy `sum (1+xi_n^2)^s |u^_n|^2 < infty`,
`xi_n = 2 pi n/L`, with norm `||u||_{H^s}^2 = sum (1+xi_n^2)^s |u^_n|^2`.  `LLFPSobolevCoords L s u` is the
`l^2` sequence `((1+xi_n^2)^(s/2) u^_n)_n` (so that `||u||_{H^s} = ||LLFPSobolevCoords L s u||_{l^2}`,
`LLFPSobolevCoords_hasSum_norm_sq`), and "compact in `H^s`" is compactness of the image in `l^2` (the coordinate
map is the isometric embedding `H^s -> l^2`).

Added hypothesis: the shared provider contract `hB : LLFPExtBirkhoffContract Phi` (EXT-BIRKHOFF stays OPEN).  It is
used ONLY through the BK5 field `hB.sobolev : LLFPBirkhoffSobolev Phi` (`mapsTo_inv`, `analytic_inv` at the integer
level `m = ceil s + 1`: `T^{-1} = F ∘ Phi^{-1}` maps `h^m` to itself continuously), which is exactly the source's
"by the corresponding Birkhoff regularity".  `LLFPQ3009_of_sobolev` takes BK5 alone.

Proof (the node's skeleton): (1) admissibility gives `sum <n>^(2m) E_{-n} < infty` (exact
`admissible_polynomial_moments`); (2) the weighted fiber `{x in h^m : <n>^(2m)|x_n|^2 = L E_{-n}}` is compact
(`Q3009Core`: F0-018 fiber compactness through the isometry `h^m -> l^2`); (3) its image under the continuous
`T^{-1}|_{h^m}` (BK5) is compact in `h^m`; (4) the real-order `H^s` coordinates of `K_E` are the image of that set under a
bounded reflected diagonal operator on `l^2` (`s <= m`).  The set of `H^s`-coordinates of `K_E` is shown to EQUAL
this compact image (both inclusions), so no closedness argument is needed.

Aux names `LLFPCond_aux_Q3009_*`.
-/
import LiebLiniger.FixedPeriod.Conditional.Q3009Core
import LiebLiniger.FixedPeriod.Conditional.F0019Conditional
import LiebLiniger.FixedPeriod.Spectral.RemainderBounds

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory
open NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.Birkhoff NlsGge.Sobolev38
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open LiebLiniger.FixedPeriod.Spectral NlsGge
open scoped ENNReal

/-! ### `H^s(T_L)` through orthonormal Fourier coefficients -/

/-- The Sobolev multiplier `(1 + xi_n^2)^(s/2)`, `xi_n = 2 pi n / L`. -/
def LLFPQ3009SobolevWeight (L s : ℝ) (n : ℤ) : ℝ :=
  (1 + (2 * Real.pi * (n : ℝ) / L) ^ 2) ^ (s / 2)

/-- The weighted orthonormal Fourier coefficients `((1+xi_n^2)^(s/2) u^_n)_n` of `u in L^2(T_L)`. -/
def LLFPSobolevSeq (L : ℝ) [Fact (0 < L)] (s : ℝ) (u : LLFPPeriodPhysicalL2 L) : ℤ → ℂ :=
  fun n => (LLFPQ3009SobolevWeight L s n : ℂ) * periodFourierCoefficient L u n

/-- `u in H^s(T_L)`: the weighted coefficients are square summable. -/
def LLFPIsInSobolev (L : ℝ) [Fact (0 < L)] (s : ℝ) (u : LLFPPeriodPhysicalL2 L) : Prop :=
  Memℓp (LLFPSobolevSeq L s u) 2

open Classical in
/-- The `H^s` coordinates in `l^2` (junk `0` off `H^s`, never used outside `H^s`). -/
def LLFPSobolevCoords (L : ℝ) [Fact (0 < L)] (s : ℝ) (u : LLFPPeriodPhysicalL2 L) :
    lp (fun _ : ℤ => ℂ) 2 :=
  if h : LLFPIsInSobolev L s u then ⟨LLFPSobolevSeq L s u, h⟩ else 0

/-- `K ⊆ H^s(T_L)` and `K` is compact for the `H^s` norm, i.e. its `H^s` coordinates are compact in `l^2`. -/
def LLFPIsCompactInSobolev (L : ℝ) [Fact (0 < L)] (s : ℝ) (K : Set (LLFPPeriodPhysicalL2 L)) : Prop :=
  (∀ u ∈ K, LLFPIsInSobolev L s u) ∧ IsCompact (LLFPSobolevCoords L s '' K)

theorem LLFPQ3009SobolevWeight_nonneg (L s : ℝ) (n : ℤ) : 0 ≤ LLFPQ3009SobolevWeight L s n :=
  Real.rpow_nonneg (by positivity) _

theorem LLFPQ3009SobolevWeight_sq (L s : ℝ) (n : ℤ) :
    LLFPQ3009SobolevWeight L s n ^ 2 = (1 + (2 * Real.pi * (n : ℝ) / L) ^ 2) ^ s := by
  unfold LLFPQ3009SobolevWeight
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  congr 1
  push_cast
  ring

/-- Sanity: on `H^s` the coordinate norm is the Sobolev norm, `||u||_{H^s}^2 = sum (1+xi_n^2)^s |u^_n|^2`. -/
theorem LLFPSobolevCoords_hasSum_norm_sq (L : ℝ) [Fact (0 < L)] (s : ℝ) (u : LLFPPeriodPhysicalL2 L)
    (hu : LLFPIsInSobolev L s u) :
    HasSum (fun n : ℤ => (1 + (2 * Real.pi * (n : ℝ) / L) ^ 2) ^ s * ‖periodFourierCoefficient L u n‖ ^ 2)
      (‖LLFPSobolevCoords L s u‖ ^ 2) := by
  have h := lp.hasSum_norm (p := (2 : ℝ≥0∞)) (by norm_num) (⟨LLFPSobolevSeq L s u, hu⟩ : lp (fun _ : ℤ => ℂ) 2)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  have hc : LLFPSobolevCoords L s u = ⟨LLFPSobolevSeq L s u, hu⟩ := by
    unfold LLFPSobolevCoords
    rw [dite_eq_left hu]
  rw [hc]
  convert h using 1
  funext n
  show _ = ‖(LLFPQ3009SobolevWeight L s n : ℂ) * periodFourierCoefficient L u n‖ ^ 2
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (LLFPQ3009SobolevWeight_nonneg L s n),
    mul_pow, LLFPQ3009SobolevWeight_sq]

/-- Sanity: `H^0 = L^2` isometrically (`s = 0`). -/
theorem LLFPSobolevCoords_zero_norm (L : ℝ) [Fact (0 < L)] (u : LLFPPeriodPhysicalL2 L) :
    LLFPIsInSobolev L 0 u ∧ ‖LLFPSobolevCoords L 0 u‖ = ‖u‖ := by
  have hw : ∀ n : ℤ, LLFPQ3009SobolevWeight L 0 n = 1 := by
    intro n
    simp [LLFPQ3009SobolevWeight]
  have hfun : LLFPSobolevSeq L 0 u = fun n => periodFourierCoefficient L u n := by
    funext n
    simp [LLFPSobolevSeq, hw]
  have hmem : LLFPIsInSobolev L 0 u := by
    unfold LLFPIsInSobolev
    rw [hfun, memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (hasSum_periodFourierCoefficient_sq L u).summable
  refine ⟨hmem, ?_⟩
  have h1 := LLFPSobolevCoords_hasSum_norm_sq L 0 u hmem
  simp only [Real.rpow_zero, one_mul] at h1
  have h2 := h1.unique (hasSum_periodFourierCoefficient_sq L u)
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2

/-! ### The period-`L` coefficients of `Phi_L^{-1} z` in terms of the BK5 inverse -/

section Coefficients

variable (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

theorem LLFPCond_aux_Q3009_seqInv_apply (q : PhysicalL2) :
    LLFPBirkhoffSeqInv Φ (Φ q : ℤ → ℂ) = (reflectedFourierL2 q : ℤ → ℂ) := by
  unfold LLFPBirkhoffSeqInv
  have hm : Memℓp (Φ q : ℤ → ℂ) 2 := (Φ q).2
  rw [dite_eq_left hm]
  have h : (⟨(Φ q : ℤ → ℂ), hm⟩ : LLFPBirkhoffCoordinates) = Φ q := rfl
  rw [h, Equiv.symm_apply_apply]

/-- `S_L (Phi_L^{-1} z) = Phi^{-1}(sqrt L z)`. -/
theorem LLFPCond_aux_Q3009_S_inv (z : LLFPBirkhoffCoordinates) :
    LLFPCond_aux_F6_S L (LLFPPeriodBirkhoffInv L Φ z) = Φ.symm ((Real.sqrt L : ℂ) • z) := by
  unfold LLFPPeriodBirkhoffInv LLFPCond_aux_F6_inv
  rw [LLFPCond_aux_F6_S_eq, LinearIsometryEquiv.apply_symm_apply, smul_smul,
    LLFPCond_aux_F6_sqrt_mul_c, one_smul]

/-- The orthonormal period-`L` Fourier coefficients of `u = Phi_L^{-1} z` are
`u^_n = - (T^{-1}(sqrt L z))_{-n} / sqrt L`, `T^{-1} = F ∘ Phi^{-1}` the sequence-side inverse of BK5. -/
theorem LLFPCond_aux_Q3009_coeff (z : LLFPBirkhoffCoordinates) (n : ℤ) :
    periodFourierCoefficient L (LLFPPeriodBirkhoffInv L Φ z) n =
      -(LLFPBirkhoffSeqInv Φ (((Real.sqrt L : ℂ) • z : LLFPBirkhoffCoordinates) : ℤ → ℂ)) (-n) /
        (Real.sqrt L : ℂ) := by
  have hq := LLFPCond_aux_Q3009_S_inv L Φ z
  have h1 : periodFourierCoefficient L (LLFPPeriodBirkhoffInv L Φ z) n =
      physicalFourier (Φ.symm ((Real.sqrt L : ℂ) • z)) n / (Real.sqrt L : ℂ) := by
    rw [← period_fourier_coefficient_scale L (LLFPPeriodBirkhoffInv L Φ z) n,
      ← periodPhysicalRescalingCLM_apply]
    change physicalFourier (LLFPCond_aux_F6_S L (LLFPPeriodBirkhoffInv L Φ z)) n / _ = _
    rw [hq]
  have h2 : (Φ (Φ.symm ((Real.sqrt L : ℂ) • z)) : LLFPBirkhoffCoordinates) = (Real.sqrt L : ℂ) • z :=
    Φ.apply_symm_apply _
  have h3 := LLFPCond_aux_Q3009_seqInv_apply Φ (Φ.symm ((Real.sqrt L : ℂ) • z))
  rw [h2] at h3
  rw [h1, h3, reflectedFourierL2_apply]
  simp only [reflectedFourier, neg_neg, neg_neg]

end Coefficients

/-! ### Admissibility gives the integer Sobolev moments -/

theorem LLFPCond_aux_Q3009_weight_nat (k : ℕ) (n : ℤ) :
    sobolevModeWeight (k : ℝ) n = (1 + (n : ℝ) ^ 2) ^ k := by
  unfold sobolevModeWeight japaneseBracket
  rw [Real.rpow_eq_pow, show (2 * (k : ℝ)) = ((2 * k : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, pow_mul,
    Real.sq_sqrt (by positivity)]

section Moments

variable (L : ℝ) [Fact (0 < L)]

theorem LLFPCond_aux_Q3009_moment_summable {c : ℕ → ℝ} (b : CoefficientBounds c) (E : ℤ → ℝ)
    (hE : E ∈ admissibleActionSet c L) (m : ℕ) :
    Summable (fun n : ℤ => sobolevModeWeight (m : ℝ) n * (L * E (-n))) := by
  have hL : 0 < L := Fact.out
  have hE0 : ∀ k, 0 ≤ E k := hE.1
  have hS := (fullWeightActionSum_ne_top_iff b L E hE.1).1 hE.2.ne
  have hpoly := admissible_polynomial_moments b L hL E hE0 hS (m : ℝ)
  set κ : ℝ := 1 + (L / (2 * Real.pi)) ^ 2 with hκ
  have hg : Summable (fun k : ℤ => (1 + (k : ℝ) ^ 2) ^ m * E k) := by
    refine (hpoly.mul_left (κ ^ m)).of_nonneg_of_le (fun k => mul_nonneg (by positivity) (hE0 k)) (fun k => ?_)
    rw [Real.rpow_natCast, ← mul_assoc, ← mul_pow]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ m) (hE0 k)
    have hpi := Real.pi_pos
    have hk : (k : ℝ) = (L / (2 * Real.pi)) * (2 * Real.pi * (k : ℝ) / L) := by
      field_simp
    set ξ : ℝ := 2 * Real.pi * (k : ℝ) / L
    set a : ℝ := L / (2 * Real.pi)
    rw [hk]
    nlinarith [sq_nonneg ξ, sq_nonneg a, sq_nonneg (a * ξ)]
  have hg' := ((Equiv.neg ℤ).summable_iff.2 hg).mul_left L
  refine hg'.congr (fun n => ?_)
  rw [LLFPCond_aux_Q3009_weight_nat]
  simp only [Function.comp_apply, Equiv.neg_apply, Int.cast_neg, neg_sq]
  ring

end Moments

/-! ### The bounded multiplier -/

section Multiplier

/-- `d_n = - (1+xi_n^2)^(s/2) / (sqrt L <n>^m)`: `(1+xi_n^2)^(s/2) u^_n = d_n (J_m T^{-1}(sqrt L z))_{-n}`. -/
def LLFPCond_aux_Q3009_d (L s : ℝ) (m : ℕ) (n : ℤ) : ℂ :=
  Complex.ofReal (-(LLFPQ3009SobolevWeight L s n / (Real.sqrt L * Real.sqrt (sobolevModeWeight (m : ℝ) n))))

/-- The uniform bound `C = (1 + (2 pi / L)^2)^(m/2) / sqrt L`. -/
def LLFPCond_aux_Q3009_C (L : ℝ) (m : ℕ) : ℝ :=
  (1 + (2 * Real.pi / L) ^ 2) ^ ((m : ℝ) / 2) / Real.sqrt L

theorem LLFPCond_aux_Q3009_C_nonneg (L : ℝ) (m : ℕ) : 0 ≤ LLFPCond_aux_Q3009_C L m :=
  div_nonneg (Real.rpow_nonneg (by positivity) _) (Real.sqrt_nonneg _)

theorem LLFPCond_aux_Q3009_sqrt_weight (m : ℕ) (n : ℤ) :
    Real.sqrt (sobolevModeWeight (m : ℝ) n) = (1 + (n : ℝ) ^ 2) ^ ((m : ℝ) / 2) := by
  rw [LLFPCond_aux_Q3009_weight_nat, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity)]
  congr 1
  ring

theorem LLFPCond_aux_Q3009_d_bound (L : ℝ) (hL : 0 < L) (s : ℝ) (m : ℕ) (hsm : s ≤ (m : ℝ)) (n : ℤ) :
    ‖LLFPCond_aux_Q3009_d L s m n‖ ≤ LLFPCond_aux_Q3009_C L m := by
  have hsqL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  have hsw : 0 < Real.sqrt (sobolevModeWeight (m : ℝ) n) :=
    Real.sqrt_pos.mpr ((sobolevModeWeightPositive (m : ℝ)).out n)
  have hwt := LLFPQ3009SobolevWeight_nonneg L s n
  have hn : 0 < 1 + (n : ℝ) ^ 2 := by positivity
  set a : ℝ := 2 * Real.pi / L with ha
  have hξ : 2 * Real.pi * (n : ℝ) / L = a * (n : ℝ) := by rw [ha]; ring
  have h2 : 1 + (2 * Real.pi * (n : ℝ) / L) ^ 2 ≤ (1 + a ^ 2) * (1 + (n : ℝ) ^ 2) := by
    rw [hξ]
    nlinarith [sq_nonneg a, sq_nonneg (n : ℝ), sq_nonneg (a * (n : ℝ))]
  have h1 : LLFPQ3009SobolevWeight L s n ≤ (1 + (2 * Real.pi * (n : ℝ) / L) ^ 2) ^ ((m : ℝ) / 2) := by
    unfold LLFPQ3009SobolevWeight
    exact Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg (2 * Real.pi * (n : ℝ) / L)])
      (by linarith)
  have h3 : (1 + (2 * Real.pi * (n : ℝ) / L) ^ 2) ^ ((m : ℝ) / 2) ≤
      ((1 + a ^ 2) * (1 + (n : ℝ) ^ 2)) ^ ((m : ℝ) / 2) :=
    Real.rpow_le_rpow (by positivity) h2 (by positivity)
  have h4 : ((1 + a ^ 2) * (1 + (n : ℝ) ^ 2)) ^ ((m : ℝ) / 2) =
      (1 + a ^ 2) ^ ((m : ℝ) / 2) * (1 + (n : ℝ) ^ 2) ^ ((m : ℝ) / 2) :=
    Real.mul_rpow (by positivity) hn.le
  have h5 := LLFPCond_aux_Q3009_sqrt_weight m n
  have hmain : LLFPQ3009SobolevWeight L s n ≤
      (1 + a ^ 2) ^ ((m : ℝ) / 2) * Real.sqrt (sobolevModeWeight (m : ℝ) n) := by
    rw [h5, ← h4]
    exact h1.trans h3
  unfold LLFPCond_aux_Q3009_d LLFPCond_aux_Q3009_C
  rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
  rw [mul_comm (Real.sqrt L), ← div_div]
  refine div_le_div_of_nonneg_right ?_ hsqL.le
  rw [div_le_iff₀ hsw]
  exact hmain

end Multiplier

/-! ### Main theorem -/

section Main

variable (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- The equality `(1+xi_n^2)^(s/2) u^_n = d_n (J_m T^{-1}(sqrt L z))_{-n}` for `u = Phi_L^{-1} z`, whenever the
integer-level carrier element `x` has coordinates `sqrt L z`. -/
theorem LLFPCond_aux_Q3009_seq_eq (s : ℝ) (m : ℕ)
    (hmaps : ∀ x ∈ seqSobolev38 (m : ℝ), LLFPBirkhoffSeqInv Φ x ∈ seqSobolev38 (m : ℝ))
    (C : ℝ) (hC : 0 ≤ C) (hd : ∀ n, ‖LLFPCond_aux_Q3009_d L s m n‖ ≤ C)
    (z : LLFPBirkhoffCoordinates) (x : SobolevCarrier38 (m : ℝ))
    (hx : carrierCoe38 (m : ℝ) x = (((Real.sqrt L : ℂ) • z : LLFPBirkhoffCoordinates) : ℤ → ℂ)) (n : ℤ) :
    LLFPSobolevSeq L s (LLFPPeriodBirkhoffInv L Φ z) n =
      LLFPCond_aux_Q3009_diagRefl (LLFPCond_aux_Q3009_d L s m) C hC hd
        (LLFPCond_aux_Q3009_J (m : ℝ)
          (carrierMap38 (m : ℝ) (m : ℝ) (LLFPBirkhoffSeqInv Φ) hmaps x)) n := by
  have hL : 0 < L := Fact.out
  rw [LLFPCond_aux_Q3009_diagRefl_apply, LLFPCond_aux_Q3009_J_apply, carrierMap38_coe, hx]
  unfold LLFPSobolevSeq
  rw [LLFPCond_aux_Q3009_coeff, sobolevModeWeight_neg]
  have h1 : (Real.sqrt L : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hL).ne'
  have h2 : (Real.sqrt (sobolevModeWeight (m : ℝ) n) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr ((sobolevModeWeightPositive (m : ℝ)).out n)).ne'
  unfold LLFPCond_aux_Q3009_d
  push_cast
  field_simp

/-- **`LLFP-Q3-009`, CONDITIONAL on BK5 of `LLFP-EXT-BIRKHOFF`** (the Sobolev field alone).  For every `s >= 0` and every
admissible action sequence `E` (`E in admissibleActionSet c L`, i.e. `E >= 0` and
`sum_m W(2 pi m/L) E_m/<m>^(3/2) < infty` for a coefficient sequence `c` with `c_- <= c_j <= c_+`), the torus
`K_E = {Phi_L^{-1} z : |z_{-m}|^2 = E_m for all m}` is contained in `H^s(T_L)` and compact in the `H^s` norm. -/
theorem LLFPQ3009_of_sobolev (hS : LLFPBirkhoffSobolev Φ) {c : ℕ → ℝ} (b : CoefficientBounds c) (E : ℤ → ℝ)
    (hE : E ∈ admissibleActionSet c L) (s : ℝ) (_hs : 0 ≤ s) :
    LLFPIsCompactInSobolev L s (LLFPActionTorus L Φ E) := by
  have hL : 0 < L := Fact.out
  have hsqL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  have hE0 : ∀ k, 0 ≤ E k := hE.1
  set m : ℕ := ⌈s⌉₊ + 1 with hmdef
  have hm1 : 1 ≤ m := Nat.le_add_left 1 _
  have hsm : s ≤ (m : ℝ) := by
    have := Nat.le_ceil s
    rw [hmdef]
    push_cast
    linarith
  have hmaps := hS.mapsTo_inv m hm1
  have hC := LLFPCond_aux_Q3009_C_nonneg L m
  have hd := LLFPCond_aux_Q3009_d_bound L hL s m hsm
  set I : ℤ → ℝ := fun n => sobolevModeWeight (m : ℝ) n * (L * E (-n)) with hIdef
  have hI : Summable I := LLFPCond_aux_Q3009_moment_summable L b E hE m
  set D : Set (SobolevCarrier38 (m : ℝ)) :=
    {x | ∀ n, sobolevModeWeight (m : ℝ) n * ‖carrierCoe38 (m : ℝ) x n‖ ^ 2 = I n} with hDdef
  have hD : IsCompact D := LLFPCond_aux_Q3009_fiber_compact (m : ℝ) I hI
  set Ψ := carrierMap38 (m : ℝ) (m : ℝ) (LLFPBirkhoffSeqInv Φ) hmaps with hΨdef
  have hΨ : Continuous Ψ := continuousOn_univ.mp (hS.analytic_inv m hm1).continuousOn
  set Λ : SobolevCarrier38 (m : ℝ) → lp (fun _ : ℤ => ℂ) 2 := fun x =>
    LLFPCond_aux_Q3009_diagRefl (LLFPCond_aux_Q3009_d L s m) (LLFPCond_aux_Q3009_C L m) hC hd
      (LLFPCond_aux_Q3009_J (m : ℝ) x) with hΛdef
  have hΛ : Continuous Λ :=
    (LLFPCond_aux_Q3009_diagRefl (LLFPCond_aux_Q3009_d L s m) (LLFPCond_aux_Q3009_C L m) hC hd).continuous.comp
      (LLFPCond_aux_Q3009_J_isometry (m : ℝ)).continuous
  -- the coordinates of `Phi_L^{-1} z` are `Λ (Ψ x)` whenever `x` has coordinates `sqrt L z`
  have key : ∀ (z : LLFPBirkhoffCoordinates) (x : SobolevCarrier38 (m : ℝ)),
      carrierCoe38 (m : ℝ) x = (((Real.sqrt L : ℂ) • z : LLFPBirkhoffCoordinates) : ℤ → ℂ) →
      LLFPIsInSobolev L s (LLFPPeriodBirkhoffInv L Φ z) ∧
        LLFPSobolevCoords L s (LLFPPeriodBirkhoffInv L Φ z) = Λ (Ψ x) := by
    intro z x hx
    have hfun : LLFPSobolevSeq L s (LLFPPeriodBirkhoffInv L Φ z) = ⇑(Λ (Ψ x)) :=
      funext (LLFPCond_aux_Q3009_seq_eq L Φ s m hmaps _ hC hd z x hx)
    have hmem : LLFPIsInSobolev L s (LLFPPeriodBirkhoffInv L Φ z) := by
      unfold LLFPIsInSobolev
      rw [hfun]
      exact lp.memℓp _
    refine ⟨hmem, ?_⟩
    unfold LLFPSobolevCoords
    rw [dite_eq_left hmem]
    exact lp.ext hfun
  -- from a point of the torus to a point of the weighted fiber
  have build : ∀ z : LLFPBirkhoffCoordinates, (∀ k : ℤ, ‖(z : ℤ → ℂ) (-k)‖ ^ 2 = E k) →
      ∃ x ∈ D, carrierCoe38 (m : ℝ) x = (((Real.sqrt L : ℂ) • z : LLFPBirkhoffCoordinates) : ℤ → ℂ) := by
    intro z hz
    have hynorm : ∀ n : ℤ, ‖(((Real.sqrt L : ℂ) • z : LLFPBirkhoffCoordinates) : ℤ → ℂ) n‖ ^ 2 =
        L * E (-n) := by
      intro n
      have h := hz (-n)
      rw [neg_neg] at h
      simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hsqL.le, mul_pow, Real.sq_sqrt hL.le]
      rw [h]
    have hy : (((Real.sqrt L : ℂ) • z : LLFPBirkhoffCoordinates) : ℤ → ℂ) ∈ seqSobolev38 (m : ℝ) := by
      rw [mem_seqSobolev38_iff]
      refine hI.congr (fun n => ?_)
      change sobolevModeWeight (m : ℝ) n * (L * E (-n)) = _
      rw [hynorm]
      rfl
    refine ⟨carrierMk38 (m : ℝ) _ hy, fun n => ?_, rfl⟩
    rw [carrierCoe38_mk, hynorm]
  have himg : LLFPSobolevCoords L s '' LLFPActionTorus L Φ E = (fun x => Λ (Ψ x)) '' D := by
    ext v
    constructor
    · rintro ⟨u, ⟨z, hz, rfl⟩, rfl⟩
      obtain ⟨x, hxD, hx⟩ := build z hz
      exact ⟨x, hxD, ((key z x hx).2).symm⟩
    · rintro ⟨x, hxD, rfl⟩
      have hx0 : carrierCoe38 (m : ℝ) x ∈ seqSobolev38 0 :=
        seqSobolev38_natCast_mono (carrierCoe38_mem (m : ℝ) x)
      set y0 : LLFPBirkhoffCoordinates := seqToLp38 (carrierCoe38 (m : ℝ) x) hx0 with hy0
      have hxnorm : ∀ n : ℤ, ‖carrierCoe38 (m : ℝ) x n‖ ^ 2 = L * E (-n) := by
        intro n
        have h := hxD n
        rw [hIdef] at h
        exact mul_left_cancel₀ ((sobolevModeWeightPositive (m : ℝ)).out n).ne' h
      set z : LLFPBirkhoffCoordinates := ((Real.sqrt L)⁻¹ : ℂ) • y0 with hzdef
      have hsz : ((Real.sqrt L : ℂ) • z : LLFPBirkhoffCoordinates) = y0 := by
        rw [hzdef, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hsqL.ne'), one_smul]
      have hzt : ∀ k : ℤ, ‖(z : ℤ → ℂ) (-k)‖ ^ 2 = E k := by
        intro k
        have h := hxnorm (-k)
        rw [neg_neg] at h
        have h' : ((Real.sqrt L : ℝ) ^ 2) * ‖(z : ℤ → ℂ) (-k)‖ ^ 2 = L * E k := by
          have := congrArg (fun w : LLFPBirkhoffCoordinates => ‖(w : ℤ → ℂ) (-k)‖ ^ 2) hsz
          simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg hsqL.le, mul_pow] at this
          rw [this]
          exact h
        rw [Real.sq_sqrt hL.le] at h'
        exact mul_left_cancel₀ hL.ne' h'
      have hx' : carrierCoe38 (m : ℝ) x =
          (((Real.sqrt L : ℂ) • z : LLFPBirkhoffCoordinates) : ℤ → ℂ) := by
        rw [hsz]
        rfl
      exact ⟨LLFPPeriodBirkhoffInv L Φ z, ⟨z, hzt, rfl⟩, (key z x hx').2⟩
  refine ⟨?_, ?_⟩
  · rintro u ⟨z, hz, rfl⟩
    obtain ⟨x, _, hx⟩ := build z hz
    exact (key z x hx).1
  · rw [himg]
    exact hD.image (hΛ.comp hΨ)

/-- **`LLFP-Q3-009`, CONDITIONAL on `LLFP-EXT-BIRKHOFF`** (shared contract `hB`; used only through its BK5 field
`hB.sobolev`): for each fixed `s >= 0` and admissible `E`, `K_E` is contained and compact in `H^s(T_L)`. -/
theorem LLFPQ3009_conditional (hB : LLFPExtBirkhoffContract Φ) {c : ℕ → ℝ} (b : CoefficientBounds c)
    (E : ℤ → ℝ) (hE : E ∈ admissibleActionSet c L) (s : ℝ) (hs : 0 ≤ s) :
    LLFPIsCompactInSobolev L s (LLFPActionTorus L Φ E) :=
  LLFPQ3009_of_sobolev L Φ hB.sobolev b E hE s hs

/-- The "smooth support" form (source: "support in every fixed Sobolev class"): for every `s >= 0` simultaneously. -/
theorem LLFPQ3009_conditional_forall (hB : LLFPExtBirkhoffContract Φ) {c : ℕ → ℝ} (b : CoefficientBounds c)
    (E : ℤ → ℝ) (hE : E ∈ admissibleActionSet c L) :
    ∀ s : ℝ, 0 ≤ s → LLFPIsCompactInSobolev L s (LLFPActionTorus L Φ E) :=
  fun s hs => LLFPQ3009_conditional L Φ hB b E hE s hs

end Main

end LiebLiniger.FixedPeriod.Conditional
