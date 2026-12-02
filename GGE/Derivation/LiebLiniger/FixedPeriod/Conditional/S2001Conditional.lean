/-
CONDITIONAL `LLFP-S2-001` (support-only, not rooted, no ledger credit; providers EXT-BIRKHOFF / NLS-UNIT stay OPEN):
"Obtain a smooth classical field from polynomial action moments".  Frozen source
`handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex` l.402-414 (`sp:prop:minimizer`, first
sentence of the classical input) and the atomic record `LLFP-S2-001`:

  For every nonnegative `E` with all polynomial action moments finite, the inverse Birkhoff field
  `u_E = Phi_L^{-1}(z)`, `|z_{-m}|^2 = E_m`, belongs to every Sobolev space on `T_L`, and hence is smooth.
  Changing the chosen phases leaves the spectral data unchanged under the retained Birkhoff interface.

Carriers.  `Phi_L = LLFPBirkhoffPeriodMap L Phi` (F0-006), `Phi_L^{-1} = LLFPCond_aux_F6_inv L Phi`, one unit-period
`Phi` with `LLFPExtBirkhoffContract Phi` throughout.  The chosen phases are `theta : Z -> R`,
`z_{-m} = sqrt(E_m) exp(i theta_m)` (`LLFPS2001Coords`).  `H^s(T_L)` is `LLFPS2001IsInSobolev` (`S2001Fourier`).

Contract fields used (see `S2001.NOTES.md`):
* smoothness and Sobolev membership: BK5 `sobolev.mapsTo_inv` ONLY (`T^{-1} = F Phi^{-1}` maps `h^m` into `h^m` at the
  integer levels `m >= 1`), as in Q3-009;
* phase independence of the spectral data: BK1, BK3, BK6 through F0-017 (whole `LLFPExtBirkhoffContract`);
* the action formula `I_{-m}(u_E) = E_m`: BK6.
The moment hypothesis is the node's `hMom`; the S4-006 implication admissible => moments is a separate (exact)
theorem `admissible_polynomial_moments` and is used only in `LLFPS2001_conditional_of_admissible`.

Aux names `LLFPCond_aux_S2001_*`.
-/
import LiebLiniger.FixedPeriod.Conditional.S2001Fourier
import LiebLiniger.FixedPeriod.Conditional.F0017Conditional
import LiebLiniger.FixedPeriod.Spectral.FullWeight

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Filter Topology
open NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.Birkhoff NlsGge.Sobolev38
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open LiebLiniger.FixedPeriod.Conditional.F0007Chain
open scoped ENNReal ContDiff

/-! ### The period-`L` Fourier coefficients of `Phi_L^{-1} z` through the sequence-side inverse of BK5 -/

section Coefficients

variable (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

theorem LLFPCond_aux_S2001_seqInv_apply (q : PhysicalL2) :
    LLFPBirkhoffSeqInv Φ (Φ q : ℤ → ℂ) = (reflectedFourierL2 q : ℤ → ℂ) := by
  unfold LLFPBirkhoffSeqInv
  have hm : Memℓp (Φ q : ℤ → ℂ) 2 := (Φ q).2
  rw [dite_eq_left hm]
  have h : (⟨(Φ q : ℤ → ℂ), hm⟩ : LLFPBirkhoffCoordinates) = Φ q := rfl
  rw [h, Equiv.symm_apply_apply]

/-- `S_L (Phi_L^{-1} z) = Phi^{-1}(sqrt L z)`. -/
theorem LLFPCond_aux_S2001_S_inv (z : LLFPBirkhoffCoordinates) :
    LLFPCond_aux_F6_S L (LLFPCond_aux_F6_inv L Φ z) = Φ.symm ((Real.sqrt L : ℂ) • z) := by
  unfold LLFPCond_aux_F6_inv
  rw [LLFPCond_aux_F6_S_eq, LinearIsometryEquiv.apply_symm_apply, smul_smul,
    LLFPCond_aux_F6_sqrt_mul_c, one_smul]

/-- The orthonormal period-`L` Fourier coefficients of `u = Phi_L^{-1} z` are
`u^_n = - (T^{-1}(sqrt L z))_{-n} / sqrt L`, `T^{-1} = F ∘ Phi^{-1}` the sequence-side inverse of BK5. -/
theorem LLFPCond_aux_S2001_coeff (z : LLFPBirkhoffCoordinates) (n : ℤ) :
    periodFourierCoefficient L (LLFPCond_aux_F6_inv L Φ z) n =
      -(LLFPBirkhoffSeqInv Φ (((Real.sqrt L : ℂ) • z : LLFPBirkhoffCoordinates) : ℤ → ℂ)) (-n) /
        (Real.sqrt L : ℂ) := by
  have hq := LLFPCond_aux_S2001_S_inv L Φ z
  have h1 : periodFourierCoefficient L (LLFPCond_aux_F6_inv L Φ z) n =
      physicalFourier (Φ.symm ((Real.sqrt L : ℂ) • z)) n / (Real.sqrt L : ℂ) := by
    rw [← period_fourier_coefficient_scale L (LLFPCond_aux_F6_inv L Φ z) n,
      ← periodPhysicalRescalingCLM_apply]
    change physicalFourier (LLFPCond_aux_F6_S L (LLFPCond_aux_F6_inv L Φ z)) n / _ = _
    rw [hq]
  have h2 : (Φ (Φ.symm ((Real.sqrt L : ℂ) • z)) : LLFPBirkhoffCoordinates) = (Real.sqrt L : ℂ) • z :=
    Φ.apply_symm_apply _
  have h3 := LLFPCond_aux_S2001_seqInv_apply Φ (Φ.symm ((Real.sqrt L : ℂ) • z))
  rw [h2] at h3
  rw [h1, h3, reflectedFourierL2_apply]
  simp only [reflectedFourier, neg_neg, neg_neg]

end Coefficients

/-! ### Integer Sobolev carriers -/

theorem LLFPCond_aux_S2001_weight_nat (k : ℕ) (n : ℤ) :
    sobolevModeWeight (k : ℝ) n = (1 + (n : ℝ) ^ 2) ^ k := by
  unfold sobolevModeWeight japaneseBracket
  rw [Real.rpow_eq_pow, show (2 * (k : ℝ)) = ((2 * k : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, pow_mul,
    Real.sq_sqrt (by positivity)]

theorem LLFPCond_aux_S2001_mem_seqSobolev_iff (m : ℕ) (x : ℤ → ℂ) :
    x ∈ seqSobolev38 (m : ℝ) ↔ Summable (fun n : ℤ => (1 + (n : ℝ) ^ 2) ^ m * ‖x n‖ ^ 2) := by
  unfold seqSobolev38
  change Memℓp (weightedCoordinates (sobolevModeWeight (m : ℝ)) x) 2 ↔ _
  rw [LLFPCond_aux_S2001_memℓp_two_iff]
  have hw : ∀ n, 0 ≤ sobolevModeWeight (m : ℝ) n := fun n => ((sobolevModeWeightPositive (m : ℝ)).out n).le
  refine summable_congr (fun n => ?_)
  rw [weightedCoordinates_norm_sq _ hw, LLFPCond_aux_S2001_weight_nat]

/-- **BK5 consumption.**  If the Birkhoff coordinates `z in ell^2` have finite integer moments
`sum (1+n^2)^m |z_n|^2`, then so does `Phi_L^{-1} z` in its orthonormal period-`L` Fourier coefficients.  Only
`LLFPBirkhoffSobolev.mapsTo_inv` (at the level `m + 1 >= 1`) is used. -/
theorem LLFPS2001_intMoments_of_bk5 (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)
    (hS : LLFPBirkhoffSobolev Φ) (z : LLFPBirkhoffCoordinates)
    (hz : ∀ m : ℕ, Summable (fun n : ℤ => (1 + (n : ℝ) ^ 2) ^ m * ‖(z : ℤ → ℂ) n‖ ^ 2)) (m : ℕ) :
    Summable (fun n : ℤ => (1 + (n : ℝ) ^ 2) ^ m *
      ‖periodFourierCoefficient L (LLFPCond_aux_F6_inv L Φ z) n‖ ^ 2) := by
  have hL : 0 < L := Fact.out
  have hsq : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  set x : ℤ → ℂ := (((Real.sqrt L : ℂ) • z : LLFPBirkhoffCoordinates) : ℤ → ℂ) with hxdef
  have hx : x ∈ seqSobolev38 (((m + 1 : ℕ)) : ℝ) := by
    rw [LLFPCond_aux_S2001_mem_seqSobolev_iff]
    refine ((hz (m + 1)).mul_left L).congr (fun n => ?_)
    have hxn : ‖x n‖ ^ 2 = L * ‖(z : ℤ → ℂ) n‖ ^ 2 := by
      rw [hxdef]
      show ‖(Real.sqrt L : ℂ) * (z : ℤ → ℂ) n‖ ^ 2 = _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsq, mul_pow, Real.sq_sqrt hL.le]
    rw [hxn]
    ring
  have hy := hS.mapsTo_inv (m + 1) (Nat.succ_pos m) x hx
  rw [LLFPCond_aux_S2001_mem_seqSobolev_iff] at hy
  have hy' := ((Equiv.neg ℤ).summable_iff.2 hy).mul_left (1 / L)
  refine hy'.of_nonneg_of_le (fun n => mul_nonneg (by positivity) (sq_nonneg _)) (fun n => ?_)
  have hc : ‖periodFourierCoefficient L (LLFPCond_aux_F6_inv L Φ z) n‖ ^ 2 =
      ‖(LLFPBirkhoffSeqInv Φ x) (-n)‖ ^ 2 / L := by
    rw [LLFPCond_aux_S2001_coeff, norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsq,
      div_pow, Real.sq_sqrt hL.le]
  rw [hc]
  simp only [Function.comp_apply, Equiv.neg_apply, Int.cast_neg, neg_sq]
  have hb : (1 + (n : ℝ) ^ 2) ^ m ≤ (1 + (n : ℝ) ^ 2) ^ (m + 1) :=
    pow_le_pow_right₀ (by nlinarith [sq_nonneg (n : ℝ)]) (Nat.le_succ m)
  have hnn : 0 ≤ ‖(LLFPBirkhoffSeqInv Φ x) (-n)‖ ^ 2 := sq_nonneg _
  calc (1 + (n : ℝ) ^ 2) ^ m * (‖(LLFPBirkhoffSeqInv Φ x) (-n)‖ ^ 2 / L)
      = (1 / L) * ((1 + (n : ℝ) ^ 2) ^ m * ‖(LLFPBirkhoffSeqInv Φ x) (-n)‖ ^ 2) := by ring
    _ ≤ (1 / L) * ((1 + (n : ℝ) ^ 2) ^ (m + 1) * ‖(LLFPBirkhoffSeqInv Φ x) (-n)‖ ^ 2) := by
        gcongr

/-- **`LLFP-S2-001`, the Birkhoff-regularity step, CONDITIONAL on BK5 alone**: `Phi_L^{-1} z` of a coordinate sequence
with all integer moments finite lies in every `H^s(T_L)`, `s >= 0`, and is the class of a smooth `L`-periodic function. -/
theorem LLFPS2001_of_sobolev (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)
    (hS : LLFPBirkhoffSobolev Φ) (z : LLFPBirkhoffCoordinates)
    (hz : ∀ m : ℕ, Summable (fun n : ℤ => (1 + (n : ℝ) ^ 2) ^ m * ‖(z : ℤ → ℂ) n‖ ^ 2)) :
    (∀ s : ℝ, 0 ≤ s → LLFPS2001IsInSobolev L s (LLFPCond_aux_F6_inv L Φ z)) ∧
    ∃ U : ℝ → ℂ, ContDiff ℝ ∞ U ∧ ∃ hper : Function.Periodic U L,
      ((LLFPCond_aux_F6_inv L Φ z : LLFPPeriodPhysicalL2 L) : AddCircle L → ℂ) =ᵐ[(volume : Measure (AddCircle L))]
        hper.lift :=
  ⟨LLFPS2001_sobolev_of_intMoments L _ (LLFPS2001_intMoments_of_bk5 L Φ hS z hz),
    LLFPS2001_smooth_of_intMoments L _ (LLFPS2001_intMoments_of_bk5 L Φ hS z hz)⟩

/-! ### The action/phase coordinates and the inverse Birkhoff field `u_E` -/

/-- The Birkhoff coordinates with `|z_{-m}|^2 = E_m` and chosen phases `theta_m`: `z_{-m} = sqrt(E_m) e^{i theta_m}`,
i.e. `z_n = sqrt(E_{-n}) exp(i theta_{-n})`. -/
def LLFPS2001Coords (E θ : ℤ → ℝ) : ℤ → ℂ :=
  fun n => (Real.sqrt (E (-n)) : ℂ) * Complex.exp ((θ (-n) : ℂ) * Complex.I)

open Classical in
/-- The inverse Birkhoff field `u_E = Phi_L^{-1}(z)`, `z_{-m} = sqrt(E_m) e^{i theta_m}`.  Junk value `0` when the
coordinate sequence is not in `ell^2` (never used: the theorems prove `Memℓp` from the moment hypothesis). -/
def LLFPS2001InverseBirkhoff (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates) (E θ : ℤ → ℝ) :
    LLFPPeriodPhysicalL2 L :=
  if h : Memℓp (LLFPS2001Coords E θ) 2 then LLFPCond_aux_F6_inv L Φ ⟨LLFPS2001Coords E θ, h⟩ else 0

theorem LLFPCond_aux_S2001_coords_norm_sq (E θ : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m) (n : ℤ) :
    ‖LLFPS2001Coords E θ n‖ ^ 2 = E (-n) := by
  unfold LLFPS2001Coords
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    Complex.norm_exp_ofReal_mul_I, mul_one, Real.sq_sqrt (hE _)]

theorem LLFPS2001_hMom_zero {L : ℝ} {E : ℤ → ℝ}
    (hMom : ∀ s : ℝ, 0 ≤ s → Summable (fun m : ℤ => (1 + (2 * Real.pi * (m : ℝ) / L) ^ 2) ^ s * E m)) :
    Summable E := by
  simpa using hMom 0 le_rfl

theorem LLFPCond_aux_S2001_coords_mem (E θ : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m) (hs : Summable E) :
    Memℓp (LLFPS2001Coords E θ) 2 := by
  rw [LLFPCond_aux_S2001_memℓp_two_iff]
  have h := (Equiv.neg ℤ).summable_iff.2 hs
  refine h.congr (fun n => ?_)
  rw [LLFPCond_aux_S2001_coords_norm_sq E θ hE]
  rfl

theorem LLFPCond_aux_S2001_coords_moments (L : ℝ) [Fact (0 < L)] (E θ : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hMom : ∀ s : ℝ, 0 ≤ s → Summable (fun m : ℤ => (1 + (2 * Real.pi * (m : ℝ) / L) ^ 2) ^ s * E m))
    (m : ℕ) :
    Summable (fun n : ℤ => (1 + (n : ℝ) ^ 2) ^ m * ‖LLFPS2001Coords E θ n‖ ^ 2) := by
  have hL : 0 < L := Fact.out
  have h1 : Summable (fun k : ℤ => (1 + (k : ℝ) ^ 2) ^ m * E k) := by
    have h := hMom (m : ℝ) (Nat.cast_nonneg m)
    simp only [Real.rpow_natCast] at h
    refine (h.mul_left ((1 + (L / (2 * Real.pi)) ^ 2) ^ m)).of_nonneg_of_le
      (fun k => mul_nonneg (by positivity) (hE k)) (fun k => ?_)
    calc (1 + (k : ℝ) ^ 2) ^ m * E k
        ≤ ((1 + (L / (2 * Real.pi)) ^ 2) ^ m * (1 + (2 * Real.pi * (k : ℝ) / L) ^ 2) ^ m) * E k :=
          mul_le_mul_of_nonneg_right (LLFPCond_aux_S2001_n_le L hL m k) (hE k)
      _ = _ := by ring
  have h2 := (Equiv.neg ℤ).summable_iff.2 h1
  refine h2.congr (fun n => ?_)
  rw [LLFPCond_aux_S2001_coords_norm_sq E θ hE]
  simp only [Function.comp_apply, Equiv.neg_apply, Int.cast_neg, neg_sq]

theorem LLFPS2001_inverseBirkhoff_eq (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)
    (E θ : ℤ → ℝ) (h : Memℓp (LLFPS2001Coords E θ) 2) :
    LLFPS2001InverseBirkhoff L Φ E θ = LLFPCond_aux_F6_inv L Φ ⟨LLFPS2001Coords E θ, h⟩ := by
  unfold LLFPS2001InverseBirkhoff
  simp only [h, dite_true]

/-! ### Headline -/

/-- **`LLFP-S2-001`, CONDITIONAL on `LLFP-EXT-BIRKHOFF` (whole contract; smoothness part uses BK5 only).**
For `L > 0`, every unit-period `Phi` with `LLFPExtBirkhoffContract Phi`, every nonnegative `E : Z -> R` with all
polynomial action moments `sum_m (1 + (2 pi m / L)^2)^s E_m` finite (`s >= 0`) and every choice of phases
`theta : Z -> R`: the inverse Birkhoff field `u_E = Phi_L^{-1}(z)`, `z_{-m} = sqrt(E_m) e^{i theta_m}`,

1. belongs to `H^s(T_L)` for every `s >= 0`;
2. is smooth: it is a.e. equal to the function induced on the circle by a `C^infty` `L`-periodic `U : R -> C`;
3. has the actions `I_{-m}(u_E) = E_m` (BK6) and its spectral data -- the entire discriminant, the height `v` and the
   gap actions -- do not depend on the chosen phases. -/
theorem LLFPS2001_conditional (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)
    (hB : LLFPExtBirkhoffContract Φ) (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hMom : ∀ s : ℝ, 0 ≤ s → Summable (fun m : ℤ => (1 + (2 * Real.pi * (m : ℝ) / L) ^ 2) ^ s * E m))
    (θ : ℤ → ℝ) :
    (∀ s : ℝ, 0 ≤ s → LLFPS2001IsInSobolev L s (LLFPS2001InverseBirkhoff L Φ E θ)) ∧
    (∃ U : ℝ → ℂ, ContDiff ℝ ∞ U ∧ ∃ hper : Function.Periodic U L,
      ((LLFPS2001InverseBirkhoff L Φ E θ : LLFPPeriodPhysicalL2 L) : AddCircle L → ℂ) =ᵐ[(volume : Measure (AddCircle L))]
        hper.lift) ∧
    (∀ n : ℤ, periodGapAction L (LLFPS2001InverseBirkhoff L Φ E θ) n = E (-n)) ∧
    (∀ θ' : ℤ → ℝ,
      (∀ ζ : ℂ, periodRawDiscriminant L (LLFPS2001InverseBirkhoff L Φ E θ) ζ =
        periodRawDiscriminant L (LLFPS2001InverseBirkhoff L Φ E θ') ζ) ∧
      (∀ x : ℝ, rescaledPeriodHeight L (LLFPS2001InverseBirkhoff L Φ E θ) x =
        rescaledPeriodHeight L (LLFPS2001InverseBirkhoff L Φ E θ') x) ∧
      (∀ n : ℤ, periodGapAction L (LLFPS2001InverseBirkhoff L Φ E θ) n =
        periodGapAction L (LLFPS2001InverseBirkhoff L Φ E θ') n)) := by
  have hmem : ∀ θ : ℤ → ℝ, Memℓp (LLFPS2001Coords E θ) 2 := fun θ =>
    LLFPCond_aux_S2001_coords_mem E θ hE (LLFPS2001_hMom_zero hMom)
  -- the action formula, for every phase choice
  have hact : ∀ (θ : ℤ → ℝ) (n : ℤ), periodGapAction L (LLFPS2001InverseBirkhoff L Φ E θ) n = E (-n) := by
    intro θ n
    rw [LLFPS2001_inverseBirkhoff_eq L Φ E θ (hmem θ), ← F0017.gapAction_eq_normSq L hB,
      LLFPCond_aux_F6_right_inv]
    exact LLFPCond_aux_S2001_coords_norm_sq E θ hE n
  refine ⟨?_, ?_, hact θ, fun θ' => ?_⟩
  · rw [LLFPS2001_inverseBirkhoff_eq L Φ E θ (hmem θ)]
    exact (LLFPS2001_of_sobolev L Φ hB.sobolev ⟨LLFPS2001Coords E θ, hmem θ⟩
      (LLFPCond_aux_S2001_coords_moments L E θ hE hMom)).1
  · rw [LLFPS2001_inverseBirkhoff_eq L Φ E θ (hmem θ)]
    exact (LLFPS2001_of_sobolev L Φ hB.sobolev ⟨LLFPS2001Coords E θ, hmem θ⟩
      (LLFPCond_aux_S2001_coords_moments L E θ hE hMom)).2
  · have hac : ∀ n, periodGapAction L (LLFPS2001InverseBirkhoff L Φ E θ) n =
        periodGapAction L (LLFPS2001InverseBirkhoff L Φ E θ') n := fun n => by rw [hact θ n, hact θ' n]
    have hdisc : ∀ ζ : ℂ, periodRawDiscriminant L (LLFPS2001InverseBirkhoff L Φ E θ) ζ =
        periodRawDiscriminant L (LLFPS2001InverseBirkhoff L Φ E θ') ζ :=
      (F0017.LLFPF0017_conditional L Φ hB _ _).2 hac
    refine ⟨hdisc, fun x => ?_, hac⟩
    unfold rescaledPeriodHeight rescaledPeriodHalfTrace
    rw [hdisc (x : ℂ)]

/-- The same, with the node's admissibility hypothesis (the Q1-023 form `E in admissibleActionSet c L` over
`CoefficientBounds c`) in place of the polynomial moments: S4-006 `admissible_polynomial_moments`. -/
theorem LLFPS2001_conditional_of_admissible (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)
    (hB : LLFPExtBirkhoffContract Φ) {c : ℕ → ℝ} (b : NlsGge.CoefficientBounds c) (E : ℤ → ℝ)
    (hE0 : ∀ m, 0 ≤ E m)
    (hE : Summable (fun m : ℤ => NlsGge.Weights.weight c (2 * Real.pi * (m : ℝ) / L) * E m /
      (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ)))
    (θ : ℤ → ℝ) :
    (∀ s : ℝ, 0 ≤ s → LLFPS2001IsInSobolev L s (LLFPS2001InverseBirkhoff L Φ E θ)) ∧
    (∃ U : ℝ → ℂ, ContDiff ℝ ∞ U ∧ ∃ hper : Function.Periodic U L,
      ((LLFPS2001InverseBirkhoff L Φ E θ : LLFPPeriodPhysicalL2 L) : AddCircle L → ℂ) =ᵐ[(volume : Measure (AddCircle L))]
        hper.lift) :=
  have h := LLFPS2001_conditional L Φ hB E hE0
    (fun s _ => LiebLiniger.FixedPeriod.Spectral.admissible_polynomial_moments b L Fact.out E hE0 hE s) θ
  ⟨h.1, h.2.1⟩

/-! ### Bridge to the repo's smooth-field carrier `smoothPeriodL2` (F0-007 chain) -/

/-- A class that is a.e. the circle function of a smooth `L`-periodic `U` is `smoothPeriodL2 L U`. -/
theorem LLFPS2001_eq_smoothPeriodL2 (L : ℝ) [Fact (0 < L)] (u : LLFPPeriodPhysicalL2 L) (U : ℝ → ℂ)
    (hU : ContDiff ℝ ∞ U) (hper : Function.Periodic U L)
    (h : (u : AddCircle L → ℂ) =ᵐ[(volume : Measure (AddCircle L))] hper.lift) :
    u = smoothPeriodL2 L U hU hper := by
  apply Lp.ext
  have h2 := smoothPeriodL2_coeFn L U hU hper
  have h3 : AddCircle.liftIoc L 0 U = hper.lift := by
    funext x
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [hper.lift_coe]
    exact LLFPCond_aux_F7_liftIoc_coe L U hper t
  rw [h3] at h2
  exact h.trans h2.symm

/-- `u_E` is `smoothPeriodL2 L U` for a smooth `L`-periodic `U` (the smooth classical field of the node). -/
theorem LLFPS2001_conditional_smoothPeriodL2 (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)
    (hB : LLFPExtBirkhoffContract Φ) (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hMom : ∀ s : ℝ, 0 ≤ s → Summable (fun m : ℤ => (1 + (2 * Real.pi * (m : ℝ) / L) ^ 2) ^ s * E m))
    (θ : ℤ → ℝ) :
    ∃ (U : ℝ → ℂ) (hU : ContDiff ℝ ∞ U) (hper : Function.Periodic U L),
      LLFPS2001InverseBirkhoff L Φ E θ = smoothPeriodL2 L U hU hper := by
  obtain ⟨U, hU, hper, h⟩ := (LLFPS2001_conditional L Φ hB E hE hMom θ).2.1
  exact ⟨U, hU, hper, LLFPS2001_eq_smoothPeriodL2 L _ U hU hper h⟩

end LiebLiniger.FixedPeriod.Conditional
