import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_002Global

/-! LLFP-A-002, the contact characterization of the domain of `H_{ε,L}^{(2)}` (converse part).

`ChamberData u β s h` states that, for every total-momentum sector `M`, the relative-coordinate
slice `β M` of `u` on the collision-free chamber `0 < x₂ - x₁ < L` is an `H²(0,L)` function
(derivative representatives `s M = β M'`, `h M = β M''`) with the Fourier coefficients of `u`, with
matching traces `β M (0+) = β M (L-)`, and with finite total `H²(chamber)` norm.
`ContactCondition` is `(∂_{x₂}-∂_{x₁})ψ|_{x₂=x₁+0} = ε ψ|_{x₂=x₁+0}` in these coordinates. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory Set intervalIntegral
open scoped InnerProductSpace ComplexConjugate Real

namespace LiebLiniger.FixedPeriod.A002
open LLFP.A009Reuse LiebLiniger.FixedPeriod.A009

variable (L : ℝ) [Fact (0 < L)]

/-- Sector data of a two-particle vector on the open collision-free chamber `0 < x₂ - x₁ < L`.
The slice `β M (r) = ∫₀^L u(x, x + r) e^{-i K_M x} dx` has Fourier coefficients
`coef u (M - n, n)`; `s M`, `h M` are its first and second derivative representatives. -/
structure ChamberData (u : PhysicalTwoParticleL2 L) (β s h : ℤ → ℝ → ℂ) : Prop where
  h2 : ∀ M, IsH2Rep L (β M) (s M) (h M)
  coeff : ∀ M n, sc L (β M) n = coef L u (M - n, n)
  matching : ∀ M, β M L = β M 0
  summable_beta : Summable fun M : ℤ =>
    (1 + freq L M ^ 2 + freq L M ^ 4) * ∫ r in (0 : ℝ)..L, ‖β M r‖ ^ 2
  summable_s : Summable fun M : ℤ => (1 + freq L M ^ 2) * ∫ r in (0 : ℝ)..L, ‖s M r‖ ^ 2
  summable_h : Summable fun M : ℤ => ∫ r in (0 : ℝ)..L, ‖h M r‖ ^ 2

/-- `(∂_{x₂} - ∂_{x₁}) ψ|_{x₂ = x₁ + 0} = ε ψ|_{x₂ = x₁ + 0}`: in the coordinates
`(x₁, r = x₂ - x₁)` and total momentum `K_M`, `∂_{x₂} - ∂_{x₁} = 2∂_r - iK_M`. -/
def ContactCondition (ε : ℝ) (β s : ℤ → ℝ → ℂ) : Prop :=
  ∀ M, 2 * s M 0 - Complex.I * (freq L M : ℂ) * β M 0 = (ε : ℂ) * β M 0

theorem lap_coeff_sq_bound (a b c : ℂ) (K : ℝ) :
    ‖-2 * a + (2 * Complex.I * (K : ℂ)) * b + ((K : ℂ) ^ 2) * c‖ ^ 2 ≤
      16 * ‖a‖ ^ 2 + 16 * K ^ 2 * ‖b‖ ^ 2 + 2 * K ^ 4 * ‖c‖ ^ 2 := by
  have h1 := norm_sq_add_le' (-2 * a + (2 * Complex.I * (K : ℂ)) * b) (((K : ℂ) ^ 2) * c)
  have h2 := norm_sq_add_le' (-2 * a) ((2 * Complex.I * (K : ℂ)) * b)
  have e1 : ‖-2 * a‖ ^ 2 = 4 * ‖a‖ ^ 2 := by
    rw [norm_mul, mul_pow]; norm_num
  have e2 : ‖(2 * Complex.I * (K : ℂ)) * b‖ ^ 2 = 4 * K ^ 2 * ‖b‖ ^ 2 := by
    rw [norm_mul, mul_pow, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
    rw [mul_pow, mul_pow, sq_abs]; norm_num
  have e3 : ‖((K : ℂ) ^ 2) * c‖ ^ 2 = K ^ 4 * ‖c‖ ^ 2 := by
    rw [norm_mul, mul_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, ← pow_mul]
    have h4 : |K| ^ (2 * 2) = K ^ 4 := by rw [pow_mul, sq_abs]; ring
    rw [h4]
  rw [e1, e2] at h2
  rw [e3] at h1
  nlinarith

theorem mem_domain_of_chamber (ε : ℝ) {u : PhysicalTwoParticleL2 L} (hus : IsSymmetric L u)
    {β s h : ℤ → ℝ → ℂ} (hC : ChamberData L u β s h) (hcon : ContactCondition L ε β s) :
    ∃ hu : u ∈ (hamOp L ε).domain, ∀ M n, coef L (hamOp L ε ⟨u, hu⟩) (M - n, n) =
      sc L (lap L M (β M) (s M) (h M)) n := by
  have hL : 0 < L := Fact.out
  have hu' := (isSymmetric_iff L u).1 hus
  have hsym : ∀ M n, sc L (β M) (M - n) = sc L (β M) n := by
    intro M n
    rw [hC.coeff, hC.coeff]
    have := hu' (M - n, n)
    simpa [Prod.swap] using this
  have hsc := fun M => sector_converse hL ε (hC.h2 M) (hC.matching M) (hsym M) (hcon M)
  have hPars := fun M => sector_parseval L hL (hC.h2 M) (hC.matching M)
  have hIb : ∀ M, 0 ≤ ∫ r in (0 : ℝ)..L, ‖β M r‖ ^ 2 := fun M =>
    intervalIntegral.integral_nonneg hL.le (fun r _ => by positivity)
  have hIs : ∀ M, 0 ≤ ∫ r in (0 : ℝ)..L, ‖s M r‖ ^ 2 := fun M =>
    intervalIntegral.integral_nonneg hL.le (fun r _ => by positivity)
  have hIh : ∀ M, 0 ≤ ∫ r in (0 : ℝ)..L, ‖h M r‖ ^ 2 := fun M =>
    intervalIntegral.integral_nonneg hL.le (fun r _ => by positivity)
  have hK2 : ∀ M, 0 ≤ freq L M ^ 2 := fun M => sq_nonneg _
  have hK4 : ∀ M, 0 ≤ freq L M ^ 4 := fun M => by positivity
  have hLi : 0 ≤ L⁻¹ := inv_nonneg.mpr hL.le
  -- the three sector sums and their global summability
  have hAb : Summable fun M => L⁻¹ * ∫ r in (0 : ℝ)..L, ‖β M r‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun M => mul_nonneg hLi (hIb M)) (fun M => ?_)
      (hC.summable_beta.mul_left L⁻¹)
    refine mul_le_mul_of_nonneg_left ?_ hLi
    nlinarith [hIb M, hK2 M, hK4 M, mul_nonneg (hK2 M) (hIb M), mul_nonneg (hK4 M) (hIb M)]
  have hAb2 : Summable fun M => (freq L M) ^ 2 * (L⁻¹ * ∫ r in (0 : ℝ)..L, ‖β M r‖ ^ 2) := by
    refine Summable.of_nonneg_of_le
      (fun M => mul_nonneg (hK2 M) (mul_nonneg hLi (hIb M))) (fun M => ?_)
      (hC.summable_beta.mul_left L⁻¹)
    nlinarith [hIb M, hK2 M, hK4 M, mul_nonneg hLi (hIb M), mul_nonneg hLi (mul_nonneg (hK2 M) (hIb M)),
      mul_nonneg hLi (mul_nonneg (hK4 M) (hIb M))]
  have hAb4 : Summable fun M => (freq L M) ^ 4 * (L⁻¹ * ∫ r in (0 : ℝ)..L, ‖β M r‖ ^ 2) := by
    refine Summable.of_nonneg_of_le
      (fun M => mul_nonneg (hK4 M) (mul_nonneg hLi (hIb M))) (fun M => ?_)
      (hC.summable_beta.mul_left L⁻¹)
    nlinarith [hIb M, hK2 M, hK4 M, mul_nonneg hLi (hIb M), mul_nonneg hLi (mul_nonneg (hK2 M) (hIb M)),
      mul_nonneg hLi (mul_nonneg (hK4 M) (hIb M))]
  have hBs : Summable fun M => L⁻¹ * ∫ r in (0 : ℝ)..L, ‖s M r‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun M => mul_nonneg hLi (hIs M)) (fun M => ?_)
      (hC.summable_s.mul_left L⁻¹)
    refine mul_le_mul_of_nonneg_left ?_ hLi
    nlinarith [hIs M, hK2 M, mul_nonneg (hK2 M) (hIs M)]
  have hBs2 : Summable fun M => (freq L M) ^ 2 * (L⁻¹ * ∫ r in (0 : ℝ)..L, ‖s M r‖ ^ 2) := by
    refine Summable.of_nonneg_of_le
      (fun M => mul_nonneg (hK2 M) (mul_nonneg hLi (hIs M))) (fun M => ?_)
      (hC.summable_s.mul_left L⁻¹)
    nlinarith [hIs M, hK2 M, mul_nonneg hLi (hIs M), mul_nonneg hLi (mul_nonneg (hK2 M) (hIs M))]
  have hCh : Summable fun M => L⁻¹ * ∫ r in (0 : ℝ)..L, ‖h M r‖ ^ 2 := hC.summable_h.mul_left L⁻¹
  set fhat : ℤ × ℤ → ℂ := fun p =>
    (w2 L p : ℂ) * coef L u p + (2 * ε / L : ℂ) * trace L u (p.1 + p.2) with hfhat
  have htr : ∀ M, trace L u M = ∑' n, sc L (β M) n := by
    intro M; unfold trace; exact tsum_congr fun n => (hC.coeff M n).symm
  have hfsec : ∀ M n, fhat (M - n, n) = sc L (lap L M (β M) (s M) (h M)) n := by
    intro M n
    rw [(hsc M).2.2 n]
    simp only [hfhat, w2_sector, sub_add_cancel, htr M, ← hC.coeff M n]
  have hbd : ∀ M n, ‖fhat (M - n, n)‖ ^ 2 ≤ 16 * ‖sc L (h M) n‖ ^ 2 +
      16 * (freq L M) ^ 2 * ((freq L n) ^ 2 * ‖sc L (β M) n‖ ^ 2) +
      2 * (freq L M) ^ 4 * ‖sc L (β M) n‖ ^ 2 := by
    intro M n
    rw [hfsec, sc_lap_lin L ((hC.h2 M).β_int hL) ((hC.h2 M).s_int hL) ((hC.h2 M).h_int hL)]
    have := lap_coeff_sq_bound (sc L (h M) n) (sc L (s M) n) (sc L (β M) n) (freq L M)
    have hb2 : ‖sc L (s M) n‖ ^ 2 = (freq L n) ^ 2 * ‖sc L (β M) n‖ ^ 2 := by
      rw [sc_s hL (hC.h2 M) (hC.matching M) n, norm_sq_I_mul]
    rw [hb2] at this
    exact this
  have hHS : ∀ M, HasSum (fun n : ℤ => 16 * ‖sc L (h M) n‖ ^ 2 +
      16 * (freq L M) ^ 2 * ((freq L n) ^ 2 * ‖sc L (β M) n‖ ^ 2) +
      2 * (freq L M) ^ 4 * ‖sc L (β M) n‖ ^ 2)
      (16 * (L⁻¹ * ∫ r in (0 : ℝ)..L, ‖h M r‖ ^ 2) +
        16 * (freq L M) ^ 2 * (L⁻¹ * ∫ r in (0 : ℝ)..L, ‖s M r‖ ^ 2) +
        2 * (freq L M) ^ 4 * (L⁻¹ * ∫ r in (0 : ℝ)..L, ‖β M r‖ ^ 2)) := fun M =>
    (((hPars M).2.2.mul_left 16).add ((hPars M).2.1.mul_left (16 * (freq L M) ^ 2))).add
      ((hPars M).1.mul_left (2 * (freq L M) ^ 4))
  have hfib : ∀ M, Summable fun n : ℤ => ‖fhat (M - n, n)‖ ^ 2 := fun M =>
    Summable.of_nonneg_of_le (fun n => by positivity) (hbd M) (hHS M).summable
  have hsec : ∀ M, ∑' n : ℤ, ‖fhat (M - n, n)‖ ^ 2 ≤
      16 * (L⁻¹ * ∫ r in (0 : ℝ)..L, ‖h M r‖ ^ 2) +
        16 * ((freq L M) ^ 2 * (L⁻¹ * ∫ r in (0 : ℝ)..L, ‖s M r‖ ^ 2)) +
        2 * ((freq L M) ^ 4 * (L⁻¹ * ∫ r in (0 : ℝ)..L, ‖β M r‖ ^ 2)) := by
    intro M
    have := Summable.tsum_le_tsum (hbd M) (hfib M) (hHS M).summable
    rw [(hHS M).tsum_eq] at this
    linarith
  have hfsum : Summable fun p => ‖fhat p‖ ^ 2 := by
    refine summable_of_sector (fun p => by positivity) hfib ?_
    exact Summable.of_nonneg_of_le (fun M => tsum_nonneg fun n => by positivity) hsec
      (((hCh.mul_left 16).add (hBs2.mul_left 16)).add (hAb4.mul_left 2))
  -- H¹
  have hH1fib : ∀ M, Summable fun n : ℤ => w2 L (M - n, n) * ‖coef L u (M - n, n)‖ ^ 2 := by
    intro M
    have hb := (((hPars M).1.summable).mul_left (2 * (freq L M) ^ 2)).add
      (((hPars M).2.1.summable).mul_left 3)
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (w2_nonneg L _) (sq_nonneg _))
      (fun n => ?_) hb
    rw [w2_sector, ← hC.coeff M n]
    nlinarith [wt_le (L := L) M n, sq_nonneg ‖sc L (β M) n‖]
  have hH1sec : ∀ M, ∑' n : ℤ, w2 L (M - n, n) * ‖coef L u (M - n, n)‖ ^ 2 ≤
      2 * ((freq L M) ^ 2 * (L⁻¹ * ∫ r in (0 : ℝ)..L, ‖β M r‖ ^ 2)) +
        3 * (L⁻¹ * ∫ r in (0 : ℝ)..L, ‖s M r‖ ^ 2) := by
    intro M
    have hb := ((hPars M).1.mul_left (2 * (freq L M) ^ 2)).add ((hPars M).2.1.mul_left 3)
    have := Summable.tsum_le_tsum (f := fun n : ℤ => w2 L (M - n, n) * ‖coef L u (M - n, n)‖ ^ 2)
      (fun n => by
        rw [w2_sector, ← hC.coeff M n]
        nlinarith [wt_le (L := L) M n, sq_nonneg ‖sc L (β M) n‖]) (hH1fib M) hb.summable
    rw [hb.tsum_eq] at this
    linarith
  have hH1 : IsH1 L u := by
    refine summable_of_sector (fun p => mul_nonneg (w2_nonneg L p) (sq_nonneg _)) hH1fib ?_
    exact Summable.of_nonneg_of_le
      (fun M => tsum_nonneg fun n => mul_nonneg (w2_nonneg L _) (sq_nonneg _)) hH1sec
      ((hAb2.mul_left 2).add (hBs.mul_left 3))
  obtain ⟨f, hf⟩ := exists_vec_of_summable_sq L hfsum
  have hfs : IsSymmetric L f := (isSymmetric_iff L f).2 fun p => by
    rw [hf, hf]
    simp only [hfhat, w2_swap, hu' p, Prod.fst_swap, Prod.snd_swap, add_comm p.2 p.1]
  have hmode : ModeEq L ε u f := fun p => by rw [hf]
  have hmem : u ∈ (hamOp L ε).domain :=
    (mem_hamOp_domain_iff L ε u).2 ⟨hus, hH1, f, hfs, hmode⟩
  refine ⟨hmem, fun M n => ?_⟩
  have : hamOp L ε ⟨u, hmem⟩ = f := (hamOp_eq_iff L ε ⟨u, hmem⟩ f).2 ⟨hfs, hmode⟩
  rw [this, hf, hfsec]

end LiebLiniger.FixedPeriod.A002
