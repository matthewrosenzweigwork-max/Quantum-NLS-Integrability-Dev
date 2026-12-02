import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_002Characterization

/-! LLFP-A-002, necessity: every vector of the domain of `H_{ε,L}^{(2)}` is symmetric, has `H²`
sector profiles on the open collision-free chamber with matching traces, finite total `H²(chamber)`
norm, satisfies the contact condition `(∂_{x₂}-∂_{x₁})ψ|_{x₂=x₁+0} = εψ|_{x₂=x₁+0}`, and `Hψ`
is the free Laplacian of the chamber profiles. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory Set intervalIntegral
open scoped InnerProductSpace ComplexConjugate Real

namespace LiebLiniger.FixedPeriod.A002
open LLFP.A009Reuse LiebLiniger.FixedPeriod.A009

variable (L : ℝ) [Fact (0 < L)]

omit [Fact (0 < L)] in
theorem hhat_sq_le (M : ℤ) (c fh : ℤ → ℂ) (n : ℤ) :
    ‖hhat L M c fh n‖ ^ 2 ≤ (1 / 2) * ‖fh n‖ ^ 2 + (freq L M) ^ 4 * ‖c n‖ ^ 2 +
      4 * (freq L M) ^ 2 * ((freq L n) ^ 2 * ‖c n‖ ^ 2) := by
  have e : ‖hhat L M c fh n‖ ^ 2 =
      ‖-(fh n) + (((freq L M) ^ 2 - 2 * freq L M * freq L n : ℝ) : ℂ) * c n‖ ^ 2 / 4 := by
    unfold hhat; rw [norm_div, div_pow]; norm_num
  rw [e]
  have h1 := norm_sq_add_le' (-(fh n))
    ((((freq L M) ^ 2 - 2 * freq L M * freq L n : ℝ) : ℂ) * c n)
  rw [norm_neg, norm_sq_real_mul] at h1
  have h3 : ((freq L M) ^ 2 - 2 * freq L M * freq L n) ^ 2 ≤
      2 * (freq L M) ^ 4 + 8 * (freq L M) ^ 2 * (freq L n) ^ 2 := by
    nlinarith [sq_nonneg ((freq L M) ^ 2 + 2 * freq L M * freq L n)]
  have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖c n‖)
  nlinarith [h1, h4, sq_nonneg ‖fh n‖]

theorem weighted_bound {K a b ch E F : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hF : 0 ≤ F)
    (hch : ch ≤ 1 / 2 * F + K ^ 4 * a + 4 * K ^ 2 * b)
    (h1 : K ^ 2 / 2 * a ≤ E) (hbE : b ≤ E) (h4 : K ^ 4 * a ≤ 4 * F) (h5 : K ^ 2 * b ≤ 5 / 2 * F) :
    (1 + K ^ 2 + K ^ 4) * a ≤ a + 2 * E + 4 * F ∧ (1 + K ^ 2) * b ≤ E + 5 / 2 * F ∧
      ch ≤ 15 * F := by
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

theorem chamber_of_modeEq {ε : ℝ} (hε : 0 ≤ ε) {u f : PhysicalTwoParticleL2 L}
    (hus : IsSymmetric L u) (hH1 : IsH1 L u) (hmf : ModeEq L ε u f) :
    ∃ β s h : ℤ → ℝ → ℂ, ChamberData L u β s h ∧ ContactCondition L ε β s ∧
      ∀ M n, coef L f (M - n, n) = sc L (lap L M (β M) (s M) (h M)) n := by
  have hL : 0 < L := Fact.out
  have hu' := (isSymmetric_iff L u).1 hus
  have hseq : ∀ M n : ℤ, (wt L M n : ℂ) * coef L u (M - n, n) +
      (2 * ε / L : ℂ) * ∑' m : ℤ, coef L u (M - m, m) = coef L f (M - n, n) := by
    intro M n
    have := hmf (M - n, n)
    simp only [w2_sector, sub_add_cancel] at this
    exact this.symm
  have hex : ∀ M : ℤ, ∃ β s h : ℝ → ℂ, IsH2Rep L β s h ∧ β L = β 0 ∧
      (∀ n, sc L β n = coef L u (M - n, n)) ∧
      2 * s 0 - Complex.I * (freq L M : ℂ) * β 0 = (ε : ℂ) * β 0 ∧
      (∀ n, sc L (lap L M β s h) n = coef L f (M - n, n)) ∧
      HasSum (fun n => ‖coef L u (M - n, n)‖ ^ 2) (L⁻¹ * ∫ x in (0 : ℝ)..L, ‖β x‖ ^ 2) ∧
      HasSum (fun n => (freq L n) ^ 2 * ‖coef L u (M - n, n)‖ ^ 2)
        (L⁻¹ * ∫ x in (0 : ℝ)..L, ‖s x‖ ^ 2) ∧
      HasSum (fun n => ‖hhat L M (fun n => coef L u (M - n, n))
        (fun n => coef L f (M - n, n)) n‖ ^ 2) (L⁻¹ * ∫ x in (0 : ℝ)..L, ‖h x‖ ^ 2) := by
    intro M
    refine sector_forward hL ε M (c := fun n => coef L u (M - n, n))
      (fh := fun n => coef L f (M - n, n)) ?_ ?_ ?_ ?_ (hseq M)
    · intro n; have := hu' (M - n, n); simpa [Prod.swap] using this
    · exact summable_sec_freq_sq L hH1 M
    · exact summable_sec_sq L u M
    · exact summable_sec_sq L f M
  choose β s h H hb hcoef hcon hlap hA hB hCh using hex
  -- global sector sums
  have hsa : Summable fun M : ℤ => ∑' n : ℤ, ‖coef L u (M - n, n)‖ ^ 2 :=
    summable_sector_sum (summable_sq_coef L u)
  have hsE : Summable fun M : ℤ => ∑' n : ℤ, wt L M n * ‖coef L u (M - n, n)‖ ^ 2 := by
    have := summable_sector_sum (g := fun p => w2 L p * ‖coef L u p‖ ^ 2) hH1
    simpa only [w2_sector] using this
  have hsF : Summable fun M : ℤ => ∑' n : ℤ, ‖coef L f (M - n, n)‖ ^ 2 :=
    summable_sector_sum (summable_sq_coef L f)
  -- per-sector estimates
  have hbound : ∀ M : ℤ,
      (1 + freq L M ^ 2 + freq L M ^ 4) * ∫ x in (0 : ℝ)..L, ‖β M x‖ ^ 2 ≤
        L * (∑' n : ℤ, ‖coef L u (M - n, n)‖ ^ 2 +
          2 * ∑' n : ℤ, wt L M n * ‖coef L u (M - n, n)‖ ^ 2 +
          4 * ∑' n : ℤ, ‖coef L f (M - n, n)‖ ^ 2) ∧
      (1 + freq L M ^ 2) * ∫ x in (0 : ℝ)..L, ‖s M x‖ ^ 2 ≤
        L * (∑' n : ℤ, wt L M n * ‖coef L u (M - n, n)‖ ^ 2 +
          5 / 2 * ∑' n : ℤ, ‖coef L f (M - n, n)‖ ^ 2) ∧
      ∫ x in (0 : ℝ)..L, ‖h M x‖ ^ 2 ≤ L * (15 * ∑' n : ℤ, ‖coef L f (M - n, n)‖ ^ 2) := by
    intro M
    set c : ℤ → ℂ := fun n => coef L u (M - n, n) with hc
    set fh : ℤ → ℂ := fun n => coef L f (M - n, n) with hfh
    have hc0 : Summable fun n => ‖c n‖ ^ 2 := summable_sec_sq L u M
    have hc1 : Summable fun n => (freq L n) ^ 2 * ‖c n‖ ^ 2 := summable_sec_freq_sq L hH1 M
    have hf0 : Summable fun n => ‖fh n‖ ^ 2 := summable_sec_sq L f M
    have hsw := summable_wt_mul M hc1 hc0
    have ha : 0 ≤ ∑' n, ‖c n‖ ^ 2 := tsum_nonneg fun n => sq_nonneg _
    have hb' : 0 ≤ ∑' n, (freq L n) ^ 2 * ‖c n‖ ^ 2 := tsum_nonneg fun n => by positivity
    have hF : 0 ≤ ∑' n, ‖fh n‖ ^ 2 := tsum_nonneg fun n => sq_nonneg _
    have hE : 0 ≤ ∑' n, wt L M n * ‖c n‖ ^ 2 :=
      tsum_nonneg fun n => mul_nonneg (wt_nonneg M n) (sq_nonneg _)
    have hKa : (freq L M) ^ 2 / 2 * ∑' n, ‖c n‖ ^ 2 ≤ ∑' n, wt L M n * ‖c n‖ ^ 2 := by
      rw [← tsum_mul_left]
      exact Summable.tsum_le_tsum
        (fun n => mul_le_mul_of_nonneg_right (wt_ge_half M n) (sq_nonneg _))
        (hc0.mul_left _) hsw
    have hbE : ∑' n, (freq L n) ^ 2 * ‖c n‖ ^ 2 ≤ ∑' n, wt L M n * ‖c n‖ ^ 2 :=
      Summable.tsum_le_tsum
        (fun n => mul_le_mul_of_nonneg_right (freq_sq_le_wt M n) (sq_nonneg _)) hc1 hsw
    have hen : ∀ lam : ℝ, 0 < lam → ∑' n, wt L M n * ‖c n‖ ^ 2 ≤
        (1 / 2) * (lam * ∑' n, ‖c n‖ ^ 2 + (1 / lam) * ∑' n, ‖fh n‖ ^ 2) := fun lam hlam =>
      sector_energy hL hε M hc1 hc0 hf0 (hseq M) hlam
    obtain ⟨h4, h5⟩ := energy_consequences ha hb' hE hF hKa hbE hen
    have hch : ∑' n, ‖hhat L M c fh n‖ ^ 2 ≤ 1 / 2 * ∑' n, ‖fh n‖ ^ 2 +
        (freq L M) ^ 4 * ∑' n, ‖c n‖ ^ 2 +
        4 * (freq L M) ^ 2 * ∑' n, (freq L n) ^ 2 * ‖c n‖ ^ 2 := by
      have hsum : HasSum (fun n => (1 / 2) * ‖fh n‖ ^ 2 + (freq L M) ^ 4 * ‖c n‖ ^ 2 +
          4 * (freq L M) ^ 2 * ((freq L n) ^ 2 * ‖c n‖ ^ 2))
          (1 / 2 * ∑' n, ‖fh n‖ ^ 2 + (freq L M) ^ 4 * ∑' n, ‖c n‖ ^ 2 +
            4 * (freq L M) ^ 2 * ∑' n, (freq L n) ^ 2 * ‖c n‖ ^ 2) :=
        ((hf0.hasSum.mul_left (1 / 2)).add (hc0.hasSum.mul_left _)).add
          (hc1.hasSum.mul_left _)
      have := Summable.tsum_le_tsum (hhat_sq_le L M c fh) (hCh M).summable hsum.summable
      rwa [hsum.tsum_eq] at this
    obtain ⟨w1, w2', w3⟩ := weighted_bound ha hb' hF hch hKa hbE h4 h5
    have hI1 : ∫ x in (0 : ℝ)..L, ‖β M x‖ ^ 2 = L * ∑' n, ‖c n‖ ^ 2 := by
      rw [(hA M).tsum_eq]; field_simp
    have hI2 : ∫ x in (0 : ℝ)..L, ‖s M x‖ ^ 2 = L * ∑' n, (freq L n) ^ 2 * ‖c n‖ ^ 2 := by
      rw [(hB M).tsum_eq]; field_simp
    have hI3 : ∫ x in (0 : ℝ)..L, ‖h M x‖ ^ 2 = L * ∑' n, ‖hhat L M c fh n‖ ^ 2 := by
      rw [(hCh M).tsum_eq]; field_simp
    refine ⟨?_, ?_, ?_⟩
    · rw [hI1, mul_left_comm]; exact mul_le_mul_of_nonneg_left w1 hL.le
    · rw [hI2, mul_left_comm]; exact mul_le_mul_of_nonneg_left w2' hL.le
    · rw [hI3]; exact mul_le_mul_of_nonneg_left w3 hL.le
  refine ⟨β, s, h, ⟨H, hcoef, hb, ?_, ?_, ?_⟩, hcon, fun M n => (hlap M n).symm⟩
  · refine Summable.of_nonneg_of_le (fun M => mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg hL.le (fun r _ => by positivity)))
      (fun M => (hbound M).1) ?_
    exact ((hsa.add (hsE.mul_left 2)).add (hsF.mul_left 4)).mul_left L
  · refine Summable.of_nonneg_of_le (fun M => mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg hL.le (fun r _ => by positivity)))
      (fun M => (hbound M).2.1) ?_
    exact (hsE.add (hsF.mul_left (5 / 2))).mul_left L
  · refine Summable.of_nonneg_of_le (fun M =>
      intervalIntegral.integral_nonneg hL.le (fun r _ => by positivity))
      (fun M => (hbound M).2.2) ?_
    exact (hsF.mul_left 15).mul_left L

/-- Necessity: every vector in the domain of `H_{ε,L}^{(2)}` has the chamber `H²` regularity, the
contact condition, and `H` acts as the free Laplacian in the chamber. -/
theorem chamber_of_mem_domain {ε : ℝ} (hε : 0 ≤ ε) (u : (hamOp L ε).domain) :
    IsSymmetric L (u : PhysicalTwoParticleL2 L) ∧
    ∃ β s h : ℤ → ℝ → ℂ, ChamberData L (u : PhysicalTwoParticleL2 L) β s h ∧
      ContactCondition L ε β s ∧
      ∀ M n, coef L (hamOp L ε u) (M - n, n) = sc L (lap L M (β M) (s M) (h M)) n := by
  obtain ⟨hus, hH1, f0, hfs0, hm0⟩ := (mem_hamOp_domain_iff L ε u).1 u.2
  exact ⟨hus, chamber_of_modeEq L hε hus hH1 (hamOp_spec L ε u).2⟩

end LiebLiniger.FixedPeriod.A002
