/-
Batch005 E5 (completeness) statement skeleton, Part 12 of 16 (support-only, not rooted, no node credit).
Pieces: 0013-340, 0013-341, 0013-344.
`E5Statements.lean` (monolithic reference) is NOT imported: it declares the same `LLFPB4_B5_*` names as the parts.
Auxiliary lemmas must be named `LLFPB5_aux_E5P12_*` and wrapped in `-- AUX-BEGIN <name>` / `-- AUX-END` markers.
-/
import Mathlib
import LiebLiniger.FixedPeriod.Quantum.BetheOccupationLabels
import LiebLiniger.FixedPeriod.Quantum.BetheOccupationConfigurations
import LiebLiniger.FixedPeriod.Quantum.FockSpace
import LiebLiniger.FixedPeriod.Spectral.LocalizationTheorem
import LiebLiniger.FixedPeriod.Consultations.Batch004b.P1Part09
import LiebLiniger.FixedPeriod.Atomic.EXT.LLFP_EXT_BetheHamN
import LiebLiniger.FixedPeriod.Consultations.Batch005.E5Part3

noncomputable section
open scoped BigOperators ComplexConjugate InnerProductSpace Topology NNReal
open MeasureTheory Filter
open LiebLiniger.FixedPeriod.EXT.HamN
universe u
namespace LiebLiniger.FixedPeriod.Quantum

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

-- B4-0013-340
-- NEW (names proposed)
def LLFPB4_B5_realVandermonde {N : ℕ} (k : Fin N → ℝ) : ℝ :=
  ∏ a : Fin N, ∏ b ∈ Finset.univ.filter (fun b => a < b), (k b - k a)

def LLFPB4_B5_pairCount (N : ℕ) : ℕ := N * (N - 1) / 2

noncomputable def LLFPB4_B5_averagedChamberWave {N : ℕ}
    (t : ℝ) (k : Fin N → ℝ) (x : Fin N → ℝ) : ℂ :=
  (N.factorial : ℂ)⁻¹ *
    ∑ σ : Equiv.Perm (Fin N),
      (∏ a : Fin N, ∏ b ∈ Finset.univ.filter (fun b => a < b),
        (1 - Complex.I * (t : ℂ) /
          ((k (σ b) : ℂ) - (k (σ a) : ℂ)))) *
        Complex.exp (Complex.I *
          ∑ a : Fin N, (k (σ a) : ℂ) * (x a : ℂ))

noncomputable def LLFPB4_B5_averagedWave {N : ℕ}
    (t : ℝ) (k : Fin N → ℝ) (x : Fin N → ℝ) : ℂ :=
  LLFPB4_B5_averagedChamberWave t k (LLFPB4_sort x)

-- NEW (names proposed)
-- AUX-BEGIN LLFPB4_B5_signed_vandermonde
theorem LLFPB5_aux_E5P12_vandermonde_det {n : ℕ} (K : Fin n → ℂ) :
    LLFPB4_vandermonde K = (Matrix.vandermonde K).det := by
  rw [Matrix.det_vandermonde]
  unfold LLFPB4_vandermonde
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Finset.filter_lt_eq_Ioi]
-- AUX-END
theorem LLFPB4_B5_signed_vandermonde {N : ℕ}
    (k : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      LLFPB4_vandermonde (fun a => (k (σ a) : ℂ)) =
        (LLFPB4_B5_realVandermonde k : ℂ) := by
  have h1 : LLFPB4_vandermonde (fun a => (k (σ a) : ℂ)) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * LLFPB4_vandermonde (fun a => (k a : ℂ)) := by
    rw [LLFPB5_aux_E5P12_vandermonde_det, LLFPB5_aux_E5P12_vandermonde_det]
    have : Matrix.vandermonde (fun a => (k (σ a) : ℂ)) =
        (Matrix.vandermonde (fun a => (k a : ℂ))).submatrix σ id := by
      ext i j
      simp [Matrix.vandermonde_apply]
    rw [this, Matrix.det_permute]
  have h2 : ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have h3 : LLFPB4_vandermonde (fun a => (k a : ℂ)) = (LLFPB4_B5_realVandermonde k : ℂ) := by
    unfold LLFPB4_vandermonde LLFPB4_B5_realVandermonde
    push_cast
    rfl
  rw [h1, ← mul_assoc, h2, one_mul, h3]

theorem LLFPB4_B5_realVandermonde_pos {N : ℕ}
    (k : Fin N → ℝ) (hk : StrictMono k) :
    0 < LLFPB4_B5_realVandermonde k := by
  unfold LLFPB4_B5_realVandermonde
  refine Finset.prod_pos fun a _ => Finset.prod_pos fun b hb => ?_
  have hab : a < b := (Finset.mem_filter.1 hb).2
  exact sub_pos.2 (hk hab)

theorem LLFPB4_B5_wave_averaged_factor {N : ℕ}
    (t : ℝ) (k : Fin N → ℝ) (hk : StrictMono k)
    (x : Fin N → ℝ) :
    LLFPB4_wave (Complex.I * (t : ℂ)) (fun a => (k a : ℂ)) x =
      (((N.factorial : ℝ) * LLFPB4_B5_realVandermonde k : ℝ) : ℂ) *
        LLFPB4_B5_averagedWave t k x := by
  have hN : (N.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero N
  have hamp : ∀ σ : Equiv.Perm (Fin N),
      LLFPB4_amp (Complex.I * (t : ℂ)) (fun a => (k a : ℂ)) σ =
        (LLFPB4_B5_realVandermonde k : ℂ) *
          ∏ a : Fin N, ∏ b ∈ Finset.univ.filter (fun b => a < b),
            (1 - Complex.I * (t : ℂ) / ((k (σ b) : ℂ) - (k (σ a) : ℂ))) := by
    intro σ
    have hdne : ∀ a b : Fin N, a < b → (k (σ b) : ℂ) - (k (σ a) : ℂ) ≠ 0 := by
      intro a b hab
      have h1 : k (σ b) ≠ k (σ a) := hk.injective.ne (σ.injective.ne hab.ne')
      exact_mod_cast sub_ne_zero.2 h1
    have hs := LLFPB4_B5_signed_vandermonde k σ
    simp only [LLFPB4_vandermonde] at hs
    unfold LLFPB4_amp
    have hprod : ∏ a : Fin N, ∏ b ∈ Finset.univ.filter (fun b => a < b),
          ((k (σ b) : ℂ) - (k (σ a) : ℂ) - Complex.I * (t : ℂ)) =
        (∏ a : Fin N, ∏ b ∈ Finset.univ.filter (fun b => a < b),
          ((k (σ b) : ℂ) - (k (σ a) : ℂ))) *
        ∏ a : Fin N, ∏ b ∈ Finset.univ.filter (fun b => a < b),
          (1 - Complex.I * (t : ℂ) / ((k (σ b) : ℂ) - (k (σ a) : ℂ))) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun a _ => ?_
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun b hb => ?_
      have hne := hdne a b (Finset.mem_filter.1 hb).2
      field_simp
    rw [hprod, ← mul_assoc, hs]
  unfold LLFPB4_wave LLFPB4_chi LLFPB4_B5_averagedWave LLFPB4_B5_averagedChamberWave
  simp only [hamp, mul_assoc]
  rw [← Finset.mul_sum]
  push_cast
  field_simp

-- B4-0013-341
-- NEW (name proposed)
noncomputable def LLFPB4_B5_waveBoundConstant (L : ℝ) (N : ℕ) : ℝ :=
  ((LLFPB4_B5_pairCount N : ℕ) : ℝ) *
      LLFPB4_B5_gapConstant L N *
        (2 : ℝ) ^ (LLFPB4_B5_pairCount N - 1) +
    (1 / 2 : ℝ) * Real.sqrt (L * (N : ℝ) ^ 2 * ((N : ℝ) - 1))

-- NEW (name proposed)
-- AUX-BEGIN LLFPB4_B5_averaged_wave_uniform_bound
theorem LLFPB5_aux_E5P12_norm_exp_I_sum {N : ℕ} (q y : Fin N → ℝ) :
    ‖Complex.exp (Complex.I * ∑ a : Fin N, (q a : ℂ) * (y a : ℂ))‖ = 1 := by
  have : Complex.I * ∑ a : Fin N, (q a : ℂ) * (y a : ℂ) =
      Complex.I * ((∑ a : Fin N, q a * y a : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [this, Complex.norm_exp_I_mul_ofReal]

theorem LLFPB5_aux_E5P12_pair_card (N : ℕ) :
    (Finset.univ.sigma fun a : Fin N => Finset.univ.filter (fun b : Fin N => a < b)).card =
      LLFPB4_B5_pairCount N := by
  rw [Finset.card_sigma]
  have h1 : ∀ a : Fin N, (Finset.univ.filter (fun b : Fin N => a < b)).card = N - 1 - a.val := by
    intro a
    rw [Finset.filter_lt_eq_Ioi, Fin.card_Ioi]
  rw [Finset.sum_congr rfl fun a _ => h1 a,
    Fin.sum_univ_eq_sum_range (fun i : ℕ => N - 1 - i) N,
    Finset.sum_range_reflect (fun i : ℕ => i) N, Finset.sum_range_id]
  rfl

theorem LLFPB5_aux_E5P12_chamber_factor_bound {N : ℕ} (hN : 2 ≤ N) (L : ℝ) (hL : 0 < L)
    (m : Fin N → ℤ) (hm : Monotone m) (t : ℝ) (ht : 0 < t)
    (hsmall : LLFPB4_B5_gapConstant L N * Real.sqrt t ≤ 1) (σ : Equiv.Perm (Fin N)) :
    ‖(∏ a : Fin N, ∏ b ∈ Finset.univ.filter (fun b => a < b),
        (1 - Complex.I * (t : ℂ) / ((LLFPB4_B5_modeRoots L hL m hm t (σ b) : ℂ) -
          (LLFPB4_B5_modeRoots L hL m hm t (σ a) : ℂ)))) - 1‖ ≤
      ((LLFPB4_B5_pairCount N : ℕ) : ℝ) * (LLFPB4_B5_gapConstant L N * Real.sqrt t) *
        (2 : ℝ) ^ (LLFPB4_B5_pairCount N - 1) := by
  classical
  set k := LLFPB4_B5_modeRoots L hL m hm t with hk
  set s := Finset.univ.sigma fun a : Fin N => Finset.univ.filter (fun b : Fin N => a < b) with hs
  set δ := LLFPB4_B5_gapConstant L N * Real.sqrt t with hδ
  have hδ0 : 0 ≤ δ := by rw [hδ]; unfold LLFPB4_B5_gapConstant; positivity
  have hprod : (∏ a : Fin N, ∏ b ∈ Finset.univ.filter (fun b => a < b),
        (1 - Complex.I * (t : ℂ) / ((k (σ b) : ℂ) - (k (σ a) : ℂ)))) =
      ∏ x ∈ s, (1 + (-(Complex.I * (t : ℂ) / ((k (σ x.2) : ℂ) - (k (σ x.1) : ℂ))))) := by
    rw [hs, ← Finset.prod_sigma' (Finset.univ : Finset (Fin N))
      (fun a => Finset.univ.filter (fun b : Fin N => a < b))
      (fun a b => (1 + (-(Complex.I * (t : ℂ) / ((k (σ b) : ℂ) - (k (σ a) : ℂ))))))]
    refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun b _ => ?_
    ring
  rw [hprod]
  have hbound := LLFPB4_B5_finset_product_near_one_bound s
    (fun x => -(Complex.I * (t : ℂ) / ((k (σ x.2) : ℂ) - (k (σ x.1) : ℂ)))) δ hδ0 hsmall
    (by
      intro x hx
      have hab : x.1 < x.2 := (Finset.mem_filter.1 (Finset.mem_sigma.1 hx).2).2
      have habs := LLFPB4_B5_scaled_gap_abs_bound hN L hL m hm t ht hsmall (σ x.1) (σ x.2)
        (σ.injective.ne hab.ne)
      have e : (k (σ x.2) : ℂ) - (k (σ x.1) : ℂ) = ((k (σ x.2) - k (σ x.1) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [norm_neg, e, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg ht.le, Real.norm_eq_abs]
      rw [abs_div, abs_of_pos ht] at habs
      exact habs)
  rw [LLFPB5_aux_E5P12_pair_card] at hbound
  exact hbound
-- AUX-END
theorem LLFPB4_B5_averaged_wave_uniform_bound {N : ℕ}
    (hN : 2 ≤ N) (L : ℝ) (hL : 0 < L)
    (m : Fin N → ℤ) (hm : Monotone m)
    (t : ℝ) (ht : 0 < t)
    (hsmall : LLFPB4_B5_gapConstant L N * Real.sqrt t ≤ 1)
    (x : Fin N → ℝ) (hx : ∀ a : Fin N, |x a| ≤ L / 2) :
    ‖LLFPB4_B5_averagedWave t
        (LLFPB4_B5_modeRoots L hL m hm t) x -
      LLFPB4_B5_averagedWave 0
        (LLFPB4_B5_modeFrequencies L m) x‖ ≤
      LLFPB4_B5_waveBoundConstant L N * Real.sqrt t := by
  classical
  set k := LLFPB4_B5_modeRoots L hL m hm t with hk
  set p := LLFPB4_B5_modeFrequencies L m with hp
  set y := LLFPB4_sort x with hy
  have hyb : ∀ a, |y a| ≤ L / 2 := fun a => hx _
  set W := LLFPB4_B5_waveBoundConstant L N with hW
  have hper : ∀ σ : Equiv.Perm (Fin N),
      ‖(∏ a : Fin N, ∏ b ∈ Finset.univ.filter (fun b => a < b),
          (1 - Complex.I * (t : ℂ) / ((k (σ b) : ℂ) - (k (σ a) : ℂ)))) *
          Complex.exp (Complex.I * ∑ a : Fin N, (k (σ a) : ℂ) * (y a : ℂ)) -
        (∏ a : Fin N, ∏ b ∈ Finset.univ.filter (fun b => a < b),
          (1 - Complex.I * ((0 : ℝ) : ℂ) / ((p (σ b) : ℂ) - (p (σ a) : ℂ)))) *
          Complex.exp (Complex.I * ∑ a : Fin N, (p (σ a) : ℂ) * (y a : ℂ))‖ ≤ W * Real.sqrt t := by
    intro σ
    have h0 : (∏ a : Fin N, ∏ b ∈ Finset.univ.filter (fun b => a < b),
          (1 - Complex.I * ((0 : ℝ) : ℂ) / ((p (σ b) : ℂ) - (p (σ a) : ℂ)))) = 1 := by
      simp
    rw [h0, one_mul]
    have hQ := LLFPB5_aux_E5P12_chamber_factor_bound hN L hL m hm t ht hsmall σ
    have hE := LLFPB4_B5_plane_wave_difference_bound L hL m hm t ht σ y hyb
    have hnorm := LLFPB5_aux_E5P12_norm_exp_I_sum (fun a => k (σ a)) y
    set Q := (∏ a : Fin N, ∏ b ∈ Finset.univ.filter (fun b => a < b),
          (1 - Complex.I * (t : ℂ) / ((k (σ b) : ℂ) - (k (σ a) : ℂ)))) with hQdef
    set Ek := Complex.exp (Complex.I * ∑ a : Fin N, (k (σ a) : ℂ) * (y a : ℂ)) with hEk
    set Ep := Complex.exp (Complex.I * ∑ a : Fin N, (p (σ a) : ℂ) * (y a : ℂ)) with hEp
    have e : Q * Ek - Ep = (Q - 1) * Ek + (Ek - Ep) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    have hEk1 : ‖Ek‖ = 1 := hnorm
    rw [hEk1, mul_one]
    have : ‖Ek - Ep‖ ≤ (1 / 2 : ℝ) * Real.sqrt (L * (N : ℝ) ^ 2 * ((N : ℝ) - 1)) * Real.sqrt t := hE
    rw [hW]
    unfold LLFPB4_B5_waveBoundConstant
    nlinarith [hQ, this]
  unfold LLFPB4_B5_averagedWave LLFPB4_B5_averagedChamberWave
  rw [← mul_sub, norm_mul, ← Finset.sum_sub_distrib]
  have hfac : ‖((N.factorial : ℂ))⁻¹‖ = ((N.factorial : ℝ))⁻¹ := by
    rw [norm_inv]; simp
  rw [hfac]
  have hsum : ‖∑ σ : Equiv.Perm (Fin N),
      ((∏ a : Fin N, ∏ b ∈ Finset.univ.filter (fun b => a < b),
          (1 - Complex.I * (t : ℂ) / ((k (σ b) : ℂ) - (k (σ a) : ℂ)))) *
          Complex.exp (Complex.I * ∑ a : Fin N, (k (σ a) : ℂ) * (y a : ℂ)) -
        (∏ a : Fin N, ∏ b ∈ Finset.univ.filter (fun b => a < b),
          (1 - Complex.I * ((0 : ℝ) : ℂ) / ((p (σ b) : ℂ) - (p (σ a) : ℂ)))) *
          Complex.exp (Complex.I * ∑ a : Fin N, (p (σ a) : ℂ) * (y a : ℂ)))‖ ≤
      (N.factorial : ℝ) * (W * Real.sqrt t) := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ fun σ _ => hper σ).trans ?_
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hfpos : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  calc ((N.factorial : ℝ))⁻¹ * _ ≤ ((N.factorial : ℝ))⁻¹ * ((N.factorial : ℝ) * (W * Real.sqrt t)) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hfpos.le)
    _ = W * Real.sqrt t := by field_simp

-- B4-0013-344
-- NEW (name proposed)
noncomputable def LLFPB4_B5_positiveNormalize
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (u : E) : E :=
  ((‖u‖ : ℝ) : ℂ)⁻¹ • u

-- NEW (names proposed)
theorem LLFPB4_B5_positiveNormalize_pos_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : ℝ) (hc : 0 < c) (u : E) :
    LLFPB4_B5_positiveNormalize ((c : ℂ) • u) =
      LLFPB4_B5_positiveNormalize u := by
  unfold LLFPB4_B5_positiveNormalize
  by_cases hu : u = 0
  · simp [hu]
  · have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc.le, smul_smul]
    congr 1
    have h1 : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    have h2 : (‖u‖ : ℂ) ≠ 0 := by exact_mod_cast hn
    push_cast
    field_simp

theorem LLFPB4_B5_positiveNormalize_difference
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (u v : E) (hu : u ≠ 0) (hv : v ≠ 0) :
    ‖LLFPB4_B5_positiveNormalize u -
      LLFPB4_B5_positiveNormalize v‖ ≤ 2 * ‖u - v‖ / ‖v‖ := by
  unfold LLFPB4_B5_positiveNormalize
  have ha : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hb : 0 < ‖v‖ := norm_pos_iff.2 hv
  have e : ((‖u‖ : ℝ) : ℂ)⁻¹ • u - ((‖v‖ : ℝ) : ℂ)⁻¹ • v =
      ((‖v‖ : ℝ) : ℂ)⁻¹ • (u - v) + (((‖u‖ : ℝ) : ℂ)⁻¹ - ((‖v‖ : ℝ) : ℂ)⁻¹) • u := by
    rw [smul_sub, sub_smul]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  have h1 : ‖((‖v‖ : ℝ) : ℂ)⁻¹‖ = ‖v‖⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hb.le]
  have h2 : ‖((‖u‖ : ℝ) : ℂ)⁻¹ - ((‖v‖ : ℝ) : ℂ)⁻¹‖ = |‖u‖⁻¹ - ‖v‖⁻¹| := by
    have : ((‖u‖ : ℝ) : ℂ)⁻¹ - ((‖v‖ : ℝ) : ℂ)⁻¹ = ((‖u‖⁻¹ - ‖v‖⁻¹ : ℝ) : ℂ) := by
      push_cast; rfl
    rw [this, Complex.norm_real, Real.norm_eq_abs]
  rw [h1, h2]
  have h3 : |‖u‖⁻¹ - ‖v‖⁻¹| * ‖u‖ = |‖v‖ - ‖u‖| / ‖v‖ := by
    have : ‖u‖⁻¹ - ‖v‖⁻¹ = (‖v‖ - ‖u‖) / (‖u‖ * ‖v‖) := by field_simp
    rw [this, abs_div, abs_of_pos (mul_pos ha hb)]
    field_simp
  have h4 : |‖v‖ - ‖u‖| ≤ ‖u - v‖ := by
    rw [abs_sub_comm]; exact abs_norm_sub_norm_le u v
  calc ‖v‖⁻¹ * ‖u - v‖ + |‖u‖⁻¹ - ‖v‖⁻¹| * ‖u‖
      = ‖v‖⁻¹ * ‖u - v‖ + |‖v‖ - ‖u‖| / ‖v‖ := by rw [h3]
    _ ≤ ‖v‖⁻¹ * ‖u - v‖ + ‖u - v‖ / ‖v‖ := by gcongr
    _ = 2 * ‖u - v‖ / ‖v‖ := by field_simp; ring

theorem LLFPB4_B5_positiveNormalize_continuousOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    ContinuousOn (LLFPB4_B5_positiveNormalize : E → E)
      ({0}ᶜ : Set E) := by
  intro u hu
  have hu' : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
  have hc : ContinuousAt (fun w : E => ((‖w‖ : ℝ) : ℂ)) u :=
    (Complex.continuous_ofReal.comp continuous_norm).continuousAt
  have hinv : ContinuousAt (fun w : E => ((‖w‖ : ℝ) : ℂ)⁻¹) u :=
    hc.inv₀ (by exact_mod_cast hu')
  exact (hinv.smul continuousAt_id).continuousWithinAt

end LiebLiniger.FixedPeriod.Quantum
