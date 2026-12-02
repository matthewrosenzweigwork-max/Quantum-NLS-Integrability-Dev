/-
Batch005 E1, Part 4 of 5 (support-only, not rooted, no node credit). Status: PROVED 319, 320, 321, 326, 327, 329, 330, 331 (all heads; escalated author E1P4 proved 329 and thereby 330).
Pieces: B4-0012-319, B4-0012-320, B4-0012-321, B4-0012-326, B4-0012-327, B4-0012-329, B4-0012-330, B4-0012-331.
`E1Statements.lean` (monolithic reference) is NOT imported: it declares the same `LLFPB4_B5_*` names as the parts.
Auxiliary lemmas must be named `LLFPB5_aux_E1P4_*` and lie between `-- AUX-BEGIN` / `-- AUX-END` lines.
-/
import Mathlib
import LiebLiniger.FixedPeriod.Consultations.Batch004b.P1Part09
import LiebLiniger.FixedPeriod.Atomic.EXT.LLFP_EXT_BetheHamNRestrictForm
import LiebLiniger.FixedPeriod.Atomic.EXT.LLFP_EXT_BetheHamNBridgeCarrier
import LiebLiniger.FixedPeriod.Atomic.EXT.LLFP_EXT_BetheChiSector
import LiebLiniger.FixedPeriod.Atomic.EXT.LLFP_EXT_BetheChiNorm
import LiebLiniger.FixedPeriod.Consultations.Batch005.E1Part2

noncomputable section
open scoped BigOperators ComplexConjugate InnerProductSpace NNReal
open MeasureTheory
open LiebLiniger.FixedPeriod.EXT
namespace LiebLiniger.FixedPeriod.Quantum

-- B4-0012-319
theorem LLFPB4_B5_interval_trace_bound
    (L : ℝ) (hL : 0 < L) (g dg : ℝ → ℂ)
    (hg : Continuous g) (hdg : Continuous dg)
    (hderiv : ∀ t ∈ Set.Icc (-L / 2) (L / 2), HasDerivAt g (dg t) t)
    (s : ℝ) (hs : s ∈ Set.Icc (-L / 2) (L / 2)) :
    ‖g s‖ ^ 2 ≤
      (2 / L) * (∫ t in (-L / 2)..(L / 2), ‖g t‖ ^ 2) +
      (2 * L) * (∫ t in (-L / 2)..(L / 2), ‖dg t‖ ^ 2) := by
  set a : ℝ := -L / 2 with ha
  set b : ℝ := L / 2 with hb
  have hab : a ≤ b := by rw [ha, hb]; linarith
  have hba : b - a = L := by rw [ha, hb]; ring
  set H : ℝ → ℝ := fun t => ‖g t‖ ^ 2 with hH
  set H' : ℝ → ℝ := fun t => 2 * inner ℝ (g t) (dg t) with hH'
  have hderivH : ∀ t ∈ Set.Icc a b, HasDerivAt H (H' t) t := fun t ht => (hderiv t ht).norm_sq
  have hH'c : Continuous H' := continuous_const.mul (hg.inner hdg)
  have hHc : Continuous H := (continuous_norm.comp hg).pow 2
  have hsub : ∀ t ∈ Set.Icc a b, H s - H t ≤ ∫ x in a..b, |H' x| := by
    intro t ht
    rcases le_total t s with hts | hst
    · have hsub' : Set.uIcc t s ⊆ Set.Icc a b := by
        rw [Set.uIcc_of_le hts]; exact Set.Icc_subset_Icc ht.1 hs.2
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (a := t) (b := s) (f := H) (f' := H') (fun x hx => hderivH x (hsub' hx))
        (hH'c.intervalIntegrable _ _)
      rw [← hftc]
      calc ∫ x in t..s, H' x ≤ |∫ x in t..s, H' x| := le_abs_self _
        _ ≤ ∫ x in t..s, |H' x| := intervalIntegral.abs_integral_le_integral_abs hts
        _ ≤ ∫ x in a..b, |H' x| :=
          intervalIntegral.integral_mono_interval ht.1 hts hs.2
            (Filter.Eventually.of_forall fun x => abs_nonneg _)
            ((hH'c.abs).intervalIntegrable _ _)
    · have hsub' : Set.uIcc s t ⊆ Set.Icc a b := by
        rw [Set.uIcc_of_le hst]; exact Set.Icc_subset_Icc hs.1 ht.2
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (a := s) (b := t) (f := H) (f' := H') (fun x hx => hderivH x (hsub' hx))
        (hH'c.intervalIntegrable _ _)
      have : H s - H t = -∫ x in s..t, H' x := by rw [hftc]; ring
      rw [this]
      calc -∫ x in s..t, H' x ≤ |∫ x in s..t, H' x| := neg_le_abs _
        _ ≤ ∫ x in s..t, |H' x| := intervalIntegral.abs_integral_le_integral_abs hst
        _ ≤ ∫ x in a..b, |H' x| :=
          intervalIntegral.integral_mono_interval hs.1 hst ht.2
            (Filter.Eventually.of_forall fun x => abs_nonneg _)
            ((hH'c.abs).intervalIntegrable _ _)
  have hpt : ∀ t, |H' t| ≤ ‖g t‖ ^ 2 / L + L * ‖dg t‖ ^ 2 := by
    intro t
    have h1 : |H' t| ≤ 2 * (‖g t‖ * ‖dg t‖) := by
      simp only [hH']
      rw [abs_mul, abs_two]
      exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)
    have h2 : 2 * (‖g t‖ * ‖dg t‖) ≤ ‖g t‖ ^ 2 / L + L * ‖dg t‖ ^ 2 := by
      rw [div_add' _ _ _ hL.ne', le_div_iff₀ hL]
      nlinarith [sq_nonneg (‖g t‖ - L * ‖dg t‖)]
    exact h1.trans h2
  have hgn : Continuous fun t => ‖g t‖ ^ 2 := hHc
  have hdn : Continuous fun t => ‖dg t‖ ^ 2 := (continuous_norm.comp hdg).pow 2
  have hA : ∫ x in a..b, |H' x| ≤
      (∫ t in a..b, ‖g t‖ ^ 2) / L + L * ∫ t in a..b, ‖dg t‖ ^ 2 := by
    calc ∫ x in a..b, |H' x| ≤ ∫ x in a..b, (‖g x‖ ^ 2 / L + L * ‖dg x‖ ^ 2) :=
          intervalIntegral.integral_mono_on hab ((hH'c.abs).intervalIntegrable _ _)
            (((hgn.div_const L).add (hdn.const_mul L)).intervalIntegrable _ _)
            (fun x _ => hpt x)
      _ = (∫ t in a..b, ‖g t‖ ^ 2) / L + L * ∫ t in a..b, ‖dg t‖ ^ 2 := by
          rw [intervalIntegral.integral_add ((hgn.div_const L).intervalIntegrable _ _)
            ((hdn.const_mul L).intervalIntegrable _ _),
            intervalIntegral.integral_div, intervalIntegral.integral_const_mul]
  have havg : (b - a) * H s ≤ (∫ t in a..b, H t) + (b - a) * ∫ x in a..b, |H' x| := by
    have h1 : ∫ t in a..b, H s ≤ ∫ t in a..b, (H t + ∫ x in a..b, |H' x|) :=
      intervalIntegral.integral_mono_on hab (continuous_const.intervalIntegrable _ _)
        ((hHc.add continuous_const).intervalIntegrable _ _)
        (fun t ht => by linarith [hsub t ht])
    rw [intervalIntegral.integral_const, intervalIntegral.integral_add (hHc.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const] at h1
    simpa [smul_eq_mul] using h1
  rw [hba] at havg
  have hI2 : 0 ≤ ∫ t in a..b, ‖dg t‖ ^ 2 :=
    intervalIntegral.integral_nonneg hab (fun t _ => by positivity)
  have hHs : H s = ‖g s‖ ^ 2 := rfl
  have key : L * ‖g s‖ ^ 2 ≤ (∫ t in a..b, ‖g t‖ ^ 2) +
      L * ((∫ t in a..b, ‖g t‖ ^ 2) / L + L * ∫ t in a..b, ‖dg t‖ ^ 2) := by
    calc L * ‖g s‖ ^ 2 = L * H s := rfl
      _ ≤ (∫ t in a..b, H t) + L * ∫ x in a..b, |H' x| := havg
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left hA hL.le
          linarith
  set I1 : ℝ := ∫ t in a..b, ‖g t‖ ^ 2 with hI1
  set I2 : ℝ := ∫ t in a..b, ‖dg t‖ ^ 2 with hI2def
  apply le_of_mul_le_mul_left _ hL
  have e1 : L * (I1 / L) = I1 := by field_simp
  have e2 : L * ((2 / L) * I1 + (2 * L) * I2) = 2 * I1 + 2 * L * L * I2 := by field_simp
  rw [e2]
  nlinarith [key, e1, hI2, mul_nonneg (mul_self_nonneg L) hI2]

-- B4-0012-320
theorem LLFPB4_B5_pair_fibre_absolute
    {N : ℕ} (L : ℝ) [Fact (0 < L)] (u : HamN.SymSec L N)
    (hu : HamN.IsH1N L N u) (p : HamN.PairIdx N)
    (r : HamN.PairLat N p.1.2) :
    Summable (fun n : ℤ =>
      ‖HamN.coefSec L N u
        (HamN.pairSplit p.1.1 p.1.2 (ne_of_lt p.2) (r, n))‖) := by
  have hL : 0 < L := Fact.out
  have hw : ∀ m : Fin N → ℤ, 0 < 1 + HamN.wtN L N m := fun m => by
    have := HamN.wtN_nonneg L N m; linarith
  set s : (Fin N → ℤ) → ℝ := fun m => (Real.sqrt (1 + HamN.wtN L N m))⁻¹ with hsdef
  have hs : ∀ (r : HamN.PairLat N p.1.2) (F : Finset ℤ),
      ∑ n ∈ F, s (HamN.pairSplit p.1.1 p.1.2 (ne_of_lt p.2) (r, n)) ^ 2 ≤
        ∑' n : ℤ, (1 + HamN.waveNumber L n ^ 2)⁻¹ := by
    intro r F
    refine le_trans (le_of_eq ?_) (HamN.pair_fibre_bound L hL p.1.1 p.1.2 (ne_of_lt p.2) r F)
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [hsdef]
    rw [inv_pow, Real.sq_sqrt (hw _).le]
  have hsq : ∀ m : Fin N → ℤ, ‖((Real.sqrt (1 + HamN.wtN L N m) : ℝ) : ℂ) * HamN.coefSec L N u m‖ ^ 2 =
      ‖HamN.coefSec L N u m‖ ^ 2 + HamN.wtN L N m * ‖HamN.coefSec L N u m‖ ^ 2 := by
    intro m
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt (hw m).le]
    ring
  have hsum : Summable fun m : Fin N → ℤ =>
      ‖((Real.sqrt (1 + HamN.wtN L N m) : ℝ) : ℂ) * HamN.coefSec L N u m‖ ^ 2 := by
    simp_rw [hsq]
    exact (HamN.summable_sq_Ell2 (HamN.cSector L N u)).add hu
  have key := HamN.trFun_summable (HamN.pairSplit p.1.1 p.1.2 (ne_of_lt p.2)) s hs
    (HamN.mkEll2 (fun m => ((Real.sqrt (1 + HamN.wtN L N m) : ℝ) : ℂ) * HamN.coefSec L N u m) hsum) r
  refine key.congr fun n => ?_
  set m := HamN.pairSplit p.1.1 p.1.2 (ne_of_lt p.2) (r, n) with hm
  have hpos : 0 < Real.sqrt (1 + HamN.wtN L N m) := Real.sqrt_pos.2 (hw m)
  simp only [HamN.mkEll2_apply, hsdef]
  rw [← mul_assoc, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (inv_pos.2 hpos), abs_of_pos hpos, inv_mul_cancel₀ hpos.ne', one_mul]

-- B4-0012-321
theorem LLFPB4_B5_fibre_fourier_at_zero
    (L : ℝ) [Fact (0 < L)] (G : C(AddCircle L, ℂ))
    (hG : Summable (fourierCoeff (T := L) G)) :
    G 0 = ∑' n : ℤ, fourierCoeff (T := L) G n := by
  have h := has_pointwise_sum_fourier_series_of_summable hG 0
  have h' : HasSum (fun n : ℤ => fourierCoeff (T := L) G n) (G 0) := by simpa using h
  exact h'.tsum_eq.symm

-- B4-0012-326
-- AUX-BEGIN LLFPB4_B5_trig_coordinate_derivative
theorem LLFPB5_aux_E1P4_char_deriv (L : ℝ) [Fact (0 < L)] (n : ℤ) (y : AddCircle L) :
    HasDerivAt (fun t : ℝ => HamN.charE L n (y + (t : AddCircle L)))
      (Complex.I * (HamN.waveNumber L n : ℂ) * HamN.charE L n y) 0 := by
  have hL : (L : ℂ) ≠ 0 := by
    have : (0 : ℝ) < L := Fact.out
    exact_mod_cast this.ne'
  set c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) / (L : ℂ) with hc
  have h1 : (fun t : ℝ => HamN.charE L n (y + (t : AddCircle L))) =
      fun t : ℝ => HamN.charE L n y * Complex.exp (c * (t : ℂ)) := by
    funext t
    unfold HamN.charE
    have e : fourier n (y + (t : AddCircle L)) = fourier n y * fourier n (t : AddCircle L) := by
      simp only [fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]
    rw [e, fourier_coe_apply]
    have : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (t : ℂ) / (L : ℂ) = c * (t : ℂ) := by
      rw [hc]; ring
    rw [this]
    ring
  rw [h1]
  have hd : HasDerivAt (fun w : ℂ => Complex.exp (c * w)) (Complex.exp (c * ((0 : ℝ) : ℂ)) * (c * 1))
      ((0 : ℝ) : ℂ) := by
    simpa using ((hasDerivAt_id (((0 : ℝ) : ℂ))).const_mul c).cexp
  have hd2 := (hd.comp_ofReal).const_mul (HamN.charE L n y)
  convert hd2 using 1
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, mul_one]
  unfold HamN.waveNumber
  rw [hc]
  push_cast
  field_simp

theorem LLFPB5_aux_E1P4_charN_deriv {N : ℕ} (L : ℝ) [Fact (0 < L)] (m : Fin N → ℤ) (p : Fin N)
    (x : Fin N → AddCircle L) :
    HasDerivAt (fun t : ℝ => HamN.charN L N m (Function.update x p (x p + (t : AddCircle L))))
      (Complex.I * (HamN.waveNumber L (m p) : ℂ) * HamN.charN L N m x) 0 := by
  have h1 : ∀ t : ℝ, HamN.charN L N m (Function.update x p (x p + (t : AddCircle L))) =
      HamN.charE L (m p) (x p + (t : AddCircle L)) *
        ∏ i ∈ Finset.univ.erase p, HamN.charE L (m i) (x i) := by
    intro t
    unfold HamN.charN
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p)]
    rw [Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have h2 : HamN.charN L N m x = HamN.charE L (m p) (x p) *
      ∏ i ∈ Finset.univ.erase p, HamN.charE L (m i) (x i) := by
    unfold HamN.charN
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p)]
  simp_rw [h1]
  have := (LLFPB5_aux_E1P4_char_deriv L (m p) (x p)).mul_const
    (∏ i ∈ Finset.univ.erase p, HamN.charE L (m i) (x i))
  convert this using 1
  rw [h2]
  ring
-- AUX-END LLFPB4_B5_trig_coordinate_derivative
theorem LLFPB4_B5_trig_coordinate_derivative
    {N : ℕ} (L : ℝ) [Fact (0 < L)]
    (S : Finset (Fin N → ℤ)) (c : (Fin N → ℤ) → ℂ)
    (p : Fin N) (x : Fin N → AddCircle L) :
    HasDerivAt
      (fun t : ℝ => HamN.trigPoly (L := L) S c
        (Function.update x p (x p + (t : AddCircle L))))
      (HamN.trigPoly (L := L) S
        (fun m => Complex.I * (HamN.waveNumber L (m p) : ℂ) * c m) x) 0 := by
  unfold HamN.trigPoly
  have := HasDerivAt.fun_sum (u := S) (x := (0 : ℝ))
    (A := fun m t => c m * HamN.charN L N m (Function.update x p (x p + (t : AddCircle L))))
    (A' := fun m => c m * (Complex.I * (HamN.waveNumber L (m p) : ℂ) * HamN.charN L N m x))
    (fun m _ => (LLFPB5_aux_E1P4_charN_deriv L m p x).const_mul (c m))
  convert this using 1
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

-- B4-0012-327
theorem LLFPB4_B5_coeff_derivatives_imply_H1
    {N : ℕ} (L : ℝ) [Fact (0 < L)] (u : HamN.SymSec L N)
    (g : Fin N → ProductL2 (volume : Measure (AddCircle L)) (Fin N))
    (hg : ∀ (p : Fin N) (m : Fin N → ℤ),
      (HamN.fourierBasisN L N).repr (g p) m =
        Complex.I * (HamN.waveNumber L (m p) : ℂ) * HamN.coefSec L N u m) :
    HamN.IsH1N L N u := by
  unfold HamN.IsH1N
  have hs : ∀ p : Fin N, Summable fun m => ‖(HamN.fourierBasisN L N).repr (g p) m‖ ^ 2 := by
    intro p
    have := ((HamN.fourierBasisN L N).repr (g p)).2.summable (by simp)
    simpa using this
  have heq : ∀ m, HamN.wtN L N m * ‖HamN.coefSec L N u m‖ ^ 2 =
      ∑ p, ‖(HamN.fourierBasisN L N).repr (g p) m‖ ^ 2 := by
    intro m
    rw [HamN.wtN, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hg, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs]
  simp_rw [heq]
  exact summable_sum fun p _ => hs p

-- B4-0012-329
-- AUX-BEGIN LLFPB4_B5_relative_fibre_coefficients
theorem LLFPB5_aux_E1P4_map_update {N : ℕ} (L : ℝ) [Fact (0 < L)] (b : Fin N) :
    (Measure.map (fun z : (Fin N → AddCircle L) × AddCircle L => Function.update z.1 b z.2)
      ((Measure.pi fun _ : Fin N => (volume : Measure (AddCircle L))).prod
        (volume : Measure (AddCircle L)))) =
      ENNReal.ofReal L • (Measure.pi fun _ : Fin N => (volume : Measure (AddCircle L))) := by
  have hL : (0 : ℝ) < L := Fact.out
  have hm : Measurable (fun z : (Fin N → AddCircle L) × AddCircle L => Function.update z.1 b z.2) :=
    (continuous_fst.update b continuous_snd).measurable
  have h0 : ENNReal.ofReal L ≠ 0 := by simpa using hL
  have h1 : (ENNReal.ofReal L)⁻¹ • (Measure.map
      (fun z : (Fin N → AddCircle L) × AddCircle L => Function.update z.1 b z.2)
      ((Measure.pi fun _ : Fin N => (volume : Measure (AddCircle L))).prod
        (volume : Measure (AddCircle L)))) =
      Measure.pi fun _ : Fin N => (volume : Measure (AddCircle L)) := by
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.smul_apply, Measure.map_apply hm (MeasurableSet.univ_pi hs)]
    have hpre : (fun z : (Fin N → AddCircle L) × AddCircle L => Function.update z.1 b z.2) ⁻¹'
        (Set.pi Set.univ s) = (Set.pi Set.univ (Function.update s b Set.univ)) ×ˢ (s b) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
      constructor
      · intro h
        refine ⟨fun i => ?_, by simpa using h b⟩
        by_cases hi : i = b
        · subst hi; simp
        · simpa [Function.update_of_ne hi] using h i
      · rintro ⟨h1, h2⟩ i
        by_cases hi : i = b
        · subst hi; simpa using h2
        · simpa [Function.update_of_ne hi] using h1 i
    rw [hpre, Measure.prod_prod, Measure.pi_pi]
    have e1 : ∏ i, (volume : Measure (AddCircle L)) (Function.update s b Set.univ i) =
        (volume : Measure (AddCircle L)) Set.univ *
          ∏ i ∈ Finset.univ.erase b, (volume : Measure (AddCircle L)) (s i) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b)]
      simp only [Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    have e2 : ∏ i, (volume : Measure (AddCircle L)) (s i) =
        (volume : Measure (AddCircle L)) (s b) *
          ∏ i ∈ Finset.univ.erase b, (volume : Measure (AddCircle L)) (s i) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b)]
    rw [e1, e2, AddCircle.measure_univ, smul_eq_mul]
    have hc : (ENNReal.ofReal L)⁻¹ * ENNReal.ofReal L = 1 :=
      ENNReal.inv_mul_cancel h0 ENNReal.ofReal_ne_top
    rw [show ∀ c P v : ENNReal, c⁻¹ * ((c * P) * v) = (c⁻¹ * c) * (v * P) from
      fun c P v => by ring, hc, one_mul]
  calc _ = ENNReal.ofReal L • ((ENNReal.ofReal L)⁻¹ • Measure.map
        (fun z : (Fin N → AddCircle L) × AddCircle L => Function.update z.1 b z.2)
        ((Measure.pi fun _ : Fin N => (volume : Measure (AddCircle L))).prod
          (volume : Measure (AddCircle L)))) := by
        rw [smul_smul, ENNReal.mul_inv_cancel h0 ENNReal.ofReal_ne_top, one_smul]
    _ = _ := by rw [h1]

theorem LLFPB5_aux_E1P4_split_prod {N : ℕ} (a b : Fin N) (hab : a ≠ b) (g : Fin N → ℂ) :
    ∏ i, g i = g a * g b * ∏ i ∈ (Finset.univ.erase a).erase b, g i := by
  rw [mul_assoc, Finset.mul_prod_erase (Finset.univ.erase a) g
    (Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ b⟩), Finset.mul_prod_erase _ g
    (Finset.mem_univ a)]

theorem LLFPB5_aux_E1P4_fourier_add_circle (L : ℝ) [Fact (0 < L)] (n : ℤ) (y t : AddCircle L) :
    fourier n (y + t) = fourier n y * fourier n t := by
  simp only [fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]

theorem LLFPB5_aux_E1P4_conj_charE (L : ℝ) [Fact (0 < L)] (k : ℤ) (y : AddCircle L) :
    conj (HamN.charE L k y) = (Real.sqrt L : ℂ)⁻¹ * fourier (-k) y := by
  unfold HamN.charE
  rw [map_mul, map_inv₀, Complex.conj_ofReal, fourier_neg]

theorem LLFPB5_aux_E1P4_pointwise {N : ℕ} (L : ℝ) [Fact (0 < L)] (a b : Fin N) (hab : a ≠ b)
    (r : HamN.PairLat N b) (n : ℤ) (x : Fin N → AddCircle L) (t : AddCircle L) :
    fourier (-n) t * conj (HamN.charN L N r.1 x) =
      conj (HamN.charN L N (HamN.pairSplit a b hab (r, n)) (Function.update x b (x a + t))) := by
  unfold HamN.charN
  rw [map_prod, map_prod, LLFPB5_aux_E1P4_split_prod a b hab,
    LLFPB5_aux_E1P4_split_prod a b hab]
  have hrest : ∏ i ∈ (Finset.univ.erase a).erase b, conj (HamN.charE L (r.1 i) (x i)) =
      ∏ i ∈ (Finset.univ.erase a).erase b,
        conj (HamN.charE L (HamN.pairSplit a b hab (r, n) i)
          (Function.update x b (x a + t) i)) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    have hib : i ≠ b := (Finset.mem_erase.1 hi).1
    have hia : i ≠ a := (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1
    rw [HamN.pairSplit_apply_other a b hab r n i hia hib, Function.update_of_ne hib]
  rw [hrest]
  have hb : r.1 b = 0 := r.2
  rw [HamN.pairSplit_apply_a, HamN.pairSplit_apply_b, Function.update_self,
    Function.update_of_ne hab, hb]
  rw [LLFPB5_aux_E1P4_conj_charE, LLFPB5_aux_E1P4_conj_charE, LLFPB5_aux_E1P4_conj_charE,
    LLFPB5_aux_E1P4_conj_charE]
  have h1 : fourier (-(r.1 a - n)) (x a) = fourier (-(r.1 a)) (x a) * fourier n (x a) := by
    rw [show -(r.1 a - n) = -(r.1 a) + n by ring, fourier_add]
  have h2 : fourier n (x a) * fourier (-n) (x a) = 1 := by
    rw [← fourier_add]; simp
  have h3 : fourier (-n) (x a + t) = fourier (-n) (x a) * fourier (-n) t :=
    LLFPB5_aux_E1P4_fourier_add_circle L (-n) (x a) t
  rw [h1, h3]
  simp only [neg_zero, fourier_zero]
  generalize (∏ i ∈ (Finset.univ.erase a).erase b,
    conj (HamN.charE L (HamN.pairSplit a b hab (r, n) i)
      (Function.update x b (x a + t) i))) = R
  linear_combination (-(((Real.sqrt L : ℂ)⁻¹ * (Real.sqrt L : ℂ)⁻¹) * fourier (-n) t *
    fourier (-(r.1 a)) (x a) * R)) * h2


theorem LLFPB5_aux_E1P4_charN_continuous {N : ℕ} (L : ℝ) [Fact (0 < L)] (m : Fin N → ℤ) :
    Continuous (HamN.charN L N m) := by
  unfold HamN.charN
  refine continuous_finsetProd _ fun i _ => ?_
  unfold HamN.charE
  exact continuous_const.mul ((fourier (m i)).continuous.comp (continuous_apply i))

theorem LLFPB5_aux_E1P4_integrand_continuous {N : ℕ} (L : ℝ) [Fact (0 < L)] (a b : Fin N)
    (r : HamN.PairLat N b) (F : (Fin N → AddCircle L) → ℂ) (hF : Continuous F) :
    Continuous (fun z : (Fin N → AddCircle L) × AddCircle L =>
      conj (HamN.charN L N r.1 z.1) * F (Function.update z.1 b (z.1 a + z.2))) := by
  have h1 : Continuous fun z : (Fin N → AddCircle L) × AddCircle L =>
      conj (HamN.charN L N r.1 z.1) :=
    Complex.continuous_conj.comp ((LLFPB5_aux_E1P4_charN_continuous L r.1).comp continuous_fst)
  have h2 : Continuous fun z : (Fin N → AddCircle L) × AddCircle L =>
      Function.update z.1 b (z.1 a + z.2) :=
    continuous_fst.update b (((continuous_apply a).comp continuous_fst).add continuous_snd)
  exact h1.mul (hF.comp h2)

theorem LLFPB5_aux_E1P4_shear {N : ℕ} (L : ℝ) [Fact (0 < L)] (a : Fin N) :
    MeasurePreserving (fun z : (Fin N → AddCircle L) × AddCircle L => (z.1, z.1 a + z.2))
      ((Measure.pi fun _ : Fin N => (volume : Measure (AddCircle L))).prod
        (volume : Measure (AddCircle L)))
      ((Measure.pi fun _ : Fin N => (volume : Measure (AddCircle L))).prod
        (volume : Measure (AddCircle L))) := by
  have h := MeasurePreserving.skew_product
    (μa := Measure.pi fun _ : Fin N => (volume : Measure (AddCircle L)))
    (μc := (volume : Measure (AddCircle L))) (μd := (volume : Measure (AddCircle L)))
    (f := fun x : Fin N → AddCircle L => x) (g := fun (x : Fin N → AddCircle L) (t : AddCircle L) => x a + t)
    (MeasurePreserving.id _) (((continuous_apply a).comp continuous_fst).add continuous_snd).measurable
    (Filter.Eventually.of_forall fun x => (measurePreserving_add_left volume (x a)).map_eq)
  exact h

theorem LLFPB5_aux_E1P4_integral_update {N : ℕ} (L : ℝ) [Fact (0 < L)] (b : Fin N)
    (G : (Fin N → AddCircle L) → ℂ) (hG : Continuous G) :
    ∫ z, G (Function.update z.1 b z.2)
        ∂((Measure.pi fun _ : Fin N => (volume : Measure (AddCircle L))).prod
          (volume : Measure (AddCircle L))) =
      (L : ℂ) * ∫ y, G y ∂(Measure.pi fun _ : Fin N => (volume : Measure (AddCircle L))) := by
  have hm : Measurable (fun z : (Fin N → AddCircle L) × AddCircle L => Function.update z.1 b z.2) :=
    (continuous_fst.update b continuous_snd).measurable
  rw [← integral_map hm.aemeasurable hG.aestronglyMeasurable, LLFPB5_aux_E1P4_map_update,
    integral_smul_measure, ENNReal.toReal_ofReal (Fact.out : 0 < L).le, Complex.real_smul]

theorem LLFPB5_aux_E1P4_fibre_coeff {N : ℕ} (L : ℝ) [Fact (0 < L)] (a b : Fin N) (hab : a ≠ b)
    (F : (Fin N → AddCircle L) → ℂ) (hF : Continuous F) (r : HamN.PairLat N b) (n : ℤ) :
    fourierCoeff (T := L) (fun t : AddCircle L => ∫ x, conj (HamN.charN L N r.1 x) *
        F (Function.update x b (x a + t))
        ∂(Measure.pi fun _ : Fin N => (volume : Measure (AddCircle L)))) n =
      ∫ y, conj (HamN.charN L N (HamN.pairSplit a b hab (r, n)) y) * F y
        ∂(Measure.pi fun _ : Fin N => (volume : Measure (AddCircle L))) := by
  have hL : (0 : ℝ) < L := Fact.out
  set μ : Measure (Fin N → AddCircle L) := Measure.pi fun _ : Fin N => (volume : Measure (AddCircle L)) with hμ
  set G : (Fin N → AddCircle L) → ℂ := fun y =>
    conj (HamN.charN L N (HamN.pairSplit a b hab (r, n)) y) * F y with hG
  have hGc : Continuous G :=
    (Complex.continuous_conj.comp (LLFPB5_aux_E1P4_charN_continuous L _)).mul hF
  have hΦ := LLFPB5_aux_E1P4_integrand_continuous L a b r F hF
  have hInt : Integrable (fun z : (Fin N → AddCircle L) × AddCircle L =>
      fourier (-n) z.2 * (conj (HamN.charN L N r.1 z.1) * F (Function.update z.1 b (z.1 a + z.2))))
      (μ.prod volume) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    exact (((fourier (-n)).continuous.comp continuous_snd)).mul hΦ
  have e1 : fourierCoeff (T := L) (fun t : AddCircle L => ∫ x, conj (HamN.charN L N r.1 x) * F (Function.update x b (x a + t)) ∂μ) n =
      (L : ℂ)⁻¹ * ∫ t, fourier (-n) t *
        (∫ x, conj (HamN.charN L N r.1 x) * F (Function.update x b (x a + t)) ∂μ) := by
    unfold fourierCoeff
    rw [AddCircle.integral_haarAddCircle, Complex.real_smul]
    simp only [smul_eq_mul, Complex.ofReal_inv]
  rw [e1]
  have e2 : ∫ t, fourier (-n) t *
        (∫ x, conj (HamN.charN L N r.1 x) * F (Function.update x b (x a + t)) ∂μ) =
      ∫ z, fourier (-n) z.2 * (conj (HamN.charN L N r.1 z.1) *
        F (Function.update z.1 b (z.1 a + z.2))) ∂(μ.prod volume) := by
    rw [integral_prod_symm _ hInt]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    rw [integral_const_mul]
  have e3 : ∀ z : (Fin N → AddCircle L) × AddCircle L,
      fourier (-n) z.2 * (conj (HamN.charN L N r.1 z.1) *
        F (Function.update z.1 b (z.1 a + z.2))) =
      (fun w : (Fin N → AddCircle L) × AddCircle L => G (Function.update w.1 b w.2))
        (z.1, z.1 a + z.2) := by
    intro z
    simp only [hG]
    rw [← mul_assoc, LLFPB5_aux_E1P4_pointwise L a b hab r n z.1 z.2]
  have hsh := LLFPB5_aux_E1P4_shear L a
  have hHc : Continuous (fun w : (Fin N → AddCircle L) × AddCircle L =>
      G (Function.update w.1 b w.2)) := hGc.comp (continuous_fst.update b continuous_snd)
  have e4 : ∫ z, (fun w : (Fin N → AddCircle L) × AddCircle L =>
        G (Function.update w.1 b w.2)) (z.1, z.1 a + z.2) ∂(μ.prod volume) =
      ∫ w, G (Function.update w.1 b w.2) ∂(μ.prod volume) := by
    have h := integral_map (μ := μ.prod volume)
      (φ := fun z : (Fin N → AddCircle L) × AddCircle L => (z.1, z.1 a + z.2))
      (f := fun w : (Fin N → AddCircle L) × AddCircle L => G (Function.update w.1 b w.2))
      hsh.measurable.aemeasurable (by rw [hsh.map_eq]; exact hHc.aestronglyMeasurable)
    rw [hsh.map_eq] at h
    exact h.symm
  rw [e2, integral_congr_ae (Filter.Eventually.of_forall e3), e4,
    LLFPB5_aux_E1P4_integral_update L b G hGc]
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  rw [← mul_assoc, inv_mul_cancel₀ hL', one_mul]

theorem LLFPB5_aux_E1P4_param_continuous (L : ℝ) [Fact (0 < L)] (N : ℕ)
    (f : AddCircle L → (Fin N → AddCircle L) → ℂ) (hf : Continuous (Function.uncurry f)) :
    Continuous (fun t => ∫ x, f t x ∂(Measure.pi fun _ : Fin N => (volume : Measure (AddCircle L)))) := by
  have := continuous_parametric_integral_of_continuous
    (μ := Measure.pi fun _ : Fin N => (volume : Measure (AddCircle L))) hf isCompact_univ
  rwa [Measure.restrict_univ] at this

theorem LLFPB5_aux_E1P4_fibre_continuous {N : ℕ} (L : ℝ) [Fact (0 < L)] (a b : Fin N)
    (F : (Fin N → AddCircle L) → ℂ) (hF : Continuous F) (r : HamN.PairLat N b) :
    Continuous (fun t : AddCircle L => ∫ x, conj (HamN.charN L N r.1 x) *
        F (Function.update x b (x a + t))
        ∂(Measure.pi fun _ : Fin N => (volume : Measure (AddCircle L)))) := by
  have hcont : Continuous (Function.uncurry fun (t : AddCircle L) (x : Fin N → AddCircle L) =>
      conj (HamN.charN L N r.1 x) * F (Function.update x b (x a + t))) := by
    show Continuous fun q : AddCircle L × (Fin N → AddCircle L) =>
      conj (HamN.charN L N r.1 q.2) * F (Function.update q.2 b (q.2 a + q.1))
    have h1 : Continuous fun q : AddCircle L × (Fin N → AddCircle L) =>
        conj (HamN.charN L N r.1 q.2) :=
      Complex.continuous_conj.comp ((LLFPB5_aux_E1P4_charN_continuous L r.1).comp continuous_snd)
    have h2 : Continuous fun q : AddCircle L × (Fin N → AddCircle L) =>
        Function.update q.2 b (q.2 a + q.1) :=
      continuous_snd.update b (((continuous_apply a).comp continuous_snd).add continuous_fst)
    exact h1.mul (hF.comp h2)
  exact LLFPB5_aux_E1P4_param_continuous L N (fun (t : AddCircle L) (x : Fin N → AddCircle L) =>
    conj (HamN.charN L N r.1 x) * F (Function.update x b (x a + t))) hcont
-- AUX-END LLFPB4_B5_relative_fibre_coefficients
-- NEW: relative-coordinate circle fibre with duplicated b integration retained.
-- charN is normalized in N dimensions. The redundant b integral cancels
-- the 1/L in one-dimensional fourierCoeff, so no sqrt L is missing.
def LLFPB4_B5_relativeFibre {N : ℕ} (L : ℝ) [Fact (0 < L)]
    (p : HamN.PairIdx N) (F : (Fin N → AddCircle L) → ℂ)
    (r : HamN.PairLat N p.1.2) (t : AddCircle L) : ℂ :=
  ∫ x, conj (HamN.charN L N r.1 x) *
    F (Function.update x p.1.2 (x p.1.1 + t))
    ∂(Measure.pi fun _ : Fin N => (volume : Measure (AddCircle L)))
theorem LLFPB4_B5_relative_fibre_coefficients
    {N : ℕ} (L : ℝ) [Fact (0 < L)] (p : HamN.PairIdx N)
    (u : HamN.SymSec L N) (F : (Fin N → AddCircle L) → ℂ)
    (hF : Continuous F)
    (hrep : (u : (Fin N → AddCircle L) → ℂ) =ᵐ[
      Measure.pi fun _ : Fin N => (volume : Measure (AddCircle L))] F)
    (r : HamN.PairLat N p.1.2) :
    Continuous (LLFPB4_B5_relativeFibre L p F r) ∧
    ∀ n : ℤ, fourierCoeff (T := L) (LLFPB4_B5_relativeFibre L p F r) n =
      HamN.coefSec L N u
        (HamN.pairSplit p.1.1 p.1.2 (ne_of_lt p.2) (r, n)) := by
  refine ⟨?_, fun n => ?_⟩
  · exact LLFPB5_aux_E1P4_fibre_continuous L p.1.1 p.1.2 F hF r
  · have h := LLFPB5_aux_E1P4_fibre_coeff L p.1.1 p.1.2 (ne_of_lt p.2) F hF r n
    refine h.trans ?_
    unfold HamN.coefSec
    rw [HamN.cSector_apply, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [HamN.fourierVecN_ae (L := L) (N := N)
      (HamN.pairSplit p.1.1 p.1.2 (ne_of_lt p.2) (r, n)), hrep] with x h1 h2
    rw [h1, h2]
    simp [mul_comm]

-- B4-0012-330
theorem LLFPB4_B5_classical_diagonal_coefficient
    {N : ℕ} (L : ℝ) [Fact (0 < L)] (p : HamN.PairIdx N)
    (u : HamN.SymSec L N) (hu : HamN.IsH1N L N u)
    (F : (Fin N → AddCircle L) → ℂ) (hF : Continuous F)
    (hrep : (u : (Fin N → AddCircle L) → ℂ) =ᵐ[
      Measure.pi fun _ : Fin N => (volume : Measure (AddCircle L))] F)
    (r : HamN.PairLat N p.1.2) :
    HamN.diagTraceN L N p u r =
      ∫ x, conj (HamN.charN L N r.1 x) * F (HamN.diagSubst p.1.1 p.1.2 x)
        ∂(Measure.pi fun _ : Fin N => (volume : Measure (AddCircle L))) := by
  obtain ⟨hcont, hcoef⟩ := LLFPB4_B5_relative_fibre_coefficients L p u F hF hrep r
  let G : C(AddCircle L, ℂ) := ⟨LLFPB4_B5_relativeFibre L p F r, hcont⟩
  have hGc : ∀ n : ℤ, fourierCoeff (T := L) G n =
      HamN.coefSec L N u (HamN.pairSplit p.1.1 p.1.2 (ne_of_lt p.2) (r, n)) := hcoef
  have hsumm : Summable (fourierCoeff (T := L) G) := by
    have h1 : Summable fun n : ℤ => ‖fourierCoeff (T := L) G n‖ := by
      refine (LLFPB4_B5_pair_fibre_absolute L u hu p r).congr fun n => ?_
      rw [hGc n]
    exact h1.of_norm
  have h0 := LLFPB4_B5_fibre_fourier_at_zero L G hsumm
  unfold HamN.diagTraceN
  simp_rw [← hGc]
  rw [← h0]
  show LLFPB4_B5_relativeFibre L p F r 0 = _
  unfold LLFPB4_B5_relativeFibre
  simp [HamN.diagSubst]

-- B4-0012-331
-- AUX-BEGIN LLFPB4_B5_finite_diagonal_pairing
theorem LLFPB5_aux_E1P4_trig_pad {N : ℕ} (L : ℝ) [Fact (0 < L)] (S U : Finset (Fin N → ℤ))
    (c : (Fin N → ℤ) → ℂ) (hSU : S ⊆ U) :
    HamN.trigPoly (L := L) S c =
      HamN.trigPoly (L := L) U (fun m => if m ∈ S then c m else 0) := by
  funext x
  unfold HamN.trigPoly
  rw [← Finset.sum_subset hSU]
  · refine Finset.sum_congr rfl fun m hm => ?_
    simp [hm]
  · intro m _ hm
    simp [hm]

theorem LLFPB5_aux_E1P4_integral_conj_mul_trigPoly {N : ℕ} (L : ℝ) [Fact (0 < L)]
    (U : Finset (Fin N → ℤ)) (d c : (Fin N → ℤ) → ℂ) :
    ∫ x, conj (HamN.trigPoly (L := L) U d x) * HamN.trigPoly (L := L) U c x
        ∂(Measure.pi fun _ : Fin N => (volume : Measure (AddCircle L))) =
      ∑ m ∈ U, conj (d m) * c m := by
  have h2 : ⟪HamN.trigVec (L := L) U d, HamN.trigVec (L := L) U c⟫_ℂ =
      ∫ x, conj (HamN.trigPoly (L := L) U d x) * HamN.trigPoly (L := L) U c x
        ∂(Measure.pi fun _ : Fin N => (volume : Measure (AddCircle L))) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [HamN.trigVec_ae (L := L) U d, HamN.trigVec_ae (L := L) U c] with x h1 h2
    rw [h1, h2]
    simp [mul_comm]
  rw [← h2]
  unfold HamN.trigVec
  rw [(HamN.fourierVecN_orthonormal L N).inner_sum]
-- AUX-END LLFPB4_B5_finite_diagonal_pairing
theorem LLFPB4_B5_finite_diagonal_pairing
    {N : ℕ} (L : ℝ) [Fact (0 < L)] (p : HamN.PairIdx N)
    (S T : Finset (Fin N → ℤ)) (c d : (Fin N → ℤ) → ℂ) :
    (∫ x, conj (HamN.trigPoly (L := L) T d (HamN.diagSubst p.1.1 p.1.2 x)) *
      HamN.trigPoly (L := L) S c (HamN.diagSubst p.1.1 p.1.2 x)
      ∂(Measure.pi fun _ : Fin N => (volume : Measure (AddCircle L)))) =
    ∑' r : HamN.PairLat N p.1.2,
      conj (∑' n : ℤ, if HamN.pairSplit p.1.1 p.1.2 (ne_of_lt p.2) (r, n) ∈ T
        then d (HamN.pairSplit p.1.1 p.1.2 (ne_of_lt p.2) (r, n)) else 0) *
      (∑' n : ℤ, if HamN.pairSplit p.1.1 p.1.2 (ne_of_lt p.2) (r, n) ∈ S
        then c (HamN.pairSplit p.1.1 p.1.2 (ne_of_lt p.2) (r, n)) else 0) := by
  obtain ⟨⟨a, b⟩, hlt⟩ := p
  dsimp only
  have hab : a ≠ b := ne_of_lt hlt
  set T' := T.image (HamN.mergeMode a b) with hT'
  set S' := S.image (HamN.mergeMode a b) with hS'
  set U := T' ∪ S' with hU
  have hzeroT : ∀ r : Fin N → ℤ, r ∉ T' → HamN.fibreSum a b T d r = 0 := by
    intro r hr
    unfold HamN.fibreSum
    have : (T.filter fun m => HamN.mergeMode a b m = r) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro m hm
      rw [Finset.mem_filter] at hm
      exact hr (by rw [hT', Finset.mem_image]; exact ⟨m, hm.1, hm.2⟩)
    rw [this, Finset.sum_empty]
  have hzeroS : ∀ r : Fin N → ℤ, r ∉ S' → HamN.fibreSum a b S c r = 0 := by
    intro r hr
    unfold HamN.fibreSum
    have : (S.filter fun m => HamN.mergeMode a b m = r) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro m hm
      rw [Finset.mem_filter] at hm
      exact hr (by rw [hS', Finset.mem_image]; exact ⟨m, hm.1, hm.2⟩)
    rw [this, Finset.sum_empty]
  -- left side
  have hL : (∫ x, conj (HamN.trigPoly (L := L) T d (HamN.diagSubst a b x)) *
      HamN.trigPoly (L := L) S c (HamN.diagSubst a b x)
      ∂(Measure.pi fun _ : Fin N => (volume : Measure (AddCircle L)))) =
      ∑ r ∈ U, conj (HamN.fibreSum a b T d r) * HamN.fibreSum a b S c r := by
    simp only [HamN.trigPoly_diagSubst a b hab]
    rw [LLFPB5_aux_E1P4_trig_pad L T' U (HamN.fibreSum a b T d) Finset.subset_union_left,
      LLFPB5_aux_E1P4_trig_pad L S' U (HamN.fibreSum a b S c) Finset.subset_union_right,
      LLFPB5_aux_E1P4_integral_conj_mul_trigPoly]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases h1 : r ∈ T' <;> by_cases h2 : r ∈ S'
    · simp [h1, h2]
    · simp [h1, h2, hzeroS r h2]
    · simp [h1, h2, hzeroT r h1]
    · simp [h1, h2, hzeroT r h1]
  -- right side
  have hRT : ∀ r : HamN.PairLat N b, (∑' n : ℤ, if HamN.pairSplit a b hab (r, n) ∈ T then
      d (HamN.pairSplit a b hab (r, n)) else 0) = HamN.fibreSum a b T d r.1 :=
    fun r => HamN.tsum_pairSplit_eq_fibreSum a b hab T d r
  have hRS : ∀ r : HamN.PairLat N b, (∑' n : ℤ, if HamN.pairSplit a b hab (r, n) ∈ S then
      c (HamN.pairSplit a b hab (r, n)) else 0) = HamN.fibreSum a b S c r.1 :=
    fun r => HamN.tsum_pairSplit_eq_fibreSum a b hab S c r
  simp only [hRT, hRS]
  have hz : ∀ r : {r : Fin N → ℤ // r b = 0},
      r ∉ U.subtype (fun r : Fin N → ℤ => r b = 0) →
      conj (HamN.fibreSum a b T d r.1) * HamN.fibreSum a b S c r.1 = 0 := by
    intro r hr
    have hrU : r.1 ∉ U := fun h => hr (by rw [Finset.mem_subtype]; exact h)
    have h1 : r.1 ∉ T' := fun h => hrU (Finset.mem_union_left _ h)
    rw [hzeroT r.1 h1]
    simp
  have h : ∑' r : {r : Fin N → ℤ // r b = 0},
      conj (HamN.fibreSum a b T d r.1) * HamN.fibreSum a b S c r.1 =
      ∑ r ∈ U.subtype (fun r : Fin N → ℤ => r b = 0),
        conj (HamN.fibreSum a b T d r.1) * HamN.fibreSum a b S c r.1 := tsum_eq_sum hz
  have h2 := Finset.sum_subtype_of_mem (s := U) (p := fun r : Fin N → ℤ => r b = 0)
    (fun r => conj (HamN.fibreSum a b T d r) * HamN.fibreSum a b S c r)
    (fun r hr => by
      rcases Finset.mem_union.1 hr with h | h
      · obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 h
        exact HamN.mergeMode_b a b m
      · obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 h
        exact HamN.mergeMode_b a b m)
  rw [hL]
  exact h2.symm.trans h.symm

end LiebLiniger.FixedPeriod.Quantum
