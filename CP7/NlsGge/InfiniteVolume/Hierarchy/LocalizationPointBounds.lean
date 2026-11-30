import NlsGge.InfiniteVolume.Hierarchy.LocalizationEnergyC1
import NlsGge.InfiniteVolume.Hierarchy.LocalizationInterpolation

/-!
# HI-14: the per-time energy inequalities in the model space (hard-chain, round 68)

For a coefficient family `C` (smooth, derivatives through `j−1` of the `ν ≤ 2j−2` coefficients bounded by `K ≥ 1`), the
operator `A = opSC j C` (`(-1)^j ∂^{2j} + R`) and any `g ∈ SCSpace`:

* `inner_opSC_self`: `⟪A g, g⟫ = ‖∂^j g‖² + Re ∫ ḡ R g` (integration by parts, `opPair_idCoeff_shift`);
* `coercive_time`: with `K₁ = (C_r + 1) K`, `M = 1 + C' K₁^j` (`C_r` from `remainder_pairing_bound`, `c_j, C'` from
  `coercivity_abstract`, all depending only on `j`), `y = ⟪A g, g⟫ + M ‖g‖²` satisfies
  `c_j ‖g‖²_{H^j} ≤ y ≤ (2 + K₁ + C' K₁^j) ‖g‖²_{H^j}`;
* `deriv_time_bound`: with a second family `Ct` (bound `Kt`) and any `F ∈ SCSpace`,
  `|⟪Ȧ g, g⟫ + M⟪g, J₀Ag − AJ₀g⟫ + 2⟪Ag + Mg, F⟫| ≤ (C_r Kt + 2 C_c K M)/c_j · y + 2 (C_p + 2 + C'') /√c_j · K^j √y ‖F‖_{H^j}`
  (`C_c` from `commutator_pairing_bound`, `C_p` from `hiOperator_pairing_bound_y`, `C'' = C' (C_r+1)^j`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ContDiff ComplexConjugate RealInnerProductSpace

namespace NlsGge.InfiniteVolume.Hierarchy

open LocalizationModel LocalizationAssembly CP7HI14Probe

theorem re_conj_mul_comm (a b : ℂ) : (conj a * b).re = (conj b * a).re := by
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring

theorem inner_SC_eq_re (g h : SCSpace) : ⟪g, h⟫ = ∫ x, (conj (fn g x) * fn h x).re := by
  rw [inner_eq]; exact (integral_re (integrable_conj_mul g h)).symm

theorem inner_self_SC (g : SCSpace) : ⟪g, g⟫ = ∫ x, ‖iteratedDeriv 0 (fn g) x‖ ^ 2 := by
  rw [real_inner_self_eq_norm_sq, norm_sq_eq, iteratedDeriv_zero]

theorem opPair_id_self (φ : ℝ → ℂ) : opPair idCoeff φ φ = ∫ x, ‖φ x‖ ^ 2 := by
  unfold opPair
  congr 1
  funext x
  simp only [idCoeff, ContinuousLinearMap.id_apply]
  rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- `⟪A g, g⟫ = ‖∂^j g‖² + Re ∫ ḡ R g` -/
theorem inner_opSC_self (j : ℕ) (C : ℕ → ℝ → ℂ →L[ℝ] ℂ) (hC : ∀ ν, ContDiff ℝ ∞ (C ν)) (g : SCSpace) :
    ⟪opSC j C hC g, g⟫ = (∫ x, ‖iteratedDeriv j (fn g) x‖ ^ 2) +
      ∫ x, (conj (fn g x) * remainderOp j C (fn g) x).re := by
  have hg := fn_smooth g
  have hgc := fn_cpt g
  rw [inner_SC_eq_re, fn_opSC]
  have e1 : (fun x => (conj (hiOperator j C (fn g) x) * fn g x).re) = fun x =>
      (-1 : ℝ) ^ j * (conj (fn g x) * idCoeff x (iteratedDeriv (2 * j) (fn g) x)).re +
        (conj (fn g x) * remainderOp j C (fn g) x).re := by
    funext x
    rw [re_conj_mul_comm]
    simp only [hiOperator, mul_add, Complex.add_re]
    congr 1
    have := congrFun (pairing_re_const_mul ((-1 : ℝ) ^ j) (fn g) (iteratedDeriv (2 * j) (fn g))) x
    simpa only [principalOp] using this
  have hP : Integrable (fun x => (conj (fn g x) * idCoeff x (iteratedDeriv (2 * j) (fn g) x)).re) :=
    integrable_pairing idCoeff continuous_const (fn g) (iteratedDeriv (2 * j) (fn g)) hg.continuous hgc
      (iteratedDeriv_smooth hg _).continuous
  have hR : Integrable (fun x => (conj (fn g x) * remainderOp j C (fn g) x).re) := by
    have e : (fun x => (conj (fn g x) * remainderOp j C (fn g) x).re) =
        fun x => (conj (fn g x) * idCoeff x (remainderOp j C (fn g) x)).re := rfl
    rw [e]
    exact integrable_pairing idCoeff continuous_const (fn g) _ hg.continuous hgc
      (ContDiff.sum fun ν _ => (hC ν).clm_apply (iteratedDeriv_smooth hg ν)).continuous
  rw [e1, integral_add (hP.const_mul _) hR, integral_const_mul]
  congr 1
  have hsh := opPair_idCoeff_shift (fn g) (fn g) hg hgc hg j 0 j
  rw [iteratedDeriv_zero, zero_add, ← two_mul] at hsh
  have h2 : ∫ x, (conj (fn g x) * idCoeff x (iteratedDeriv (2 * j) (fn g) x)).re =
      opPair idCoeff (fn g) (iteratedDeriv (2 * j) (fn g)) := rfl
  rw [h2, hsh, opPair_id_self, ← mul_assoc, ← mul_pow]
  norm_num

/-- **coercivity at one time** -/
theorem coercive_time (j : ℕ) (hj : 1 ≤ j) :
    ∃ cj C' Cr : ℝ, 0 < cj ∧ 1 ≤ C' ∧ 0 < Cr ∧ ∀ K : ℝ, 1 ≤ K → ∀ (C : ℕ → ℝ → ℂ →L[ℝ] ℂ)
      (hC : ∀ ν, ContDiff ℝ ∞ (C ν)),
      (∀ ν, ν + 2 ≤ 2 * j → ∀ b, b ≤ j - 1 → ∀ x, ‖iteratedDeriv b (C ν) x‖ ≤ K) → ∀ g : SCSpace,
        cj * lineSobolevNormSq j (fn g) ≤
          ⟪opSC j C hC g, g⟫ + (1 + C' * ((Cr + 1) * K) ^ j) * ⟪g, g⟫ ∧
        ⟪opSC j C hC g, g⟫ + (1 + C' * ((Cr + 1) * K) ^ j) * ⟪g, g⟫ ≤
          (2 + (Cr + 1) * K + C' * ((Cr + 1) * K) ^ j) * lineSobolevNormSq j (fn g) := by
  obtain ⟨cj, C', hcj, hC', hco⟩ := coercivity_abstract j hj
  obtain ⟨Cr, hCr, hrem⟩ := remainder_pairing_bound j hj
  refine ⟨cj, C', Cr, hcj, hC', hCr, fun K hK C hC hb g => ?_⟩
  have hg := fn_smooth g
  have hgc := fn_cpt g
  set a : ℕ → ℝ := fun m => ∫ x, ‖iteratedDeriv m (fn g) x‖ ^ 2 with ha
  have ha0 : ∀ k, 0 ≤ a k := fun k => integral_nonneg fun x => by positivity
  have hint : ∀ m : ℕ, 1 ≤ m → ∀ ε : ℝ, 0 < ε → a m ≤ (ε * a (m + 1) + a (m - 1) / ε) / 2 :=
    fun m hm ε hε => derivative_young (fn g) hg hgc m hm ε hε
  set r := ∫ x, (conj (fn g x) * remainderOp j C (fn g) x).re with hr
  have hK1 : 1 ≤ (Cr + 1) * K := by nlinarith
  have hsumj : lineSobolevNormSq (j - 1) (fn g) = ∑ m ∈ Finset.range j, a m := by
    unfold lineSobolevNormSq; rw [Nat.sub_add_cancel hj]
  have hrb : |r| ≤ (Cr + 1) * K * ∑ m ∈ Finset.range j, a m := by
    have h1 := hrem K (by linarith) C hC hb (fn g) hg hgc
    rw [hsumj] at h1
    have hS : 0 ≤ ∑ m ∈ Finset.range j, a m := Finset.sum_nonneg fun k _ => ha0 k
    calc |r| ≤ Cr * K * ∑ m ∈ Finset.range j, a m := h1
      _ ≤ (Cr + 1) * K * ∑ m ∈ Finset.range j, a m := by
          apply mul_le_mul_of_nonneg_right _ hS; nlinarith
  have hy : ⟪opSC j C hC g, g⟫ + (1 + C' * ((Cr + 1) * K) ^ j) * ⟪g, g⟫ =
      a j + r + (1 + C' * ((Cr + 1) * K) ^ j) * a 0 := by
    rw [inner_opSC_self, inner_self_SC]
  have hH : lineSobolevNormSq j (fn g) = ∑ m ∈ Finset.range (j + 1), a m := rfl
  rw [hy, hH]
  exact hco a ha0 hint ((Cr + 1) * K) hK1 r hrb

/-- **the derivative bound at one time** -/
theorem deriv_time_bound (j : ℕ) (hj : 1 ≤ j) :
    ∃ cj C' Cr Cr' Cc Cp : ℝ, 0 < cj ∧ 1 ≤ C' ∧ 0 < Cr ∧ 0 < Cr' ∧ 0 < Cc ∧ 0 < Cp ∧
      ∀ K : ℝ, 1 ≤ K → ∀ Kt : ℝ, 0 ≤ Kt →
      ∀ (C Ct : ℕ → ℝ → ℂ →L[ℝ] ℂ) (hC : ∀ ν, ContDiff ℝ ∞ (C ν)) (hCt : ∀ ν, ContDiff ℝ ∞ (Ct ν)),
      (∀ ν, ν + 2 ≤ 2 * j → ∀ b, b ≤ j - 1 → ∀ x, ‖iteratedDeriv b (C ν) x‖ ≤ K) →
      (∀ ν, ν + 2 ≤ 2 * j → ∀ b, b ≤ j - 1 → ∀ x, ‖iteratedDeriv b (Ct ν) x‖ ≤ Kt) → ∀ g F : SCSpace,
        cj * lineSobolevNormSq j (fn g) ≤
          ⟪opSC j C hC g, g⟫ + (1 + C' * ((Cr + 1) * K) ^ j) * ⟪g, g⟫ ∧
        ⟪opSC j C hC g, g⟫ + (1 + C' * ((Cr + 1) * K) ^ j) * ⟪g, g⟫ ≤
          (2 + (Cr + 1) * K + C' * ((Cr + 1) * K) ^ j) * lineSobolevNormSq j (fn g) ∧
        |⟪remSC j Ct hCt g, g⟫ + (1 + C' * ((Cr + 1) * K) ^ j) *
            ⟪g, J0SC (opSC j C hC g) - opSC j C hC (J0SC g)⟫ +
            2 * ⟪opSC j C hC g + (1 + C' * ((Cr + 1) * K) ^ j) • g, F⟫| ≤
          (Cr' * Kt + Cc * (2 * K) * (1 + C' * ((Cr + 1) * K) ^ j)) / cj *
              (⟪opSC j C hC g, g⟫ + (1 + C' * ((Cr + 1) * K) ^ j) * ⟪g, g⟫) +
            2 * ((Cp + 2 + C' * (Cr + 1) ^ j) / Real.sqrt cj * K ^ j) *
              Real.sqrt (⟪opSC j C hC g, g⟫ + (1 + C' * ((Cr + 1) * K) ^ j) * ⟪g, g⟫) *
              Real.sqrt (lineSobolevNormSq j (fn F)) := by
  obtain ⟨cj, C', Cr, hcj, hC', hCr, hco⟩ := coercive_time j hj
  obtain ⟨Cr', hCr', hrem⟩ := remainder_pairing_bound j hj
  obtain ⟨Cc, hCc, hcom⟩ := commutator_pairing_bound j hj
  obtain ⟨Cp, hCp, hpair⟩ := hiOperator_pairing_bound_y j hj
  refine ⟨cj, C', Cr, Cr', Cc, Cp, hcj, hC', hCr, hCr', hCc, hCp,
    fun K hK Kt hKt C Ct hC hCt hb hbt g F => ?_⟩
  obtain ⟨hlo, hhi⟩ := hco K hK C hC hb g
  refine ⟨hlo, hhi, ?_⟩
  have hg := fn_smooth g
  have hgc := fn_cpt g
  set M := 1 + C' * ((Cr + 1) * K) ^ j with hM
  set y := ⟪opSC j C hC g, g⟫ + M * ⟪g, g⟫ with hy
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hHn : 0 ≤ lineSobolevNormSq j (fn g) := Finset.sum_nonneg fun m _ => integral_nonneg fun x => by positivity
  have hy0 : 0 ≤ y := le_trans (mul_nonneg hcj.le hHn) hlo
  have hHj : lineSobolevNormSq j (fn g) ≤ y / cj := by
    rw [le_div_iff₀ hcj]; linarith
  have hHj1 : lineSobolevNormSq (j - 1) (fn g) ≤ y / cj := (lineSobolev_mono _ hg hgc j).trans hHj
  -- T1
  have e1 : ⟪remSC j Ct hCt g, g⟫ = ∫ x, (starRingEnd ℂ (fn g x) * remainderOp j Ct (fn g) x).re := by
    rw [inner_SC_eq_re, fn_remSC]
    congr 1; funext x; exact re_conj_mul_comm _ _
  have hT1 : |⟪remSC j Ct hCt g, g⟫| ≤ Cr' * Kt * (y / cj) := by
    rw [e1]
    exact (hrem Kt hKt Ct hCt hbt (fn g) hg hgc).trans
      (mul_le_mul_of_nonneg_left hHj1 (by positivity))
  -- T2
  have e2 : ⟪g, J0SC (opSC j C hC g) - opSC j C hC (J0SC g)⟫ =
      ∫ x, (starRingEnd ℂ (fn g x) * (-Complex.I * hiOperator j C (fn g) x -
        hiOperator j C (J0fun (fn g)) x)).re := by
    rw [inner_SC_eq_re]; rfl
  have hT2 : |⟪g, J0SC (opSC j C hC g) - opSC j C hC (J0SC g)⟫| ≤ Cc * (2 * K) * (y / cj) := by
    rw [e2]
    exact (hcom K (by linarith) C hC hb (fn g) hg hgc).trans
      (mul_le_mul_of_nonneg_left (hHj1) (by positivity))
  -- T3
  have e3 : ⟪opSC j C hC g + M • g, F⟫ =
      ∫ x, (starRingEnd ℂ (fn F x) * (hiOperator j C (fn g) x + (M : ℂ) * fn g x)).re := by
    rw [inner_SC_eq_re]
    congr 1; funext x
    rw [re_conj_mul_comm]
    simp only [fn_add, fn_smul, fn_opSC, Pi.add_apply, Pi.smul_apply, Complex.real_smul]
  have hMb : M ≤ 1 + C' * (Cr + 1) ^ j * K ^ j := by rw [hM, mul_pow, mul_assoc]
  have hT3 : |⟪opSC j C hC g + M • g, F⟫| ≤
      (Cp + 2 + C' * (Cr + 1) ^ j) / Real.sqrt cj * K ^ j * Real.sqrt y *
        Real.sqrt (lineSobolevNormSq j (fn F)) := by
    rw [e3]
    exact hpair cj (C' * (Cr + 1) ^ j) hcj (by positivity) K hK M hM0 hMb C hC hb (fn F) (fn g)
      (fn_smooth F) (fn_cpt F) hg hgc y hlo
  have hsum := abs_add_three ⟪remSC j Ct hCt g, g⟫ (M * ⟪g, J0SC (opSC j C hC g) - opSC j C hC (J0SC g)⟫)
    (2 * ⟪opSC j C hC g + M • g, F⟫)
  rw [abs_mul, abs_mul, abs_of_nonneg hM0, abs_two] at hsum
  have hT2' := mul_le_mul_of_nonneg_left hT2 hM0
  have hT3' := mul_le_mul_of_nonneg_left hT3 (by norm_num : (0 : ℝ) ≤ 2)
  have hfin : Cr' * Kt * (y / cj) + M * (Cc * (2 * K) * (y / cj)) =
      (Cr' * Kt + Cc * (2 * K) * M) / cj * y := by field_simp
  calc _ ≤ _ := hsum
    _ ≤ Cr' * Kt * (y / cj) + M * (Cc * (2 * K) * (y / cj)) +
        2 * ((Cp + 2 + C' * (Cr + 1) ^ j) / Real.sqrt cj * K ^ j * Real.sqrt y *
          Real.sqrt (lineSobolevNormSq j (fn F))) := by linarith
    _ = _ := by rw [hfin]; ring

end NlsGge.InfiniteVolume.Hierarchy
