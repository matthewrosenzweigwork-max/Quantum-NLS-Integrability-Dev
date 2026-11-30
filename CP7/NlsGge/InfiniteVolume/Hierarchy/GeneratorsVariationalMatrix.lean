import NlsGge.InfiniteVolume.Hierarchy.GeneratorsVariationalSeries

/-!
# IN-HIERARCHY-GENERATOR clause (1), step V3: the Riccati matrix is the generator series

With `d = 1 − XY` (formally invertible, `e = d⁻¹`), the series `Ã = (1+XY)e`, `B̃ = −2Xe`,
`C̃ = 2Ye` satisfy the defining recurrence of `pABC` (DEF-HI-GENERATOR) and therefore coincide

-/

set_option autoImplicit false
noncomputable section
open MvPolynomial

namespace NlsGge.InfiniteVolume.Hierarchy

/-! ## uniqueness for the recurrence -/

theorem sum_Ioo_zero_eq_range (g : ℕ → JetPoly) (n : ℕ) :
    ∑ k ∈ Finset.Ioo 0 (n + 1), g k = ∑ i ∈ Finset.range n, g (i + 1) := by
  have h : Finset.Ioo 0 (n + 1) = Finset.Icc 1 n := by
    ext k; simp only [Finset.mem_Ioo, Finset.mem_Icc]; omega
  rw [h, sum_Icc_one_eq_range]

theorem eq_pABC_of_rec (a b c : ℕ → JetPoly) (ha0 : a 0 = 1) (hb0 : b 0 = 0) (hc0 : c 0 = 0)
    (hb : ∀ n, b (n + 1) = C (Complex.I / 2) * (jetDer (b n) + 2 * X (0, false) * a n))
    (hc : ∀ n, c (n + 1) = C (-(Complex.I / 2)) * (jetDer (c n) - 2 * X (0, true) * a n))
    (hd : ∀ n, ∑ p ∈ Finset.antidiagonal (n + 1), (a p.1 * a p.2 + b p.1 * c p.2) = 0) :
    ∀ n, (a n, b n, c n) = pABC n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · rw [pABC_zero, ha0, hb0, hc0]
    have ihn := ih n (by omega)
    rw [pABC_succ]
    have e0 : a n = (pABC n).1 := congrArg Prod.fst ihn
    have e1 : b n = (pABC n).2.1 := congrArg (fun t => t.2.1) ihn
    have e2 : c n = (pABC n).2.2 := congrArg (fun t => t.2.2) ihn
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show a (n + 1) = _
      have h := hd n
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => a i * a j + b i * c j),
        Finset.sum_range_succ, Finset.sum_range_succ', Nat.sub_self, Nat.sub_zero] at h
      simp only [ha0, hb0, hc0, zero_mul, mul_zero, add_zero, one_mul, mul_one] at h
      rw [Finset.sum_attach (Finset.Ioo 0 (n + 1)) (fun k => (pABC k).1 * (pABC (n + 1 - k)).1 +
        (pABC k).2.1 * (pABC (n + 1 - k)).2.2), sum_Ioo_zero_eq_range]
      have hs : ∑ i ∈ Finset.range n, ((pABC (i + 1)).1 * (pABC (n + 1 - (i + 1))).1 +
          (pABC (i + 1)).2.1 * (pABC (n + 1 - (i + 1))).2.2) =
          ∑ i ∈ Finset.range n, (a (i + 1) * a (n + 1 - (i + 1)) + b (i + 1) * c (n + 1 - (i + 1))) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := Finset.mem_range.mp hi
        have f1 := ih (i + 1) (by omega)
        have f2 := ih (n + 1 - (i + 1)) (by omega)
        rw [← f1, ← f2]
      rw [hs]
      have hhalf : (C (-(1 / 2 : ℂ)) : JetPoly) * 2 = -1 := by
        rw [two_eq_C, ← map_mul]; norm_num
      linear_combination (-(C (-(1 / 2 : ℂ)) : JetPoly)) * h + a (n + 1) * hhalf
    · show b (n + 1) = _
      rw [hb n, e0, e1]
    · show c (n + 1) = _
      rw [hc n, e0, e2]

/-! ## the Riccati matrix -/

abbrev qs : PowerSeries JetPoly := PowerSeries.C (X (0, false))
abbrev rs : PowerSeries JetPoly := PowerSeries.C (X (0, true))

/-- `Y = Σ (2i)^{-n} p_n s^n` -/
def Ys : PowerSeries JetPoly := ricS false (2 * Complex.I)⁻¹
/-- `X = Σ (−2i)^{-n} p_n(r, q) s^n` -/
def Xs : PowerSeries JetPoly := ricS true (-(2 * Complex.I))⁻¹

theorem two_I_ne : (2 * Complex.I) ≠ 0 := by simp

theorem Ys_ode : cs (2 * Complex.I) * Ys = PowerSeries.X * (sD Ys - rs + qs * Ys ^ 2) := by
  have h := ricS_ode false (2 * Complex.I)⁻¹ (2 * Complex.I) (mul_inv_cancel₀ two_I_ne)
  rw [kap_X, kap_X] at h
  exact h

theorem Xs_ode : cs (-(2 * Complex.I)) * Xs = PowerSeries.X * (sD Xs - qs + rs * Xs ^ 2) := by
  have h := ricS_ode true (-(2 * Complex.I))⁻¹ (-(2 * Complex.I))
    (mul_inv_cancel₀ (neg_ne_zero.mpr two_I_ne))
  rw [kap_X, kap_X] at h
  exact h

def dS : PowerSeries JetPoly := 1 - Xs * Ys

theorem constantCoeff_dS : PowerSeries.constantCoeff dS = ((1 : JetPolyˣ) : JetPoly) := by
  rw [dS, map_sub, map_one, map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, Xs,
    coeff_zero_ricS]
  simp

def eS : PowerSeries JetPoly := PowerSeries.invOfUnit dS 1

theorem dS_mul_eS : dS * eS = 1 := PowerSeries.mul_invOfUnit dS 1 constantCoeff_dS

theorem constantCoeff_eS : PowerSeries.constantCoeff eS = 1 := by
  rw [eS, PowerSeries.constantCoeff_invOfUnit]; simp

theorem sD_eS : sD eS = -(eS * eS * sD dS) := by
  have h : sD (dS * eS) = 0 := by rw [dS_mul_eS, sD_one]
  rw [sD_mul] at h
  linear_combination eS * h - sD eS * dS_mul_eS

theorem sD_dS : sD dS = -(sD Xs * Ys + Xs * sD Ys) := by
  rw [dS, sD_sub, sD_one, sD_mul]; ring

theorem C_two' : (C (2 : ℂ) : JetPoly) = 2 := map_ofNat C 2
theorem PC_two : (PowerSeries.C (2 : JetPoly)) = 2 := map_ofNat PowerSeries.C 2

theorem cs_two_I : cs (2 * Complex.I) = 2 * cs Complex.I := by simp [cs, C_two', PC_two]
theorem cs_neg_two_I : cs (-(2 * Complex.I)) = -(2 * cs Complex.I) := by simp [cs, C_two', PC_two]
theorem cs_I_sq : cs Complex.I * cs Complex.I = -1 := by
  rw [cs, ← map_mul, ← map_mul, Complex.I_mul_I]; simp
theorem cs_half : 2 * cs (Complex.I / 2) = cs Complex.I := by
  rw [show (2 : PowerSeries JetPoly) = cs 2 by simp [cs, C_two', PC_two], cs, cs, cs, ← map_mul, ← map_mul]
  congr 2; ring

theorem hYs : PowerSeries.X * sD Ys =
    2 * cs Complex.I * Ys + PowerSeries.X * rs - PowerSeries.X * qs * Ys ^ 2 := by
  have h := Ys_ode
  rw [cs_two_I] at h
  linear_combination -h

theorem hXs : PowerSeries.X * sD Xs =
    -(2 * cs Complex.I * Xs) + PowerSeries.X * qs - PowerSeries.X * rs * Xs ^ 2 := by
  have h := Xs_ode
  rw [cs_neg_two_I] at h
  linear_combination -h

theorem hEs : PowerSeries.X * sD eS = PowerSeries.X * (qs * Ys + rs * Xs) * eS := by
  have H1 := sD_eS
  have H2 := sD_dS
  have H3 := hXs
  have H4 := hYs
  have H6 := dS_mul_eS
  have H7 : dS = 1 - Xs * Ys := rfl
  linear_combination PowerSeries.X * H1 - PowerSeries.X * eS ^ 2 * H2 + eS ^ 2 * Ys * H3 +
    eS ^ 2 * Xs * H4 + PowerSeries.X * (qs * Ys + rs * Xs) * eS * H6 -
    PowerSeries.X * (qs * Ys + rs * Xs) * eS ^ 2 * H7

def At : PowerSeries JetPoly := (1 + Xs * Ys) * eS
def Bt : PowerSeries JetPoly := cs (-2) * (Xs * eS)
def Ct : PowerSeries JetPoly := cs 2 * (Ys * eS)

theorem cs_neg_two : cs (-2) = -2 := by simp [cs, C_two', PC_two]
theorem cs_two : cs 2 = 2 := by simp [cs, C_two', PC_two]

theorem At_sq_add : At * At + Bt * Ct = 1 := by
  have H6 := dS_mul_eS
  have H7 : dS = 1 - Xs * Ys := rfl
  rw [At, Bt, Ct, cs_neg_two, cs_two]
  linear_combination (dS * eS + 1) * H6 - eS ^ 2 * (dS + 1 - Xs * Ys) * H7

theorem Bt_rec : Bt = PowerSeries.X *
    (cs (Complex.I / 2) * (sD Bt + PowerSeries.C (2 * X (0, false)) * At)) := by
  have hsB : sD Bt = cs (-2) * (sD Xs * eS + Xs * sD eS) := by
    rw [Bt, sD_mul, sD_mul, sD_cs]; ring
  have hq : PowerSeries.C (2 * X (0, false) : JetPoly) = 2 * qs := by simp [PC_two]
  rw [hsB, hq, At, Bt, cs_neg_two]
  have H3 := hXs
  have He := hEs
  have Hh := cs_half
  have Hi := cs_I_sq
  linear_combination 2 * cs (Complex.I / 2) * eS * H3 + 2 * cs (Complex.I / 2) * Xs * He -
    2 * cs Complex.I * Xs * eS * Hh - 2 * Xs * eS * Hi

theorem Ct_rec : Ct = PowerSeries.X *
    (cs (-(Complex.I / 2)) * (sD Ct - PowerSeries.C (2 * X (0, true)) * At)) := by
  have hsC : sD Ct = cs 2 * (sD Ys * eS + Ys * sD eS) := by
    rw [Ct, sD_mul, sD_mul, sD_cs]; ring
  have hr : PowerSeries.C (2 * X (0, true) : JetPoly) = 2 * rs := by simp [PC_two]
  have hneg : cs (-(Complex.I / 2)) = -cs (Complex.I / 2) := by simp [cs, C_two', PC_two]
  rw [hsC, hr, At, Ct, cs_two, hneg]
  have H4 := hYs
  have He := hEs
  have Hh := cs_half
  have Hi := cs_I_sq
  linear_combination 2 * cs (Complex.I / 2) * eS * H4 + 2 * cs (Complex.I / 2) * Ys * He +
    2 * Ys * eS * Hi + 2 * cs Complex.I * Ys * eS * Hh

/-! ## coefficient identification -/

theorem coeff_succ_rec (F G : PowerSeries JetPoly) (c : ℂ) (h : F = PowerSeries.X * (cs c * G))
    (n : ℕ) : PowerSeries.coeff (n + 1) F = C c * PowerSeries.coeff n G := by
  rw [h, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul]

theorem coeff_zero_rec (F G : PowerSeries JetPoly) (c : ℂ) (h : F = PowerSeries.X * (cs c * G)) :
    PowerSeries.coeff 0 F = 0 := by
  rw [h, PowerSeries.coeff_zero_X_mul]

/-- the Riccati matrix series coincides with the generator recurrence -/
theorem riccati_matrix_eq_pABC (n : ℕ) :
    (PowerSeries.coeff n At, PowerSeries.coeff n Bt, PowerSeries.coeff n Ct) = pABC n := by
  refine eq_pABC_of_rec (fun n => PowerSeries.coeff n At) (fun n => PowerSeries.coeff n Bt)
    (fun n => PowerSeries.coeff n Ct) ?_ (coeff_zero_rec _ _ _ Bt_rec) (coeff_zero_rec _ _ _ Ct_rec)
    ?_ ?_ ?_ n
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, At, map_mul, constantCoeff_eS, map_add,
      map_one, map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, Xs, coeff_zero_ricS]
    simp
  · intro n
    rw [coeff_succ_rec _ _ _ Bt_rec, map_add, coeff_sD, PowerSeries.coeff_C_mul]
  · intro n
    rw [coeff_succ_rec _ _ _ Ct_rec, map_sub, coeff_sD, PowerSeries.coeff_C_mul]
  · intro n
    have h := congrArg (PowerSeries.coeff (n + 1)) At_sq_add
    rw [map_add, PowerSeries.coeff_mul, PowerSeries.coeff_mul, ← Finset.sum_add_distrib,
      PowerSeries.coeff_one, if_neg (by omega)] at h
    exact h

theorem coeff_Bt (n : ℕ) : PowerSeries.coeff n Bt = (pABC n).2.1 :=
  congrArg (fun t => t.2.1) (riccati_matrix_eq_pABC n)

theorem coeff_Ct (n : ℕ) : PowerSeries.coeff n Ct = (pABC n).2.2 :=
  congrArg (fun t => t.2.2) (riccati_matrix_eq_pABC n)

end NlsGge.InfiniteVolume.Hierarchy
