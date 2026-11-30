import NlsGge.InfiniteVolume.Hierarchy.GeneratorsVariationalMatrix

/-!
# IN-HIERARCHY-GENERATOR clause (1), step V4: the exact first-variation identity

Jet ring with independent variation variables `VarPoly` (`(k,b,false)`: `q^{(k)}` / `r^{(k)}`;
`(k,b,true)`: `δq^{(k)}` / `δr^{(k)}`), spatial derivation `D2`, variation derivation `δv`
(`δv q^{(k)} = δq^{(k)}`, `δv δq^{(k)} = 0`), which commute.  The linearized Riccati equation,

`2 δ(q Y) = δq · C̃ + δr · B̃ − 2 ∂(w δY)`, coefficientwise `var_identity_coeff`.
-/

set_option autoImplicit false
noncomputable section
open MvPolynomial

namespace NlsGge.InfiniteVolume.Hierarchy

abbrev VarPoly := MvPolynomial (ℕ × Bool × Bool) ℂ

def ιR : JetPoly →+* VarPoly := (rename fun v : ℕ × Bool => (v.1, v.2, false)).toRingHom

@[simp] theorem ιR_X (v : ℕ × Bool) : ιR (X v) = X (v.1, v.2, false) := by simp [ιR]
@[simp] theorem ιR_C (c : ℂ) : ιR (C c) = C c := by simp [ιR]

def D2 : Derivation ℂ VarPoly VarPoly := mkDerivation ℂ fun v => X (v.1 + 1, v.2)
def δv : Derivation ℂ VarPoly VarPoly :=
  mkDerivation ℂ fun v => if v.2.2 then 0 else X (v.1, v.2.1, true)

theorem D2_X (v : ℕ × Bool × Bool) : D2 (X v) = X (v.1 + 1, v.2) := mkDerivation_X _ _ _
theorem δv_X (v : ℕ × Bool × Bool) :
    δv (X v) = if v.2.2 then 0 else X (v.1, v.2.1, true) := mkDerivation_X _ _ _
theorem D2_C (c : ℂ) : D2 (C c) = 0 := by
  rw [← MvPolynomial.algebraMap_eq]; exact Derivation.map_algebraMap _ _
theorem δv_C (c : ℂ) : δv (C c) = 0 := by
  rw [← MvPolynomial.algebraMap_eq]; exact Derivation.map_algebraMap _ _

theorem D2_ιR (P : JetPoly) : D2 (ιR P) = ιR (jetDer P) := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [ιR_C, D2_C, jetDer_C, map_zero]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P v hP =>
    have e1 : jetDer (P * X v) = P * X (v.1 + 1, v.2) + X v * jetDer P := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, jetDer_X]
    have e2 : D2 (ιR P * X (v.1, v.2, false)) =
        ιR P * X (v.1 + 1, v.2, false) + X (v.1, v.2, false) * D2 (ιR P) := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, D2_X]
    rw [map_mul, ιR_X, e2, e1, map_add, map_mul, map_mul, ιR_X, ιR_X, hP]

theorem δv_D2 (P : VarPoly) : δv (D2 P) = D2 (δv P) := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [D2_C, δv_C, map_zero, map_zero]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P v hP =>
    have hv : δv (D2 (X v)) = D2 (δv (X v)) := by
      rw [D2_X, δv_X, δv_X]
      split_ifs <;> simp [D2_X]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, hP, hv]
    ring

theorem δv_ιR_X (k : ℕ) (b : Bool) : δv (ιR (X (k, b))) = X (k, b, true) := by
  rw [ιR_X, δv_X]; rfl

/-- evaluation of a variation vanishes where the variation jets vanish -/
theorem eval_δv_eq_zero (val : ℕ × Bool × Bool → ℂ) (h : ∀ k b, val (k, b, true) = 0)
    (P : VarPoly) : eval val (δv P) = 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [δv_C, map_zero]
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, add_zero]
  | mul_X P v hP =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hP, mul_zero,
      add_zero, δv_X]
    split_ifs
    · rw [map_zero, mul_zero]
    · rw [eval_X, h, mul_zero]

/-! ## coefficientwise derivations of formal series over `VarPoly` -/

def cw (Δ : Derivation ℂ VarPoly VarPoly) (f : PowerSeries VarPoly) : PowerSeries VarPoly :=
  PowerSeries.mk fun n => Δ (PowerSeries.coeff n f)

@[simp] theorem coeff_cw (Δ : Derivation ℂ VarPoly VarPoly) (n : ℕ) (f : PowerSeries VarPoly) :
    PowerSeries.coeff n (cw Δ f) = Δ (PowerSeries.coeff n f) := PowerSeries.coeff_mk _ _

theorem cw_add (Δ : Derivation ℂ VarPoly VarPoly) (f g : PowerSeries VarPoly) :
    cw Δ (f + g) = cw Δ f + cw Δ g := by
  refine PowerSeries.ext fun n => ?_; simp

theorem cw_sub (Δ : Derivation ℂ VarPoly VarPoly) (f g : PowerSeries VarPoly) :
    cw Δ (f - g) = cw Δ f - cw Δ g := by
  refine PowerSeries.ext fun n => ?_; simp

theorem cw_neg (Δ : Derivation ℂ VarPoly VarPoly) (f : PowerSeries VarPoly) :
    cw Δ (-f) = -cw Δ f := by
  refine PowerSeries.ext fun n => ?_; simp

theorem cw_mul (Δ : Derivation ℂ VarPoly VarPoly) (f g : PowerSeries VarPoly) :
    cw Δ (f * g) = cw Δ f * g + f * cw Δ g := by
  refine PowerSeries.ext fun n => ?_
  simp only [coeff_cw, PowerSeries.coeff_mul, map_add, map_sum, Derivation.leibniz, smul_eq_mul]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => by ring

theorem cw_C (Δ : Derivation ℂ VarPoly VarPoly) (a : VarPoly) :
    cw Δ (PowerSeries.C a) = PowerSeries.C (Δ a) := by
  refine PowerSeries.ext fun n => ?_
  simp only [coeff_cw, PowerSeries.coeff_C]
  split_ifs <;> simp

theorem cw_X (Δ : Derivation ℂ VarPoly VarPoly) : cw Δ (PowerSeries.X : PowerSeries VarPoly) = 0 := by
  refine PowerSeries.ext fun n => ?_
  simp only [coeff_cw, PowerSeries.coeff_X, map_zero]
  split_ifs <;> simp

theorem cw_D2_map (f : PowerSeries JetPoly) :
    cw D2 (PowerSeries.map ιR f) = PowerSeries.map ιR (sD f) := by
  refine PowerSeries.ext fun n => ?_
  rw [coeff_cw, PowerSeries.coeff_map, PowerSeries.coeff_map, coeff_sD, D2_ιR]

theorem cw_δv_D2 (f : PowerSeries VarPoly) : cw δv (cw D2 f) = cw D2 (cw δv f) := by
  refine PowerSeries.ext fun n => ?_
  simp only [coeff_cw, δv_D2]

/-! ## the mapped Riccati data -/

abbrev k2 (c : ℂ) : PowerSeries VarPoly := PowerSeries.C (C c)
abbrev q2 : PowerSeries VarPoly := PowerSeries.C (X (0, false, false))
abbrev r2 : PowerSeries VarPoly := PowerSeries.C (X (0, true, false))
abbrev dq : PowerSeries VarPoly := PowerSeries.C (X (0, false, true))
abbrev dr : PowerSeries VarPoly := PowerSeries.C (X (0, true, true))
abbrev Y2 : PowerSeries VarPoly := PowerSeries.map ιR Ys
abbrev X2 : PowerSeries VarPoly := PowerSeries.map ιR Xs
abbrev e2 : PowerSeries VarPoly := PowerSeries.map ιR eS
/-- the variation `η = δY` -/
abbrev η2 : PowerSeries VarPoly := cw δv Y2

theorem map_two : PowerSeries.map ιR (2 : PowerSeries JetPoly) = 2 := map_ofNat _ 2
theorem map_cs (c : ℂ) : PowerSeries.map ιR (cs c) = k2 c := by
  rw [cs, PowerSeries.map_C, ιR_C]
theorem map_qs : PowerSeries.map ιR qs = q2 := by rw [PowerSeries.map_C, ιR_X]
theorem map_rs : PowerSeries.map ιR rs = r2 := by rw [PowerSeries.map_C, ιR_X]

theorem HY2 : PowerSeries.X * cw D2 Y2 =
    2 * k2 Complex.I * Y2 + PowerSeries.X * r2 - PowerSeries.X * q2 * (Y2 * Y2) := by
  have h := congrArg (PowerSeries.map ιR) hYs
  simp only [map_add, map_sub, map_mul, map_pow, PowerSeries.map_X, map_two, map_cs, map_qs,
    map_rs, ← cw_D2_map] at h
  rw [h]; ring

theorem HX2 : PowerSeries.X * cw D2 X2 =
    -(2 * k2 Complex.I * X2) + PowerSeries.X * q2 - PowerSeries.X * r2 * (X2 * X2) := by
  have h := congrArg (PowerSeries.map ιR) hXs
  simp only [map_add, map_sub, map_neg, map_mul, map_pow, PowerSeries.map_X, map_two, map_cs,
    map_qs, map_rs, ← cw_D2_map] at h
  rw [h]; ring

theorem HE2 : PowerSeries.X * cw D2 e2 = PowerSeries.X * (q2 * Y2 + r2 * X2) * e2 := by
  have h := congrArg (PowerSeries.map ιR) hEs
  simp only [map_add, map_mul, PowerSeries.map_X, map_qs, map_rs, ← cw_D2_map] at h
  exact h

theorem Hde2 : (1 - X2 * Y2) * e2 = 1 := by
  have h := congrArg (PowerSeries.map ιR) dS_mul_eS
  simp only [dS, map_sub, map_one, map_mul] at h
  exact h

theorem cw_δv_k2 (c : ℂ) : cw δv (k2 c) = 0 := by rw [cw_C, δv_C, map_zero]
theorem cw_δv_two : cw δv (2 : PowerSeries VarPoly) = 0 := by
  rw [show (2 : PowerSeries VarPoly) = k2 2 by simp [k2, map_ofNat]]; exact cw_δv_k2 2
theorem cw_δv_q2 : cw δv q2 = dq := by rw [cw_C, δv_X]; rfl
theorem cw_δv_r2 : cw δv r2 = dr := by rw [cw_C, δv_X]; rfl

/-- linearized Riccati equation -/
theorem Hη2 : PowerSeries.X * cw D2 η2 = 2 * k2 Complex.I * η2 + PowerSeries.X * dr -
    PowerSeries.X * (dq * (Y2 * Y2) + 2 * q2 * Y2 * η2) := by
  have h := congrArg (cw δv) HY2
  simp only [cw_mul, cw_add, cw_sub, cw_X, cw_δv_k2, cw_δv_two, cw_δv_q2, cw_δv_r2, cw_δv_D2]
    at h
  rw [show cw D2 η2 = cw D2 (cw δv Y2) from rfl]
  linear_combination h

/-- the exact variation identity of the Riccati charge series -/
theorem var_identity :
    PowerSeries.C (2 : VarPoly) * cw δv (q2 * Y2) =
      dq * PowerSeries.map ιR Ct + dr * PowerSeries.map ιR Bt -
        PowerSeries.C (2 : VarPoly) * cw D2 (PowerSeries.map ιR (-(Xs * eS)) * η2) := by
  apply PowerSeries.X_mul_cancel
  have hC2 : PowerSeries.C (2 : VarPoly) = 2 := map_ofNat _ 2
  have hCt : PowerSeries.map ιR Ct = 2 * (Y2 * e2) := by
    rw [Ct, map_mul, map_cs, map_mul, show k2 2 = 2 by simp [k2, map_ofNat]]
  have hBt : PowerSeries.map ιR Bt = -(2 * (X2 * e2)) := by
    rw [Bt, map_mul, map_cs, map_mul, show k2 (-2) = -2 by simp [k2, map_ofNat]]; ring
  have hw : PowerSeries.map ιR (-(Xs * eS)) = -(X2 * e2) := by rw [map_neg, map_mul]
  rw [hC2, hCt, hBt, hw, cw_mul, cw_δv_q2, cw_mul, cw_neg, cw_mul]
  have HX := HX2
  have HE := HE2
  have Hη := Hη2
  have Hde := Hde2
  linear_combination (-2 * e2 * η2) * HX + (-2 * X2 * η2) * HE + (-2 * X2 * e2) * Hη +
    (-2 * PowerSeries.X * (dq * Y2 + q2 * η2)) * Hde

/-- coefficient form: `2 δ(q Y_n) = δq C_n + δr B_n − 2 ∂ G_n` with `G_n = Σ w_a δY_b` -/
theorem var_identity_coeff (n : ℕ) :
    2 * δv (ιR (X (0, false) * PowerSeries.coeff n Ys)) =
      X (0, false, true) * ιR (pABC n).2.2 + X (0, true, true) * ιR (pABC n).2.1 -
        2 * D2 (∑ p ∈ Finset.antidiagonal n,
          ιR (PowerSeries.coeff p.1 (-(Xs * eS))) * δv (ιR (PowerSeries.coeff p.2 Ys))) := by
  have h := congrArg (PowerSeries.coeff n) var_identity
  rw [PowerSeries.coeff_C_mul, map_sub, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_C_mul, coeff_cw, coeff_cw, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul] at h
  simp only [PowerSeries.coeff_map, coeff_cw, coeff_Ct, coeff_Bt] at h
  rw [map_mul, ιR_X]
  exact h

/-- the total-derivative remainder `G_n = Σ_{a+b=n} w_a δY_b` -/
def Gv (n : ℕ) : VarPoly :=
  ∑ p ∈ Finset.antidiagonal n,
    ιR (PowerSeries.coeff p.1 (-(Xs * eS))) * δv (ιR (PowerSeries.coeff p.2 Ys))

theorem var_identity_Gv (n : ℕ) :
    2 * δv (ιR (X (0, false) * PowerSeries.coeff n Ys)) =
      X (0, false, true) * ιR (pABC n).2.2 + X (0, true, true) * ιR (pABC n).2.1 - 2 * D2 (Gv n) :=
  var_identity_coeff n

theorem eval_Gv_eq_zero (val : ℕ × Bool × Bool → ℂ) (h : ∀ k b, val (k, b, true) = 0) (n : ℕ) :
    eval val (Gv n) = 0 := by
  rw [Gv, map_sum]
  exact Finset.sum_eq_zero fun p _ => by rw [map_mul, eval_δv_eq_zero val h, mul_zero]

end NlsGge.InfiniteVolume.Hierarchy
