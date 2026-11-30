import NlsGge.InfiniteVolume.Hierarchy.GeneratorsJetSupport
import NlsGge.Hierarchy.RiccatiAttachedRecursionCore
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# IN-HIERARCHY-GENERATOR clause (1), step V2: formal Riccati series

Formal series in the inverse spectral variable `s = z⁻¹` with coefficients in the jet polynomial
ring `JetPoly` (variables `(k,false) = q^{(k)}`, `(k,true) = r^{(k)}`), with the coefficientwise
spatial derivation `sD`.  The source Riccati coefficients `p_n` (`NlsGge.HierarchyRiccati.Core.p`,
the recursion of IN-SPECTRAL-TRACE: `p₁ = -r`, `p_{n+1} = ∂p_n + q Σ_{k=1}^{n-1} p_k p_{n-k}`) are
transported by `kap false` (identity on jets) or `kap true` (exchange `q ↔ r`).  With
`Y = Σ (2i)^{-n} p_n s^n` and `X = Σ (-2i)^{-n} p_n(r,q) s^n` the source Riccati equations
`Y_x = r + 2izY - qY²`, `X_x = q - 2izX - rX²` hold in the form `ricS_ode`

-/

set_option autoImplicit false
noncomputable section
open MvPolynomial

namespace NlsGge.InfiniteVolume.Hierarchy

/-- coefficientwise spatial derivative of a formal series with jet-polynomial coefficients -/
def sD (f : PowerSeries JetPoly) : PowerSeries JetPoly :=
  PowerSeries.mk fun n => jetDer (PowerSeries.coeff n f)

@[simp] theorem coeff_sD (n : ℕ) (f : PowerSeries JetPoly) :
    PowerSeries.coeff n (sD f) = jetDer (PowerSeries.coeff n f) := PowerSeries.coeff_mk _ _

theorem sD_add (f g : PowerSeries JetPoly) : sD (f + g) = sD f + sD g := by
  ext n; simp

theorem sD_sub (f g : PowerSeries JetPoly) : sD (f - g) = sD f - sD g := by
  ext n; simp

theorem sD_neg (f : PowerSeries JetPoly) : sD (-f) = -sD f := by
  ext n; simp

theorem sD_mul (f g : PowerSeries JetPoly) : sD (f * g) = sD f * g + f * sD g := by
  refine PowerSeries.ext fun n => ?_
  simp only [coeff_sD, PowerSeries.coeff_mul, map_add, map_sum, Derivation.leibniz, smul_eq_mul]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => by ring

theorem sD_C (a : JetPoly) : sD (PowerSeries.C a) = PowerSeries.C (jetDer a) := by
  refine PowerSeries.ext fun n => ?_
  simp only [coeff_sD, PowerSeries.coeff_C]
  split_ifs <;> simp

theorem sD_X : sD (PowerSeries.X : PowerSeries JetPoly) = 0 := by
  refine PowerSeries.ext fun n => ?_
  simp only [coeff_sD, PowerSeries.coeff_X, map_zero]
  split_ifs <;> simp

theorem sD_one : sD (1 : PowerSeries JetPoly) = 0 := by
  refine PowerSeries.ext fun n => ?_
  simp only [coeff_sD, PowerSeries.coeff_one, map_zero]
  split_ifs <;> simp

/-- a complex constant as a formal series -/
abbrev cs (c : ℂ) : PowerSeries JetPoly := PowerSeries.C (C c)

theorem sD_cs (c : ℂ) : sD (cs c) = 0 := by
  rw [sD_C, jetDer_C, map_zero]

/-! ## Transport of the source Riccati polynomials -/

/-- `kap b`: source jet `(β, n)` (`β = false` ↦ `q`, `true` ↦ `r`) to `(n, xor b β)` -/
def kap (b : Bool) : NlsGge.HierarchyRiccati.Core.Poly →+* JetPoly :=
  eval₂Hom (Int.castRingHom JetPoly) (fun v => X (v.2, xor b v.1))

theorem kap_X (b : Bool) (v : NlsGge.HierarchyRiccati.Core.Jet) :
    kap b (X v) = X (v.2, xor b v.1) := by
  simp [kap]

theorem kap_spatialD (b : Bool) (P : NlsGge.HierarchyRiccati.Core.Poly) :
    kap b (NlsGge.HierarchyRiccati.Core.spatialD P) = jetDer (kap b P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have h1 : NlsGge.HierarchyRiccati.Core.spatialD (C a) = 0 := by
      rw [← MvPolynomial.algebraMap_eq]
      exact Derivation.map_algebraMap _ _
    have h2 : kap b (C a) = C (a : ℂ) := by simp [kap]
    rw [h1, h2, map_zero, jetDer_C]
  | add P Q hP hQ =>
    simp only [map_add, hP, hQ]
  | mul_X P v hP =>
    have e1 : NlsGge.HierarchyRiccati.Core.spatialD (P * X v) =
        P * X (v.1, v.2 + 1) + X v * NlsGge.HierarchyRiccati.Core.spatialD P := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, NlsGge.HierarchyRiccati.Core.spatialD_jet]
    have e2 : jetDer (kap b P * X (v.2, xor b v.1)) =
        kap b P * X (v.2 + 1, xor b v.1) + X (v.2, xor b v.1) * jetDer (kap b P) := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, jetDer_X]
    rw [e1, map_mul, kap_X, e2, map_add, map_mul, map_mul, kap_X, kap_X, hP]

/-- the Riccati series `Σ_n c^n κ_b(p_n) s^n` -/
def ricS (b : Bool) (c : ℂ) : PowerSeries JetPoly :=
  PowerSeries.mk fun n => C (c ^ n) * kap b (NlsGge.HierarchyRiccati.Core.p n)

theorem coeff_ricS (b : Bool) (c : ℂ) (n : ℕ) :
    PowerSeries.coeff n (ricS b c) = C (c ^ n) * kap b (NlsGge.HierarchyRiccati.Core.p n) :=
  PowerSeries.coeff_mk _ _

theorem coeff_zero_ricS (b : Bool) (c : ℂ) : PowerSeries.coeff 0 (ricS b c) = 0 := by
  rw [coeff_ricS, NlsGge.HierarchyRiccati.Core.p, map_zero, mul_zero]

theorem sum_Icc_one_eq_range (g : ℕ → JetPoly) (k : ℕ) :
    ∑ l ∈ Finset.Icc 1 k, g l = ∑ i ∈ Finset.range k, g (i + 1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

theorem jetDer_C_mul (a : ℂ) (P : JetPoly) : jetDer (C a * P) = C a * jetDer P := by
  rw [Derivation.leibniz, jetDer_C, smul_zero, add_zero, smul_eq_mul]

/-- the Riccati equation `λ Z = s (∂Z − r̂ + q̂ Z²)` with `q̂ = κ_b(q)`, `r̂ = κ_b(r)`, `λ c = 1` -/
theorem ricS_ode (b : Bool) (c lam : ℂ) (hc : lam * c = 1) :
    cs lam * ricS b c =
      PowerSeries.X * (sD (ricS b c) - PowerSeries.C (kap b (X (true, 0)))
        + PowerSeries.C (kap b (X (false, 0))) * ricS b c ^ 2) := by
  refine PowerSeries.ext fun n => ?_
  rcases n with _ | m
  · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul, coeff_zero_ricS, mul_zero]
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, map_add, map_sub, coeff_sD,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C, sq, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i k => PowerSeries.coeff i (ricS b c) *
      PowerSeries.coeff k (ricS b c))]
  have h0 : NlsGge.HierarchyRiccati.Core.p 0 = 0 := by rw [NlsGge.HierarchyRiccati.Core.p]
  rcases m with _ | k
  · have h1 : NlsGge.HierarchyRiccati.Core.p 1 = -X (true, 0) := by rw [NlsGge.HierarchyRiccati.Core.p]
    simp only [coeff_ricS, Finset.sum_range_one, h0, h1, map_zero, mul_zero, ↓reduceIte,
      map_neg, kap_X, zero_add, pow_one, add_zero, zero_sub]
    rw [← mul_assoc, ← map_mul, hc, map_one, one_mul]
  · rw [if_neg (by omega), sub_zero, Finset.sum_range_succ, Finset.sum_range_succ', Nat.sub_self,
      coeff_zero_ricS]
    simp only [zero_mul, mul_zero, add_zero]
    have hsum : ∑ i ∈ Finset.range k, PowerSeries.coeff (i + 1) (ricS b c) *
          PowerSeries.coeff (k + 1 - (i + 1)) (ricS b c) =
        C (c ^ (k + 1)) * ∑ i ∈ Finset.range k, kap b (NlsGge.HierarchyRiccati.Core.p (k + 1 - (i + 1)) *
          NlsGge.HierarchyRiccati.Core.p (i + 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      have hp : c ^ (k + 1) = c ^ (i + 1) * c ^ (k + 1 - (i + 1)) := by
        rw [← pow_add]; congr 1; omega
      rw [coeff_ricS, coeff_ricS, hp, map_mul, map_mul]
      ring
    have hlam : C lam * C (c ^ (k + 1 + 1)) = (C (c ^ (k + 1)) : JetPoly) := by
      rw [← map_mul]; congr 1; rw [pow_succ]; linear_combination c ^ (k + 1) * hc
    rw [hsum, coeff_ricS, coeff_ricS, jetDer_C_mul, ← kap_spatialD,
      NlsGge.HierarchyRiccati.Core.p_recurrence k, map_add, map_mul, map_sum,
      Finset.sum_attach (Finset.Icc 1 k) (fun l => kap b (NlsGge.HierarchyRiccati.Core.p (k + 1 - l) *
        NlsGge.HierarchyRiccati.Core.p l)), sum_Icc_one_eq_range, ← mul_assoc, hlam]
    ring

end NlsGge.InfiniteVolume.Hierarchy
