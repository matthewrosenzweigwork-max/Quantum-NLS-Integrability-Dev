import NlsGge.InfiniteVolume.Hierarchy.TemporalRiccatiEvolution
import NlsGge.InfiniteVolume.Hierarchy.TemporalEnergy

/-! ===== Round 92 (hard-chain; HI-09 ownership transferred): the general temporal identity.
In the inverse spectral variable `w = ζ⁻¹` (the formal variable `X`), with `g = ricS false (-1)` (the HI-09 Riccati
series `g(ζ) = O(ζ⁻¹)`), `κ_{j,n} = (−i 2^{2j}/2)(i/2)^{2j}(−2i)^n` (so `κ_{j,2j−ℓ}` is the `ζ^ℓ` prefactor of the
literal temporal matrix `matrixCoefficient j ℓ`):

  `X^{2j} · ∂_{t_j} g = Σ_{n ≤ 2j} X^n κ_{j,n} (C_n − 2 A_n g − B_n g²)`,

i.e. `g_{t_j} = γ_j − 2 α_j g − β_j^{temp} g²` in the exact ζ variable (source proof:HI-09).  Route as in the source:
the zero-curvature identities of the truncated (polynomial part) matrix, the cubic cancellation, and uniqueness of
the homogeneous linearized Riccati residual (`formal_residual_eq_zero`).  Only frozen hierarchy modules are imported. -/

set_option autoImplicit false
noncomputable section
open MvPolynomial

namespace NlsGge.InfiniteVolume.Hierarchy.HI09Series
open NlsGge.InfiniteVolume.Hierarchy NlsGge.InfiniteVolume.Hierarchy.TemporalSupport

theorem X_mul_cancel {f g : PowerSeries JetPoly} (h : PowerSeries.X * f = PowerSeries.X * g) : f = g := by
  refine PowerSeries.ext fun n => ?_
  have := congrArg (PowerSeries.coeff (n + 1)) h
  simpa only [PowerSeries.coeff_succ_X_mul] using this

/-- the third zero-curvature identity for the full generator series: `A' = q C − r B` -/
theorem sD_At : sD At = qs * Ct - rs * Bt := by
  apply X_mul_cancel
  have hX := hXs
  have hY := hYs
  have hE := hEs
  have e : sD At = (sD Xs * Ys + Xs * sD Ys) * eS + (1 + Xs * Ys) * sD eS := by
    rw [At, sD_mul, sD_add, sD_one, sD_mul]; ring
  rw [e, Bt, Ct, cs_neg_two, cs_two]
  linear_combination eS * Ys * hX + eS * Xs * hY + (1 + Xs * Ys) * hE

theorem coeff_At (n : ℕ) : PowerSeries.coeff n At = (pABC n).1 :=
  congrArg Prod.fst (riccati_matrix_eq_pABC n)

theorem jetDer_pABC_A (n : ℕ) :
    jetDer (pABC n).1 = X (0, false) * (pABC n).2.2 - X (0, true) * (pABC n).2.1 := by
  have h := congrArg (PowerSeries.coeff n) sD_At
  simp only [qs, rs, coeff_sD, map_sub, PowerSeries.coeff_C_mul, coeff_Bt, coeff_Ct, coeff_At] at h
  exact h

/-- the prefactors -/
def kapT (j n : ℕ) : ℂ := (-Complex.I * 2 ^ (2 * j) / 2) * (Complex.I / 2) ^ (2 * j) * (-2 * Complex.I) ^ n

theorem kapT_succ_half (j n : ℕ) : kapT j (n + 1) * (Complex.I / 2) = kapT j n := by
  have h : (-2 * Complex.I) * (Complex.I / 2) = 1 := by
    rw [show (-2 * Complex.I) * (Complex.I / 2) = -(Complex.I * Complex.I) by ring, Complex.I_mul_I, neg_neg]
  rw [kapT, kapT, pow_succ]
  linear_combination (-Complex.I * 2 ^ (2 * j) / 2 * (Complex.I / 2) ^ (2 * j) * (-2 * Complex.I) ^ n) * h

theorem kapT_succ_neg_half (j n : ℕ) : kapT j (n + 1) * (-(Complex.I / 2)) = -kapT j n := by
  rw [mul_neg, kapT_succ_half]

theorem kapT_top (j : ℕ) : kapT j (2 * j + 1) = -2 ^ (2 * j) := by
  have h : Complex.I / 2 * (-2 * Complex.I) = 1 := by
    rw [show Complex.I / 2 * (-2 * Complex.I) = -(Complex.I * Complex.I) by ring, Complex.I_mul_I, neg_neg]
  have e1 : (Complex.I / 2) ^ (2 * j) * (-2 * Complex.I) ^ (2 * j) = 1 := by rw [← mul_pow, h, one_pow]
  rw [kapT, pow_succ]
  linear_combination (-Complex.I * 2 ^ (2 * j) / 2 * (-2 * Complex.I)) * e1 + 2 ^ (2 * j) * Complex.I_sq

/-! ### the truncated (polynomial-part) matrix series -/

/-- `Σ_{n ≤ 2j} X^n κ_{j,n} P_n` -/
def truncS (j : ℕ) (P : ℕ → JetPoly) : PowerSeries JetPoly :=
  ∑ n ∈ Finset.range (2 * j + 1), PowerSeries.X ^ n * PowerSeries.C (C (kapT j n) * P n)

theorem sD_zero' : sD (0 : PowerSeries JetPoly) = 0 := by
  ext n; simp

theorem sD_X_pow (n : ℕ) : sD ((PowerSeries.X : PowerSeries JetPoly) ^ n) = 0 := by
  induction n with
  | zero => rw [pow_zero, sD_one]
  | succ n ih => rw [pow_succ, sD_mul, ih, sD_X]; ring

theorem sD_mono (n : ℕ) (p : JetPoly) :
    sD (PowerSeries.X ^ n * PowerSeries.C p) = PowerSeries.X ^ n * PowerSeries.C (jetDer p) := by
  rw [sD_mul, sD_X_pow, sD_C]; ring

theorem sD_sum {ι : Type*} (s : Finset ι) (f : ι → PowerSeries JetPoly) :
    sD (∑ i ∈ s, f i) = ∑ i ∈ s, sD (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, sD_zero']
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, sD_add, ih]

theorem sD_truncS (j : ℕ) (P : ℕ → JetPoly) :
    sD (truncS j P) = truncS j (fun n => jetDer (P n)) := by
  rw [truncS, sD_sum, truncS]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [sD_mono, jetDer_C_mul]

/-- `α' = q γ − r β` for the truncated series -/
theorem zc_alpha (j : ℕ) :
    sD (truncS j fun n => (pABC n).1) =
      qs * truncS j (fun n => (pABC n).2.2) - rs * truncS j (fun n => (pABC n).2.1) := by
  rw [sD_truncS, truncS, truncS, truncS, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [jetDer_pABC_A]
  simp only [qs, rs, map_mul, map_sub]
  ring

/-- `X β' − β + 2 X q α = X^{2j+1} q_{t_j}` -/
theorem zc_beta (j : ℕ) :
    PowerSeries.X * sD (truncS j fun n => (pABC n).2.1) - truncS j (fun n => (pABC n).2.1) +
        2 * PowerSeries.X * qs * truncS j (fun n => (pABC n).1) =
      PowerSeries.X ^ (2 * j + 1) * PowerSeries.C (evolutionPoly j false) := by
  set f : ℕ → PowerSeries JetPoly := fun n =>
    PowerSeries.X ^ n * PowerSeries.C (C (kapT j n) * (pABC n).2.1) with hf
  have hterm : ∀ n, PowerSeries.X * (PowerSeries.X ^ n * PowerSeries.C (C (kapT j n) * jetDer (pABC n).2.1)) -
      PowerSeries.X ^ n * PowerSeries.C (C (kapT j n) * (pABC n).2.1) +
      2 * PowerSeries.X * qs * (PowerSeries.X ^ n * PowerSeries.C (C (kapT j n) * (pABC n).1)) = f (n + 1) - f n := by
    intro n
    have hB : C (kapT j (n + 1)) * (pABC (n + 1)).2.1 =
        C (kapT j n) * (jetDer (pABC n).2.1 + 2 * X (0, false) * (pABC n).1) := by
      rw [pABC_succ]
      dsimp only
      rw [← mul_assoc, ← map_mul, kapT_succ_half]
    simp only [hf]
    rw [hB]
    simp only [qs, map_mul, map_add, map_ofNat]
    ring
  rw [sD_truncS, truncS, truncS, truncS, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun n _ => hterm n, Finset.sum_range_sub]
  simp only [hf, pABC_zero, mul_zero, map_zero, sub_zero]
  rw [kapT_top]
  simp only [evolutionPoly, Bool.false_eq_true, if_false, map_neg, map_mul, map_pow]

/-- `γ + X γ' − 2 X r α = X^{2j+1} r_{t_j}` -/
theorem zc_gamma (j : ℕ) :
    truncS j (fun n => (pABC n).2.2) + PowerSeries.X * sD (truncS j fun n => (pABC n).2.2) -
        2 * PowerSeries.X * rs * truncS j (fun n => (pABC n).1) =
      PowerSeries.X ^ (2 * j + 1) * PowerSeries.C (evolutionPoly j true) := by
  set f : ℕ → PowerSeries JetPoly := fun n =>
    PowerSeries.X ^ n * PowerSeries.C (C (kapT j n) * (pABC n).2.2) with hf
  have hterm : ∀ n, PowerSeries.X ^ n * PowerSeries.C (C (kapT j n) * (pABC n).2.2) +
      PowerSeries.X * (PowerSeries.X ^ n * PowerSeries.C (C (kapT j n) * jetDer (pABC n).2.2)) -
      2 * PowerSeries.X * rs * (PowerSeries.X ^ n * PowerSeries.C (C (kapT j n) * (pABC n).1)) =
        -(f (n + 1) - f n) := by
    intro n
    have hC : C (kapT j (n + 1)) * (pABC (n + 1)).2.2 =
        -(C (kapT j n) * (jetDer (pABC n).2.2 - 2 * X (0, true) * (pABC n).1)) := by
      rw [pABC_succ]
      dsimp only
      rw [← mul_assoc, ← map_mul, kapT_succ_neg_half, map_neg, neg_mul]
    simp only [hf]
    rw [hC]
    simp only [rs, map_mul, map_sub, map_neg, map_ofNat]
    ring
  rw [sD_truncS, truncS, truncS, truncS, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl fun n _ => hterm n, Finset.sum_neg_distrib, Finset.sum_range_sub]
  simp only [hf, pABC_zero, mul_zero, map_zero, sub_zero]
  rw [kapT_top]
  simp only [evolutionPoly, if_true, map_neg, map_mul, map_pow]
  ring

/-- **HI-09 general temporal identity, exact ζ form**:
`X^{2j} ∂_{t_j} g = Σ_{n ≤ 2j} X^n κ_{j,n} (C_n − 2 A_n g − B_n g²)` with `g = ricS false (-1)`. -/
theorem temporal_series_identity (j : ℕ) :
    PowerSeries.X ^ (2 * j) * seriesTimeDer j (ricS false (-1)) =
      truncS j (fun n => (pABC n).2.2) - 2 * truncS j (fun n => (pABC n).1) * ricS false (-1) -
        truncS j (fun n => (pABC n).2.1) * ricS false (-1) ^ 2 := by
  set g := ricS false (-1) with hgdef
  set G := seriesTimeDer j g with hGdef
  set a := truncS j (fun n => (pABC n).1)
  set b := truncS j (fun n => (pABC n).2.1)
  set c := truncS j (fun n => (pABC n).2.2)
  set Q := c - 2 * a * g - b * g ^ 2 with hQ
  have hg : PowerSeries.X * sD g = PowerSeries.X * rs - g - PowerSeries.X * qs * g ^ 2 := by
    have h := spatial_riccati_identity
    rw [← hgdef] at h
    linear_combination h
  have hGl : G = PowerSeries.X * (PowerSeries.C (evolutionPoly j true) - sD G -
      PowerSeries.C (evolutionPoly j false) * g ^ 2 - 2 * qs * g * G) := by
    have h := temporal_linearized_riccati j
    rw [← hgdef, ← hGdef] at h
    exact h
  have h2 := zc_alpha j
  have h3 := zc_beta j
  have h1 := zc_gamma j
  have hsQ : sD Q = sD c - 2 * (sD a * g + a * sD g) - (sD b * g ^ 2 + 2 * b * g * sD g) := by
    rw [hQ, sD_sub, sD_sub, sD_mul, sD_mul, sD_mul, pow_two, sD_mul]
    have h22 : sD (2 : PowerSeries JetPoly) = 0 := by
      rw [show (2 : PowerSeries JetPoly) = PowerSeries.C (C 2) by simp [map_ofNat], sD_C, jetDer_C, map_zero]
    rw [h22]
    ring
  -- E(Q) = X^{2j+1} (r_t − q_t g²)
  have hEQ : Q + PowerSeries.X * sD Q + 2 * PowerSeries.X * qs * g * Q =
      PowerSeries.X ^ (2 * j + 1) *
        (PowerSeries.C (evolutionPoly j true) - PowerSeries.C (evolutionPoly j false) * g ^ 2) := by
    rw [hsQ, hQ]
    linear_combination h1 - 2 * PowerSeries.X * g * h2 - g ^ 2 * h3 + (-2 * a - 2 * b * g) * hg
  -- E(X^{2j} G) = same
  have hEG : PowerSeries.X ^ (2 * j) * G + PowerSeries.X * sD (PowerSeries.X ^ (2 * j) * G) +
      2 * PowerSeries.X * qs * g * (PowerSeries.X ^ (2 * j) * G) =
      PowerSeries.X ^ (2 * j + 1) *
        (PowerSeries.C (evolutionPoly j true) - PowerSeries.C (evolutionPoly j false) * g ^ 2) := by
    rw [sD_mul, sD_X_pow]
    linear_combination PowerSeries.X ^ (2 * j) * hGl
  have hR : PowerSeries.X ^ (2 * j) * G - Q =
      -PowerSeries.X * (sD (PowerSeries.X ^ (2 * j) * G - Q) + (2 * qs * g) * (PowerSeries.X ^ (2 * j) * G - Q)) := by
    rw [sD_sub]
    linear_combination hEG - hEQ
  have h0 := formal_residual_eq_zero (2 * qs * g) _ hR
  exact sub_eq_zero.mp h0

end NlsGge.InfiniteVolume.Hierarchy.HI09Series

/-! ===== Round 92 (hard-chain): the first HI-09 assertion at all positive grades.
Differentiate `g^m`, use `temporal_series_identity`, compare the coefficient of `ζ^{-n-1}` (`X^{n+1}`) with the
graded powers (`coeff_evaluatedRiccati_pow_nat`), divide by `(−i)^n`.  Single-time solutions are transported to the
one-generator joint solution to reuse the frozen `hasDerivAt_update_evaluatedRiccati_pow_coeff`. -/

open MvPolynomial
open scoped ContDiff

namespace NlsGge.InfiniteVolume.Hierarchy.HI09Series
open NlsGge.InfiniteVolume.Hierarchy NlsGge.InfiniteVolume.Hierarchy.TemporalSupport

theorem seriesTimeDer_pow (j : ℕ) (f : PowerSeries JetPoly) (m : ℕ) :
    seriesTimeDer j (f ^ (m + 1)) = PowerSeries.C ((m : JetPoly) + 1) * f ^ m * seriesTimeDer j f := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, seriesTimeDer_mul, ih]
    simp only [Nat.cast_succ, map_add, map_one]
    ring

/-- the differentiated graded power, as one finite sum -/
theorem temporal_series_pow (j m : ℕ) :
    PowerSeries.X ^ (2 * j) * seriesTimeDer j (ricS false (-1) ^ (m + 1)) =
      ∑ k ∈ Finset.range (2 * j + 1), PowerSeries.X ^ k *
        (PowerSeries.C (((m : JetPoly) + 1) * (C (kapT j k) * (pABC k).2.2)) * ricS false (-1) ^ m -
          PowerSeries.C (((m : JetPoly) + 1) * (2 * (C (kapT j k) * (pABC k).1))) * ricS false (-1) ^ (m + 1) -
          PowerSeries.C (((m : JetPoly) + 1) * (C (kapT j k) * (pABC k).2.1)) * ricS false (-1) ^ (m + 2)) := by
  rw [seriesTimeDer_pow]
  have h := temporal_series_identity j
  have e1 : PowerSeries.X ^ (2 * j) * (PowerSeries.C ((m : JetPoly) + 1) * ricS false (-1) ^ m *
      seriesTimeDer j (ricS false (-1))) = PowerSeries.C ((m : JetPoly) + 1) * ricS false (-1) ^ m *
      (PowerSeries.X ^ (2 * j) * seriesTimeDer j (ricS false (-1))) := by ring
  rw [e1, h, truncS, truncS, truncS, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [map_mul, map_add, map_one, map_ofNat]
  ring

theorem coeff_temporal_pow (j m n : ℕ) :
    PowerSeries.coeff (n + 1) (seriesTimeDer j (ricS false (-1) ^ (m + 1))) =
      ∑ k ∈ Finset.range (2 * j + 1),
        (((m : JetPoly) + 1) * (C (kapT j k) * (pABC k).2.2) *
            PowerSeries.coeff (n + 2 * j - k + 1) (ricS false (-1) ^ m) -
          ((m : JetPoly) + 1) * (2 * (C (kapT j k) * (pABC k).1)) *
            PowerSeries.coeff (n + 2 * j - k + 1) (ricS false (-1) ^ (m + 1)) -
          ((m : JetPoly) + 1) * (C (kapT j k) * (pABC k).2.1) *
            PowerSeries.coeff (n + 2 * j - k + 1) (ricS false (-1) ^ (m + 2))) := by
  have h := congrArg (PowerSeries.coeff (n + 1 + 2 * j)) (temporal_series_pow j m)
  rw [PowerSeries.coeff_X_pow_mul, map_sum] at h
  rw [h]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ 2 * j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [PowerSeries.coeff_X_pow_mul', if_pos (by omega), map_sub, map_sub, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
  have e : n + 1 + 2 * j - k = n + 2 * j - k + 1 := by omega
  rw [e]

/-- single-time solutions as one-generator joint solutions -/
theorem hasDerivAt_evaluatedRiccati_pow_coeff_single {j : ℕ} {u : ℝ → ℝ → ℂ}
    (hu : CP7HI09Probe.IsSolution j u) (N M : ℕ) (t x : ℝ) :
    HasDerivAt (fun s => PowerSeries.coeff N (evaluatedRiccati (u s) x ^ M))
      (MvPolynomial.eval (jets (u t) (cf (u t)) x)
        (PowerSeries.coeff N (seriesTimeDer j (ricS false (-1) ^ M)))) t := by
  let S : Finset ℕ := {j}
  let j0 : S := ⟨j, Finset.mem_singleton_self j⟩
  let U : (S → ℝ) → ℝ → ℂ := fun τ => u (τ j0)
  have hU : CP7HI09Probe.IsJointSolution S U := by
    refine ⟨?_, ?_⟩
    · exact hu.1.comp (((contDiff_apply ℝ ℝ j0).comp contDiff_fst).prodMk contDiff_snd)
    · intro i τ y
      have hi : i = j0 := Subtype.ext (Finset.mem_singleton.mp i.2)
      subst hi
      have e : (fun s => U (Function.update τ j0 s) y) = fun s => u s y := by
        funext s
        simp only [U, Function.update_self]
      rw [e]
      exact hu.2 (τ j0) y
  have h := hasDerivAt_update_evaluatedRiccati_pow_coeff hU j0 N M (fun _ => t) x
  have e : (fun s => PowerSeries.coeff N (evaluatedRiccati (U (Function.update (fun _ => t) j0 s)) x ^ M)) =
      fun s => PowerSeries.coeff N (evaluatedRiccati (u s) x ^ M) := by
    funext s
    simp only [U, Function.update_self]
  rw [e] at h
  exact h

theorem eval_coeff_ricS_pow (v : ℝ → ℂ) (x : ℝ) (N p : ℕ) :
    MvPolynomial.eval (jets v (cf v) x) (PowerSeries.coeff N (ricS false (-1) ^ p)) =
      PowerSeries.coeff N (evaluatedRiccati v x ^ p) := by
  rw [evaluatedRiccati, ← map_pow, PowerSeries.coeff_map]

theorem kapT_reflect (j ℓ : ℕ) (hℓ : ℓ ≤ 2 * j) :
    kapT j (2 * j - ℓ) = (-Complex.I * (2 : ℂ) ^ (2 * j) / 2) * (Complex.I / 2) ^ ℓ := by
  have h : Complex.I / 2 * (-2 * Complex.I) = 1 := by
    rw [show Complex.I / 2 * (-2 * Complex.I) = -(Complex.I * Complex.I) by ring, Complex.I_mul_I, neg_neg]
  have e : (Complex.I / 2) ^ (2 * j) = (Complex.I / 2) ^ ℓ * (Complex.I / 2) ^ (2 * j - ℓ) := by
    rw [← pow_add, Nat.add_sub_cancel' hℓ]
  rw [kapT, e]
  have e2 : (Complex.I / 2) ^ (2 * j - ℓ) * (-2 * Complex.I) ^ (2 * j - ℓ) = 1 := by
    rw [← mul_pow, h, one_pow]
  linear_combination (-Complex.I * (2 : ℂ) ^ (2 * j) / 2) * (Complex.I / 2) ^ ℓ * e2

theorem matrixCoefficient_entries {j ℓ : ℕ} (hℓ : ℓ ≤ 2 * j) {v : ℝ → ℂ} (hv : ContDiff ℝ ∞ v) (x : ℝ) :
    CP7HI09Probe.matrixCoefficient j ℓ v x 1 0 =
        MvPolynomial.eval (jets v (cf v) x) (C (kapT j (2 * j - ℓ)) * (pABC (2 * j - ℓ)).2.2) ∧
      CP7HI09Probe.matrixCoefficient j ℓ v x 0 0 =
        MvPolynomial.eval (jets v (cf v) x) (C (kapT j (2 * j - ℓ)) * (pABC (2 * j - ℓ)).1) ∧
      CP7HI09Probe.matrixCoefficient j ℓ v x 0 1 =
        MvPolynomial.eval (jets v (cf v) x) (C (kapT j (2 * j - ℓ)) * (pABC (2 * j - ℓ)).2.1) := by
  have hp := eval_pABC v (cf v) hv (contDiff_cf hv) (2 * j - ℓ)
  simp only [CP7HI09Probe.matrixCoefficient, if_pos hℓ, Matrix.smul_apply, generatorMatrix,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.empty_val', Matrix.cons_val_fin_one, smul_eq_mul, map_mul, MvPolynomial.eval_C, kapT_reflect j ℓ hℓ]
  refine ⟨?_, ?_, ?_⟩
  · rw [hp.2.2]
  · rw [hp.1]
  · rw [hp.2.1]

/-- **the first assertion of HI-09 at every positive grade** (exact approved named Prop) -/
theorem positiveGradeTemporalIdentity_holds : positiveGradeTemporalIdentityStatement := by
  intro j u hu n m hm t x
  obtain ⟨m', rfl⟩ : ∃ m' : ℕ, m = ((m' + 1 : ℕ) : ℤ) := ⟨(m - 1).toNat, by omega⟩
  have hsm : ∀ s, ContDiff ℝ ∞ (u s) := fun s => hu.1.comp (contDiff_const.prodMk contDiff_id)
  have hIn : (-Complex.I) ^ n ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero)
  have hfun : (fun s => CP7HI09Probe.coefficient n ((m' + 1 : ℕ) : ℤ) (u s) x) =
      fun s => ((-Complex.I) ^ n)⁻¹ * PowerSeries.coeff (n + 1) (evaluatedRiccati (u s) x ^ (m' + 1)) := by
    funext s
    rw [coeff_evaluatedRiccati_pow_nat (hsm s), ← mul_assoc, inv_mul_cancel₀ hIn, one_mul]
  have hd := (hasDerivAt_evaluatedRiccati_pow_coeff_single hu (n + 1) (m' + 1) t x).const_mul ((-Complex.I) ^ n)⁻¹
  rw [← hfun] at hd
  rw [hd.deriv, coeff_temporal_pow, map_sum]
  rw [← Finset.sum_range_reflect]
  rw [inv_mul_eq_iff_eq_mul₀ hIn, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  have hℓ' : ℓ ≤ 2 * j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
  have hk : 2 * j + 1 - 1 - ℓ = 2 * j - ℓ := by omega
  have hidx : n + 2 * j - (2 * j - ℓ) + 1 = (n + ℓ) + 1 := by omega
  rw [hk, hidx]
  obtain ⟨h10, h00, h01⟩ := matrixCoefficient_entries hℓ' (hsm t) x
  rw [h10, h00, h01]
  simp only [map_sub, map_mul, map_add, map_one, map_natCast, map_ofNat, eval_coeff_ricS_pow]
  rw [coeff_evaluatedRiccati_pow_nat (hsm t), coeff_evaluatedRiccati_pow_nat (hsm t),
    coeff_evaluatedRiccati_pow_nat (hsm t)]
  have c1 : (((m' + 1 : ℕ) : ℤ) - 1) = ((m' : ℕ) : ℤ) := by push_cast; ring
  have c2 : (((m' + 1 : ℕ) : ℤ) + 1) = ((m' + 2 : ℕ) : ℤ) := by push_cast; ring
  rw [c1, c2]
  push_cast
  rw [pow_add]
  ring

end NlsGge.InfiniteVolume.Hierarchy.HI09Series
