import NlsGge.Signed.EnsembleTransportPlane

/-!
# FP-18 generic summation lemmas (no Gaussian objects)

* `factorial_add_ge`: `(j+k)! ≥ j!·k!·(j+1)` for `k ≥ 1`;
* `factorial_ratio_rpow_le`: `(j!/(j+k)!)^q ≤ (k!)^{-q} (j+1)^{-q}` for `q > 0`, `k ≥ 1`;
* `summable_shift_rpow_inv`: `∑ (j+1)^{-s}` converges for `s > 1`;
* `summable_geom_succ_div_factorial_rpow`: `∑ a^k (k+1)/(k!)^q` converges for `q > 0`;
* `summable_antidiagonal_majorant`: a nonnegative sequence dominated by `K ∑_{j+k=n+1} u_j v_k` with
  `u, v` nonnegative summable is summable with `∑ ≤ K (∑u)(∑v)`;
* `sector_majorant_algebra`: the exact real-number identity turning `|s_n|`, the FP-17 word bound and the
  covariance moment bound into the FP-18 majorant (`n = j+k`).
-/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Signed.NonlinearSummableAux

open Filter Topology Finset

theorem factorial_add_ge (j : ℕ) : ∀ k : ℕ, 1 ≤ k →
    (j.factorial : ℝ) * (k.factorial : ℝ) * ((j : ℝ) + 1) ≤ ((j + k).factorial : ℝ) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
      simp only [Nat.factorial_one, Nat.cast_one, mul_one]
      rw [show j + 1 = Nat.succ j from rfl, Nat.factorial_succ]
      push_cast; ring_nf; exact le_rfl
  | succ k hk ih =>
      have e : ((j + (k + 1)).factorial : ℝ) = ((j : ℝ) + (k : ℝ) + 1) * ((j + k).factorial : ℝ) := by
        rw [show j + (k + 1) = (j + k).succ from rfl, Nat.factorial_succ]
        push_cast; ring
      have e2 : (((k + 1).factorial : ℕ) : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      rw [e, e2]
      have hj : 0 ≤ (j.factorial : ℝ) * (k.factorial : ℝ) * ((j : ℝ) + 1) := by positivity
      calc (j.factorial : ℝ) * (((k : ℝ) + 1) * (k.factorial : ℝ)) * ((j : ℝ) + 1)
          = ((k : ℝ) + 1) * ((j.factorial : ℝ) * (k.factorial : ℝ) * ((j : ℝ) + 1)) := by ring
        _ ≤ ((j : ℝ) + (k : ℝ) + 1) * ((j.factorial : ℝ) * (k.factorial : ℝ) * ((j : ℝ) + 1)) := by
            apply mul_le_mul_of_nonneg_right _ hj
            have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
            linarith
        _ ≤ _ := by gcongr

theorem factorial_ratio_rpow_le (j k : ℕ) (hk : 1 ≤ k) {q : ℝ} (hq : 0 < q) :
    ((j.factorial : ℝ) / ((j + k).factorial : ℝ)) ^ q ≤
      ((k.factorial : ℝ) ^ q)⁻¹ * (((j : ℝ) + 1) ^ q)⁻¹ := by
  have h1 := factorial_add_ge j k hk
  have hj : 0 < (j.factorial : ℝ) := by exact_mod_cast j.factorial_pos
  have hkf : 0 < (k.factorial : ℝ) := by exact_mod_cast k.factorial_pos
  have hjk : 0 < ((j + k).factorial : ℝ) := by exact_mod_cast (j + k).factorial_pos
  have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hbase : (j.factorial : ℝ) / ((j + k).factorial : ℝ) ≤ (((k.factorial : ℝ)) * ((j : ℝ) + 1))⁻¹ := by
    rw [div_le_iff₀ hjk, ← one_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  calc ((j.factorial : ℝ) / ((j + k).factorial : ℝ)) ^ q
      ≤ ((((k.factorial : ℝ)) * ((j : ℝ) + 1))⁻¹) ^ q :=
        Real.rpow_le_rpow (by positivity) hbase hq.le
    _ = ((k.factorial : ℝ) ^ q)⁻¹ * (((j : ℝ) + 1) ^ q)⁻¹ := by
        rw [Real.inv_rpow (by positivity), Real.mul_rpow hkf.le hj1.le, mul_inv]

theorem summable_shift_rpow_inv {s : ℝ} (hs : 1 < s) :
    Summable (fun j : ℕ => (((j : ℝ) + 1) ^ s)⁻¹) := by
  have h : Summable (fun n : ℕ => ((n : ℝ) ^ s)⁻¹) := by
    simpa [Real.rpow_neg (Nat.cast_nonneg _)] using
      (Real.summable_nat_rpow.2 (by linarith : -s < -1))
  have := (summable_nat_add_iff 1).2 h
  refine this.congr (fun n => ?_)
  push_cast; rfl

theorem summable_geom_succ_div_factorial_rpow (a q : ℝ) (hq : 0 < q) :
    Summable (fun k : ℕ => |a| ^ k * ((k : ℝ) + 1) / ((k.factorial : ℝ) ^ q)) := by
  have h := NlsGge.Signed.EnsembleAux.summable_pow_div_factorial_rpow (2 * |a|) q hq
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) h
  have hk : (k : ℝ) + 1 ≤ 2 ^ k := by
    have := Nat.lt_two_pow_self (n := k)
    exact_mod_cast Nat.succ_le_of_lt this
  have hf : 0 < (k.factorial : ℝ) ^ q := Real.rpow_pos_of_pos (by exact_mod_cast k.factorial_pos) q
  rw [mul_pow]
  rw [div_le_div_iff_of_pos_right hf]
  calc |a| ^ k * ((k : ℝ) + 1) ≤ |a| ^ k * 2 ^ k :=
        mul_le_mul_of_nonneg_left hk (by positivity)
    _ = 2 ^ k * |a| ^ k := by ring

theorem summable_antidiagonal_majorant {u v W : ℕ → ℝ} (hu0 : ∀ j, 0 ≤ u j) (hv0 : ∀ j, 0 ≤ v j)
    (hu : Summable u) (hv : Summable v) (hW0 : ∀ n, 0 ≤ W n) {K : ℝ} (hK : 0 ≤ K)
    (hWle : ∀ n, W n ≤ K * ∑ x ∈ antidiagonal (n + 1), u x.1 * v x.2) :
    Summable W ∧ ∑' n, W n ≤ K * ((∑' j, u j) * (∑' k, v k)) := by
  have hun : Summable (fun j => ‖u j‖) := hu.congr (fun j => (Real.norm_of_nonneg (hu0 j)).symm)
  have hvn : Summable (fun j => ‖v j‖) := hv.congr (fun j => (Real.norm_of_nonneg (hv0 j)).symm)
  have hc : Summable (fun n => ∑ x ∈ antidiagonal n, u x.1 * v x.2) :=
    (summable_norm_sum_mul_antidiagonal_of_summable_norm hun hvn).of_norm
  have hct : (∑' n, ∑ x ∈ antidiagonal n, u x.1 * v x.2) = (∑' j, u j) * (∑' k, v k) :=
    (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hun hvn).symm
  have hcnn : ∀ n, 0 ≤ ∑ x ∈ antidiagonal n, u x.1 * v x.2 :=
    fun n => sum_nonneg (fun x _ => mul_nonneg (hu0 _) (hv0 _))
  have hshift : Summable (fun n => ∑ x ∈ antidiagonal (n + 1), u x.1 * v x.2) :=
    (summable_nat_add_iff (f := fun n => ∑ x ∈ antidiagonal n, u x.1 * v x.2) 1).2 hc
  have hs : Summable (fun n => K * ∑ x ∈ antidiagonal (n + 1), u x.1 * v x.2) := hshift.mul_left K
  have hWs : Summable W := Summable.of_nonneg_of_le hW0 hWle hs
  refine ⟨hWs, ?_⟩
  calc ∑' n, W n ≤ ∑' n, K * ∑ x ∈ antidiagonal (n + 1), u x.1 * v x.2 :=
        hWs.tsum_le_tsum hWle hs
    _ = K * ∑' n, ∑ x ∈ antidiagonal (n + 1), u x.1 * v x.2 := by rw [tsum_mul_left]
    _ ≤ K * ∑' n, ∑ x ∈ antidiagonal n, u x.1 * v x.2 := by
        apply mul_le_mul_of_nonneg_left _ hK
        rw [hc.tsum_eq_zero_add]
        have : 0 ≤ ∑ x ∈ antidiagonal 0, u x.1 * v x.2 := hcnn 0
        linarith
    _ = K * ((∑' j, u j) * (∑' k, v k)) := by rw [hct]

/-- The exact algebra of FP-18: `n = j+k`. -/
theorem sector_majorant_algebra {p b B_S C₀ C₁ : ℝ} (hp : 2 < p) (hb : 0 < b) (hB : 0 ≤ B_S)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (j k : ℕ) (hk : 1 ≤ k) (s T M : ℝ)
    (hs : |s| ≤ B_S * (b ^ (2 * (j + k)) / ((((j + k).factorial : ℕ) : ℝ) ^ p)))
    (hT : |T| ≤ (32 * C₀) ^ k * (((k + 1).factorial : ℕ) : ℝ) * (((j + k).choose k : ℕ) : ℝ) * M)
    (hM0 : 0 ≤ M)
    (hM : M ≤ C₁ * (b ^ (2 * j))⁻¹ * ((j.factorial : ℝ) ^ p) * (((j : ℝ) + 1) ^ (p / 2 - 1))) :
    |s| * |T| ≤ B_S * C₁ * (32 * C₀ * b ^ 2) ^ k * ((k : ℝ) + 1) * (((j : ℝ) + 1) ^ (p / 2 - 1)) *
      ((j.factorial : ℝ) / ((j + k).factorial : ℝ)) ^ (p - 1) := by
  have hbn : 0 < b := hb
  set A : ℝ := (j.factorial : ℝ) with hA
  set Bn : ℝ := ((j + k).factorial : ℝ) with hBn
  have hA0 : 0 < A := by rw [hA]; exact_mod_cast j.factorial_pos
  have hBn0 : 0 < Bn := by rw [hBn]; exact_mod_cast (j + k).factorial_pos
  set r : ℝ := A / Bn with hr
  have hr0 : 0 < r := div_pos hA0 hBn0
  have hp0 : (0 : ℝ) < p := by linarith
  -- choose identity: (k+1)! * C(n,k) = (k+1) * n!/j!
  have hch : (((k + 1).factorial : ℕ) : ℝ) * (((j + k).choose k : ℕ) : ℝ) = ((k : ℝ) + 1) * (Bn / A) := by
    have h1 : ((j + k).choose k : ℝ) * (k.factorial : ℝ) * (j.factorial : ℝ) = ((j + k).factorial : ℝ) := by
      have := Nat.add_choose_mul_factorial_mul_factorial j k
      have h' : ((j + k).choose k : ℝ) * (j.factorial : ℝ) * (k.factorial : ℝ) = ((j + k).factorial : ℝ) := by
        exact_mod_cast this
      linarith [h']
    have h2 : (((k + 1).factorial : ℕ) : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [h2, hBn, hA]
    field_simp
    nlinarith [h1]
  have hpow : (b ^ (2 * (j + k))) * (b ^ (2 * j))⁻¹ = b ^ (2 * k) := by
    rw [show 2 * (j + k) = 2 * j + 2 * k by ring, pow_add]
    field_simp
  have hrp : r ^ p = r ^ (p - 1) * r := by
    rw [Real.rpow_sub_one hr0.ne']; field_simp
  have hrBn : (Bn / A) * r = 1 := by rw [hr]; field_simp
  have hAp : (A ^ p) / (Bn ^ p) = r ^ p := by rw [hr, Real.div_rpow hA0.le hBn0.le]
  have hMnn : 0 ≤ C₁ * (b ^ (2 * j))⁻¹ * (A ^ p) * (((j : ℝ) + 1) ^ (p / 2 - 1)) := by positivity
  have hTb : |T| ≤ (32 * C₀) ^ k * (((k + 1).factorial : ℕ) : ℝ) * (((j + k).choose k : ℕ) : ℝ) *
      (C₁ * (b ^ (2 * j))⁻¹ * (A ^ p) * (((j : ℝ) + 1) ^ (p / 2 - 1))) :=
    hT.trans (by
      apply mul_le_mul_of_nonneg_left hM
      positivity)
  have hsb : |s| ≤ B_S * (b ^ (2 * (j + k)) / (Bn ^ p)) := hs
  calc |s| * |T| ≤ (B_S * (b ^ (2 * (j + k)) / (Bn ^ p))) *
        ((32 * C₀) ^ k * (((k + 1).factorial : ℕ) : ℝ) * (((j + k).choose k : ℕ) : ℝ) *
          (C₁ * (b ^ (2 * j))⁻¹ * (A ^ p) * (((j : ℝ) + 1) ^ (p / 2 - 1)))) :=
        mul_le_mul hsb hTb (abs_nonneg _) (by positivity)
    _ = B_S * C₁ * (32 * C₀) ^ k * (b ^ (2 * (j + k)) * (b ^ (2 * j))⁻¹) *
          (((k + 1).factorial : ℕ) * ((j + k).choose k : ℕ) : ℝ) * ((A ^ p) / (Bn ^ p)) *
          (((j : ℝ) + 1) ^ (p / 2 - 1)) := by
        field_simp
    _ = B_S * C₁ * (32 * C₀ * b ^ 2) ^ k * ((k : ℝ) + 1) * (((j : ℝ) + 1) ^ (p / 2 - 1)) * r ^ (p - 1) := by
        have hmul : (32 * C₀ * b ^ 2) ^ k = (32 * C₀) ^ k * b ^ (2 * k) := by rw [mul_pow, ← pow_mul]
        rw [hpow, hch, hAp, hrp, hmul]
        have h3 : ((k : ℝ) + 1) * (Bn / A) * (r ^ (p - 1) * r) = ((k : ℝ) + 1) * r ^ (p - 1) := by
          calc ((k : ℝ) + 1) * (Bn / A) * (r ^ (p - 1) * r)
              = ((k : ℝ) + 1) * r ^ (p - 1) * ((Bn / A) * r) := by ring
            _ = _ := by rw [hrBn, mul_one]
        calc B_S * C₁ * (32 * C₀) ^ k * b ^ (2 * k) * (((k : ℝ) + 1) * (Bn / A)) * (r ^ (p - 1) * r) *
              (((j : ℝ) + 1) ^ (p / 2 - 1)) = B_S * C₁ * ((32 * C₀) ^ k * b ^ (2 * k)) *
              (((k : ℝ) + 1) * (Bn / A) * (r ^ (p - 1) * r)) * (((j : ℝ) + 1) ^ (p / 2 - 1)) := by ring
          _ = _ := by rw [h3]; ring
    _ = _ := by rw [hr]

end NlsGge.Signed.NonlinearSummableAux
