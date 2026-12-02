import LiebLiniger.FixedPeriod.Conditional.Nls004Defs

/-!
# NLS-004 G17, margin algebra (SUPPORT-ONLY)

Fix `b lo up : ℝ` with `0 < b`, `0 < lo ≤ up` and `d : BoundedCoefficients lo up`.

* `tiltDelta b lo = lo * min 1 (b^4) / 64`  (the margin `δ`);
* `Vtilde b lo c r = V b c r - δ * (1 + r^4)`;
* `tiltNum b lo c`: the base coefficients of `Vtilde` with the same `b`: `c j` with the two low-order corrections
  subtracted, `δ` at `j = 0` (from the constant `δ`) and `16*δ/b^4 = δ*(2!)^4/b^(2*2)` at `j = 2` (from `δ*r^4`).
  "geometricNumerators Vtilde" means this sequence: `Vtilde r = Σ_j alpha b (tiltNum ..) j * r^(2*j)`
  (`Vtilde_hasSum_alpha`) and `Vtilde = V b (tiltNum ..)` (`Vtilde_eq_V_tiltNum`);
* `tiltRatio b lo c n = δ*(1+(2πn)^4)/rate b c n` (`t_n`) and `tiltProd` (`D_N`).

The identity of `V` with the geometric series is proved here locally (`V_hasSum_alpha`), not assumed.
-/

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional.Nls004

open NlsGge NlsGge.Weights NlsGge.Pilot

/-- The margin `δ = lo * min 1 (b^4) / 64`. -/
def tiltDelta (b lo : ℝ) : ℝ := lo * min 1 (b ^ 4) / 64

/-- The tilted symbol `Vtilde r = V r - δ * (1 + r^4)`. -/
def Vtilde (b lo : ℝ) (c : ℕ → ℝ) (r : ℝ) : ℝ := V b c r - tiltDelta b lo * (1 + r ^ 4)

/-- Base coefficients ("geometric numerators") of `Vtilde`: the multipliers of `b^(2*j)/(j!)^4`. -/
def tiltNum (b lo : ℝ) (c : ℕ → ℝ) (j : ℕ) : ℝ :=
  c j - (if j = 0 then tiltDelta b lo else 0) - (if j = 2 then 16 * tiltDelta b lo / b ^ 4 else 0)

/-- `t_n = δ * (1 + (2πn)^4) / a_n`. -/
def tiltRatio (b lo : ℝ) (c : ℕ → ℝ) (n : ℤ) : ℝ :=
  tiltDelta b lo * (1 + (2 * Real.pi * (n : ℝ)) ^ 4) / rate b c n

/-- `D_N = ∏_{|n| ≤ N} (1 - t_n)`. -/
def tiltProd (b lo : ℝ) (c : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∏ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (1 - tiltRatio b lo c n)

lemma tiltDelta_pos {b lo : ℝ} (hb : 0 < b) (hlo : 0 < lo) : 0 < tiltDelta b lo := by
  unfold tiltDelta
  have : 0 < min 1 (b ^ 4) := lt_min one_pos (by positivity)
  positivity

lemma tiltDelta_le_lo {b lo : ℝ} (hlo : 0 < lo) : tiltDelta b lo ≤ lo / 64 := by
  unfold tiltDelta
  have : min 1 (b ^ 4) ≤ 1 := min_le_left _ _
  nlinarith

/-- Local instance of the geometric weight identity (G01): `weightTerm c (b r) j = alpha b c j * r^(2j)`. -/
lemma weightTerm_eq_alpha (b : ℝ) (c : ℕ → ℝ) (r : ℝ) (j : ℕ) :
    weightTerm c (b * r) j = alpha b c j * r ^ (2 * j) := by
  unfold weightTerm coefficient alpha
  rw [mul_pow]; ring

lemma weightTerm_summable_d {lo up : ℝ} (d : BoundedCoefficients lo up) (x : ℝ) :
    Summable (weightTerm d.val x) :=
  weightTerm_summable lo up d.val d.property.1 (fun j => (d.property.2.2 j).1)
    (fun j => (d.property.2.2 j).2) x

lemma weightTerm_nonneg_d {lo up : ℝ} (d : BoundedCoefficients lo up) (x : ℝ) (j : ℕ) :
    0 ≤ weightTerm d.val x j :=
  weightTerm_nonneg lo d.val d.property.1 (fun j => (d.property.2.2 j).1) x j

/-- `V r = Σ_j alpha j * r^(2j)` at every real `r` (local proof of G01 for bounded base coefficients). -/
theorem V_hasSum_alpha {lo up : ℝ} (b : ℝ) (d : BoundedCoefficients lo up) (r : ℝ) :
    HasSum (fun j : ℕ => alpha b d.val j * r ^ (2 * j)) (V b d.val r) := by
  have h := (weightTerm_summable_d d (b * r)).hasSum
  have e : (fun j : ℕ => weightTerm d.val (b * r) j) = fun j : ℕ => alpha b d.val j * r ^ (2 * j) :=
    funext (weightTerm_eq_alpha b d.val r)
  have h2 : HasSum (fun j : ℕ => alpha b d.val j * r ^ (2 * j)) (∑' j, weightTerm d.val (b * r) j) := by
    rw [← e]; exact h
  exact h2

/-- Termwise form of the tilt. -/
lemma weightTerm_tiltNum {b : ℝ} (hb : b ≠ 0) (lo : ℝ) (c : ℕ → ℝ) (r : ℝ) (j : ℕ) :
    weightTerm (tiltNum b lo c) (b * r) j =
      weightTerm c (b * r) j - (if j = 0 then tiltDelta b lo else 0) -
        (if j = 2 then tiltDelta b lo * r ^ 4 else 0) := by
  unfold weightTerm coefficient tiltNum
  by_cases h0 : j = 0
  · subst h0; simp
  · by_cases h2 : j = 2
    · subst h2
      have hb4 : b ^ 4 ≠ 0 := pow_ne_zero 4 hb
      simp only [Nat.factorial, ite_true, h0, ite_false]
      norm_num
      field_simp
    · simp [h0, h2]

/-- The geometric series of `Vtilde` with numerators `tiltNum`, at every real `r`. -/
theorem Vtilde_hasSum_alpha {lo up : ℝ} {b : ℝ} (hb : 0 < b) (d : BoundedCoefficients lo up) (r : ℝ) :
    HasSum (fun j : ℕ => alpha b (tiltNum b lo d.val) j * r ^ (2 * j)) (Vtilde b lo d.val r) := by
  have h := (weightTerm_summable_d d (b * r)).hasSum
  have h0 : HasSum (fun j : ℕ => if j = 0 then tiltDelta b lo else 0) (tiltDelta b lo) :=
    hasSum_ite_eq 0 (tiltDelta b lo)
  have h2 : HasSum (fun j : ℕ => if j = 2 then tiltDelta b lo * r ^ 4 else 0)
      (tiltDelta b lo * r ^ 4) := hasSum_ite_eq 2 (tiltDelta b lo * r ^ 4)
  have h3 := (h.sub h0).sub h2
  have e : (fun j : ℕ => alpha b (tiltNum b lo d.val) j * r ^ (2 * j)) =
      fun j : ℕ => weightTerm d.val (b * r) j - (if j = 0 then tiltDelta b lo else 0) -
        (if j = 2 then tiltDelta b lo * r ^ 4 else 0) := by
    funext j
    rw [← weightTerm_eq_alpha, weightTerm_tiltNum hb.ne']
  rw [e]
  have hv : (∑' j, weightTerm d.val (b * r) j) = V b d.val r := rfl
  rw [hv] at h3
  convert h3 using 1
  unfold Vtilde
  ring

/-- Upper/lower bounds of the numerators `tiltNum`, for every index. -/
theorem tiltNum_bounds {lo up : ℝ} {b : ℝ} (hb : 0 < b) (d : BoundedCoefficients lo up) (j : ℕ) :
    3 * lo / 4 ≤ tiltNum b lo d.val j ∧ tiltNum b lo d.val j ≤ up := by
  have hlo : 0 < lo := d.property.1
  have hd := d.property.2.2 j
  have hδ := tiltDelta_pos hb hlo
  have hδ' := tiltDelta_le_lo (b := b) hlo
  have hm1 : min 1 (b ^ 4) ≤ b ^ 4 := min_le_right _ _
  have hb4 : 0 < b ^ 4 := by positivity
  have h16 : 16 * tiltDelta b lo / b ^ 4 ≤ lo / 4 := by
    rw [div_le_iff₀ hb4]
    unfold tiltDelta
    nlinarith
  have h16' : 0 ≤ 16 * tiltDelta b lo / b ^ 4 := by positivity
  unfold tiltNum
  by_cases h0 : j = 0
  · subst h0; simp; constructor <;> linarith [hd.1, hd.2]
  · by_cases h2 : j = 2
    · subst h2; simp; constructor <;> linarith [hd.1, hd.2]
    · simp [h0, h2]; constructor <;> linarith [hd.1, hd.2]

/-- The tilted base coefficients form a `BoundedCoefficients (3*lo/4) up`. -/
def tiltCoeffs {lo up : ℝ} {b : ℝ} (hb : 0 < b) (d : BoundedCoefficients lo up) :
    BoundedCoefficients (3 * lo / 4) up :=
  ⟨tiltNum b lo d.val, by
    have hlo : 0 < lo := d.property.1
    refine ⟨by positivity, by linarith [d.property.2.1], fun j => tiltNum_bounds hb d j⟩⟩

/-- `Vtilde` is the symbol of the tilted bounded base coefficients with the same `b`. -/
theorem Vtilde_eq_V_tiltNum {lo up : ℝ} {b : ℝ} (hb : 0 < b) (d : BoundedCoefficients lo up) (r : ℝ) :
    Vtilde b lo d.val r = V b (tiltCoeffs hb d).val r := by
  have h1 := Vtilde_hasSum_alpha hb d r
  have h2 := V_hasSum_alpha b (tiltCoeffs hb d) r
  exact h1.unique h2

/-- Lower bound of `V` from the `j = 0, 2` terms of the series. -/
theorem V_ge_two_terms {lo up : ℝ} {b : ℝ} (d : BoundedCoefficients lo up) (r : ℝ) :
    d.val 0 + d.val 2 * b ^ 4 * r ^ 4 / 16 ≤ V b d.val r := by
  have h := (V_hasSum_alpha b d r)
  have hs := sum_le_hasSum ({0, 2} : Finset ℕ)
    (fun j _ => by
      have := weightTerm_nonneg_d d (b * r) j
      rwa [weightTerm_eq_alpha] at this) h
  simp [alpha, Nat.factorial] at hs
  norm_num at hs
  have e : d.val 2 * b ^ 4 / 16 * r ^ 4 = d.val 2 * b ^ 4 * r ^ 4 / 16 := by ring
  linarith

/-- Lower bound of `V` from a single term of the series. -/
theorem V_ge_term {lo up : ℝ} {b : ℝ} (d : BoundedCoefficients lo up) (r : ℝ) (j : ℕ) :
    alpha b d.val j * r ^ (2 * j) ≤ V b d.val r :=
  le_hasSum (V_hasSum_alpha b d r) j (fun k _ => by
    have := weightTerm_nonneg_d d (b * r) k
    rwa [weightTerm_eq_alpha] at this)

/-- Lower bound of `V` from the `j = 3` term. -/
theorem V_ge_sixth {lo up : ℝ} {b : ℝ} (d : BoundedCoefficients lo up) (r : ℝ) :
    d.val 3 * b ^ 6 * r ^ 6 / 1296 ≤ V b d.val r := by
  have h := V_ge_term (b := b) d r 3
  simp only [alpha, Nat.factorial] at h
  norm_num at h
  have e : d.val 3 * b ^ 6 / 1296 * r ^ 6 = d.val 3 * b ^ 6 * r ^ 6 / 1296 := by ring
  linarith

end LiebLiniger.FixedPeriod.Conditional.Nls004
