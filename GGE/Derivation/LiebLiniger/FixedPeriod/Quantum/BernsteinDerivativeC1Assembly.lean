import LiebLiniger.FixedPeriod.Quantum.BernsteinDerivativeTensorReindex
import LiebLiniger.FixedPeriod.Quantum.BernsteinDerivativeMeshEstimate
import LiebLiniger.FixedPeriod.Quantum.BernsteinMixedConvergence
import LiebLiniger.FixedPeriod.Quantum.BernsteinMixedShift

/-! Whole finite-coordinate Bernstein C1 assembly for the SAME tensor family.
Exact derivative reindexing, actual uniform mesh quotients, mixed-grid value
convergence and the adjacent-grid shift are proved providers, never premises.
The normalization cube has positive width inside the C1 neighborhood. Restriction
to any smaller target cube includes collapsed targets and dimension zero.
UNCOMPILED author candidate; independent source and compiler gates remain. -/
set_option autoImplicit false
noncomputable section
open Filter Set
open scoped BigOperators Topology unitInterval
namespace LiebLiniger.FixedPeriod.Quantum

private theorem bernstein_affine_mem_cube (d : ℕ) (a b : ℝ) (hab : a ≤ b)
    (u : BernsteinCube d) : bernsteinAffinePoint d a b u ∈ bernsteinRealCube d a b := by
  intro i hi
  have h0 := (u i).property.1
  have h1 := (u i).property.2
  change a ≤ a + (b - a) * (u i : ℝ) ∧ a + (b - a) * (u i : ℝ) ≤ b
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hab) h0)
  · have := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hab)
    linarith only [this]

def bernsteinPartialPullback (d : ℕ) (a b : ℝ) (hab : a ≤ b)
    (f : (Fin d → ℝ) → ℝ)
    (hf : ∀ x ∈ bernsteinRealCube d a b, ContDiffAt ℝ 1 f x) (j : Fin d) :
    C(BernsteinCube d, ℝ) := by
  have hD : ContinuousOn (fderiv ℝ f) (bernsteinRealCube d a b) :=
    fun x hx => ((hf x hx).continuousAt_fderiv one_ne_zero).continuousWithinAt
  have hDc : Continuous (fun u : BernsteinCube d => fderiv ℝ f (bernsteinAffinePoint d a b u)) :=
    hD.comp_continuous (by unfold bernsteinAffinePoint; fun_prop) (bernstein_affine_mem_cube d a b hab)
  exact ⟨fun u => fderiv ℝ f (bernsteinAffinePoint d a b u) (Pi.single j (1 : ℝ)),
    hDc.clm_apply continuous_const⟩

/-- Actual upper and lower physical grid points differ by exactly one mesh step
in the selected coordinate; untouched coordinates are identical. -/
private theorem bernstein_mixed_adjacent_affine (d : ℕ) (j : Fin d) (n : ℕ)
    (a b : ℝ) (k : BernsteinMixedIndex d j n) :
    bernsteinAffinePoint d a b (bernsteinMixedUpperGrid d j n k) =
      bernsteinAffinePoint d a b (bernsteinMixedLowerGrid d j n k) +
        ((b - a) / ((n + 1 : ℕ) : ℝ)) • Pi.single j (1 : ℝ) := by
  classical
  funext i
  by_cases hi : i = j
  · subst i
    simp only [bernsteinAffinePoint, bernsteinMixedLowerGrid, bernsteinMixedUpperGrid,
      dif_pos rfl, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
      mul_one, bernstein.z, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    ring
  · simp only [bernsteinAffinePoint, bernsteinMixedLowerGrid, bernsteinMixedUpperGrid,
      dif_neg hi, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hi, smul_eq_mul,
      mul_zero, add_zero]

/-- Weighted actual forward quotients uniformly approximate the actual lower-grid
partial derivative average. No convergence of quotients or gradients is assumed. -/
theorem bernsteinMixedDifference_sub_lower_uniform (d : ℕ) (j : Fin d) (a b : ℝ)
    (hab : a < b) (f : (Fin d → ℝ) → ℝ)
    (hf : ∀ x ∈ bernsteinRealCube d a b, ContDiffAt ℝ 1 f x) :
    TendstoUniformly
      (fun n u => bernsteinMixedDifferenceValue d j n a b f u -
        bernsteinMixedLowerValue d j n (bernsteinPartialPullback d a b hab.le f hf j) u)
      (fun _ => 0) atTop := by
  classical
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδQ⟩ := bernstein_cube_uniform_coordinate_quotient d a b f hf
    (ε / 2) (half_pos hε)
  have hstep := ((tendsto_const_div_atTop_nhds_zero_nat (b - a)).comp
    (tendsto_add_atTop_nat 1)).eventually_lt_const hδ
  filter_upwards [hstep] with n hn u
  let h : ℝ := (b - a) / ((n + 1 : ℕ) : ℝ)
  have hpos : 0 < h := div_pos (sub_pos.mpr hab) (by positivity)
  have hcoef : ((n + 1 : ℕ) : ℝ) / (b - a) = h⁻¹ := by
    dsimp only [h]
    rw [inv_div]
  have hq (k : BernsteinMixedIndex d j n) :
      |((n + 1 : ℕ) : ℝ) / (b - a) *
        (f (bernsteinAffinePoint d a b (bernsteinMixedUpperGrid d j n k)) -
          f (bernsteinAffinePoint d a b (bernsteinMixedLowerGrid d j n k))) -
        bernsteinPartialPullback d a b hab.le f hf j (bernsteinMixedLowerGrid d j n k)| ≤ ε / 2 := by
    have hlo := bernstein_affine_mem_cube d a b hab.le (bernsteinMixedLowerGrid d j n k)
    have hhi := bernstein_affine_mem_cube d a b hab.le (bernsteinMixedUpperGrid d j n k)
    have hadj := bernstein_mixed_adjacent_affine d j n a b k
    have hQ := hδQ _ hlo j h hpos hn (hadj ▸ hhi)
    rw [← hadj] at hQ
    simpa only [bernsteinPartialPullback, ContinuousMap.coe_mk, hcoef, div_eq_mul_inv,
      mul_comm] using hQ
  have hdiff : bernsteinMixedDifferenceValue d j n a b f u -
      bernsteinMixedLowerValue d j n (bernsteinPartialPullback d a b hab.le f hf j) u =
      ∑ k : BernsteinMixedIndex d j n, bernsteinMixedWeight d j n u k *
        (((n + 1 : ℕ) : ℝ) / (b - a) *
          (f (bernsteinAffinePoint d a b (bernsteinMixedUpperGrid d j n k)) -
            f (bernsteinAffinePoint d a b (bernsteinMixedLowerGrid d j n k))) -
          bernsteinPartialPullback d a b hab.le f hf j (bernsteinMixedLowerGrid d j n k)) := by
    unfold bernsteinMixedDifferenceValue bernsteinMixedLowerValue
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    have hupper : (f (fun i => a + (b - a) *
        (bernsteinMixedUpperGrid d j n k i : ℝ))) =
        f (bernsteinAffinePoint d a b (bernsteinMixedUpperGrid d j n k)) := by
      apply congrArg f
      funext i
      rfl
    have hlower : (f (fun i => a + (b - a) *
        (bernsteinMixedLowerGrid d j n k i : ℝ))) =
        f (bernsteinAffinePoint d a b (bernsteinMixedLowerGrid d j n k)) := by
      apply congrArg f
      funext i
      rfl
    rw [hupper, hlower]
    ring
  have herr : |bernsteinMixedDifferenceValue d j n a b f u -
      bernsteinMixedLowerValue d j n (bernsteinPartialPullback d a b hab.le f hf j) u| ≤ ε / 2 := by
    rw [hdiff]
    calc
      _ ≤ ∑ k : BernsteinMixedIndex d j n, bernsteinMixedWeight d j n u k *
          |((n + 1 : ℕ) : ℝ) / (b - a) *
            (f (bernsteinAffinePoint d a b (bernsteinMixedUpperGrid d j n k)) -
              f (bernsteinAffinePoint d a b (bernsteinMixedLowerGrid d j n k))) -
            bernsteinPartialPullback d a b hab.le f hf j (bernsteinMixedLowerGrid d j n k)| := by
        simpa only [abs_mul, abs_of_nonneg (bernsteinMixedWeight_nonneg d j n u _)] using
          (Finset.abs_sum_le_sum_abs
            (fun k : BernsteinMixedIndex d j n => bernsteinMixedWeight d j n u k *
              (((n + 1 : ℕ) : ℝ) / (b - a) *
                (f (bernsteinAffinePoint d a b (bernsteinMixedUpperGrid d j n k)) -
                  f (bernsteinAffinePoint d a b (bernsteinMixedLowerGrid d j n k))) -
                bernsteinPartialPullback d a b hab.le f hf j (bernsteinMixedLowerGrid d j n k)))
            Finset.univ)
      _ ≤ ∑ k : BernsteinMixedIndex d j n, bernsteinMixedWeight d j n u k * (ε / 2) :=
        Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hq k)
          (bernsteinMixedWeight_nonneg d j n u k))
      _ = ε / 2 := by rw [← Finset.sum_mul, bernsteinMixed_probability, one_mul]
  have hlt := herr.trans_lt (half_lt_self hε)
  simpa only [Real.dist_eq, zero_sub, abs_neg] using hlt

/-- The actual literal polynomial coordinate derivative converges uniformly on
the whole unit parameter cube to the genuine ambient coordinate derivative. -/
theorem bernstein_pderiv_uniform_affine (d : ℕ) (j : Fin d) (a b : ℝ) (hab : a < b)
    (f : (Fin d → ℝ) → ℝ)
    (hf : ∀ x ∈ bernsteinRealCube d a b, ContDiffAt ℝ 1 f x) :
    TendstoUniformly
      (fun n u => MvPolynomial.eval (bernsteinAffinePoint d a b u)
        (MvPolynomial.pderiv j (bernsteinRealCubePolynomial d a b f (n + 1))))
      (fun u => fderiv ℝ f (bernsteinAffinePoint d a b u) (Pi.single j (1 : ℝ))) atTop := by
  let g := bernsteinPartialPullback d a b hab.le f hf j
  have hQ := bernsteinMixedDifference_sub_lower_uniform d j a b hab f hf
  have hS := bernsteinMixedLower_sub_standard_uniform d j g
  have hV := bernsteinMixed_uniform_values d j g
  rw [Metric.tendstoUniformly_iff] at hQ hS hV ⊢
  intro ε hε
  have he3 : 0 < ε / 3 := div_pos hε (by norm_num)
  filter_upwards [hQ (ε / 3) he3, hS (ε / 3) he3, hV (ε / 3) he3]
    with n hnQ hnS hnV u
  rw [bernsteinRealCubePolynomial_pderiv_eq_mixed_difference d j n a b hab.ne]
  have ht1 := hnQ u
  have ht2 := hnS u
  have ht3 := hnV u
  have htriangle : dist (g u) (bernsteinMixedDifferenceValue d j n a b f u) ≤
      dist (g u) (bernsteinMixedValue d j n g u) +
      dist (bernsteinMixedValue d j n g u) (bernsteinMixedLowerValue d j n g u) +
      dist (bernsteinMixedLowerValue d j n g u) (bernsteinMixedDifferenceValue d j n a b f u) :=
    by
      calc
        _ ≤ dist (g u) (bernsteinMixedValue d j n g u) +
            dist (bernsteinMixedValue d j n g u) (bernsteinMixedDifferenceValue d j n a b f u) :=
          dist_triangle _ _ _
        _ ≤ dist (g u) (bernsteinMixedValue d j n g u) +
            (dist (bernsteinMixedValue d j n g u) (bernsteinMixedLowerValue d j n g u) +
              dist (bernsteinMixedLowerValue d j n g u) (bernsteinMixedDifferenceValue d j n a b f u)) :=
          add_le_add (le_refl (dist (g u) (bernsteinMixedValue d j n g u)))
            (dist_triangle _ _ _)
        _ = _ := by ring
  simp only [Real.dist_eq, zero_sub, abs_neg, abs_sub_comm] at ht1 ht2 ht3 htriangle ⊢
  change |bernsteinMixedDifferenceValue d j n a b f u - g u| < ε
  linarith only [htriangle, ht1, ht2, ht3]

/-- Whole Q4-011 endpoint on a positive-width normalization cube inside the C1
neighborhood: the SAME polynomial values and all actual coordinate partials
converge uniformly. The finite coordinate gradient uses its genuine sup norm. -/
theorem bernstein_uniform_C1 (d : ℕ) (a b : ℝ) (hab : a < b)
    (f : (Fin d → ℝ) → ℝ)
    (hf : ∀ x ∈ bernsteinRealCube d a b, ContDiffAt ℝ 1 f x) :
    TendstoUniformlyOn
      (fun n x => MvPolynomial.eval x (bernsteinRealCubePolynomial d a b f (n + 1)))
      f atTop (bernsteinRealCube d a b) ∧
    TendstoUniformlyOn
      (fun n x => fun j : Fin d =>
        MvPolynomial.eval x (MvPolynomial.pderiv j (bernsteinRealCubePolynomial d a b f (n + 1))))
      (fun x => fun j : Fin d => fderiv ℝ f x (Pi.single j (1 : ℝ)))
      atTop (bernsteinRealCube d a b) := by
  classical
  have hcont : ContinuousOn f (bernsteinRealCube d a b) :=
    fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hval := bernstein_uniform_values d a b hab.le f hcont
  have hpartial (j : Fin d) := bernstein_pderiv_uniform_affine d j a b hab f hf
  have hrescale (x : Fin d → ℝ) (hx : x ∈ bernsteinRealCube d a b) :
      ∃ u : BernsteinCube d, bernsteinAffinePoint d a b u = x := by
    have hside := sub_pos.mpr hab
    let u : BernsteinCube d := fun i => ⟨(x i - a) / (b - a),
      ⟨div_nonneg (sub_nonneg.mpr (hx i (Set.mem_univ i)).1) hside.le,
        (div_le_one₀ hside).mpr (by linarith only [(hx i (Set.mem_univ i)).2])⟩⟩
    refine ⟨u, ?_⟩
    funext i
    change a + (b - a) * ((x i - a) / (b - a)) = x i
    rw [mul_div_cancel₀ _ hside.ne']
    ring
  constructor
  · rw [Metric.tendstoUniformlyOn_iff] at hval ⊢
    intro ε hε
    exact (tendsto_add_atTop_nat 1).eventually (hval ε hε)
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hall : ∀ᶠ n in atTop, ∀ j : Fin d, ∀ u : BernsteinCube d,
        dist (fderiv ℝ f (bernsteinAffinePoint d a b u) (Pi.single j (1 : ℝ)))
          (MvPolynomial.eval (bernsteinAffinePoint d a b u)
            (MvPolynomial.pderiv j (bernsteinRealCubePolynomial d a b f (n + 1)))) < ε := by
      apply Filter.eventually_all.mpr
      intro j
      exact (Metric.tendstoUniformly_iff.mp (hpartial j)) ε hε
    filter_upwards [hall] with n hn x hx
    obtain ⟨u, hu⟩ := hrescale x hx
    apply (dist_pi_lt_iff hε).mpr
    intro j
    simpa only [hu] using hn j u

/-- Restricting the same positive-width Bernstein construction to any smaller
closed target cube includes collapsed targets. This is the source's slightly
larger cube argument, not a zero-width normalization of ambient derivatives. -/
theorem bernstein_uniform_C1_on_subcube (d : ℕ) (a b c e : ℝ) (hab : a < b)
    (hac : a ≤ c) (hce : c ≤ e) (heb : e ≤ b)
    (f : (Fin d → ℝ) → ℝ)
    (hf : ∀ x ∈ bernsteinRealCube d a b, ContDiffAt ℝ 1 f x) :
    TendstoUniformlyOn
      (fun n x => MvPolynomial.eval x (bernsteinRealCubePolynomial d a b f (n + 1)))
      f atTop (bernsteinRealCube d c e) ∧
    TendstoUniformlyOn
      (fun n x => fun j : Fin d =>
        MvPolynomial.eval x (MvPolynomial.pderiv j (bernsteinRealCubePolynomial d a b f (n + 1))))
      (fun x => fun j : Fin d => fderiv ℝ f x (Pi.single j (1 : ℝ)))
      atTop (bernsteinRealCube d c e) := by
  have hsub : bernsteinRealCube d c e ⊆ bernsteinRealCube d a b := by
    intro x hx i hi
    exact ⟨hac.trans (hx i hi).1, (hx i hi).2.trans heb⟩
  have h := bernstein_uniform_C1 d a b hab f hf
  exact ⟨h.1.mono hsub, h.2.mono hsub⟩
end LiebLiniger.FixedPeriod.Quantum
