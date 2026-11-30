import NlsGge.InfiniteVolume.Fields.GevreyCrossCircle

/-!
The infinite Schur step in the source argument `proof:ST-07`.
This generic result proves convergence and constructs the actual bounded operator;
the application-specific symbol and lattice majorants remain separate obligations.
-/

set_option autoImplicit false
noncomputable section
open Filter
namespace NlsGge.Thermodynamic.GaussianLocalization

variable {ι κ : Type*} (A : ι → κ → ℂ) (K : ι → κ → ℝ)
  (R C : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C)
  (hK : ∀ i j, 0 ≤ K i j) (hA : ∀ i j, ‖A i j‖ ≤ K i j)
  (hrows : ∀ i, Summable (K i))
  (hrow : ∀ i, ∑' j, K i j ≤ R)
  (hcols : ∀ j, Summable (fun i => K i j))
  (hcol : ∀ j, ∑' i, K i j ≤ C)

include hK hA hrows in
/-- Every row acts by an absolutely convergent series on an ℓ² vector. -/
theorem schur_row_summable (z : lp (fun _ : κ => ℂ) 2) (i : ι) :
    Summable (fun j => A i j * z j) := by
  apply Summable.of_norm_bounded ((hrows i).mul_right ‖z‖)
  intro j
  rw [norm_mul]
  exact mul_le_mul (hA i j) (lp.norm_apply_le_norm (by norm_num) z j)
    (norm_nonneg _) (hK i j)

include hR hC hK hA hrows hrow hcols hcol in
/-- Infinite output, finite set of rows: no totalized divergent sum is used. -/
theorem schur_sum_sq_le (z : lp (fun _ : κ => ℂ) 2) (I : Finset ι) :
    ∑ i ∈ I, ‖∑' j, A i j * z j‖ ^ 2 ≤ R * C * ‖z‖ ^ 2 := by
  classical
  have hfinite (J : Finset κ) :
      ∑ i ∈ I, ‖∑ j ∈ J, A i j * z j‖ ^ 2 ≤ R * C * ‖z‖ ^ 2 := by
    refine (finite_schur_bound I J A K z R C hR hC
      (fun i _ j _ => hK i j) (fun i _ j _ => hA i j)
      (fun i _ => ((hrows i).sum_le_tsum J (fun j _ => hK i j)).trans (hrow i))
      (fun j _ => ((hcols j).sum_le_tsum I (fun i _ => hK i j)).trans (hcol j))).trans ?_
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hR hC)
    simpa using lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) z J
  have hlim : Tendsto
      (fun J : Finset κ => ∑ i ∈ I, ‖∑ j ∈ J, A i j * z j‖ ^ 2) atTop
      (nhds (∑ i ∈ I, ‖∑' j, A i j * z j‖ ^ 2)) := by
    exact tendsto_finsetSum I fun i _ =>
      (schur_row_summable A K hK hA hrows z i).hasSum.norm.pow 2
  exact le_of_tendsto hlim (Eventually.of_forall hfinite)

include hR hC hK hA hrows hrow hcols hcol in
/-- The infinite output is square summable, with the product of row and column bounds. -/
theorem schur_tsum_sq_le (z : lp (fun _ : κ => ℂ) 2) :
    Summable (fun i => ‖∑' j, A i j * z j‖ ^ 2) ∧
      (∑' i, ‖∑' j, A i j * z j‖ ^ 2) ≤ R * C * ‖z‖ ^ 2 := by
  have hb := schur_sum_sq_le A K R C hR hC hK hA hrows hrow hcols hcol z
  exact ⟨summable_of_sum_le (fun _ => sq_nonneg _) hb,
    Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) hb⟩

include hR hC hK hA hrows hrow hcols hcol in
/-- Schur's test constructs a continuous complex linear map, with its actual row series
and operator norm bounded by `sqrt (R*C)`. In cross-circle applications the period ratios
in the two bounds cancel in this product. -/
theorem exists_schur_operator :
    ∃ B : lp (fun _ : κ => ℂ) 2 →L[ℂ] lp (fun _ : ι => ℂ) 2,
      ‖B‖ ≤ Real.sqrt (R * C) ∧
      ∀ z i, HasSum (fun j => A i j * z j) (B z i) := by
  have hmem (z : lp (fun _ : κ => ℂ) 2) :
      Memℓp (fun i => ∑' j, A i j * z j) 2 := by
    apply memℓp_gen
    simpa using (schur_tsum_sq_le A K R C hR hC hK hA hrows hrow hcols hcol z).1
  let B : lp (fun _ : κ => ℂ) 2 →ₗ[ℂ] lp (fun _ : ι => ℂ) 2 :=
    { toFun := fun z => ⟨fun i => ∑' j, A i j * z j, hmem z⟩
      map_add' := by
        intro z w
        apply Subtype.ext
        funext i
        change (∑' j, A i j * (z j + w j)) =
          (∑' j, A i j * z j) + (∑' j, A i j * w j)
        simp_rw [mul_add]
        exact (schur_row_summable A K hK hA hrows z i).tsum_add
          (schur_row_summable A K hK hA hrows w i)
      map_smul' := by
        intro c z
        apply Subtype.ext
        funext i
        change (∑' j, A i j * (c * z j)) = c * ∑' j, A i j * z j
        simp_rw [mul_left_comm (A i _) c]
        exact (schur_row_summable A K hK hA hrows z i).tsum_mul_left c }
  have hbound (z : lp (fun _ : κ => ℂ) 2) : ‖B z‖ ≤ Real.sqrt (R * C) * ‖z‖ := by
    apply lp.norm_le_of_tsum_le (by norm_num) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    have hb := (schur_tsum_sq_le A K R C hR hC hK hA hrows hrow hcols hcol z).2
    simpa [B, mul_pow, Real.sq_sqrt (mul_nonneg hR hC)] using hb
  refine ⟨B.mkContinuous (Real.sqrt (R * C)) hbound,
    B.mkContinuous_norm_le (Real.sqrt_nonneg _) hbound, ?_⟩
  intro z i
  exact (schur_row_summable A K hK hA hrows z i).hasSum

end NlsGge.Thermodynamic.GaussianLocalization
