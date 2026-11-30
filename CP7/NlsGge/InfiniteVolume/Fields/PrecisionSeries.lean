import NlsGge.InfiniteVolume.Analysis.GevreyCutoffs
import NlsGge.Signed.ReferenceDefinitions

/-! Absolute derivative majorants for the local precision series in `proof:ST-07`.
The strict source margin `2*σ<p` is retained. -/
set_option autoImplicit false
open Filter
open scoped Topology ContDiff
noncomputable section
namespace NlsGge.Thermodynamic.GaussianLocalization
open NlsGge.InfiniteVolume.Analysis

/-- The factorial majorant at a fixed derivative order. -/
def factorialDerivativeMajorant (p σ D : ℝ) (k j : ℕ) : ℝ :=
  D ^ j * ((2 * j + k).factorial : ℝ) ^ σ / (j.factorial : ℝ) ^ p

/-- The extra two derivatives cost `2σ` factorial powers, leaving the strict margin `p-2σ`.
This proves actual summability for every fixed derivative order, with no bound on that order. -/
theorem summable_factorialDerivativeMajorant {p σ D : ℝ}
    (hσ : 0 ≤ σ) (hgap : 2 * σ < p) (hD : 0 < D) (k : ℕ) :
    Summable (factorialDerivativeMajorant p σ D k) := by
  let a := factorialDerivativeMajorant p σ D k
  have ha (j : ℕ) : 0 < a j := by
    dsimp [a, factorialDerivativeMajorant]
    positivity
  have hrec (j : ℕ) : a (j + 1) ≤
      (D * ((k : ℝ) + 2) ^ (2 * σ) * ((j : ℝ) + 1) ^ (2 * σ - p)) * a j := by
    have hj : 0 < (j : ℝ) + 1 := by positivity
    have hk : 0 < (k : ℝ) + 2 := by positivity
    have hfac : ((2 * (j + 1) + k).factorial : ℝ) =
        (2 * j + k + 2 : ℝ) * (2 * j + k + 1 : ℝ) * ((2 * j + k).factorial : ℝ) := by
      rw [show 2 * (j + 1) + k = (2 * j + k + 1) + 1 by omega,
        Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    have hexact : a (j + 1) =
        (D * ((2 * j + k + 2 : ℝ) ^ σ * (2 * j + k + 1 : ℝ) ^ σ) /
          ((j : ℝ) + 1) ^ p) * a j := by
      dsimp [a, factorialDerivativeMajorant]
      rw [hfac, Nat.factorial_succ]
      push_cast
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity), pow_succ]
      field_simp
    have hbd : (2 * j + k + 2 : ℝ) ^ σ * (2 * j + k + 1 : ℝ) ^ σ ≤
        ((k : ℝ) + 2) ^ (2 * σ) * ((j : ℝ) + 1) ^ (2 * σ) := by
      calc
        _ ≤ (((k : ℝ) + 2) * ((j : ℝ) + 1)) ^ σ *
            (((k : ℝ) + 2) * ((j : ℝ) + 1)) ^ σ := by
          apply mul_le_mul
          · apply Real.rpow_le_rpow (by positivity) _ hσ
            nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j), (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
          · apply Real.rpow_le_rpow (by positivity) _ hσ
            nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j), (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
          · positivity
          · positivity
        _ = _ := by
          rw [← Real.rpow_add (mul_pos hk hj), show σ + σ = 2 * σ by ring,
            Real.mul_rpow hk.le hj.le]
    rw [hexact]
    calc
      _ ≤ (D * (((k : ℝ) + 2) ^ (2 * σ) * ((j : ℝ) + 1) ^ (2 * σ)) /
          ((j : ℝ) + 1) ^ p) * a j := by
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbd hD.le)
            (Real.rpow_nonneg hj.le p)) (ha j).le
      _ = _ := by rw [Real.rpow_sub hj]; ring
  have hlim : Tendsto
      (fun j : ℕ => D * ((k : ℝ) + 2) ^ (2 * σ) * ((j : ℝ) + 1) ^ (2 * σ - p))
      atTop (nhds 0) := by
    rw [show 2 * σ - p = -(p - 2 * σ) by ring]
    have ht := (tendsto_rpow_neg_atTop (by linarith : 0 < p - 2 * σ)).comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    simpa only [Function.comp_apply, mul_zero] using ht.const_mul (D * ((k : ℝ) + 2) ^ (2 * σ))
  apply summable_of_ratio_norm_eventually_le (r := (1 / 2 : ℝ)) (by norm_num)
  filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with j hj
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (ha _), abs_of_pos (ha _)]
  exact (hrec j).trans (mul_le_mul_of_nonneg_right hj.le (ha j).le)

/-- The literal coefficient and Gevrey bounds give a summable majorant uniform in space. -/
theorem precision_derivative_term_le {p σ b B C : ℝ} {sc : ℕ → ℝ} {χ : ℝ → ℝ}
    (hB : 0 ≤ B) (_hC : 1 ≤ C)
    (hsc : ∀ j, |sc j| ≤ B * NlsGge.Signed.factorialWeight p b j)
    (hχ : GevreyBound σ C χ) (k j : ℕ) (x : ℝ) :
    ‖sc j * (-1 : ℝ) ^ j * iteratedDeriv (2 * j + k) χ x‖ ≤
      (B * C ^ (k + 1)) * factorialDerivativeMajorant p σ (b ^ 2 * C ^ 2) k j := by
  simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
  calc
    _ ≤ (B * NlsGge.Signed.factorialWeight p b j) *
        (C ^ (2 * j + k + 1) * ((2 * j + k).factorial : ℝ) ^ σ) := by
      exact mul_le_mul (hsc j) (hχ (2 * j + k) x) (abs_nonneg _)
        (mul_nonneg hB (NlsGge.Signed.factorialWeight_nonneg p b j))
    _ = _ := by
      dsimp only [NlsGge.Signed.factorialWeight, factorialDerivativeMajorant]
      rw [show 2 * j + k + 1 = 2 * j + (k + 1) by omega, pow_add,
        mul_pow, ← pow_mul, ← pow_mul]
      ring

/-- Every formal derivative series of Qχ converges absolutely and uniformly on the whole line.
This is stronger than uniform convergence on each compact set, and uses exactly `2σ<p`. -/
theorem precision_derivative_series {p σ b B C : ℝ} {sc : ℕ → ℝ} {χ : ℝ → ℝ}
    (hσ : 0 ≤ σ) (hgap : 2 * σ < p) (hb : 0 < b) (hB : 0 ≤ B) (hC : 1 ≤ C)
    (hsc : ∀ j, |sc j| ≤ B * NlsGge.Signed.factorialWeight p b j)
    (hχ : GevreyBound σ C χ) :
    (∀ k x, Summable (fun j : ℕ =>
      sc j * (-1 : ℝ) ^ j * iteratedDeriv (2 * j + k) χ x)) ∧
    ∀ k, TendstoUniformly
      (fun N x => ∑ j ∈ Finset.range N,
        sc j * (-1 : ℝ) ^ j * iteratedDeriv (2 * j + k) χ x)
      (fun x => ∑' j : ℕ, sc j * (-1 : ℝ) ^ j * iteratedDeriv (2 * j + k) χ x) atTop := by
  have hD : 0 < b ^ 2 * C ^ 2 := mul_pos (sq_pos_of_pos hb) (sq_pos_of_pos (by linarith))
  have hmajor (k : ℕ) : Summable (fun j =>
      (B * C ^ (k + 1)) * factorialDerivativeMajorant p σ (b ^ 2 * C ^ 2) k j) :=
    (summable_factorialDerivativeMajorant hσ hgap hD k).mul_left _
  exact ⟨fun k x => Summable.of_norm_bounded (hmajor k)
      (fun j => precision_derivative_term_le hB hC hsc hχ k j x),
    fun k => tendstoUniformly_tsum_nat (hmajor k)
      (fun j x => precision_derivative_term_le hB hC hsc hχ k j x)⟩

/-- The literal precision series is smooth, may be differentiated term by term to every
order, and preserves support. No assertion about its value uses a divergent real sum. -/
theorem precision_series_smooth_local {p σ b B C : ℝ} {sc : ℕ → ℝ} {χ : ℝ → ℝ}
    (hσ : 0 ≤ σ) (hgap : 2 * σ < p) (hb : 0 < b) (hB : 0 ≤ B) (hC : 1 ≤ C)
    (hsc : ∀ j, |sc j| ≤ B * NlsGge.Signed.factorialWeight p b j)
    (hχsmooth : ContDiff ℝ ∞ χ) (hχ : GevreyBound σ C χ) :
    ContDiff ℝ ∞ (fun x => ∑' j : ℕ, sc j * (-1 : ℝ) ^ j * iteratedDeriv (2 * j) χ x) ∧
    (∀ k x, iteratedDeriv k
      (fun y => ∑' j : ℕ, sc j * (-1 : ℝ) ^ j * iteratedDeriv (2 * j) χ y) x =
        ∑' j : ℕ, sc j * (-1 : ℝ) ^ j * iteratedDeriv (2 * j + k) χ x) ∧
    tsupport (fun x => ∑' j : ℕ, sc j * (-1 : ℝ) ^ j * iteratedDeriv (2 * j) χ x) ⊆
      tsupport χ := by
  let f : ℕ → ℝ → ℝ := fun j x => sc j * (-1 : ℝ) ^ j * iteratedDeriv (2 * j) χ x
  let M : ℕ → ℕ → ℝ := fun k j =>
    (B * C ^ (k + 1)) * factorialDerivativeMajorant p σ (b ^ 2 * C ^ 2) k j
  have hderivSmooth (k : ℕ) : ContDiff ℝ ∞ (iteratedDeriv k χ) := by
    induction k with
    | zero => simpa only [iteratedDeriv_zero] using hχsmooth
    | succ k ih => rw [iteratedDeriv_succ]; exact (contDiff_infty_iff_deriv.mp ih).2
  have hf (j : ℕ) : ContDiff ℝ ∞ (f j) := contDiff_const.mul (hderivSmooth (2 * j))
  have hfd (k j : ℕ) (x : ℝ) : iteratedDeriv k (f j) x =
      sc j * (-1 : ℝ) ^ j * iteratedDeriv (2 * j + k) χ x := by
    dsimp only [f]
    rw [iteratedDeriv_const_mul_field]
    congr 1
    rw [show 2 * j + k = k + 2 * j by omega]
    simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]
  have hD : 0 < b ^ 2 * C ^ 2 := mul_pos (sq_pos_of_pos hb) (sq_pos_of_pos (by linarith))
  have hM (k : ℕ) : Summable (M k) :=
    (summable_factorialDerivativeMajorant hσ hgap hD k).mul_left _
  have hbound (k j : ℕ) (x : ℝ) : ‖iteratedFDeriv ℝ k (f j) x‖ ≤ M k j := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hfd]
    exact precision_derivative_term_le hB hC hsc hχ k j x
  refine ⟨contDiff_tsum hf (fun k _ => hM k) (fun k j x _ => hbound k j x), ?_, ?_⟩
  · intro k x
    change iteratedDeriv k (fun y => ∑' j, f j y) x = _
    rw [iteratedDeriv_eq_equiv_comp, Function.comp_apply,
      iteratedFDeriv_tsum_apply hf (fun r _ => hM r) (fun r j y _ => hbound r j y)
        (by exact_mod_cast le_top : (k : ℕ∞) ≤ ⊤) x]
    refine ((ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) ℝ).symm.toContinuousLinearEquiv.map_tsum
      (f := fun n : ℕ => iteratedFDeriv ℝ k (f n) x)).trans ?_
    apply tsum_congr
    intro j
    exact hfd k j x
  · apply closure_minimal _ (isClosed_tsupport χ)
    intro x hx
    by_contra hxχ
    have hz : χ =ᶠ[nhds x] (0 : ℝ → ℝ) := notMem_tsupport_iff_eventuallyEq.mp hxχ
    apply hx
    have ht (j : ℕ) : sc j * (-1 : ℝ) ^ j * iteratedDeriv (2 * j) χ x = 0 := by
      rw [hz.iteratedDeriv_eq (2 * j)]
      simp
    simp only [ht, tsum_zero]

end NlsGge.Thermodynamic.GaussianLocalization
