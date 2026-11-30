import NlsGge.InfiniteVolume.Fields.PrecisionSeries

/-! Same-order Gevrey preservation for the literal precision series in `proof:ST-07`.
The factorial splitting absorbs the derivative order into one Gevrey constant, while
the summable coefficient majorant retains exactly the source margin `2 * σ < p`. -/

set_option autoImplicit false
open scoped Topology ContDiff
noncomputable section
namespace NlsGge.Thermodynamic.GaussianLocalization
open NlsGge.InfiniteVolume.Analysis

/-- Binomial splitting of factorials, with an exponential loss only. -/
theorem factorial_add_le_two_pow (m n : ℕ) :
    ((m + n).factorial : ℝ) ≤ 2 ^ (m + n) * (m.factorial : ℝ) * (n.factorial : ℝ) := by
  exact_mod_cast (calc
    (m + n).factorial = (m + n).choose n * m.factorial * n.factorial :=
      (Nat.add_choose_mul_factorial_mul_factorial m n).symm
    _ ≤ 2 ^ (m + n) * m.factorial * n.factorial :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow (m + n) n)))

/-- Splitting off the derivative order leaves a single summable, order-independent sequence. -/
theorem factorialDerivativeMajorant_le_split {p σ D : ℝ}
    (hσ : 0 ≤ σ) (hD : 0 ≤ D) (k j : ℕ) :
    factorialDerivativeMajorant p σ D k j ≤
      (2 ^ σ) ^ k * (k.factorial : ℝ) ^ σ *
        factorialDerivativeMajorant p σ (D * (2 ^ σ) ^ 2) 0 j := by
  have hfac : ((2 * j + k).factorial : ℝ) ^ σ ≤
      (2 ^ σ) ^ (2 * j + k) * ((2 * j).factorial : ℝ) ^ σ *
        (k.factorial : ℝ) ^ σ := by
    calc
      _ ≤ (2 ^ (2 * j + k) * ((2 * j).factorial : ℝ) * (k.factorial : ℝ)) ^ σ :=
        Real.rpow_le_rpow (by positivity) (factorial_add_le_two_pow (2 * j) k) hσ
      _ = _ := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
          mul_comm (↑(2 * j + k) : ℝ) σ,
          Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  dsimp only [factorialDerivativeMajorant]
  calc
    _ ≤ D ^ j * ((2 ^ σ) ^ (2 * j + k) * ((2 * j).factorial : ℝ) ^ σ *
        (k.factorial : ℝ) ^ σ) / (j.factorial : ℝ) ^ p := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hfac (pow_nonneg hD _)) (by positivity)
    _ = _ := by
      rw [pow_add, mul_pow, ← pow_mul]
      simp only [Nat.add_zero]
      ring

/-- The precision series has the same Gevrey order as its input, without changing `p` or `b`. -/
theorem precision_series_isGevrey {p σ b B : ℝ} {sc : ℕ → ℝ} {χ : ℝ → ℝ}
    (hσ : 0 ≤ σ) (hgap : 2 * σ < p) (hb : 0 < b) (hB : 0 ≤ B)
    (hsc : ∀ j, |sc j| ≤ B * NlsGge.Signed.factorialWeight p b j)
    (hχ : IsGevrey σ χ) :
    IsGevrey σ (fun x => ∑' j : ℕ, sc j * (-1 : ℝ) ^ j * iteratedDeriv (2 * j) χ x) := by
  obtain ⟨hχsmooth, C, hC, hχbound⟩ := hχ
  obtain ⟨hsmooth, hderiv, _hsupp⟩ :=
    precision_series_smooth_local hσ hgap hb hB hC hsc hχsmooth hχbound
  let D := b ^ 2 * C ^ 2
  let E := C * 2 ^ σ
  let M := factorialDerivativeMajorant p σ (D * (2 ^ σ) ^ 2) 0
  have hD : 0 < D := mul_pos (sq_pos_of_pos hb) (sq_pos_of_pos (by linarith))
  have hE : 0 ≤ E := mul_nonneg (by linarith) (by positivity)
  have hM : Summable M := summable_factorialDerivativeMajorant hσ hgap
    (mul_pos hD (by positivity)) 0
  have hMnonneg (j : ℕ) : 0 ≤ M j := by dsimp [M, factorialDerivativeMajorant]; positivity
  let A := B * C * ∑' j : ℕ, M j
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg hB (by linarith)) (tsum_nonneg hMnonneg)
  let K := max 1 (A + E)
  have hK : 1 ≤ K := le_max_left _ _
  have hAK : A ≤ K := (le_add_of_nonneg_right hE).trans (le_max_right _ _)
  have hEK : E ≤ K := (le_add_of_nonneg_left hA).trans (le_max_right _ _)
  refine ⟨hsmooth, K, hK, fun k x => ?_⟩
  rw [hderiv]
  have hterm (j : ℕ) : ‖sc j * (-1 : ℝ) ^ j * iteratedDeriv (2 * j + k) χ x‖ ≤
      (B * C * E ^ k * (k.factorial : ℝ) ^ σ) * M j := by
    calc
      _ ≤ (B * C ^ (k + 1)) * factorialDerivativeMajorant p σ D k j :=
        precision_derivative_term_le hB hC hsc hχbound k j x
      _ ≤ (B * C ^ (k + 1)) *
          ((2 ^ σ) ^ k * (k.factorial : ℝ) ^ σ * M j) :=
        mul_le_mul_of_nonneg_left (factorialDerivativeMajorant_le_split hσ hD.le k j)
          (mul_nonneg hB (pow_nonneg (by linarith) _))
      _ = _ := by dsimp only [E]; rw [mul_pow, pow_succ]; ring
  calc
    _ ≤ ∑' j : ℕ, (B * C * E ^ k * (k.factorial : ℝ) ^ σ) * M j := by
      have hnorm : Summable (fun j : ℕ =>
          ‖sc j * (-1 : ℝ) ^ j * iteratedDeriv (2 * j + k) χ x‖) :=
        (hM.mul_left _).of_nonneg_of_le (fun j => norm_nonneg _) hterm
      exact (norm_tsum_le_tsum_norm hnorm).trans (hnorm.tsum_le_tsum hterm (hM.mul_left _))
    _ = A * E ^ k * (k.factorial : ℝ) ^ σ := by rw [tsum_mul_left]; dsimp only [A]; ring
    _ ≤ K * K ^ k * (k.factorial : ℝ) ^ σ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul hAK (pow_le_pow_left₀ hE hEK k) (pow_nonneg hE k) (by linarith)
    _ = K ^ (k + 1) * (k.factorial : ℝ) ^ σ := by rw [pow_succ]; ring

/-- The full local-precision conclusion, for the concrete convex reference of ST-07.
All convergence assertions precede any use of the derivative series as an identity. -/
theorem convex_precision_series_local {p σ b : ℝ} {sc : ℕ → ℝ}
    (hσ : 0 ≤ σ) (hgap : 2 * σ < p) (hb : 0 < b)
    (hsc : NlsGge.Signed.IsConvexReference p b sc)
    {χ : ℝ → ℝ} (hχ : IsGevrey σ χ) (hcχ : HasCompactSupport χ) :
    let Qχ := fun x => ∑' j : ℕ, sc j * (-1 : ℝ) ^ j * iteratedDeriv (2 * j) χ x
    (IsGevrey σ Qχ ∧ HasCompactSupport Qχ) ∧ tsupport Qχ ⊆ tsupport χ ∧
      (∀ k x, Summable (fun j : ℕ =>
        sc j * (-1 : ℝ) ^ j * iteratedDeriv (2 * j + k) χ x)) ∧
      (∀ (k : ℕ) (K : Set ℝ), IsCompact K → TendstoUniformlyOn
        (fun N x => ∑ j ∈ Finset.range N,
          sc j * (-1 : ℝ) ^ j * iteratedDeriv (2 * j + k) χ x)
        (iteratedDeriv k Qχ) Filter.atTop K) := by
  obtain ⟨B, η, hB, _hη, hbound, _hzero, _hcurv⟩ := hsc
  obtain ⟨C, hC, hχbound⟩ := hχ.2
  have hg := precision_series_isGevrey hσ hgap hb hB.le hbound hχ
  obtain ⟨_hsmooth, hderiv, hsupp⟩ :=
    precision_series_smooth_local hσ hgap hb hB.le hC hbound hχ.1 hχbound
  obtain ⟨hsum, hunif⟩ := precision_derivative_series hσ hgap hb hB.le hC hbound hχbound
  refine ⟨⟨hg, hcχ.of_isClosed_subset (isClosed_tsupport _) hsupp⟩, hsupp, hsum, ?_⟩
  intro k K _hK
  have heq : iteratedDeriv k
      (fun x => ∑' j : ℕ, sc j * (-1 : ℝ) ^ j * iteratedDeriv (2 * j) χ x) =
      fun x => ∑' j : ℕ, sc j * (-1 : ℝ) ^ j * iteratedDeriv (2 * j + k) χ x :=
    funext (hderiv k)
  rw [heq]
  exact (hunif k).tendstoUniformlyOn

end NlsGge.Thermodynamic.GaussianLocalization
