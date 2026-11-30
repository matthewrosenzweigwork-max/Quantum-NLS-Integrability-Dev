import NlsGge.InfiniteVolume.Hierarchy.Interpolation

/-!
# Shifted hierarchy weights for HI-10

Source: proof:HI-10, equation D06-shifted-weight, at the required radius 1/2.
The polynomial factor from nonzero temporal derivatives is included. Constants
are selected before the coefficient family and moving density index.
-/
set_option autoImplicit false
noncomputable section
open scoped ENNReal NNReal

namespace NlsGge.InfiniteVolume.Hierarchy.TimeBoxSupport

/-- The shifted denominator, including the temporal polynomial loss, is absorbed
by the geometric factor. No restriction on the moving index is introduced. -/
theorem shifted_denominator_polynomial_bound (ℓ d : ℕ) (aH : ℝ) (haH : 0 ≤ aH) :
    ∃ D : ℝ, 0 < D ∧ ∀ k : ℕ,
      ((k + ℓ).factorial : ℝ) ^ 4 * (((k + ℓ : ℕ) : ℝ) + 1) ^ aH *
          ((k : ℝ) + 1) ^ d ≤
        D * (4 : ℝ) ^ k * (k.factorial : ℝ) ^ 4 * ((k : ℝ) + 1) ^ aH := by
  obtain ⟨K, hK, hbound⟩ := exists_polynomial_geometric_bound (4 * ℓ + d)
  refine ⟨(ℓ.factorial : ℝ) ^ 4 * ((ℓ : ℝ) + 1) ^ aH * K, by positivity, fun k => ?_⟩
  have hfac := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (k + ℓ).factorial)
    (factorial_shift_bound k ℓ) 4
  have hpol : (((k + ℓ : ℕ) : ℝ) + 1) ^ aH ≤
      ((ℓ : ℝ) + 1) ^ aH * ((k : ℝ) + 1) ^ aH := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    apply Real.rpow_le_rpow (by positivity) _ haH
    push_cast
    nlinarith only [mul_nonneg (Nat.cast_nonneg ℓ : (0 : ℝ) ≤ ℓ) (Nat.cast_nonneg k)]
  have hfirst := mul_le_mul_of_nonneg_right
    (mul_le_mul hfac hpol (by positivity) (by positivity))
    (show 0 ≤ ((k : ℝ) + 1) ^ d by positivity)
  have hsecond := mul_le_mul_of_nonneg_left (hbound k)
    (show 0 ≤ (ℓ.factorial : ℝ) ^ 4 * ((ℓ : ℝ) + 1) ^ aH *
      (k.factorial : ℝ) ^ 4 * ((k : ℝ) + 1) ^ aH by positivity)
  simp only [mul_pow] at hfirst
  calc
    _ ≤ (ℓ.factorial : ℝ) ^ 4 * ((ℓ : ℝ) + 1) ^ aH *
        (k.factorial : ℝ) ^ 4 * ((k : ℝ) + 1) ^ aH *
        ((k : ℝ) + 1) ^ (4 * ℓ + d) := by
      calc
        _ ≤ _ := hfirst
        _ = _ := by rw [pow_add, ← pow_mul]; ring
    _ ≤ _ := by nlinarith only [hsecond]

/-- Actual factorial-four hierarchy weights, uniformly in the allowed family c.
The exponent d is arbitrary, so this includes the loss 2|α| in HI-09. -/
theorem hierarchy_weight_half_shift (ℓ d : ℕ) (aH cminus cplus : ℝ)
    (haH : 0 ≤ aH) (hcminus : 0 < cminus) (hcc : cminus ≤ cplus) :
    ∃ C : ℝ, 0 < C ∧ ∀ c : ℕ → ℝ≥0,
      (∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) → ∀ k : ℕ,
      ((c k : ℝ) * (1 / 2 : ℝ) ^ (2 * k) /
        ((k.factorial : ℝ) ^ 4 * ((k : ℝ) + 1) ^ aH)) * ((k : ℝ) + 1) ^ d ≤
      C * ((c (k + ℓ) : ℝ) * (1 : ℝ) ^ (2 * (k + ℓ)) /
        (((k + ℓ).factorial : ℝ) ^ 4 * (((k + ℓ : ℕ) : ℝ) + 1) ^ aH)) := by
  obtain ⟨D, hD, hden⟩ := shifted_denominator_polynomial_bound ℓ d aH haH
  refine ⟨(cplus / cminus) * D, mul_pos (div_pos (hcminus.trans_le hcc) hcminus) hD,
    fun c hc k => ?_⟩
  let dk : ℝ := (k.factorial : ℝ) ^ 4 * ((k : ℝ) + 1) ^ aH
  let dl : ℝ := ((k + ℓ).factorial : ℝ) ^ 4 * (((k + ℓ : ℕ) : ℝ) + 1) ^ aH
  have hdk : 0 < dk := by dsimp [dk]; positivity
  have hdl : 0 < dl := by dsimp [dl]; positivity
  have hquot : ((k : ℝ) + 1) ^ d / ((4 : ℝ) ^ k * dk) ≤ D / dl := by
    apply (div_le_div_iff₀ (mul_pos (by positivity) hdk) hdl).mpr
    dsimp only [dk, dl]
    nlinarith only [hden k]
  have hcshift : cplus ≤ (cplus / cminus) * (c (k + ℓ) : ℝ) := by
    calc
      cplus = (cplus / cminus) * cminus := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hc (k + ℓ)).1
        (div_nonneg (hcminus.trans_le hcc).le hcminus.le)
  have hhalf : (1 / 2 : ℝ) ^ (2 * k) = 1 / (4 : ℝ) ^ k := by
    rw [div_pow, one_pow, pow_mul]
    norm_num
  simp only [one_pow]
  change ((c k : ℝ) * (1 / 2 : ℝ) ^ (2 * k) / dk) * ((k : ℝ) + 1) ^ d ≤
    (cplus / cminus * D) * ((c (k + ℓ) : ℝ) * 1 / dl)
  calc
    _ = (c k : ℝ) * (((k : ℝ) + 1) ^ d / ((4 : ℝ) ^ k * dk)) := by
      rw [hhalf]; ring
    _ ≤ (c k : ℝ) * (D / dl) :=
      mul_le_mul_of_nonneg_left hquot (c k).coe_nonneg
    _ ≤ cplus * (D / dl) :=
      mul_le_mul_of_nonneg_right (hc k).2 (div_nonneg hD.le hdl.le)
    _ ≤ ((cplus / cminus) * (c (k + ℓ) : ℝ)) * (D / dl) :=
      mul_le_mul_of_nonneg_right hcshift (div_nonneg hD.le hdl.le)
    _ = _ := by ring

/-- The shifted-density step of HI-10, uniformly in every finite density cutoff.
The right side is the actual extended energy; it need not be finite. This does
not require a solution premise because it is the weight/reindexing step alone. -/
theorem finite_shifted_densities_le_energy (J d : ℕ) (aH cminus cplus : ℝ)
    (haH : 0 ≤ aH) (hcminus : 0 < cminus) (hcc : cminus ≤ cplus) :
    ∃ C : ℝ, 0 < C ∧ ∀ c : ℕ → ℝ≥0,
      (∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) →
      ∀ (N : ℕ) (u : ℝ → ℂ) (x : ℝ),
      (∑ k ∈ Finset.range N, ENNReal.ofReal
        ((((c k : ℝ) * (1 / 2 : ℝ) ^ (2 * k) /
          ((k.factorial : ℝ) ^ 4 * ((k : ℝ) + 1) ^ aH)) * ((k : ℝ) + 1) ^ d) *
          ∑ ℓ ∈ Finset.range (J + 1), NlsGge.Hierarchy.Positive.density (k + ℓ) u x)) ≤
        ENNReal.ofReal C * positiveEnergy c aH 1 u x := by
  classical
  choose C hC hweight using fun ℓ : ℕ =>
    hierarchy_weight_half_shift ℓ d aH cminus cplus haH hcminus hcc
  refine ⟨∑ ℓ ∈ Finset.range (J + 1), C ℓ, ?_, fun c hc N u x => ?_⟩
  · exact Finset.sum_pos (fun ℓ _ => hC ℓ)
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  let w : ℕ → ℝ := fun k => (c k : ℝ) * (1 / 2 : ℝ) ^ (2 * k) /
    ((k.factorial : ℝ) ^ 4 * ((k : ℝ) + 1) ^ aH) * ((k : ℝ) + 1) ^ d
  let v : ℕ → ℝ := fun k => (c k : ℝ) * (1 : ℝ) ^ (2 * k) /
    ((k.factorial : ℝ) ^ 4 * ((k : ℝ) + 1) ^ aH)
  let ρ : ℕ → ℝ := fun k => NlsGge.Hierarchy.Positive.density k u x
  have hw (k : ℕ) : 0 ≤ w k := by dsimp [w]; positivity
  have hρ (k : ℕ) : 0 ≤ ρ k := NlsGge.Hierarchy.Positive.density_nonneg k u x
  have hshift (ℓ : ℕ) :
      (∑ k ∈ Finset.range N, ENNReal.ofReal (w k * ρ (k + ℓ))) ≤
        ENNReal.ofReal (C ℓ) * positiveEnergy c aH 1 u x := by
    calc
      _ ≤ ∑ k ∈ Finset.range N,
          ENNReal.ofReal (C ℓ) * ENNReal.ofReal (v (k + ℓ) * ρ (k + ℓ)) := by
        apply Finset.sum_le_sum
        intro k _
        rw [← ENNReal.ofReal_mul (hC ℓ).le, ← mul_assoc]
        apply ENNReal.ofReal_le_ofReal
        exact mul_le_mul_of_nonneg_right (hweight ℓ c hc k) (hρ _)
      _ = ENNReal.ofReal (C ℓ) * ∑ k ∈ Finset.range N,
          ENNReal.ofReal (v (k + ℓ) * ρ (k + ℓ)) := by rw [Finset.mul_sum]
      _ ≤ ENNReal.ofReal (C ℓ) * ∑' k : ℕ,
          ENNReal.ofReal (v (k + ℓ) * ρ (k + ℓ)) :=
        mul_le_mul' le_rfl (ENNReal.sum_le_tsum _)
      _ ≤ ENNReal.ofReal (C ℓ) * positiveEnergy c aH 1 u x := by
        apply mul_le_mul' le_rfl
        exact ENNReal.tsum_comp_le_tsum_of_injective
          (fun k m h => Nat.add_right_cancel h)
          (fun k : ℕ => ENNReal.ofReal (v k * ρ k))
  change (∑ k ∈ Finset.range N,
    ENNReal.ofReal (w k * ∑ ℓ ∈ Finset.range (J + 1), ρ (k + ℓ))) ≤ _
  calc
    _ = ∑ k ∈ Finset.range N, ∑ ℓ ∈ Finset.range (J + 1),
        ENNReal.ofReal (w k * ρ (k + ℓ)) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg
        (fun ℓ _ => mul_nonneg (hw k) (hρ _))]
    _ = ∑ ℓ ∈ Finset.range (J + 1), ∑ k ∈ Finset.range N,
        ENNReal.ofReal (w k * ρ (k + ℓ)) := Finset.sum_comm
    _ ≤ ∑ ℓ ∈ Finset.range (J + 1),
        ENNReal.ofReal (C ℓ) * positiveEnergy c aH 1 u x :=
      Finset.sum_le_sum (fun ℓ _ => hshift ℓ)
    _ = _ := by
      rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun ℓ _ => (hC ℓ).le)]

end NlsGge.InfiniteVolume.Hierarchy.TimeBoxSupport
