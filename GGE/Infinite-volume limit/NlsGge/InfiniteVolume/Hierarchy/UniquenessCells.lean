import NlsGge.InfiniteVolume.Hierarchy.Interpolation

/-!
# HI-01 helpers (hard-chain, round 51): cell sums and the weight shift


resulting derivative norms") and :398-402 (weight shift, `log_+ M ≤ C_J(1 + log L) + j|log h_L|`).

* `factorialNormSq_mono_set`, `factorialNormSq_biUnion_le`: monotone and finitely subadditive in the set.
* `Icc_subset_cells`, `factorialNormSq_Icc_le_cells`: the `4L` unit cells cover `[−2L, 2L]`; a uniform cell
  bound `Q` gives `N²_{h,[−2L,2L]} ≤ 4L·Q`.
* `HI15HalfRadiusStatement`: the exact approved statement of HI-15's `factorialNorm_derivative_half_radius`

  (`hi15_half_radius_statement`); `shiftedFactorialNormSq_le_of_HI15` (named conditional helper):
  `M² ≤ K h^{−2j} N_h²`; `log_M_le` turns this into the logarithmic weight-shift bound.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped NNReal ENNReal ContDiff

namespace NlsGge.InfiniteVolume.Hierarchy.UniquenessGeneric

open NlsGge.InfiniteVolume.Hierarchy

theorem factorialNormSq_eq (aH r : ℝ) (I : Set ℝ) (u : SmoothLocal) :
    factorialNormSq aH r I u = ∑' j : ℕ, NlsGge.InfiniteVolume.PositiveEnergy.weight 4 aH r j *
      ∫⁻ x in I, ENNReal.ofReal (‖iteratedDeriv j u.toFun x‖ ^ 2) := rfl

theorem factorialNormSq_mono_set (aH r : ℝ) {I I' : Set ℝ} (h : I ⊆ I') (u : SmoothLocal) :
    factorialNormSq aH r I u ≤ factorialNormSq aH r I' u := by
  rw [factorialNormSq_eq, factorialNormSq_eq]
  exact ENNReal.tsum_le_tsum fun j => mul_le_mul_of_nonneg_left (lintegral_mono_set h) zero_le

theorem lintegral_biUnion_finset_le (g : ℝ → ℝ≥0∞) (s : Finset ℕ) (I : ℕ → Set ℝ) :
    ∫⁻ x in ⋃ i ∈ s, I i, g x ≤ ∑ i ∈ s, ∫⁻ x in I i, g x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi]
    exact (lintegral_union_le g _ _).trans (add_le_add le_rfl ih)

theorem factorialNormSq_biUnion_le (aH r : ℝ) (s : Finset ℕ) (I : ℕ → Set ℝ) (u : SmoothLocal) :
    factorialNormSq aH r (⋃ i ∈ s, I i) u ≤ ∑ i ∈ s, factorialNormSq aH r (I i) u := by
  simp only [factorialNormSq_eq]
  rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  refine ENNReal.tsum_le_tsum fun j => ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (lintegral_biUnion_finset_le _ s I) zero_le

/-- the unit cell `[−2L + i, −2L + i + 1]` -/
def cell (L : ℕ) (i : ℕ) : Set ℝ := Icc (-2 * (L : ℝ) + i) (-2 * (L : ℝ) + i + 1)

theorem cell_ordConnected (L i : ℕ) : (cell L i).OrdConnected := ordConnected_Icc

theorem volume_cell (L i : ℕ) : volume (cell L i) = 1 := by
  rw [cell, Real.volume_Icc]; simp

theorem Icc_subset_cells {L : ℕ} (hL : 1 ≤ L) :
    Icc (-2 * (L : ℝ)) (2 * (L : ℝ)) ⊆ ⋃ i ∈ Finset.range (4 * L), cell L i := by
  intro x hx
  simp only [mem_iUnion, Finset.mem_range]
  set y := x + 2 * (L : ℝ) with hy
  have hy0 : 0 ≤ y := by rw [hy]; linarith [hx.1]
  have hy4 : y ≤ 4 * (L : ℝ) := by rw [hy]; linarith [hx.2]
  refine ⟨min (⌊y⌋₊) (4 * L - 1), by omega, ?_⟩
  have hL4 : ((4 * L - 1 : ℕ) : ℝ) = 4 * (L : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [cell, mem_Icc]
  rcases le_total (⌊y⌋₊) (4 * L - 1) with h | h
  · rw [min_eq_left h]
    have h1 := Nat.floor_le hy0
    have h2 := Nat.lt_floor_add_one y
    constructor <;> linarith
  · rw [min_eq_right h, hL4]
    have h1 : ((4 * L - 1 : ℕ) : ℝ) ≤ (⌊y⌋₊ : ℝ) := by exact_mod_cast h
    have h1' := Nat.floor_le hy0
    rw [hL4] at h1
    constructor <;> linarith

theorem factorialNormSq_Icc_le_cells (aH r : ℝ) {L : ℕ} (hL : 1 ≤ L) (u : SmoothLocal) {Q : ℝ}
    (hQ : 0 ≤ Q) (hcell : ∀ i < 4 * L, factorialNormSq aH r (cell L i) u ≤ ENNReal.ofReal Q) :
    factorialNormSq aH r (Icc (-2 * (L : ℝ)) (2 * (L : ℝ))) u ≤ ENNReal.ofReal (4 * L * Q) := by
  calc factorialNormSq aH r (Icc (-2 * (L : ℝ)) (2 * (L : ℝ))) u
      ≤ factorialNormSq aH r (⋃ i ∈ Finset.range (4 * L), cell L i) u :=
        factorialNormSq_mono_set aH r (Icc_subset_cells hL) u
    _ ≤ ∑ i ∈ Finset.range (4 * L), factorialNormSq aH r (cell L i) u :=
        factorialNormSq_biUnion_le aH r _ _ u
    _ ≤ ∑ i ∈ Finset.range (4 * L), ENNReal.ofReal Q :=
        Finset.sum_le_sum fun i hi => hcell i (Finset.mem_range.mp hi)
    _ = ENNReal.ofReal (4 * L * Q) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity)]
        push_cast; ring_nf

/-! ## weight shift -/

/-- the exact approved statement of HI-15's `factorialNorm_derivative_half_radius` -/
def HI15HalfRadiusStatement : Prop :=
  ∀ (a : ℕ) (aH : ℝ) (haH : 2 < aH),
    ∃ C : ℝ, 0 < C ∧
      ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f), HasCompactSupport f →
        factorialNormSq aH (h / 2) Set.univ (differentiatedField f hf a) ≤
          ENNReal.ofReal (C ^ 2 * h ^ (-((2 * a : ℕ) : ℤ))) *
            factorialNormSq aH h Set.univ (SmoothField.ofContDiff f hf)

theorem hi15_half_radius_statement : HI15HalfRadiusStatement :=
  fun a aH haH => factorialNorm_derivative_half_radius a aH haH

/-- **named conditional helper on HI-15**: `M² ≤ K h^{−2j} N_h²` -/
theorem shiftedFactorialNormSq_le_of_HI15 (hHI15 : HI15HalfRadiusStatement) (j : ℕ) (aH : ℝ)
    (haH : 2 < aH) :
    ∃ K : ℝ, 0 < K ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f), HasCompactSupport f →
        shiftedFactorialNormSq j aH (h / 2) f hf ≤
          ENNReal.ofReal (K * h ^ (-((2 * j : ℕ) : ℤ))) *
            factorialNormSq aH h Set.univ (SmoothField.ofContDiff f hf) := by
  choose C hC hbd using fun a => hHI15 a aH haH
  refine ⟨∑ a ∈ Finset.range (j + 1), C a ^ 2, ?_, fun h hh hh1 f hf hc => ?_⟩
  · exact Finset.sum_pos (fun a _ => pow_pos (hC a) 2) ⟨0, by simp⟩
  have hpow : ∀ a ∈ Finset.range (j + 1), h ^ (-((2 * a : ℕ) : ℤ)) ≤ h ^ (-((2 * j : ℕ) : ℤ)) := by
    intro a ha
    have ha' := Finset.mem_range.mp ha
    apply zpow_le_zpow_right_of_le_one₀ hh hh1
    push_cast; omega
  calc shiftedFactorialNormSq j aH (h / 2) f hf
      = ∑ a ∈ Finset.range (j + 1), factorialNormSq aH (h / 2) Set.univ (differentiatedField f hf a) := rfl
    _ ≤ ∑ a ∈ Finset.range (j + 1), ENNReal.ofReal (C a ^ 2 * h ^ (-((2 * a : ℕ) : ℤ))) *
          factorialNormSq aH h Set.univ (SmoothField.ofContDiff f hf) :=
        Finset.sum_le_sum fun a _ => hbd a h hh hh1 f hf hc
    _ ≤ ∑ a ∈ Finset.range (j + 1), ENNReal.ofReal (C a ^ 2 * h ^ (-((2 * j : ℕ) : ℤ))) *
          factorialNormSq aH h Set.univ (SmoothField.ofContDiff f hf) := by
        refine Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_right ?_ zero_le
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hpow a ha) (sq_nonneg _))
    _ = ENNReal.ofReal ((∑ a ∈ Finset.range (j + 1), C a ^ 2) * h ^ (-((2 * j : ℕ) : ℤ))) *
          factorialNormSq aH h Set.univ (SmoothField.ofContDiff f hf) := by
        rw [Finset.sum_mul (Finset.range (j + 1)) (fun a => C a ^ 2), ENNReal.ofReal_sum_of_nonneg
          (fun a _ => mul_nonneg (sq_nonneg _) (zpow_nonneg hh.le _)), Finset.sum_mul]

/-- numeric form: `log M ≤ ½ log K + j·(−log h) + ½ log Q` when `M² ≤ K h^{−2j} Q` -/
theorem log_M_le {M K h Q : ℝ} (j : ℕ) (hM : 0 < M) (hK : 0 < K) (hh : 0 < h) (hQ : 0 < Q)
    (hsq : M ^ 2 ≤ K * h ^ (-((2 * j : ℕ) : ℤ)) * Q) :
    Real.log M ≤ (1 / 2) * Real.log K + j * (-Real.log h) + (1 / 2) * Real.log Q := by
  have hpos : 0 < K * h ^ (-((2 * j : ℕ) : ℤ)) * Q := by positivity
  have hl := Real.log_le_log (by positivity) hsq
  rw [Real.log_pow, Real.log_mul (by positivity) hQ.ne', Real.log_mul hK.ne' (by positivity),
    Real.log_zpow] at hl
  push_cast at hl
  nlinarith

/-- `M = finiteNormSqrt ⟨M², _⟩` satisfies the logarithmic weight-shift bound -/
theorem log_finiteNormSqrt_le {s : {t : ℝ≥0∞ // t < ⊤}} {K h Q : ℝ} {N : ℝ≥0∞} (j : ℕ)
    (hK : 0 < K) (hh : 0 < h) (hQ : 0 < Q) (hpos : 0 < finiteNormSqrt s)
    (hs : s.val ≤ ENNReal.ofReal (K * h ^ (-((2 * j : ℕ) : ℤ))) * N) (hN : N ≤ ENNReal.ofReal Q) :
    Real.log (finiteNormSqrt s) ≤ (1 / 2) * Real.log K + j * (-Real.log h) + (1 / 2) * Real.log Q := by
  apply log_M_le j hpos hK hh hQ
  have hsq : finiteNormSqrt s ^ 2 = s.val.toReal := by
    rw [finiteNormSqrt, Real.sq_sqrt ENNReal.toReal_nonneg]
  rw [hsq]
  have h1 : s.val ≤ ENNReal.ofReal (K * h ^ (-((2 * j : ℕ) : ℤ)) * Q) := by
    rw [ENNReal.ofReal_mul (by positivity)]
    exact hs.trans (mul_le_mul_of_nonneg_left hN zero_le)
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h1

end NlsGge.InfiniteVolume.Hierarchy.UniquenessGeneric
