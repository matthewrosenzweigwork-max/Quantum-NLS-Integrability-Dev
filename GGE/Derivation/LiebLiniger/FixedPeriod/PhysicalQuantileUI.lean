import LiebLiniger.FixedPeriod.PhysicalQuantileCore

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal

namespace LiebLiniger.FixedPeriod.PhysicalQuantiles.Actions
open LiebLiniger.FixedPeriod.CellAveragingCandidate

/-- S3-007: the actual root powers are uniformly integrable. The tail bound
    is proved from the derived 2r moment, not supplied as a hypothesis. -/
theorem rootQuantile_power_uniformIntegrable (D : Actions) (hM : 0 < D.mass)
    (r : ℝ) (hr : 1 ≤ r) :
    UniformIntegrable (fun ε : D.GoodEpsilon => fun t => |D.rootQuantile hM ε t| ^ r)
      1 unitMeasure := by
  classical
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  let K : ℝ := D.rootMomentBound (2 * r)
  have hK : 0 ≤ K := D.rootMomentBound_nonneg hM (2 * r)
  apply uniformIntegrable_of (by norm_num) (by norm_num)
  · intro ε
    exact (step_comp_memLp (D.goodEpsilon_count_pos hM ε) (D.roots ε.1 ε.2.1)
      (fun x => |x| ^ r) 1).aestronglyMeasurable
  · intro η hη
    by_cases hηtop : η = ∞
    · subst η
      exact ⟨0, fun _ => le_top⟩
    have hηr : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hηtop
    let C : ℝ := K / η.toReal + 1
    have hC : 0 < C := by dsimp [C]; positivity
    let cn : ℝ≥0 := ⟨C, hC.le⟩
    refine ⟨cn, ?_⟩
    intro ε
    let g : ℝ → ℝ := fun t => |D.rootQuantile hM ε t| ^ r
    let A : Set ℝ := {t | cn ≤ ‖g t‖₊}
    have hgnonneg (t : ℝ) : 0 ≤ g t := Real.rpow_nonneg (abs_nonneg _) r
    have hgm : MemLp g 2 unitMeasure :=
      step_comp_memLp (D.goodEpsilon_count_pos hM ε) (D.roots ε.1 ε.2.1) (fun x => |x| ^ r) 2
    have hhm : MemLp (A.indicator g) 1 unitMeasure := by
      change MemLp (fun t => if cn ≤ ‖(|D.rootQuantile hM ε t| ^ r : ℝ)‖₊ then
        |D.rootQuantile hM ε t| ^ r else 0) 1 unitMeasure
      exact step_comp_memLp (D.goodEpsilon_count_pos hM ε) (D.roots ε.1 ε.2.1)
        (fun x => if cn ≤ ‖(|x| ^ r : ℝ)‖₊ then |x| ^ r else 0) 1
    have hh_nonneg (t : ℝ) : 0 ≤ A.indicator g t := by
      by_cases ht : t ∈ A
      · rw [Set.indicator_of_mem ht]
        exact hgnonneg t
      · simp only [Set.indicator_of_notMem ht, le_refl]
    have hsq : (∫ t, g t ^ 2 ∂unitMeasure) ≤ K := by
      have heq : (∫ t, g t ^ 2 ∂unitMeasure) =
          ∫ t, |D.rootQuantile hM ε t| ^ (2 * r) ∂unitMeasure := by
        apply integral_congr_ae
        apply Filter.Eventually.of_forall
        intro t
        simpa only [g, Real.rpow_two, mul_comm] using
          (Real.rpow_mul (abs_nonneg (D.rootQuantile hM ε t)) r (2 : ℝ)).symm
      rw [heq]
      exact D.rootQuantile_power_integral_le hM ε (2 * r) (by positivity)
    have htail : (∫ t, A.indicator g t ∂unitMeasure) ≤ η.toReal := by
      have hi : C * (∫ t, A.indicator g t ∂unitMeasure) ≤ ∫ t, g t ^ 2 ∂unitMeasure := by
        rw [← integral_const_mul]
        apply integral_mono ((hhm.integrable (by norm_num)).const_mul C) hgm.integrable_sq
        intro t
        change C * A.indicator g t ≤ g t ^ 2
        by_cases ht : t ∈ A
        · rw [Set.indicator_of_mem ht]
          have ht' : cn ≤ ‖g t‖₊ := ht
          have htg : C ≤ g t := by
            have hh : C ≤ ‖g t‖ := by exact_mod_cast ht'
            simpa only [Real.norm_eq_abs, abs_of_nonneg (hgnonneg t)] using hh
          simpa only [pow_two] using mul_le_mul_of_nonneg_right htg (hgnonneg t)
        · rw [Set.indicator_of_notMem ht, mul_zero]
          exact sq_nonneg _
      have hKC : K ≤ C * η.toReal := by
        dsimp [C]
        rw [add_mul, div_mul_cancel₀ K hηr.ne', one_mul]
        exact le_add_of_nonneg_right hηr.le
      exact (mul_le_mul_iff_right₀ hC).mp ((hi.trans hsq).trans hKC)
    change eLpNorm (A.indicator g) 1 unitMeasure ≤ η
    rw [← ofReal_lpNorm hhm, lpNorm_one_eq_integral_norm hhm.aestronglyMeasurable]
    have hnorm : (∫ t, ‖A.indicator g t‖ ∂unitMeasure) = ∫ t, A.indicator g t ∂unitMeasure := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun t => by
        change ‖A.indicator g t‖ = A.indicator g t
        rw [Real.norm_eq_abs, abs_of_nonneg (hh_nonneg t)])
    rw [hnorm]
    exact (ENNReal.ofReal_le_ofReal htail).trans_eq (ENNReal.ofReal_toReal hηtop)


/-- The source uniform integrability of q² is precisely the L2 small-set
    condition consumed by Vitali convergence. No compactness premise is used. -/
theorem rootQuantile_unifIntegrable_L2 (D : Actions) (hM : 0 < D.mass) :
    UnifIntegrable (fun ε : D.GoodEpsilon => D.rootQuantile hM ε) 2 unitMeasure := by
  have hpowers := (D.rootQuantile_power_uniformIntegrable hM 2 (by norm_num)).1
  apply unifIntegrable_iff'.mpr
  intro η hη
  obtain ⟨δ, hδ, hbound⟩ := unifIntegrable_iff'.mp hpowers
    (η ^ (2 : ℝ)) (ENNReal.rpow_pos_of_nonneg hη (by norm_num))
  refine ⟨δ, hδ, ?_⟩
  intro ε s hs hμs
  have heq : eLpNorm (fun t => |D.rootQuantile hM ε t| ^ (2 : ℝ)) 1
        (unitMeasure.restrict s) =
      eLpNorm (D.rootQuantile hM ε) 2 (unitMeasure.restrict s) ^ (2 : ℝ) := by
    simpa only [Real.norm_eq_abs, ENNReal.ofReal_ofNat, one_mul] using
      (eLpNorm_norm_rpow (p := 1) (q := (2 : ℝ)) (D.rootQuantile hM ε)
        (D.rootQuantile_memLp hM ε 2).aestronglyMeasurable.restrict (by norm_num))
  exact (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp
    (heq ▸ hbound ε s hs hμs)


end LiebLiniger.FixedPeriod.PhysicalQuantiles.Actions
