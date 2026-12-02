import LiebLiniger.FixedPeriod.PhysicalQuantileUI
import LiebLiniger.FixedPeriod.RootLimit
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.UniformIntegrable

/-! Concrete S3-011 subsequence spine. This consumes the physical quantiles
constructed from the source action data and the same canonical Bethe roots.
No compactness, L2 bound, or uniform-integrability premise is assumed.
UNCOMPILED: the physical moment/UI prerequisite is under staged checks. -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace LiebLiniger.FixedPeriod.PhysicalQuantiles.Actions

open LiebLiniger.FixedPeriod.CellAveragingCandidate

/-- On the actually realized small-epsilon tail, every sequence of the SAME
canonical physical root quantiles has a subsequence converging almost
 everywhere and strongly in L2 to a finite nondecreasing L2 representative. -/
theorem rootQuantile_good_subsequence (D : Actions) (hM : 0 < D.mass)
    (ε : ℕ → D.GoodEpsilon) :
    ∃ (φ : ℕ → ℕ) (f : ℝ → ℝ),
      StrictMono φ ∧ MonotoneOn f (Ioo (0 : ℝ) 1) ∧
      MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)) ∧
      (∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)),
        Tendsto (fun n => D.rootQuantile hM (ε (φ n)) t) atTop (𝓝 (f t))) ∧
      Tendsto (fun n => lpNorm (D.rootQuantile hM (ε (φ n)) - f) 2
        (volume.restrict (Ioo (0 : ℝ) 1))) atTop (𝓝 (0 : ℝ)) := by
  have hmem (n : ℕ) : MemLp (D.rootQuantile hM (ε n)) 2
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    rw [source_unitMeasure_eq]
    exact D.rootQuantile_memLp hM (ε n) 2
  have hnorm (n : ℕ) : lpNorm (D.rootQuantile hM (ε n)) 2
      (volume.restrict (Ioo (0 : ℝ) 1)) ≤ Real.sqrt (D.rootMomentBound 2) := by
    rw [source_unitMeasure_eq]
    exact D.rootQuantile_L2_bound hM (ε n)
  obtain ⟨φ, f, hφ, hmono, hae⟩ :=
    RootLimitCandidate.monotone_L2_ae_subsequence
      (fun n => D.rootQuantile_monotoneOn hM (ε n)) hmem hnorm
  have hmeas (n : ℕ) : AEStronglyMeasurable (D.rootQuantile hM (ε (φ n)))
      (volume.restrict (Ioo (0 : ℝ) 1)) := (hmem (φ n)).aestronglyMeasurable
  have hfmeas : AEStronglyMeasurable f (volume.restrict (Ioo (0 : ℝ) 1)) :=
    aestronglyMeasurable_of_tendsto_ae atTop hmeas hae
  have hEbound (n : ℕ) : eLpNorm (D.rootQuantile hM (ε (φ n))) 2
      (volume.restrict (Ioo (0 : ℝ) 1)) ≤ ENNReal.ofReal (Real.sqrt (D.rootMomentBound 2)) := by
    rw [← ofReal_lpNorm (hmem (φ n))]
    exact ENNReal.ofReal_le_ofReal (hnorm (φ n))
  have hfbound : eLpNorm f 2 (volume.restrict (Ioo (0 : ℝ) 1)) ≤
      ENNReal.ofReal (Real.sqrt (D.rootMomentBound 2)) :=
    Lp.eLpNorm_le_of_ae_tendsto (Filter.Eventually.of_forall hEbound) hmeas hfmeas hae
  have hfmem : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    hfbound.trans_lt ENNReal.ofReal_lt_top
  have hui : UnifIntegrable (fun n => D.rootQuantile hM (ε (φ n))) 2
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    rw [source_unitMeasure_eq]
    simpa only [Function.comp_def] using!
      (D.rootQuantile_unifIntegrable_L2 hM).comp (fun n => ε (φ n))
  have hstrong := tendsto_Lp_finite_of_tendsto_ae (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hmeas hfmem hui hae
  refine ⟨φ, f, hφ, hmono, hfmem, hae, ?_⟩
  simpa only [Function.comp_def, toReal_eLpNorm, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hstrong

/-- S3-011 for the full source positive-epsilon limit: only finitely many
terms are discarded. The output certificates refer to the SAME eps_n and
canonical roots at each selected index, with no alternate root witness. -/
theorem rootQuantile_subsequence (D : Actions) (hM : 0 < D.mass)
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝[>] (0 : ℝ))) :
    ∃ (φ : ℕ → ℕ) (f : ℝ → ℝ)
      (hgood : ∀ n, 0 < ε (φ n) ∧ D.mass / 2 ≤ D.quantumMass (ε (φ n))),
      StrictMono φ ∧ MonotoneOn f (Ioo (0 : ℝ) 1) ∧
      MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)) ∧
      (∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)),
        Tendsto (fun n => D.rootQuantile hM ⟨ε (φ n), hgood n⟩ t) atTop (𝓝 (f t))) ∧
      Tendsto (fun n => lpNorm (D.rootQuantile hM ⟨ε (φ n), hgood n⟩ - f) 2
        (volume.restrict (Ioo (0 : ℝ) 1))) atTop (𝓝 (0 : ℝ)) := by
  have htail := hε.eventually (D.eventually_goodEpsilon hM)
  obtain ⟨N, hN⟩ := eventually_atTop.mp htail
  let εgood : ℕ → D.GoodEpsilon := fun n =>
    ⟨ε (n + N), hN (n + N) (Nat.le_add_left N n)⟩
  obtain ⟨ψ, f, hψ, hfmono, hfmem, hae, hstrong⟩ :=
    D.rootQuantile_good_subsequence hM εgood
  let φ : ℕ → ℕ := fun n => ψ n + N
  have hφ : StrictMono φ := fun i j hij => Nat.add_lt_add_right (hψ hij) N
  let hgood : ∀ n, 0 < ε (φ n) ∧ D.mass / 2 ≤ D.quantumMass (ε (φ n)) :=
    fun n => hN (ψ n + N) (Nat.le_add_left N (ψ n))
  exact ⟨φ, f, hgood, hφ, hfmono, hfmem, hae, hstrong⟩

end LiebLiniger.FixedPeriod.PhysicalQuantiles.Actions
