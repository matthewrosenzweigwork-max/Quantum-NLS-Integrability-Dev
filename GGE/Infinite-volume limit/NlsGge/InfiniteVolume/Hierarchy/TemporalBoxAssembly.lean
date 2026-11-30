import NlsGge.InfiniteVolume.Hierarchy.TemporalRadiusOneFin

/-!
# HI-10 assembly from the exact HI-09 mixed estimate

This is a conditional supporting result. The full HI-09 mixed estimate remains
an explicit unproved input, and no unconditional HI-10 theorem is declared.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ContDiff NNReal

namespace NlsGge.InfiniteVolume.Hierarchy
open CP7HI10Probe TimeBoxSupport

/-- The remaining mathematical input to HI-10 is precisely the approved HI-09
mixed estimate. Every finite-cutoff, coordinate and integration step is supplied. -/
theorem finiteTimeBoxEstimate_of_mixedTemporalEstimate
    (hMixed : mixedTemporalEstimateStatement) : finiteTimeBoxEstimateStatement := by
  intro aH cminus cplus haH hcminus hcc n T hT
  let d := n + 1
  let s := d
  have hs : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < 2 * (s : ℝ) := by
    rw [finrank_euclideanSpace_fin]
    dsimp [s, d]
    have hn := Nat.cast_nonneg (α := ℝ) n
    push_cast
    linarith
  obtain ⟨B, hB, hsob⟩ := exists_uniform_time_box_sobolev (Fin d) T hT s hs
  obtain ⟨A, M, C, hC, hword⟩ := finite_word_integrals_common hMixed d s
    aH cminus cplus (by linarith) hcminus hcc
  let Q : ℝ := ∑ r ∈ Finset.range (s + 1), (Fintype.card (Fin r → Fin d) : ℝ)
  have hQ : 0 ≤ Q := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  refine ⟨A, M, B * (Q + 1) * C, mul_pos (mul_pos hB (by linarith)) hC,
    fun c hc u hu L hL N t ht => ?_⟩
  let H : (Fin d → ℝ) → CutoffHilbert N L :=
    fun z => hilbertCutoff c aH N L (u z) (smooth_spatial_slice hu.1 z)
  have hH : ContDiff ℝ ∞ H := contDiff_hilbertCutoff hu.1 c aH N L
  let a : Fin d → ℝ := fun _ => -T - 1
  let b : Fin d → ℝ := fun _ => T + 1
  let I := boxIntegral c aH 1 u a b L
  let K := ENNReal.ofReal (C * (1 + jetSup A u a b L) ^ M)
  have hInt (r : ℕ) (v : Fin r → Fin d) :
      IntegrableOn (fun y => ‖iteratedFDeriv ℝ r H y
        (fun i => Pi.single (v i) 1)‖ ^ 2) (Icc a b) := by
    have hd := hH.continuous_iteratedFDeriv (m := r) (by simp)
    exact ((continuous_eval.comp (hd.prodMk continuous_const)).norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  have hentry (r : ℕ) (hr : r ∈ Finset.range (s + 1)) (v : Fin r → Fin d) :
      ENNReal.ofReal (∫ y in Icc a b,
        ‖iteratedFDeriv ℝ r H y (fun i => Pi.single (v i) 1)‖ ^ 2) ≤ K * I := by
    rw [ofReal_integral_eq_lintegral_ofReal (hInt r v)
      (Filter.Eventually.of_forall (fun _ => sq_nonneg _))]
    exact hword c hc u hu N a b L r (by simpa using Finset.mem_range.mp hr) v
  have hsum : ENNReal.ofReal
      (∑ r ∈ Finset.range (s + 1), ∑ v : Fin r → Fin d,
        ∫ y in Icc a b, ‖iteratedFDeriv ℝ r H y (fun i => Pi.single (v i) 1)‖ ^ 2) ≤
          ENNReal.ofReal (Q + 1) * (K * I) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun r _ => Finset.sum_nonneg
      (fun v _ => integral_nonneg (fun _ => sq_nonneg _)))]
    calc
      _ ≤ ∑ r ∈ Finset.range (s + 1), ∑ _v : Fin r → Fin d, K * I := by
        apply Finset.sum_le_sum
        intro r hr
        rw [ENNReal.ofReal_sum_of_nonneg
          (fun v _ => integral_nonneg (fun _ => sq_nonneg _))]
        exact Finset.sum_le_sum (fun v _ => hentry r hr v)
      _ = ENNReal.ofReal Q * (K * I) := by
        dsimp [Q]
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Nat.cast_nonneg _)]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ENNReal.ofReal_natCast, Finset.sum_mul]
      _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl
  rw [finiteSpatialEnergy_eq_norm_hilbertCutoff_sq c aH u N t L
    (smooth_spatial_slice hu.1 t)]
  calc
    _ ≤ ENNReal.ofReal B * ENNReal.ofReal
        (∑ r ∈ Finset.range (s + 1), ∑ v : Fin r → Fin d,
          ∫ y in Icc a b, ‖iteratedFDeriv ℝ r H y (fun i => Pi.single (v i) 1)‖ ^ 2) := by
      rw [← ENNReal.ofReal_mul hB.le]
      exact ENNReal.ofReal_le_ofReal (hsob (CutoffHilbert N L) H hH t ht)
    _ ≤ ENNReal.ofReal B * (ENNReal.ofReal (Q + 1) * (K * I)) :=
      mul_le_mul' le_rfl hsum
    _ = _ := by
      dsimp [K, I]
      rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hB.le,
        ← ENNReal.ofReal_mul (mul_nonneg hB.le (by linarith : 0 ≤ Q + 1))]
      congr 2
      ring

/-- Both exact approved assertions of HI-10 follow from the still-open HI-09
mixed estimate. This declaration is not an unconditional node certificate. -/
theorem hi10_of_mixedTemporalEstimate (hMixed : mixedTemporalEstimateStatement) :
    hi10Statement :=
  hi10_of_finiteTimeBoxEstimate (finiteTimeBoxEstimate_of_mixedTemporalEstimate hMixed)

/-- Definitional equality with the complete independently approved HI-10 type.
-/
theorem hi10_statement_eq_approved_type : hi10Statement = (
    ∀ (aH cminus cplus : ℝ), 2 < aH → 0 < cminus → cminus ≤ cplus →
    ∀ (n : ℕ) (T : ℝ), 1 ≤ T →
    ∃ A M : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ c : ℕ → ℝ≥0, (∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) →
      ∀ u : (Fin (n + 1) → ℝ) → ℝ → ℂ,
        IsJointSolution (fun j : Fin (n + 1) => j.val) u →
        (∀ L : ℝ, 1 ≤ L →
          boxEnergy c aH (1 / 2) u (fun _ => -T) (fun _ => T) L ≤
            ENNReal.ofReal (C * (1 + jetSup A u (fun _ => -T - 1) (fun _ => T + 1) L) ^ M) *
              boxIntegral c aH 1 u (fun _ => -T - 1) (fun _ => T + 1) L) ∧
        (MixedSubpolynomial u →
          (∀ δ : ℝ, 0 < δ → ∃ D : ℝ, ∀ L : ℝ, 1 ≤ L →
            boxIntegral c aH 1 u (fun _ => -T - 1) (fun _ => T + 1) L ≤
              ENNReal.ofReal (D * L ^ (1 + δ))) →
          ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, ∀ L : ℝ, 1 ≤ L →
            boxEnergy c aH (1 / 2) u (fun _ => -T) (fun _ => T) L ≤
              ENNReal.ofReal (D * L ^ (1 + ε)))) := rfl

end NlsGge.InfiniteVolume.Hierarchy
