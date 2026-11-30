import NlsGge.InfiniteVolume.Hierarchy.TemporalFiniteCoordinates
import NlsGge.InfiniteVolume.Hierarchy.TemporalTimeBoxSobolev
import NlsGge.InfiniteVolume.Hierarchy.TemporalJetSup

/-!
# Radius-one energy controls the actual finite derivative integrals

The sole mathematical input is the explicitly named, still-unproved HI-09
mixed estimate. No finiteness or continuity of the infinite energy is used.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ContDiff NNReal

namespace NlsGge.InfiniteVolume.Hierarchy.TimeBoxSupport
open CP7HI10Probe

/-- Actual coordinate derivatives of the finite Hilbert vector are controlled
after spatial and temporal integration, uniformly in N, L, c and the solution.
The compact boxes may be empty; all integrals are nonnegative extended values. -/
theorem finite_fin_word_integral_of_estimate (hMixed : mixedTemporalEstimateStatement)
    (d r : ℕ) (v : Fin r → Fin d) (aH cminus cplus : ℝ)
    (haH : 0 ≤ aH) (hcminus : 0 < cminus) (hcc : cminus ≤ cplus) :
    ∃ A M : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ c : ℕ → ℝ≥0, (∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) →
      ∀ (u : (Fin d → ℝ) → ℝ → ℂ) (hu : CP7HI10Probe.IsJointSolution (fun j : Fin d => j.val) u),
      ∀ (N : ℕ) (a b : Fin d → ℝ) (L : ℝ),
        (∫⁻ t in Icc a b,
          ENNReal.ofReal (‖iteratedFDeriv ℝ r
            (fun s => hilbertCutoff c aH N L (u s)
              (TimeBoxSupport.smooth_spatial_slice hu.1 s)) t
                (fun i => Pi.single (v i) 1)‖ ^ 2)) ≤
          ENNReal.ofReal (C * (1 + jetSup A u a b L) ^ M) *
            boxIntegral c aH 1 u a b L := by
  obtain ⟨A, M, C, hC, hword⟩ := finite_weighted_fin_word_of_estimate hMixed d r v
    aH cminus cplus haH hcminus hcc
  refine ⟨A, M, C * ((A + 1 : ℕ) : ℝ) ^ M, mul_pos hC (by positivity),
    fun c hc u hu N a b L => ?_⟩
  let K := ENNReal.ofReal
    ((C * ((A + 1 : ℕ) : ℝ) ^ M) * (1 + jetSup A u a b L) ^ M)
  have hpoint (t : Fin d → ℝ) (ht : t ∈ Icc a b) (x : ℝ)
      (hx : x ∈ Icc (-L) L) :
      ENNReal.ofReal (timeWordDensity c aH u N r (fun i => Pi.single (v i) 1) t x) ≤
        K * positiveEnergy c aH 1 (u t) x := by
    apply (hword c hc u hu N t x).trans
    apply mul_le_mul' _ le_rfl
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ C * (((A + 1 : ℕ) : ℝ) ^ M * (1 + jetSup A u a b L) ^ M) :=
        mul_le_mul_of_nonneg_left (spatial_jet_sum_pow_le hu.1 A M ht hx) hC.le
      _ = _ := (mul_assoc _ _ _).symm
  have hspace (t : Fin d → ℝ) (ht : t ∈ Icc a b) :
      ENNReal.ofReal (‖iteratedFDeriv ℝ r
        (fun s => hilbertCutoff c aH N L (u s)
          (hu.1.comp (contDiff_const.prodMk contDiff_id))) t
            (fun i => Pi.single (v i) 1)‖ ^ 2) ≤
        K * spatialEnergy c aH 1 u t L := by
    rw [ofReal_norm_iteratedFDeriv_hilbertCutoff_sq hu.1 c aH N L r t]
    calc
      _ ≤ ∫⁻ x in Icc (-L) L, K * positiveEnergy c aH 1 (u t) x :=
        setLIntegral_mono' measurableSet_Icc (hpoint t ht)
      _ = _ := lintegral_const_mul' K _ ENNReal.ofReal_ne_top
  calc
    _ ≤ ∫⁻ t in Icc a b, K * spatialEnergy c aH 1 u t L :=
      setLIntegral_mono' measurableSet_Icc hspace
    _ = _ := lintegral_const_mul' K _ ENNReal.ofReal_ne_top

/-- The finitely many Sobolev words have common constants, still chosen before
N, L, the coefficient family and the solution. Order zero is retained. -/
theorem finite_word_integrals_common (hMixed : mixedTemporalEstimateStatement)
    (d s : ℕ) (aH cminus cplus : ℝ)
    (haH : 0 ≤ aH) (hcminus : 0 < cminus) (hcc : cminus ≤ cplus) :
    ∃ A M : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ c : ℕ → ℝ≥0, (∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) →
      ∀ (u : (Fin d → ℝ) → ℝ → ℂ)
        (hu : CP7HI10Probe.IsJointSolution (fun j : Fin d => j.val) u),
      ∀ (N : ℕ) (a b : Fin d → ℝ) (L : ℝ) (r : ℕ), r ≤ s →
      ∀ v : Fin r → Fin d,
        (∫⁻ t in Icc a b,
          ENNReal.ofReal (‖iteratedFDeriv ℝ r
            (fun z => hilbertCutoff c aH N L (u z)
              (smooth_spatial_slice hu.1 z)) t
                (fun i => Pi.single (v i) 1)‖ ^ 2)) ≤
          ENNReal.ofReal (C * (1 + jetSup A u a b L) ^ M) *
            boxIntegral c aH 1 u a b L := by
  classical
  let I := Σ r : Fin (s + 1), (Fin r.val → Fin d)
  have h (w : I) := finite_fin_word_integral_of_estimate hMixed d w.1.val w.2
    aH cminus cplus haH hcminus hcc
  choose A M C hC hb using h
  obtain ⟨A₀, M₀, C₀, hC₀, hfactor⟩ := finite_jet_factor_bound (ι := Fin d) A M C
  refine ⟨A₀, M₀, C₀, hC₀, fun c hc u hu N a b L r hr v => ?_⟩
  let w : I := ⟨⟨r, by omega⟩, v⟩
  apply (hb w c hc u hu N a b L).trans
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hfactor u hu.1 a b L w)) le_rfl

end NlsGge.InfiniteVolume.Hierarchy.TimeBoxSupport
