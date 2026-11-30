import NlsGge.InfiniteVolume.Hierarchy.TemporalDerivativeSlices
import NlsGge.InfiniteVolume.Hierarchy.TemporalGradedPowers
import NlsGge.InfiniteVolume.Hierarchy.TemporalWeightedMixed
import NlsGge.InfiniteVolume.Hierarchy.TemporalHilbertSmooth

/-!
# The actual weighted coordinate-word densities in HI-10

The pointwise radius-one estimate below explicitly depends on the still-open
HI-09 mixed estimate. The coordinate conversion and all integrability and
representative identities are proved here; no full source theorem is claimed.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ContDiff NNReal

namespace NlsGge.InfiniteVolume.Hierarchy.TimeBoxSupport
open NlsGge.Hierarchy.Positive CP7HI09Probe

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The finite, nonnegative squared density of a genuine time-derivative word. -/
def timeWordDensity (c : ℕ → ℝ≥0) (aH : ℝ) (u : E → ℝ → ℂ)
    (N r : ℕ) (v : Fin r → E) (t : E) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, ∑ m ∈ Finset.Icc 1 (k + 1),
    ‖iteratedFDeriv ℝ r (fun s =>
      (Real.sqrt (cutoffWeight c aH k) : ℂ) * gradedComponent k m (u s) x) t v‖ ^ 2

theorem timeWordDensity_nonneg (c : ℕ → ℝ≥0) (aH : ℝ) (u : E → ℝ → ℂ)
    (N r : ℕ) (v : Fin r → E) (t : E) (x : ℝ) :
    0 ≤ timeWordDensity c aH u N r v t x :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))

theorem continuous_timeWordDensity {u : E → ℝ → ℂ}
    (hu : ContDiff ℝ ∞ (fun z : E × ℝ => u z.1 z.2))
    (c : ℕ → ℝ≥0) (aH : ℝ) (N r : ℕ) (v : Fin r → E) :
    Continuous (fun p : E × ℝ => timeWordDensity c aH u N r v p.1 p.2) := by
  apply continuous_finsetSum
  intro k hk
  apply continuous_finsetSum
  intro m hm
  exact (TemporalSupport.contDiff_iteratedFDeriv_time_slice
    (contDiff_const.mul (TemporalSupport.contDiff_gradedComponent_joint hu k m))
      r v).continuous.norm.pow 2

/-- The finite Hilbert derivative norm is the integral of its genuine
nonnegative derivative density, on the original closed spatial interval. -/
theorem norm_iteratedFDeriv_hilbertCutoff_sq_eq_integral {u : E → ℝ → ℂ}
    (hu : ContDiff ℝ ∞ (fun z : E × ℝ => u z.1 z.2))
    (c : ℕ → ℝ≥0) (aH : ℝ) (N : ℕ) (L : ℝ) (r : ℕ)
    (t : E) (v : Fin r → E) :
    ‖iteratedFDeriv ℝ r (fun s => hilbertCutoff c aH N L (u s)
      (hu.comp (contDiff_const.prodMk contDiff_id))) t v‖ ^ 2 =
        ∫ x in Icc (-L) L, timeWordDensity c aH u N r v t x := by
  rw [norm_iteratedFDeriv_hilbertCutoff_sq hu c aH N L r t v,
    ← integral_finsetSum]
  · apply integral_congr_ae
    filter_upwards [] with x
    simp only [Fintype.sum_sigma]
    calc
      _ = ∑ k : Fin N, ∑ m ∈ Finset.Icc 1 (k.val + 1),
          ‖iteratedFDeriv ℝ r (fun s =>
            (Real.sqrt (cutoffWeight c aH k.val) : ℂ) *
              gradedComponent k.val m (u s) x) t v‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro k hk
        let f : ℕ → ℝ := fun m => ‖iteratedFDeriv ℝ r (fun s =>
          (Real.sqrt (cutoffWeight c aH k.val) : ℂ) *
            gradedComponent k.val m (u s) x) t v‖ ^ 2
        exact (Fin.sum_univ_eq_sum_range (fun m => f (m + 1)) (k.val + 1)).trans
          (sum_range_succ_eq_sum_Icc f (k.val + 1))
      _ = _ := Fin.sum_univ_eq_sum_range (fun k => ∑ m ∈ Finset.Icc 1 (k + 1),
        ‖iteratedFDeriv ℝ r (fun s =>
          (Real.sqrt (cutoffWeight c aH k) : ℂ) * gradedComponent k m (u s) x) t v‖ ^ 2) N
  · intro i hi
    exact ((TemporalSupport.contDiff_iteratedFDeriv_time_slice
      (contDiff_const.mul (TemporalSupport.contDiff_gradedComponent_joint hu _ _))
        r v).continuous.comp (continuous_const.prodMk continuous_id)).norm.pow 2 |>.integrableOn_Icc

/-- Conversion to a nonnegative integral occurs only after compact integrability
has been proved. In particular, no divergent real sum or integral is used. -/
theorem ofReal_norm_iteratedFDeriv_hilbertCutoff_sq {u : E → ℝ → ℂ}
    (hu : ContDiff ℝ ∞ (fun z : E × ℝ => u z.1 z.2))
    (c : ℕ → ℝ≥0) (aH : ℝ) (N : ℕ) (L : ℝ) (r : ℕ)
    (t : E) (v : Fin r → E) :
    ENNReal.ofReal (‖iteratedFDeriv ℝ r (fun s => hilbertCutoff c aH N L (u s)
      (hu.comp (contDiff_const.prodMk contDiff_id))) t v‖ ^ 2) =
        ∫⁻ x in Icc (-L) L, ENNReal.ofReal (timeWordDensity c aH u N r v t x) := by
  rw [norm_iteratedFDeriv_hilbertCutoff_sq_eq_integral hu c aH N L r t v]
  exact ofReal_integral_eq_lintegral_ofReal
    (((continuous_timeWordDensity hu c aH N r v).comp
      (continuous_const.prodMk continuous_id)).integrableOn_Icc)
    (Filter.Eventually.of_forall (timeWordDensity_nonneg c aH u N r v t))

/-- Pulling a fixed nonnegative weight through an actual finite derivative. -/
theorem norm_iteratedFDeriv_sqrt_mul_sq {f : E → ℂ} (hf : ContDiff ℝ ∞ f)
    (w : ℝ) (hw : 0 ≤ w) (r : ℕ) (t : E) (v : Fin r → E) :
    ‖iteratedFDeriv ℝ r (fun s => (Real.sqrt w : ℂ) * f s) t v‖ ^ 2 =
      w * ‖iteratedFDeriv ℝ r f t v‖ ^ 2 := by
  have hd : iteratedFDeriv ℝ r (fun s => (Real.sqrt w : ℂ) * f s) t =
      (Real.sqrt w : ℂ) • iteratedFDeriv ℝ r f t :=
    iteratedFDeriv_const_smul_apply' (𝕜 := ℝ) (i := r) (x := t)
      (f := f) (a := (Real.sqrt w : ℂ))
      ((hf.of_le (by simp : (r : WithTop ℕ∞) ≤ ∞)).contDiffAt)
  rw [hd, smul_apply, smul_eq_mul, norm_mul,
    mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hw]

/-- The weight and multi-index conversions, independently of the energy bound. -/
theorem weighted_graded_word_sq {S : Finset ℕ} {u : (S → ℝ) → ℝ → ℂ}
    (hu : ContDiff ℝ ∞ (fun z : (S → ℝ) × ℝ => u z.1 z.2))
    (c : ℕ → ℝ≥0) (aH : ℝ) (r : ℕ) (v : Fin r → S)
    (k m : ℕ) (t : S → ℝ) (x : ℝ) :
    ‖iteratedFDeriv ℝ r (fun s =>
      (Real.sqrt (cutoffWeight c aH k) : ℂ) * gradedComponent k m (u s) x)
        t (fun i => Pi.single (v i) 1)‖ ^ 2 =
      cutoffWeight c aH k *
        ‖mixedTimeDerivative (fun j => (List.ofFn v).count j)
          (fun s => coefficient k (m : ℤ) (u s) x) t‖ ^ 2 := by
  have hf : ContDiff ℝ ∞ (fun s : S → ℝ => gradedComponent k m (u s) x) :=
    (TemporalSupport.contDiff_gradedComponent_joint (u := u) hu k m).comp
      (f := fun s : S → ℝ => (s, x)) (contDiff_id.prodMk contDiff_const)
  rw [norm_iteratedFDeriv_sqrt_mul_sq hf _ (cutoffWeight_nonneg c aH k),
    TemporalSupport.iteratedFDeriv_coordinate_word v hf t]
  have he : (fun s => gradedComponent k m (u s) x) =
      (fun s => coefficient k (m : ℤ) (u s) x) :=
    funext (fun s => (TemporalSupport.coefficient_nat_eq k m (u s) x).symm)
  rw [he]

/-- The exact HI-09 mixed estimate controls every genuine ordered coordinate
word, at radius 1/2 by the radius-one energy. The explicit input is OPEN. -/
theorem finite_weighted_word_of_estimate (hMixed : mixedTemporalEstimateStatement)
    (S : Finset ℕ) (r : ℕ) (v : Fin r → S) (aH cminus cplus : ℝ)
    (haH : 0 ≤ aH) (hcminus : 0 < cminus) (hcc : cminus ≤ cplus) :
    ∃ A M : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ c : ℕ → ℝ≥0, (∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) →
      ∀ u : (S → ℝ) → ℝ → ℂ, IsJointSolution S u →
      ∀ (N : ℕ) (t : S → ℝ) (x : ℝ),
        ENNReal.ofReal (timeWordDensity c aH u N r
          (fun i => Pi.single (v i) 1) t x) ≤
        ENNReal.ofReal
          (C * (1 + ∑ a ∈ Finset.range (A + 1), ‖iteratedDeriv a (u t) x‖) ^ M) *
            positiveEnergy c aH 1 (u t) x := by
  obtain ⟨A, M, C, hC, hfinite⟩ := finite_weighted_mixed_of_estimate hMixed S
    (fun j => (List.ofFn v).count j) aH cminus cplus haH hcminus hcc
  refine ⟨A, M, C, hC, fun c hc u hu N t x => ?_⟩
  have hdensity : timeWordDensity c aH u N r (fun i => Pi.single (v i) 1) t x =
      ∑ k ∈ Finset.range N, cutoffWeight c aH k *
        ∑ m ∈ Finset.Icc 1 (k + 1),
          ‖mixedTimeDerivative (fun j => (List.ofFn v).count j)
            (fun s => coefficient k (m : ℤ) (u s) x) t‖ ^ 2 := by
    unfold timeWordDensity
    simp_rw [weighted_graded_word_sq hu.1, Finset.mul_sum]
  rw [hdensity, ENNReal.ofReal_sum_of_nonneg
    (fun k _ => mul_nonneg (cutoffWeight_nonneg c aH k)
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))]
  exact hfinite c hc u hu N t x

end NlsGge.InfiniteVolume.Hierarchy.TimeBoxSupport
