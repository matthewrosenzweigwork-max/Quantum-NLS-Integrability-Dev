import NlsGge.InfiniteVolume.Hierarchy.TemporalEnergy
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The actual finite Hilbert-valued density cutoff in HI-10

Source: proof:HI-10, H_N and its squared norm. We use k<N, consistently
with finiteSpatialEnergy. No infinite energy is converted to a real sum.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped BigOperators ContDiff NNReal

namespace NlsGge.InfiniteVolume.Hierarchy.TimeBoxSupport
open NlsGge.Hierarchy.Positive

/-- The literal factorial-four weight at radius one half. -/
def cutoffWeight (c : ℕ → ℝ≥0) (aH : ℝ) (k : ℕ) : ℝ :=
  (c k : ℝ) * (1 / 2 : ℝ) ^ (2 * k) /
    ((k.factorial : ℝ) ^ 4 * ((k : ℝ) + 1) ^ aH)

theorem cutoffWeight_nonneg (c : ℕ → ℝ≥0) (aH : ℝ) (k : ℕ) :
    0 ≤ cutoffWeight c aH k := by unfold cutoffWeight; positivity

/-- Continuity on the actual closed, bounded spatial window supplies L²
membership before constructing a quotient representative. -/
theorem memLp_window_of_continuous {f : ℝ → ℂ} (hf : Continuous f) (L : ℝ) :
    MemLp f 2 (volume.restrict (Icc (-L) L)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hf.norm.continuousOn
  apply MemLp.of_bound hf.aestronglyMeasurable.restrict C
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact hC (mem_image_of_mem (fun y => ‖f y‖) hx)

/-- A square-integrable representative has exactly the squared integral norm.
It follows directly from the pinned Mathlib Lp integral formula. -/
theorem norm_toLp_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℂ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [Lp.norm_toLp, hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [ENNReal.toReal_ofReal (by positivity), show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (integral_nonneg (fun x => sq_nonneg _))]


/-- The finite direct sum of genuine spatial L² spaces. -/
abbrev CutoffHilbert (N : ℕ) (L : ℝ) :=
  PiLp 2 (fun _ : (Σ k : Fin N, Fin (k.val + 1)) =>
    Lp ℂ 2 (volume.restrict (Icc (-L) L)))

theorem weighted_component_memLp {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u)
    (c : ℕ → ℝ≥0) (aH : ℝ) (k m : ℕ) (L : ℝ) :
    MemLp (fun x => (Real.sqrt (cutoffWeight c aH k) : ℂ) *
      gradedComponent k m u x) 2 (volume.restrict (Icc (-L) L)) :=
  memLp_window_of_continuous
    (continuous_const.mul (contDiff_gradedComponent hu k m).continuous) L

/-- The actual finite vector from the source, with its L² membership proved
before taking any quotient. The proof argument records spatial smoothness. -/
def hilbertCutoff (c : ℕ → ℝ≥0) (aH : ℝ) (N : ℕ) (L : ℝ)
    (u : ℝ → ℂ) (hu : ContDiff ℝ ∞ u) : CutoffHilbert N L :=
  WithLp.toLp 2 (fun i : (Σ k : Fin N, Fin (k.val + 1)) =>
    (weighted_component_memLp hu c aH i.1.val (i.2.val + 1) L).toLp
      (fun x => (Real.sqrt (cutoffWeight c aH i.1.val) : ℂ) *
        gradedComponent i.1.val (i.2.val + 1) u x))

theorem norm_weighted_component_sq (c : ℕ → ℝ≥0) (aH : ℝ)
    (k m : ℕ) (u : ℝ → ℂ) (x : ℝ) :
    ‖(Real.sqrt (cutoffWeight c aH k) : ℂ) * gradedComponent k m u x‖ ^ 2 =
      cutoffWeight c aH k * ‖gradedComponent k m u x‖ ^ 2 := by
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, Real.sq_sqrt (cutoffWeight_nonneg c aH k)]

theorem sum_range_succ_eq_sum_Icc (f : ℕ → ℝ) (K : ℕ) :
    (∑ m ∈ Finset.range K, f (m + 1)) = ∑ m ∈ Finset.Icc 1 K, f m := by
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]

/-- Exact Hilbert norm of the finite vector, before time differentiation. -/
theorem norm_hilbertCutoff_sq (c : ℕ → ℝ≥0) (aH : ℝ) (N : ℕ) (L : ℝ)
    (u : ℝ → ℂ) (hu : ContDiff ℝ ∞ u) :
    ‖hilbertCutoff c aH N L u hu‖ ^ 2 =
      ∑ k ∈ Finset.range N, ∫ x in Icc (-L) L,
        cutoffWeight c aH k * density k u x := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [hilbertCutoff, norm_toLp_sq,
    norm_weighted_component_sq, Fintype.sum_sigma]
  have hinner (k : Fin N) :
      (∑ m : Fin (k.val + 1), ∫ x in Icc (-L) L,
        cutoffWeight c aH k.val * ‖gradedComponent k.val (m.val + 1) u x‖ ^ 2) =
      ∫ x in Icc (-L) L, cutoffWeight c aH k.val * density k.val u x := by
    rw [← integral_finsetSum]
    · apply integral_congr_ae
      filter_upwards [] with x
      rw [← Finset.mul_sum, density]
      congr 1
      exact (Fin.sum_univ_eq_sum_range (fun m => ‖gradedComponent k.val (m + 1) u x‖ ^ 2) (k.val + 1)).trans
        (sum_range_succ_eq_sum_Icc (fun m => ‖gradedComponent k.val m u x‖ ^ 2) (k.val + 1))
    · intro m hm
      exact ((contDiff_gradedComponent hu k.val (m.val + 1)).continuous.norm.pow 2).integrableOn_Icc.const_mul _
  simp_rw [hinner]
  exact Fin.sum_univ_eq_sum_range
    (fun k : ℕ => ∫ x in Icc (-L) L, cutoffWeight c aH k * density k u x) N

/-- The finite spatial energy is precisely the extended squared Hilbert norm.
All integrals here are finite by spatial smoothness on the compact window. -/
theorem finiteSpatialEnergy_eq_norm_hilbertCutoff_sq {ι : Type} [Fintype ι]
    (c : ℕ → ℝ≥0) (aH : ℝ) (u : (ι → ℝ) → ℝ → ℂ)
    (N : ℕ) (t : ι → ℝ) (L : ℝ) (hu : ContDiff ℝ ∞ (u t)) :
    finiteSpatialEnergy c aH (1 / 2) u N t L =
      ENNReal.ofReal (‖hilbertCutoff c aH N L (u t) hu‖ ^ 2) := by
  rw [norm_hilbertCutoff_sq, ENNReal.ofReal_sum_of_nonneg
    (fun k _ => integral_nonneg (fun x =>
      mul_nonneg (cutoffWeight_nonneg c aH k) (density_nonneg k (u t) x)))]
  unfold finiteSpatialEnergy
  change (∫⁻ x in Icc (-L) L, ∑ k ∈ Finset.range N,
    ENNReal.ofReal (cutoffWeight c aH k * density k (u t) x)) = _
  rw [lintegral_finsetSum (Finset.range N)
    (f := fun k x => ENNReal.ofReal (cutoffWeight c aH k * density k (u t) x)) (fun k _ =>
    ENNReal.measurable_ofReal.comp ((continuous_density hu k).const_mul _).measurable)]
  apply Finset.sum_congr rfl
  intro k hk
  exact (ofReal_integral_eq_lintegral_ofReal
    (((continuous_density hu k).const_mul _).integrableOn_Icc)
    (Filter.Eventually.of_forall (fun x =>
      mul_nonneg (cutoffWeight_nonneg c aH k) (density_nonneg k (u t) x)))).symm

theorem finiteSpatialEnergy_ne_top {ι : Type} [Fintype ι]
    (c : ℕ → ℝ≥0) (aH : ℝ) (u : (ι → ℝ) → ℝ → ℂ)
    (N : ℕ) (t : ι → ℝ) (L : ℝ) (hu : ContDiff ℝ ∞ (u t)) :
    finiteSpatialEnergy c aH (1 / 2) u N t L ≠ ⊤ := by
  rw [finiteSpatialEnergy_eq_norm_hilbertCutoff_sq c aH u N t L hu]
  exact ENNReal.ofReal_ne_top


end NlsGge.InfiniteVolume.Hierarchy.TimeBoxSupport
