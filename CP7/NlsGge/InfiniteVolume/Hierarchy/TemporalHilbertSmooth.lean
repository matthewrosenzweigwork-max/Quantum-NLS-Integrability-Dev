import NlsGge.InfiniteVolume.Hierarchy.TemporalCompactSmooth
import NlsGge.InfiniteVolume.Hierarchy.TemporalHilbertCutoff
import NlsGge.InfiniteVolume.Hierarchy.TemporalMixedRegularity
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Topology.Order.ProjIcc

/-!
# Actual time smoothness of the finite spatial Hilbert cutoff

HI-10: compact spatial slices first enter the supremum-norm function space,
then its continuous linear image in the actual restricted-measure L² space.
The clamp used to define the linear operator agrees with the identity on
the spatial window, including its endpoints. All real L are retained.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ContDiff NNReal ENNReal

namespace NlsGge.InfiniteVolume.Hierarchy.TimeBoxSupport

/-- A compact interval containing the original window, for every real L. -/
abbrev CompactWindow (L : ℝ) := Icc (-|L|) |L|

instance compactSpaceCompactWindow (L : ℝ) : CompactSpace (CompactWindow L) :=
  isCompact_iff_compactSpace.mp isCompact_Icc

/-- Extension by clamping, followed by the continuous linear L² quotient map.
The target measure is the original window [-L,L], not the auxiliary interval. -/
def windowToLp (L : ℝ) : C(CompactWindow L, ℂ) →L[ℝ]
    Lp ℂ 2 (volume.restrict (Icc (-L) L)) :=
  (BoundedContinuousFunction.toLp 2 (volume.restrict (Icc (-L) L)) ℝ).comp
    ((BoundedContinuousFunction.compContinuousCLM ℂ ℝ
      ⟨projIcc (-|L|) |L| (neg_le_self (abs_nonneg L)), continuous_projIcc⟩).comp
      (ContinuousMap.linearIsometryBoundedOfCompact (CompactWindow L) ℂ ℝ).toContinuousLinearEquiv.toContinuousLinearMap)

theorem windowToLp_coeFn (L : ℝ) (f : C(CompactWindow L, ℂ)) :
    windowToLp L f =ᵐ[volume.restrict (Icc (-L) L)]
      fun x => f (projIcc (-|L|) |L| (neg_le_self (abs_nonneg L)) x) :=
  BoundedContinuousFunction.coeFn_toLp 2 (volume.restrict (Icc (-L) L)) ℝ
    (((ContinuousMap.linearIsometryBoundedOfCompact (CompactWindow L) ℂ ℝ) f).compContinuous
      ⟨projIcc (-|L|) |L| (neg_le_self (abs_nonneg L)), continuous_projIcc⟩)

/-- Equality of actual quotient elements is justified by almost-everywhere
representatives, before using the continuous linear operator for calculus. -/
theorem windowToLp_eq (L : ℝ) (f : ℝ → ℂ) (hf : Continuous f) :
    windowToLp L ⟨fun x : CompactWindow L => f x,
      hf.comp continuous_subtype_val⟩ = (memLp_window_of_continuous hf L).toLp f := by
  apply Lp.ext
  have hleft := BoundedContinuousFunction.coeFn_toLp
    (2 : ℝ≥0∞) (volume.restrict (Icc (-L) L)) ℝ
    (((ContinuousMap.linearIsometryBoundedOfCompact (CompactWindow L) ℂ ℝ)
      ⟨fun x : CompactWindow L => f x, hf.comp continuous_subtype_val⟩).compContinuous
        ⟨projIcc (-|L|) |L| (neg_le_self (abs_nonneg L)), continuous_projIcc⟩)
  filter_upwards [hleft, (memLp_window_of_continuous hf L).coeFn_toLp,
    ae_restrict_mem measurableSet_Icc] with x hx hy hwin
  rw [hy]
  refine hx.trans ?_
  change f (projIcc (-|L|) |L| (neg_le_self (abs_nonneg L)) x) = f x
  rw [projIcc_of_mem (neg_le_self (abs_nonneg L)) ⟨(neg_le_neg (le_abs_self L)).trans hwin.1,
    hwin.2.trans (le_abs_self L)⟩]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A jointly smooth representative is genuinely smooth in L² on each
fixed spatial window; pointwise smoothness alone is not used as a criterion. -/
theorem contDiff_window_toLp {f : E × ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (L : ℝ) :
    ContDiff ℝ ∞ (fun t =>
      (memLp_window_of_continuous
        (hf.continuous.comp (continuous_const.prodMk continuous_id)) L).toLp
          (fun x => f (t, x))) := by
  have he : (fun t =>
      (memLp_window_of_continuous
        (hf.continuous.comp (continuous_const.prodMk continuous_id)) L).toLp
          (fun x => f (t, x))) =
      fun t => windowToLp L ⟨fun x : CompactWindow L => f (t, x),
        hf.continuous.comp (continuous_const.prodMk continuous_subtype_val)⟩ := by
    funext t
    exact (windowToLp_eq L _
      (hf.continuous.comp (continuous_const.prodMk continuous_id))).symm
  rw [he]
  exact (windowToLp L).contDiff.comp
    (contDiff_compact_slices_infty (CompactWindow L) hf)

/-- Every finite time derivative has the actual pointwise derivative as its
almost-everywhere representative in the original spatial L² space. -/
theorem iteratedFDeriv_window_toLp_ae {f : E × ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (L : ℝ) (r : ℕ) (t : E) (v : Fin r → E) :
    iteratedFDeriv ℝ r (fun s =>
      (memLp_window_of_continuous
        (hf.continuous.comp (continuous_const.prodMk continuous_id)) L).toLp
          (fun x => f (s, x))) t v =ᵐ[volume.restrict (Icc (-L) L)]
      fun x => iteratedFDeriv ℝ r (fun s => f (s, x)) t v := by
  let F : E → C(CompactWindow L, ℂ) := fun s =>
    ⟨fun x => f (s, x),
      hf.continuous.comp (continuous_const.prodMk continuous_subtype_val)⟩
  have hF : ContDiff ℝ ∞ F := contDiff_compact_slices_infty (CompactWindow L) hf
  have he : (fun s =>
      (memLp_window_of_continuous
        (hf.continuous.comp (continuous_const.prodMk continuous_id)) L).toLp
          (fun x => f (s, x))) = (windowToLp L) ∘ F := by
    funext s
    exact (windowToLp_eq L _
      (hf.continuous.comp (continuous_const.prodMk continuous_id))).symm
  rw [he, (windowToLp L).iteratedFDeriv_comp_left hF.contDiffAt (by simp)]
  change windowToLp L (iteratedFDeriv ℝ r F t v) =ᵐ[_] _
  filter_upwards [windowToLp_coeFn L (iteratedFDeriv ℝ r F t v),
    ae_restrict_mem measurableSet_Icc] with x hx hwin
  rw [hx, projIcc_of_mem (neg_le_self (abs_nonneg L))
    ⟨(neg_le_neg (le_abs_self L)).trans hwin.1, hwin.2.trans (le_abs_self L)⟩]
  have h := congrArg (fun A => A v)
    ((ContinuousMap.evalCLM (R := ℝ)
      (⟨x, ⟨(neg_le_neg (le_abs_self L)).trans hwin.1,
        hwin.2.trans (le_abs_self L)⟩⟩ : CompactWindow L)).iteratedFDeriv_comp_left
          (hF.contDiffAt (x := t)) (by simp : (r : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞)))
  exact h.symm

/-- Smoothness of the actual H_N of HI-10, for every finite cutoff, every
window and coefficient family. No evolution equation or energy bound is needed. -/
theorem contDiff_hilbertCutoff {u : E → ℝ → ℂ}
    (hu : ContDiff ℝ ∞ (fun z : E × ℝ => u z.1 z.2))
    (c : ℕ → ℝ≥0) (aH : ℝ) (N : ℕ) (L : ℝ) :
    ContDiff ℝ ∞ (fun t => hilbertCutoff c aH N L (u t)
      (hu.comp (contDiff_const.prodMk contDiff_id))) := by
  apply (contDiff_piLp 2).mpr
  intro i
  have hF : ContDiff ℝ ∞ (fun z : E × ℝ =>
      (Real.sqrt (cutoffWeight c aH i.1.val) : ℂ) *
        NlsGge.Hierarchy.Positive.gradedComponent i.1.val (i.2.val + 1) (u z.1) z.2) :=
    contDiff_const.mul (TemporalSupport.contDiff_gradedComponent_joint hu _ _)
  exact contDiff_window_toLp hF L

/-- Every finite derivative of the actual Hilbert vector has the specified
spatial representative in each component. -/
theorem iteratedFDeriv_hilbertCutoff_component_ae {u : E → ℝ → ℂ}
    (hu : ContDiff ℝ ∞ (fun z : E × ℝ => u z.1 z.2))
    (c : ℕ → ℝ≥0) (aH : ℝ) (N : ℕ) (L : ℝ) (r : ℕ) (t : E)
    (v : Fin r → E) (i : Σ k : Fin N, Fin (k.val + 1)) :
    (iteratedFDeriv ℝ r (fun s => hilbertCutoff c aH N L (u s)
      (hu.comp (contDiff_const.prodMk contDiff_id))) t v) i =ᵐ[volume.restrict (Icc (-L) L)]
        fun x => iteratedFDeriv ℝ r (fun s =>
          (Real.sqrt (cutoffWeight c aH i.1.val) : ℂ) *
            NlsGge.Hierarchy.Positive.gradedComponent i.1.val (i.2.val + 1) (u s) x) t v := by
  let F : E → CutoffHilbert N L := fun s => hilbertCutoff c aH N L (u s)
    (hu.comp (contDiff_const.prodMk contDiff_id))
  have hF : ContDiff ℝ ∞ F := contDiff_hilbertCutoff hu c aH N L
  have he := congrArg (fun A => A v)
    ((PiLp.proj (𝕜 := ℝ) 2
      (fun _ : (Σ k : Fin N, Fin (k.val + 1)) =>
        Lp ℂ 2 (volume.restrict (Icc (-L) L))) i).iteratedFDeriv_comp_left
          (hF.contDiffAt (x := t)) (by simp : (r : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞)))
  change (iteratedFDeriv ℝ r F t v) i =ᵐ[_] _
  change iteratedFDeriv ℝ r (fun s => F s i) t v = (iteratedFDeriv ℝ r F t v) i at he
  rw [← he]
  exact iteratedFDeriv_window_toLp_ae
    (contDiff_const.mul (TemporalSupport.contDiff_gradedComponent_joint hu _ _)) L r t v

/-- The L² norm identity is invariant under almost-everywhere replacement;
no pointwise assertion about a quotient representative is made. -/
theorem norm_Lp_sq_of_ae {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (g : Lp ℂ 2 μ) {f : X → ℂ} (h : g =ᵐ[μ] f) :
    ‖g‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  calc
    _ = ∫ x, ‖g x‖ ^ 2 ∂μ := by
      simpa only [Lp.toLp_coeFn] using norm_toLp_sq (Lp.memLp g)
    _ = _ := integral_congr_ae (h.mono fun x hx => congrArg (fun z : ℂ => ‖z‖ ^ 2) hx)

/-- Exact squared norm of each finite Hilbert-valued time derivative. The
window, density cutoff and all finite derivative directions remain arbitrary. -/
theorem norm_iteratedFDeriv_hilbertCutoff_sq {u : E → ℝ → ℂ}
    (hu : ContDiff ℝ ∞ (fun z : E × ℝ => u z.1 z.2))
    (c : ℕ → ℝ≥0) (aH : ℝ) (N : ℕ) (L : ℝ) (r : ℕ) (t : E)
    (v : Fin r → E) :
    ‖iteratedFDeriv ℝ r (fun s => hilbertCutoff c aH N L (u s)
      (hu.comp (contDiff_const.prodMk contDiff_id))) t v‖ ^ 2 =
        ∑ i : (Σ k : Fin N, Fin (k.val + 1)), ∫ x in Icc (-L) L,
          ‖iteratedFDeriv ℝ r (fun s =>
            (Real.sqrt (cutoffWeight c aH i.1.val) : ℂ) *
              NlsGge.Hierarchy.Positive.gradedComponent i.1.val (i.2.val + 1) (u s) x) t v‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro i hi
  exact norm_Lp_sq_of_ae _ (iteratedFDeriv_hilbertCutoff_component_ae hu c aH N L r t v i)

end NlsGge.InfiniteVolume.Hierarchy.TimeBoxSupport
