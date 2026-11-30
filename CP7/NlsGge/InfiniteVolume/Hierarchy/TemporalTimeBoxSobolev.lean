import NlsGge.InfiniteVolume.Hierarchy.TemporalBoxSobolev
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The exact nested time boxes in the Hilbert Sobolev step

HI-10: a single constant for every complete complex Hilbert target. The
finite-dimensional time coordinates carry their product Lebesgue measure.
No solution equation, density cutoff or spatial length enters the constant.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ContDiff

namespace NlsGge.InfiniteVolume.Hierarchy.TimeBoxSupport

/-- The Hilbert Sobolev bound on the source closed time boxes, written with
finite ordered coordinate words. A word of length zero is included. -/
theorem exists_uniform_time_box_sobolev (ι : Type) [Fintype ι] [DecidableEq ι]
    (T : ℝ) (hT : 1 ≤ T) (s : ℕ)
    (hs : (Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ) < 2 * (s : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (H : Type) [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H]
      (f : (ι → ℝ) → H), ContDiff ℝ ∞ f →
      ∀ t ∈ Icc (fun _ => -T) (fun _ => T), ‖f t‖ ^ 2 ≤
        C * ∑ r ∈ Finset.range (s + 1), ∑ v : Fin r → ι,
          ∫ y in Icc (fun _ => -T - 1) (fun _ => T + 1),
            ‖iteratedFDeriv ℝ r f y (fun i => Pi.single (v i) 1)‖ ^ 2 := by
  obtain ⟨η, hη, hηc, _, hηone, hηsupp⟩ := exists_time_box_cutoff ι T hT
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)
  let B' : Set (ι → ℝ) := Icc (fun _ => -T - 1) (fun _ => T + 1)
  let S : Set (EuclideanSpace ℝ ι) := e ⁻¹' B'
  have hS : IsCompact S := (PiLp.homeomorph 2 (fun _ : ι => ℝ)).isCompact_preimage.mpr isCompact_Icc
  have hc : HasCompactSupport (η ∘ e) := hηc.comp_homeomorph
    (PiLp.homeomorph 2 (fun _ : ι => ℝ))
  have hsupport : tsupport (η ∘ e) ⊆ S := by
    intro ξ hξ
    have hx := tsupport_comp_subset_preimage η e.continuous hξ
    exact ⟨fun j => (hηsupp (e ξ) hx j).1.le, fun j => (hηsupp (e ξ) hx j).2.le⟩
  obtain ⟨C, hC, hsob⟩ := exists_uniform_compact_sobolev_coordinate_bound
    S hS (hη.comp e.contDiff) hc hsupport s hs
  refine ⟨C, hC, fun H _ _ _ f hf t ht => ?_⟩
  have hpoint := hsob H (f ∘ e) (hf.comp e.contDiff) (e.symm t)
    (by simpa only [Function.comp_apply, e.apply_symm_apply] using hηone t ht)
  simp only [Function.comp_apply, e.apply_symm_apply] at hpoint
  apply hpoint.trans_eq
  congr 1
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro v hv
  have he (ξ : EuclideanSpace ℝ ι) :
      iteratedFDeriv ℝ r (f ∘ e) ξ
        (fun i => EuclideanSpace.basisFun ι ℝ (v i)) =
          iteratedFDeriv ℝ r f (e ξ) (fun i => Pi.single (v i) 1) := by
    change iteratedFDeriv ℝ r (f ∘ e.toContinuousLinearMap) ξ
      (fun i => EuclideanSpace.basisFun ι ℝ (v i)) = _
    rw [e.toContinuousLinearMap.iteratedFDeriv_comp_right hf ξ (by simp)]
    change iteratedFDeriv ℝ r f (e ξ)
      (fun i => e (EuclideanSpace.basisFun ι ℝ (v i))) = _
    congr 1
    funext i
    rw [EuclideanSpace.basisFun_apply]
    rfl
  simp_rw [he]
  exact (PiLp.volume_preserving_ofLp ι).setIntegral_preimage_emb
    (MeasurableEquiv.toLp 2 (ι → ℝ)).symm.measurableEmbedding
      (fun y => ‖iteratedFDeriv ℝ r f y (fun i => Pi.single (v i) 1)‖ ^ 2) B'

end NlsGge.InfiniteVolume.Hierarchy.TimeBoxSupport
