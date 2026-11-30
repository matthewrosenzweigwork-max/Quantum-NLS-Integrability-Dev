import NlsGge.InfiniteVolume.Fields.LocalSpaces
import NlsGge.Signed.PeriodicGaussian
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! The periodic-to-local weighted lift in proof:ST-01. The map is the actual
same-series smooth realization and every cutoff is the proved ST-07 operator.
No selected canonical law is introduced. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Signed
open NlsGge.Signed.Periodic
open scoped ENNReal
namespace NlsGge.Thermodynamic.ST01Lift

/-- Periodic extension is continuous for the declared local seminorm topology. -/
theorem exists_continuous_periodic_extension
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (sc : ℕ → ℝ)
    (hsc : IsConvexReference p b sc) (σ : ℝ) (hσ : 1 < σ)
    (hσp : σ < p / 2) (sys : GevreyCutoffSystem σ) (s : ℝ)
    (L : ℝ) (hL : 0 < L) :
    ∃ e : WeightedCircle (convexSobolevWeight (lt_trans two_pos hp) hsc s) L →
      LocalSpace sys (convexSobolevWeight (lt_trans two_pos hp) hsc s),
      Continuous e ∧ ∀ c, (e c).val =
        (smoothFromCoefficients (lt_trans two_pos hp) hb hsc s hL c).val := by
  classical
  let hp₀ : 0 < p := lt_trans two_pos hp
  let w := convexSobolevWeight hp₀ hsc s
  have key := fun m : ℕ =>
    GaussianLocalization.exists_convex_multiplication hp hb hsc (zero_lt_one.trans hσ)
      hσp ⟨sys.smooth m, sys.gevrey m⟩ (sys.compact m) (sys.T_pos m) hL s 0
  choose A hA using key
  have hfinite (c : WeightedCircle w L) (m : ℕ) :
      localNormSq sys w m (smoothFromCoefficients hp₀ hb hsc s hL c).val < ⊤ := by
    have he : (A m c : ℤ → ℂ) = cellFourierCoeff (sys.T m)
        (cutoffLocalization sys m (smoothFromCoefficients hp₀ hb hsc s hL c).val.toFun) := by
      funext n
      change (A m c : ℤ → ℂ) n = cellFourierCoeff (sys.T m)
        (fun x => (sys.ζ m x : ℂ) * convexFieldOfCoeffs hp₀ hb hsc s hL c x) n
      simpa only [add_zero] using hA m c n
    change coeffNormSq w (sys.T m) _ < ⊤
    rw [← he, coeffNormSq_eq]
    exact ENNReal.ofReal_lt_top
  let e : WeightedCircle w L → LocalSpace sys w := fun c =>
    ⟨(smoothFromCoefficients hp₀ hb hsc s hL c).val, hfinite c⟩
  refine ⟨e, ?_, fun _ => rfl⟩
  apply (localCoords_isInducing sys w).continuous_iff.mpr
  apply continuous_pi
  intro m
  have he : (fun c => localEmbedding sys w (e c) m) = A m := by
    funext c
    apply Subtype.ext
    funext n
    change cellFourierCoeff (sys.T m)
      (fun x => (sys.ζ m x : ℂ) * convexFieldOfCoeffs hp₀ hb hsc s hL c x) n = (A m c : ℤ → ℂ) n
    simpa only [add_zero] using (hA m c n).symm
  change Continuous (fun c => localEmbedding sys w (e c) m)
  rw [he]
  exact (A m).continuous

/-- Every probability with a weighted periodic realization has exactly one
local weighted lift with the same underlying smooth-field distribution. -/
theorem exists_unique_local_lift
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (sc : ℕ → ℝ)
    (hsc : IsConvexReference p b sc) (σ : ℝ) (hσ : 1 < σ)
    (hσp : σ < p / 2) (sys : GevreyCutoffSystem σ) (s : ℝ)
    (L : ℝ) (hL : 0 < L) (ν : ProbabilityMeasure (SmoothPeriodic L))
    (ρ : @Measure (WeightedCircle (convexSobolevWeight (lt_trans two_pos hp) hsc s) L)
      (borel _))
    (hρ : @IsProbabilityMeasure _ (borel _) ρ)
    (hmap : @Measure.map _ _ (borel _) _
      (smoothFromCoefficients (lt_trans two_pos hp) hb hsc s hL) ρ = ν) :
    ∃! lam : ProbabilityMeasure (LocalSpace sys
      (convexSobolevWeight (lt_trans two_pos hp) hsc s)),
      lam.map (fun u => u.val) = ν.map (fun u => u.val) := by
  let w := convexSobolevWeight (lt_trans two_pos hp) hsc s
  let H := WeightedCircle w L
  let X := LocalSpace sys w
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  let : IsProbabilityMeasure ρ := hρ
  let : PolishSpace X := localConvexWeighted_polishSpace' sys hp hb hsc
    (zero_lt_one.trans hσ) hσp s
  obtain ⟨e, he, hfield⟩ := exists_continuous_periodic_extension p b hp hb sc hsc σ hσ hσp sys s L hL
  have hi : Continuous (fun u : X => u.val) :=
    continuous_localSpace_inclusion_convex (lt_trans two_pos hp) hb hsc sys
  have hiemb : MeasurableEmbedding (fun u : X => u.val) :=
    hi.measurableEmbedding Subtype.val_injective
  let lam : ProbabilityMeasure X := ProbabilityMeasure.map (⟨ρ, hρ⟩ : ProbabilityMeasure H) e
  have hlam : lam.map (fun u : X => u.val) = ν.map (fun u => u.val) := by
    apply Subtype.ext
    change (ρ.map e).map (fun u : X => u.val) =
      (ν : Measure (SmoothPeriodic L)).map (fun u => u.val)
    rw [Measure.map_map hi.measurable he.measurable]
    have heq : (fun u : X => u.val) ∘ e =
        (fun u : SmoothPeriodic L => u.val) ∘
          smoothFromCoefficients (lt_trans two_pos hp) hb hsc s hL := funext hfield
    rw [heq, ← Measure.map_map measurable_subtype_coe
      (measurable_smoothFromCoefficients (lt_trans two_pos hp) hb hsc s hL), hmap]
  refine ⟨lam, hlam, ?_⟩
  intro lam' h'
  apply Subtype.ext
  apply hiemb.map_injective
  exact congrArg (fun Q : ProbabilityMeasure SmoothLocal => (Q : Measure SmoothLocal))
    (h'.trans hlam.symm)

end NlsGge.Thermodynamic.ST01Lift
