import NlsGge.InfiniteVolume.PositiveEnergy.Conjunct3Smooth
import NlsGge.InfiniteVolume.PositiveEnergy.PolarizedAssembly

/-!
# MO-15 (W6c, part 7): the derivative bound on the weighted Hilbert space
-/

set_option autoImplicit false
open scoped ENNReal ComplexConjugate ContDiff

namespace NlsGge.InfiniteVolume.PositiveEnergy

open NlsGge.Hierarchy.Positive NlsGge.Hierarchy.Positive.FourierWords NlsGge.InfiniteVolume
open NlsGge.InfiniteVolume.PositiveEnergy.MO15Analytic NlsGge.Hierarchy.Positive.WordSymbol
open NlsGge.Signed

noncomputable section

variable {p b : ℝ} (hp : 0 < p) (hb : 0 < b) {sc : ℕ → ℝ} (hS : IsConvexReference p b sc) (s : ℝ)
  {T : ℝ} (hT : 0 < T)

include hb hT in
theorem proj_affine (c h : WeightedCircle (convexSobolevWeight hp hS s) T) (N : ℕ) (t : ℝ) :
    NlsGge.Pilot.weightedProjection _ (NlsGge.Pilot.symmetricModes N) c +
        t • NlsGge.Pilot.weightedProjection _ (NlsGge.Pilot.symmetricModes N) h =
      NlsGge.Pilot.weightedProjection _ (NlsGge.Pilot.symmetricModes N) (c + t • h) := by
  apply Subtype.ext
  funext n
  show ((NlsGge.Pilot.weightedProjection _ (NlsGge.Pilot.symmetricModes N) c : ℤ → ℂ) n) +
      (t : ℂ) * (NlsGge.Pilot.weightedProjection _ (NlsGge.Pilot.symmetricModes N) h : ℤ → ℂ) n =
    (NlsGge.Pilot.weightedProjection _ (NlsGge.Pilot.symmetricModes N) (c + t • h) : ℤ → ℂ) n
  simp only [NlsGge.Pilot.weightedProjection_apply]
  split_ifs
  · rfl
  · simp

include hb hT in
theorem remainder_proj_affine (φ : ℝ → ℝ) (j : ℕ) (c h : WeightedCircle (convexSobolevWeight hp hS s) T)
    (N : ℕ) (t : ℝ) :
    weightedRemainder hp hb hS s hT j φ
      (NlsGge.Pilot.weightedProjection _ (NlsGge.Pilot.symmetricModes N) c +
        t • NlsGge.Pilot.weightedProjection _ (NlsGge.Pilot.symmetricModes N) h) =
    localizedRemainder j φ T (fourierSeries
      (aff (planeCoeff T (c : ℤ → ℂ) (S := NlsGge.Pilot.symmetricModes N))
        (planeCoeff T (h : ℤ → ℂ) (S := NlsGge.Pilot.symmetricModes N)) t) (planeFreq T)) := by
  rw [proj_affine hp hb hS s hT c h N t]
  unfold weightedRemainder
  rw [field_projection hp hb hS s hT (c + t • h) N]
  congr 2
  funext n
  show planeCoeff T ((c : ℤ → ℂ) + (t : ℂ) • (h : ℤ → ℂ)) n = _
  unfold planeCoeff aff
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- the right-hand side of the derivative tail bound -/
def derivBound (j : ℕ) (T : ℝ) (φ : ℝ → ℝ) (τ : ℝ) (bc bh : ℤ → ℝ) : ℝ≥0∞ :=
  ∑ k ∈ Finset.Icc 1 j, ENNReal.ofReal ((T ^ k)⁻¹) *
    ∑' m : ℤ, ENNReal.ofReal (multMode φ τ T m) *
      ∑ x : Paths k × Fin (2 * k + 2), sectorT j k T m (betaPol bc bh x.2)

include hb hT in
/-- (F) trigonometric multiplier, finite plane `(c_N, h_N)`. -/
theorem trig_step {φ : ℝ → ℝ} (τ : ℝ) (j N M : ℕ)
    (c h : WeightedCircle (convexSobolevWeight hp hS s) T) :
    ENNReal.ofReal |((integralCLM (truncReal (fun x => φ (x - τ)) T M)
        (truncReal_contDiff _ T M).continuous hT).comp
        (fderiv ℝ (remainderPoly hp hb hS s hT j)
          (NlsGge.Pilot.weightedProjection _ (NlsGge.Pilot.symmetricModes N) c)))
        (NlsGge.Pilot.weightedProjection _ (NlsGge.Pilot.symmetricModes N) h)| ≤
      derivBound j T φ τ (fun t => max ‖(c : ℤ → ℂ) t‖ ‖(c : ℤ → ℂ) (-t)‖)
        (fun t => max ‖(h : ℤ → ℂ) t‖ ‖(h : ℤ → ℂ) (-t)‖) := by
  set φM := truncReal (fun x => φ (x - τ)) T M with hφM
  set x := NlsGge.Pilot.weightedProjection _ (NlsGge.Pilot.symmetricModes N) c with hx
  set y := NlsGge.Pilot.weightedProjection _ (NlsGge.Pilot.symmetricModes N) h with hy
  have hD := deriv_functional hp hb hS s hT φM (truncReal_contDiff _ T M).continuous j x
  have hline : HasDerivAt (fun t : ℝ => x + t • y) y 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const y).const_add x
    simpa using this
  have hD' : HasFDerivAt (𝕜 := ℝ) (fun v : WeightedCircle (convexSobolevWeight hp hS s) T =>
      weightedRemainder hp hb hS s hT j φM v)
      ((integralCLM φM (truncReal_contDiff _ T M).continuous hT).comp
        (fderiv ℝ (remainderPoly hp hb hS s hT j) x)) ((fun t : ℝ => x + t • y) 0) := by
    simpa using hD
  have hcomp := hD'.comp_hasDerivAt (0 : ℝ) hline
  have hfun : ((fun v : WeightedCircle (convexSobolevWeight hp hS s) T =>
      weightedRemainder hp hb hS s hT j φM v) ∘ fun t : ℝ => x + t • y) = fun t : ℝ =>
      localizedRemainder j φM T (fourierSeries
        (aff (planeCoeff T (c : ℤ → ℂ) (S := NlsGge.Pilot.symmetricModes N))
          (planeCoeff T (h : ℤ → ℂ) (S := NlsGge.Pilot.symmetricModes N)) t) (planeFreq T)) :=
    funext fun t => remainder_proj_affine hp hb hS s hT φM j c h N t
  rw [hfun] at hcomp
  exact trig_deriv_le hT (c : ℤ → ℂ) (h : ℤ → ℂ)
    (S := NlsGge.Pilot.symmetricModes N)
    (fun t => max ‖(c : ℤ → ℂ) t‖ ‖(c : ℤ → ℂ) (-t)‖) (fun t => max ‖(h : ℤ → ℂ) t‖ ‖(h : ℤ → ℂ) (-t)‖)
    (fun t => le_max_left _ _) (fun t => le_max_left _ _)
    (fun t => (norm_nonneg _).trans (le_max_left _ _)) (fun t => (norm_nonneg _).trans (le_max_left _ _))
    (fun t => by simp [max_comm]) (fun t => by simp [max_comm]) φ τ M j hcomp

/-- (G) the multiplier-truncation error of the derivative functional -/
theorem trunc_err {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hs : tsupport ψ ⊆ Set.Icc 0 T)
    (hsum : Summable (fun n : ℤ => ‖latticeCoeff ψ T n‖)) (M : ℕ) (f : C(Set.Icc (0 : ℝ) T, ℝ)) :
    ‖integralCLM ψ hψ.continuous hT f -
        integralCLM (truncReal ψ T M) (truncReal_contDiff ψ T M).continuous hT f‖ ≤
      (T * ((∑' n : ℤ, ‖latticeCoeff ψ T n‖) -
        ∑ n ∈ Finset.Icc (-(M : ℤ)) M, ‖latticeCoeff ψ T n‖)) * ‖f‖ := by
  rw [integralCLM_sub ψ _ hψ.continuous (truncReal_contDiff ψ T M).continuous hT f]
  refine (norm_integralCLM_le _ _ hT f).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  set tl : ℝ := (∑' n : ℤ, ‖latticeCoeff ψ T n‖) -
    ∑ n ∈ Finset.Icc (-(M : ℤ)) M, ‖latticeCoeff ψ T n‖ with htl
  have hpt : ∀ x ∈ Set.Icc (0 : ℝ) T, ‖ψ x - truncReal ψ T M x‖ ≤ tl := by
    intro x hx
    refine le_trans ?_ (truncSeries_tail hψ hT hs hsum M hx)
    have : ψ x - truncReal ψ T M x = ((ψ x : ℂ) - truncSeries ψ T M x).re := by
      simp [truncReal]
    rw [this, Real.norm_eq_abs]
    exact Complex.abs_re_le_norm _
  have hc : Continuous fun x => ‖ψ x - truncReal ψ T M x‖ :=
    (hψ.continuous.sub (truncReal_contDiff ψ T M).continuous).norm
  calc ∫ x in (0 : ℝ)..T, ‖ψ x - truncReal ψ T M x‖ ≤ ∫ x in (0 : ℝ)..T, tl :=
        intervalIntegral.integral_mono_on hT.le (hc.intervalIntegrable _ _)
          intervalIntegrable_const fun x hx => hpt x hx
    _ = T * tl := by simp [mul_comm]

include hb hT in
/-- (H) the derivative bound at the finite planes `(c_N, h_N)`, for the full multiplier. -/
theorem finite_step {φ : ℝ → ℝ} (τ : ℝ) (hψ : ContDiff ℝ ∞ (fun x => φ (x - τ)))
    (hs : tsupport (fun x => φ (x - τ)) ⊆ Set.Icc 0 T)
    (hsum : Summable (fun n : ℤ => ‖latticeCoeff (fun x => φ (x - τ)) T n‖)) (j N : ℕ)
    (c h : WeightedCircle (convexSobolevWeight hp hS s) T) :
    ENNReal.ofReal |((integralCLM (fun x => φ (x - τ)) hψ.continuous hT).comp
        (fderiv ℝ (remainderPoly hp hb hS s hT j)
          (NlsGge.Pilot.weightedProjection _ (NlsGge.Pilot.symmetricModes N) c)))
        (NlsGge.Pilot.weightedProjection _ (NlsGge.Pilot.symmetricModes N) h)| ≤
      derivBound j T φ τ (fun t => max ‖(c : ℤ → ℂ) t‖ ‖(c : ℤ → ℂ) (-t)‖)
        (fun t => max ‖(h : ℤ → ℂ) t‖ ‖(h : ℤ → ℂ) (-t)‖) := by
  set ψ : ℝ → ℝ := fun x => φ (x - τ) with hψdef
  set D := (fderiv ℝ (remainderPoly hp hb hS s hT j)
          (NlsGge.Pilot.weightedProjection _ (NlsGge.Pilot.symmetricModes N) c))
        (NlsGge.Pilot.weightedProjection _ (NlsGge.Pilot.symmetricModes N) h) with hD
  set tl : ℕ → ℝ := fun M => (∑' n : ℤ, ‖latticeCoeff ψ T n‖) -
    ∑ n ∈ Finset.Icc (-(M : ℤ)) M, ‖latticeCoeff ψ T n‖ with htl
  have hT0 := truncSeries_tail_tendsto (ψ := ψ) (L := T) hsum
  have hlim : Filter.Tendsto (fun M : ℕ => derivBound j T φ τ
      (fun t => max ‖(c : ℤ → ℂ) t‖ ‖(c : ℤ → ℂ) (-t)‖)
      (fun t => max ‖(h : ℤ → ℂ) t‖ ‖(h : ℤ → ℂ) (-t)‖) +
      ENNReal.ofReal ((T * tl M) * ‖D‖)) Filter.atTop (nhds (derivBound j T φ τ
      (fun t => max ‖(c : ℤ → ℂ) t‖ ‖(c : ℤ → ℂ) (-t)‖)
      (fun t => max ‖(h : ℤ → ℂ) t‖ ‖(h : ℤ → ℂ) (-t)‖) + 0)) := by
    refine Filter.Tendsto.const_add _ ?_
    have h0 : Filter.Tendsto (fun M : ℕ => (T * tl M) * ‖D‖) Filter.atTop
        (nhds ((T * 0) * ‖D‖)) := (hT0.const_mul T).mul_const _
    have h1 := ENNReal.tendsto_ofReal h0
    simpa using h1
  rw [add_zero] at hlim
  refine ge_of_tendsto' hlim fun M => ?_
  have hM := trig_step hp hb hS s hT (φ := φ) τ j N M c h
  have herr := trunc_err hT hψ hs hsum M D
  have habs : |((integralCLM ψ hψ.continuous hT).comp
        (fderiv ℝ (remainderPoly hp hb hS s hT j)
          (NlsGge.Pilot.weightedProjection _ (NlsGge.Pilot.symmetricModes N) c)))
        (NlsGge.Pilot.weightedProjection _ (NlsGge.Pilot.symmetricModes N) h)| ≤
      |((integralCLM (truncReal ψ T M) (truncReal_contDiff ψ T M).continuous hT).comp
        (fderiv ℝ (remainderPoly hp hb hS s hT j)
          (NlsGge.Pilot.weightedProjection _ (NlsGge.Pilot.symmetricModes N) c)))
        (NlsGge.Pilot.weightedProjection _ (NlsGge.Pilot.symmetricModes N) h)| +
        (T * tl M) * ‖D‖ := by
    simp only [ContinuousLinearMap.comp_apply]
    rw [← hD]
    have := abs_sub_abs_le_abs_sub (integralCLM ψ hψ.continuous hT D)
      (integralCLM (truncReal ψ T M) (truncReal_contDiff ψ T M).continuous hT D)
    rw [← Real.norm_eq_abs, ← Real.norm_eq_abs] at this
    rw [← Real.norm_eq_abs (integralCLM ψ hψ.continuous hT D) ]
    have h2 := herr
    simp only [Real.norm_eq_abs] at this h2 ⊢
    linarith
  calc _ ≤ ENNReal.ofReal (|((integralCLM (truncReal ψ T M) (truncReal_contDiff ψ T M).continuous hT).comp
        (fderiv ℝ (remainderPoly hp hb hS s hT j)
          (NlsGge.Pilot.weightedProjection _ (NlsGge.Pilot.symmetricModes N) c)))
        (NlsGge.Pilot.weightedProjection _ (NlsGge.Pilot.symmetricModes N) h)| +
        (T * tl M) * ‖D‖) := ENNReal.ofReal_le_ofReal habs
    _ ≤ _ := by
        refine ENNReal.ofReal_add_le.trans ?_
        gcongr

include hb hT in
/-- **W6c / (G2) on the weighted Hilbert space.** -/
theorem weighted_G2 {φ : ℝ → ℝ} (τ : ℝ) (hψ : ContDiff ℝ ∞ (fun x => φ (x - τ)))
    (hs : tsupport (fun x => φ (x - τ)) ⊆ Set.Icc 0 T)
    (hsum : Summable (fun n : ℤ => ‖latticeCoeff (fun x => φ (x - τ)) T n‖)) (j : ℕ)
    (c h : WeightedCircle (convexSobolevWeight hp hS s) T)
    {Λ : WeightedCircle (convexSobolevWeight hp hS s) T →L[ℝ] ℝ}
    (hΛ : HasFDerivAt (𝕜 := ℝ) (fun v : WeightedCircle (convexSobolevWeight hp hS s) T =>
      weightedRemainder hp hb hS s hT j (fun x => φ (x - τ)) v) Λ c) :
    ENNReal.ofReal |Λ h| ≤ derivBound j T φ τ (fun t => max ‖(c : ℤ → ℂ) t‖ ‖(c : ℤ → ℂ) (-t)‖)
        (fun t => max ‖(h : ℤ → ℂ) t‖ ‖(h : ℤ → ℂ) (-t)‖) := by
  set R := fun v : WeightedCircle (convexSobolevWeight hp hS s) T =>
      weightedRemainder hp hb hS s hT j (fun x => φ (x - τ)) v with hR
  have hC1 : ContDiff ℝ 1 R :=
    weightedRemainder_contDiff hp hb hS s hT _ hψ.continuous j
  have hfd : ∀ x, fderiv ℝ R x =
      (integralCLM (fun x => φ (x - τ)) hψ.continuous hT).comp
        (fderiv ℝ (remainderPoly hp hb hS s hT j) x) := fun x =>
    (deriv_functional hp hb hS s hT _ hψ.continuous j x).fderiv
  have hΛeq : Λ = fderiv ℝ R c := hΛ.fderiv.symm
  have hcont : Continuous (fun q : WeightedCircle (convexSobolevWeight hp hS s) T ×
      WeightedCircle (convexSobolevWeight hp hS s) T => fderiv ℝ R q.1 q.2) :=
    ((hC1.continuous_fderiv one_ne_zero).comp continuous_fst).clm_apply continuous_snd
  have hlim : Filter.Tendsto (fun N : ℕ =>
      (NlsGge.Pilot.weightedProjection _ (NlsGge.Pilot.symmetricModes N) c,
       NlsGge.Pilot.weightedProjection _ (NlsGge.Pilot.symmetricModes N) h)) Filter.atTop
      (nhds (c, h)) :=
    (NlsGge.Pilot.weightedProjection_tendsto _ c).prodMk_nhds
      (NlsGge.Pilot.weightedProjection_tendsto _ h)
  have h1 := ENNReal.tendsto_ofReal ((continuous_abs.tendsto _).comp
    ((hcont.tendsto (c, h)).comp hlim))
  rw [hΛeq]
  refine le_of_tendsto' h1 fun N => ?_
  simp only [Function.comp_apply]
  rw [hfd]
  exact finite_step hp hb hS s hT τ hψ hs hsum j N c h

end

end NlsGge.InfiniteVolume.PositiveEnergy
