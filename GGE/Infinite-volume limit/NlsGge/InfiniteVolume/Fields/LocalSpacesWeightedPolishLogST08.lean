import NlsGge.InfiniteVolume.Fields.LocalSpacesWeightedPolishLog
import NlsGge.Signed.PeriodicGaussian

/-!
# ST-06 (static block): the ST-08 form of the multiplier hypothesis for the logarithmic weight

`LogMultiplierST08` is the ST-08 "bounded Gevrey multiplication" clause (second conjunct), specialised to
`χ = ζ_m`, `L = T_{m+1}`, `T = T_m`, `h = 0`, in the exact shape of `thm:ST-08`:
for every `f : SmoothPeriodic L` and `c` with `c = smoothFourierCoefficients L f`, `(A c)_k` is the cell
Fourier coefficient of `ζ_m · f(· + 0)`.  It implies the generic `CutoffMultiplier`.
-/

set_option autoImplicit false
open scoped ENNReal ContDiff Topology

namespace NlsGge.InfiniteVolume

open NlsGge.Signed NlsGge.Signed.Periodic

/-- ST-08 multiplier clause, in the source form with `SmoothPeriodic` and `smoothFourierCoefficients`. -/
def LogMultiplierST08 {σ : ℝ} (sys : GevreyCutoffSystem σ) {p : ℝ} (hp : 0 < p) {b : ℝ}
    {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc) (q : ℝ)
    (A : ∀ m : ℕ, LogWeightedCircle (evenSeries sc) (IsConvexReference.evenSeries_pos hp hsc) q
        (sys.T (m + 1)) →L[ℂ]
      LogWeightedCircle (evenSeries sc) (IsConvexReference.evenSeries_pos hp hsc) q (sys.T m)) :
    Prop :=
  ∀ (m : ℕ) (f : SmoothPeriodic (sys.T (m + 1)))
    (c : LogWeightedCircle (evenSeries sc) (IsConvexReference.evenSeries_pos hp hsc) q
      (sys.T (m + 1))),
    (c : ℤ → ℂ) = smoothFourierCoefficients (sys.T (m + 1)) f →
    ∀ k : ℤ, ((A m c : LogWeightedCircle (evenSeries sc)
        (IsConvexReference.evenSeries_pos hp hsc) q (sys.T m)) : ℤ → ℂ) k =
      cellFourierCoeff (sys.T m)
        (fun x => (sys.ζ m x : ℂ) * f.val.toFun (x + 0)) k

theorem LogMultiplierST08.cutoffMultiplier {σ : ℝ} {sys : GevreyCutoffSystem σ} {p : ℝ}
    {hp : 0 < p} {b : ℝ} {sc : ℕ → ℝ} {hsc : IsConvexReference p b sc} {q : ℝ}
    {A : ∀ m : ℕ, LogWeightedCircle (evenSeries sc) (IsConvexReference.evenSeries_pos hp hsc) q
        (sys.T (m + 1)) →L[ℂ]
      LogWeightedCircle (evenSeries sc) (IsConvexReference.evenSeries_pos hp hsc) q (sys.T m)}
    (h : LogMultiplierST08 sys hp hsc q A) :
    CutoffMultiplier sys (logSobolevWeight (evenSeries sc)
      (IsConvexReference.evenSeries_pos hp hsc) q) A := by
  intro m f hf hper c hc k
  let f' : SmoothPeriodic (sys.T (m + 1)) :=
    ⟨⟨f, hf.contDiffOn, fun x hx => absurd (by simp) hx⟩, hper⟩
  have hcf : (c : ℤ → ℂ) = smoothFourierCoefficients (sys.T (m + 1)) f' := by
    funext n
    rw [hc n]
    unfold periodicFourierCoeff smoothFourierCoefficients physicalFrequency freq
    congr 3
    funext x
    show f x * Complex.exp _ = f x * Complex.exp _
    congr 2
    push_cast
    ring
  have := h m f' c hcf k
  simp only [add_zero] at this
  exact this

/-- Logarithmic case with the ST-08 form of the multiplier hypothesis. -/
theorem localLogWeighted_polishSpace_ST08 {σ : ℝ} (sys : GevreyCutoffSystem σ) {p b : ℝ}
    (hp : 0 < p) (hb : 0 < b) {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc) (q : ℝ)
    (A : ∀ m : ℕ, LogWeightedCircle (evenSeries sc) (IsConvexReference.evenSeries_pos hp hsc) q
        (sys.T (m + 1)) →L[ℂ]
      LogWeightedCircle (evenSeries sc) (IsConvexReference.evenSeries_pos hp hsc) q (sys.T m))
    (hA : LogMultiplierST08 sys hp hsc q A) :
    PolishSpace (LocalLogWeighted (evenSeries sc) (IsConvexReference.evenSeries_pos hp hsc) q sys) :=
  localLogWeighted_polishSpace sys hp hb hsc q A hA.cutoffMultiplier

end NlsGge.InfiniteVolume
