import NlsGge.Signed.PeriodicGaussian
import NlsGge.Signed.ScalarRemainderTailsSummed

/-!
# The physical weighted scalar domain for FP-09

The three literal definitions are from the independently approved FP-09
packet. Actual checked scalar and derivative tail lemmas supply summability
and continuity at every positive physical period; no FP-10 conclusion is
assumed. This proves only the weighted-domain part of FP-09.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Hierarchy.Positive NlsGge.Signed

namespace NlsGge.Signed.Periodic.CP7FP09Probe

/-- The finite differential-polynomial remainder, not the spectral gap remainder. -/
def scalarRemainder (j : ℕ) (L : ℝ) (u : ℝ → ℂ) : ℝ :=
  periodCharge j L u - ∫ x in (0 : ℝ)..L, ‖iteratedDeriv j u x‖ ^ 2

/-- The same literal remainder on the genuine physical weighted carrier. -/
def remainderOn (w : PositiveWeight) (L : ℝ) (j : ℕ) (c : WeightedCircle w L) : ℝ :=
  scalarRemainder j L (fourierSeriesTsum L (c : ℤ → ℂ))

/-- The scalar sum is used only after absolute convergence has been established on this carrier. -/
def scalarOnDomain (w : PositiveWeight) (L : ℝ) (σ : ℕ → ℝ)
    (_hV : ∀ c : WeightedCircle w L, Summable (fun j : ℕ => |σ j * remainderOn w L j c|))
    (c : WeightedCircle w L) : ℝ :=
  ∑' j : ℕ, σ j * remainderOn w L j c

end NlsGge.Signed.Periodic.CP7FP09Probe

namespace NlsGge.Signed.Periodic.ScalarLikelihood
open CP7FP09Probe

/-- The proved fixed-period derivative tails give differentiability of the
scalar sum at every positive period, on one explicit weighted carrier. -/
theorem differentiable_remXS_series {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    {S : ℝ → ℝ} {cS : ℝ} (hcS : 0 < cS)
    (hlow : ∀ r, cS * factorialSymbol p b r ≤ S r) (hSpos : ∀ r, 0 < S r)
    {B : ℝ} {a : ℕ → ℝ} (ha₀ : ∀ j, 0 ≤ a j) (haB : ∀ j, a j ≤ B * factorialWeight p b j)
    {s : ℝ} (hs₁ : 1 / 2 < s) (hs₂ : s < 1 - 1 / p)
    (κ : ℕ → ℝ) (hκ : ∀ j, |κ j| ≤ a j) {L : ℝ} (hL : 0 < L) :
    Differentiable ℝ (fun c : WeightedCircle (sobolevWeight S hSpos s) L =>
      ∑' j : ℕ, κ j * ScalarTails.remXS S hSpos s L j c) := by
  intro c
  let U : Set (WeightedCircle (sobolevWeight S hSpos s) L) := Metric.ball 0 (‖c‖ + 1)
  have hc : c ∈ U := by
    change dist c 0 < ‖c‖ + 1
    rw [dist_zero_right]
    exact lt_add_one _
  have hd (j : ℕ) : Differentiable ℝ (ScalarTails.remXS S hSpos s L j) :=
    (ScalarTails.remainderXS_contDiff (lt_trans two_pos hp) hb hcS hlow hSpos s hL j).differentiable one_ne_zero
  obtain ⟨G, hG, _⟩ := ScalarTails.hasFDerivAt_series
    (ScalarTails.remXS S hSpos s L)
    (fun j y => fderiv ℝ (ScalarTails.remXS S hSpos s L j) y)
    κ a hκ U Metric.isOpen_ball
    (fun j y _ => (hd j y).hasFDerivAt)
    (fun y _ => ScalarTails.summedSummable_XS hp hb hcS hlow hSpos ha₀ haB hs₁ hs₂ κ hκ hL y)
    (fun ε hε => by
      obtain ⟨J₀, hJ₀⟩ := ScalarTails.fixedPeriodTails_XS hp hb hcS hlow hSpos
        ha₀ haB hs₁ hs₂ hL (‖c‖ + 1) ε hε
      refine ⟨J₀, fun J hJ y hy h hh => ?_⟩
      exact (hJ₀ J hJ y h (by
        have hy' : dist y 0 < ‖c‖ + 1 := hy
        simpa only [dist_zero_right] using hy'.le) hh).2)
  exact (hG c hc).differentiableAt

/-- The scalar series is absolutely convergent and continuous on its genuine
physical weighted carrier, and all derivative integrals exist there. -/
theorem weighted_scalar_domain {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    (σ : ℕ → ℝ) (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L)
    (s : ℝ) (hs₁ : 1 / 2 < s) (hs₂ : s < 1 - 1 / p) :
    let w := convexSobolevWeight (lt_trans two_pos hp) hσ s
    ∃ hV : ∀ c : WeightedCircle w L,
        Summable (fun j : ℕ => |σ j * remainderOn w L j c|),
      (∀ (c : WeightedCircle w L) (j : ℕ),
        IntervalIntegrable (fun x => ‖iteratedDeriv j (fourierSeriesTsum L (c : ℤ → ℂ)) x‖ ^ 2)
          volume 0 L) ∧
      Continuous (scalarOnDomain w L σ hV) := by
  dsimp only
  let hp₀ : 0 < p := lt_trans two_pos hp
  have hσcopy := hσ
  obtain ⟨B, η, hW⟩ := hσcopy
  have hlow : ∀ r, η * factorialSymbol p b r ≤ evenSeries σ r := hW.le_evenSeries hp₀
  let hpos : ∀ r, 0 < evenSeries σ r := IsConvexReference.evenSeries_pos hp₀ hσ
  have hsum (c : WeightedCircle (convexSobolevWeight hp₀ hσ s) L) :
      Summable (fun j => σ j * remainderOn (convexSobolevWeight hp₀ hσ s) L j c) :=
    ScalarTails.summedSummable_XS hp hb hW.2.1 hlow hpos (fun j => abs_nonneg (σ j))
      hW.2.2.1 hs₁ hs₂ σ (fun _ => le_rfl) hL c
  have habs (c : WeightedCircle (convexSobolevWeight hp₀ hσ s) L) := (hsum c).abs
  refine ⟨habs, ?_, ?_⟩
  · intro c j
    exact smoothPeriodic_derivative_integrable L (smoothFromCoefficients hp₀ hb hσ s hL c) j
  · exact (differentiable_remXS_series hp hb hW.2.1 hlow hpos
      (fun j => abs_nonneg (σ j)) hW.2.2.1 hs₁ hs₂ σ (fun _ => le_rfl) hL).continuous

/-- Actual Fourier projections converge to the scalar value on every point
of its weighted domain. The convergence witness is produced here. -/
theorem weighted_scalar_projection_limit {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    (σ : ℕ → ℝ) (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L)
    (s : ℝ) (hs₁ : 1 / 2 < s) (hs₂ : s < 1 - 1 / p) :
    let w := convexSobolevWeight (lt_trans two_pos hp) hσ s
    ∃ hV : ∀ c : WeightedCircle w L,
        Summable (fun j : ℕ => |σ j * remainderOn w L j c|),
      Continuous (scalarOnDomain w L σ hV) ∧
      ∀ c : WeightedCircle w L,
        Tendsto (fun N : ℕ => scalarOnDomain w L σ hV
          (NlsGge.Pilot.weightedProjection _ (NlsGge.Pilot.symmetricModes N) c))
          atTop (𝓝 (scalarOnDomain w L σ hV c)) := by
  dsimp only
  obtain ⟨hV, _, hcont⟩ := weighted_scalar_domain hp hb σ hσ L hL s hs₁ hs₂
  exact ⟨hV, hcont, fun c => hcont.continuousAt.tendsto.comp
    (NlsGge.Pilot.weightedProjection_tendsto _ c)⟩

end NlsGge.Signed.Periodic.ScalarLikelihood
