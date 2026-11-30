import NlsGge.InfiniteVolume.Hierarchy.LocalizationBounds
import NlsGge.InfiniteVolume.Hierarchy.LocalizationAverage

/-! CP7 HI-14 (static): locality.  `hiGenerator`, its linearization and the averaged linearization at `x` depend only on the
germ of the background at `x`.  Hence for the truncated backgrounds `ϑ(·/L)u`, `ϑ(·/L)v` with `ϑ = 1` on `[−3,3]`,
`A_L = L_{u,v}` at every `x` with `|x| < 3L` (the source: "On `|x| < 3L` this equals `L_{u,v}`"). -/
set_option autoImplicit false
noncomputable section
open MvPolynomial
open scoped ContDiff ComplexConjugate
namespace NlsGge.InfiniteVolume.Hierarchy

theorem truncL_eventuallyEq (ϑ : ℝ → ℝ) (h1 : ∀ x ∈ Set.Icc (-3 : ℝ) 3, ϑ x = 1) {L : ℝ} (hL : 0 < L)
    (g : ℝ → ℂ) {x : ℝ} (hx : |x| < 3 * L) : truncL ϑ L g =ᶠ[nhds x] g := by
  have : {y : ℝ | |y| < 3 * L} ∈ nhds x := (isOpen_lt continuous_abs continuous_const).mem_nhds hx
  filter_upwards [this] with y hy
  have : y / L ∈ Set.Icc (-3 : ℝ) 3 := by
    have : |y / L| ≤ 3 := by
      rw [abs_div, abs_of_pos hL, div_le_iff₀ hL]; linarith
    exact abs_le.mp this
  simp [truncL, h1 _ this]

theorem jets_eq_of_eventuallyEq {q q' : ℝ → ℂ} {x : ℝ} (h : q =ᶠ[nhds x] q') :
    jets q (cf q) x = jets q' (cf q') x := by
  funext v
  rcases v with ⟨k, b⟩
  cases b
  · simpa [jets] using h.iteratedDeriv_eq k
  · have hc : cf q =ᶠ[nhds x] cf q' := h.mono fun y hy => by simp [cf, hy]
    simpa [jets] using hc.iteratedDeriv_eq k

theorem hiGenerator_local {v v' : ℝ → ℂ} (hv : ContDiff ℝ ∞ v) (hv' : ContDiff ℝ ∞ v') {x : ℝ} (h : v =ᶠ[nhds x] v')
    (j : ℕ) : hiGenerator j v x = hiGenerator j v' x := by
  rw [hiGenerator_eq_eval hv, hiGenerator_eq_eval hv', jets_eq_of_eventuallyEq h]

theorem linearizedGenerator_local (j : ℕ) {u u' g : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (hu' : ContDiff ℝ ∞ u')
    (hg : ContDiff ℝ ∞ g) {x : ℝ} (h : u =ᶠ[nhds x] u') :
    linearizedGenerator j u g x = linearizedGenerator j u' g x := by
  unfold linearizedGenerator
  have : (fun ε : ℝ => Complex.I * hiGenerator j (fun y => u y + (ε : ℂ) * g y) x) =
      fun ε : ℝ => Complex.I * hiGenerator j (fun y => u' y + (ε : ℂ) * g y) x := by
    funext ε
    have hev : (fun y => u y + (ε : ℂ) * g y) =ᶠ[nhds x] (fun y => u' y + (ε : ℂ) * g y) :=
      h.mono fun y hy => by simp only [hy]
    rw [hiGenerator_local (hu.add (contDiff_const.mul hg)) (hu'.add (contDiff_const.mul hg)) hev]
  rw [this]

theorem avgLinearization_local (j : ℕ) {q r q' r' h : ℝ → ℂ} (hq : ContDiff ℝ ∞ q) (hr : ContDiff ℝ ∞ r)
    (hq' : ContDiff ℝ ∞ q') (hr' : ContDiff ℝ ∞ r') (hh : ContDiff ℝ ∞ h) {x : ℝ}
    (e1 : q =ᶠ[nhds x] q') (e2 : r =ᶠ[nhds x] r') :
    avgLinearization j q r h x = avgLinearization j q' r' h x := by
  unfold avgLinearization
  refine intervalIntegral.integral_congr fun θ _ => ?_
  refine linearizedGenerator_local j (baseθ_smooth hq hr θ) (baseθ_smooth hq' hr' θ) hh ?_
  filter_upwards [e1, e2] with y h1 h2
  simp [baseθ, h1, h2]

/-- `A_L = L_{u,v}` at `x` for `|x| < 3L` (`ϑ = 1` on `[−3,3]`) -/
theorem avgLinearization_trunc_eq (j : ℕ) (ϑ : ℝ → ℝ) (hϑ : ContDiff ℝ ∞ ϑ) (h1 : ∀ x ∈ Set.Icc (-3 : ℝ) 3, ϑ x = 1)
    {L : ℝ} (hL : 0 < L) {u v h : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (hh : ContDiff ℝ ∞ h)
    {x : ℝ} (hx : |x| < 3 * L) :
    avgLinearization j (truncL ϑ L u) (truncL ϑ L v) h x = avgLinearization j u v h x :=
  avgLinearization_local j (truncL_smooth hϑ L hu) (truncL_smooth hϑ L hv) hu hv hh
    (truncL_eventuallyEq ϑ h1 hL u hx) (truncL_eventuallyEq ϑ h1 hL v hx)

#print axioms avgLinearization_trunc_eq

end NlsGge.InfiniteVolume.Hierarchy
