import NlsGge.InfiniteVolume.Nls.BorelClasses
import NlsGge.InfiniteVolume.Nls.PathSpacesTopology

/-!
# NS-07 helper: the positive densities are jointly continuous in (path, spacetime point)

proof:NS-07, first paragraph: every `ρ_{2j}` is a finite sum of squares of differential polynomials
in the spatial derivatives, hence continuous on path space.  Here: the class `IsJetPoly` of
polynomial expressions in the spatial jets `∂ₓ^k u` and their conjugates; it is closed under the
spatial derivative and every member is jointly continuous.
-/

noncomputable section
open scoped ENNReal ComplexConjugate ContDiff
open NlsGge.Hierarchy.Positive NlsGge.InfiniteVolume

namespace NlsGge.InfiniteVolume.Nls

/-- The spatial slice of a path at time `t`. -/
abbrev slice (u : SmoothNlsPath) (t : ℝ) : ℝ → ℂ := fun x => u.toFun (t, x)

theorem contDiff_slice (u : SmoothNlsPath) (t : ℝ) : ContDiff ℝ ∞ (slice u t) :=
  u.contDiff.comp (contDiff_const.prodMk contDiff_id)

/-- The `k`-th spatial derivative of the path at a spacetime point. -/
def spatialJet (k : ℕ) (u : SmoothNlsPath) (z : ℝ × ℝ) : ℂ :=
  iteratedDeriv k (slice u z.1) z.2

theorem spatialJet_eq_mixedPartial (k : ℕ) (u : SmoothNlsPath) (z : ℝ × ℝ) :
    spatialJet k u z = u.mixedPartial ⟨k, fun _ => 1⟩ z := by
  obtain ⟨t, x⟩ := z
  rw [spatialJet, SmoothNlsPath.iteratedDeriv_spatial_slice]
  simp [SmoothNlsPath.mixedPartial, SmoothNlsPath.coordinateDirection]

theorem continuous_spatialJet (k : ℕ) :
    Continuous (fun p : SmoothNlsPath × (ℝ × ℝ) => spatialJet k p.1 p.2) := by
  simp_rw [spatialJet_eq_mixedPartial]
  exact SmoothNlsPath.continuous_mixedPartial_apply _

/-- Polynomial expressions in spatial jets and their conjugates. -/
inductive IsJetPoly : (SmoothNlsPath → ℝ × ℝ → ℂ) → Prop
  | jet (k : ℕ) : IsJetPoly (spatialJet k)
  | const (c : ℂ) : IsJetPoly (fun _ _ => c)
  | add {f g : SmoothNlsPath → ℝ × ℝ → ℂ} :
      IsJetPoly f → IsJetPoly g → IsJetPoly (fun u z => f u z + g u z)
  | mul {f g : SmoothNlsPath → ℝ × ℝ → ℂ} :
      IsJetPoly f → IsJetPoly g → IsJetPoly (fun u z => f u z * g u z)
  | star {f : SmoothNlsPath → ℝ × ℝ → ℂ} :
      IsJetPoly f → IsJetPoly (fun u z => star (f u z))

theorem IsJetPoly.continuous {Ψ : SmoothNlsPath → ℝ × ℝ → ℂ} (h : IsJetPoly Ψ) :
    Continuous (fun p : SmoothNlsPath × (ℝ × ℝ) => Ψ p.1 p.2) := by
  induction h with
  | jet k => exact continuous_spatialJet k
  | const c => exact continuous_const
  | add _ _ ih1 ih2 => exact ih1.add ih2
  | mul _ _ ih1 ih2 => exact ih1.mul ih2
  | star _ ih => exact ih.star

theorem IsJetPoly.smooth_deriv {Ψ : SmoothNlsPath → ℝ × ℝ → ℂ} (h : IsJetPoly Ψ) :
    (∀ u t, ContDiff ℝ ∞ (fun x => Ψ u (t, x))) ∧
      ∃ Ψ', IsJetPoly Ψ' ∧ ∀ u t x, deriv (fun x => Ψ u (t, x)) x = Ψ' u (t, x) := by
  induction h with
  | jet k =>
    refine ⟨fun u t => ?_, spatialJet (k + 1), IsJetPoly.jet _, fun u t x => ?_⟩
    · have := (contDiff_slice u t).iterate_deriv k
      simpa only [spatialJet, iteratedDeriv_eq_iterate] using this
    · simp only [spatialJet, iteratedDeriv_succ]
  | const c =>
    exact ⟨fun u t => contDiff_const, fun _ _ => 0, IsJetPoly.const 0, fun u t x => by simp⟩
  | @add f g h1 h2 ih1 ih2 =>
    obtain ⟨c1, g1, hg1, d1⟩ := ih1
    obtain ⟨c2, g2, hg2, d2⟩ := ih2
    refine ⟨fun u t => (c1 u t).add (c2 u t), fun u z => g1 u z + g2 u z, hg1.add hg2,
      fun u t x => ?_⟩
    have hd1 := (((c1 u t).differentiable (by simp)).differentiableAt (x := x)).hasDerivAt
    have hd2 := (((c2 u t).differentiable (by simp)).differentiableAt (x := x)).hasDerivAt
    rw [d1 u t x] at hd1
    rw [d2 u t x] at hd2
    exact (hd1.add hd2).deriv
  | @mul f g h1 h2 ih1 ih2 =>
    obtain ⟨c1, g1, hg1, d1⟩ := ih1
    obtain ⟨c2, g2, hg2, d2⟩ := ih2
    refine ⟨fun u t => (c1 u t).mul (c2 u t),
      fun u z => g1 u z * g u z + f u z * g2 u z,
      (hg1.mul h2).add (h1.mul hg2), fun u t x => ?_⟩
    have hd1 := (((c1 u t).differentiable (by simp)).differentiableAt (x := x)).hasDerivAt
    have hd2 := (((c2 u t).differentiable (by simp)).differentiableAt (x := x)).hasDerivAt
    rw [d1 u t x] at hd1
    rw [d2 u t x] at hd2
    exact (hd1.mul hd2).deriv
  | @star f h1 ih =>
    obtain ⟨c1, g1, hg1, d1⟩ := ih
    refine ⟨fun u t => Complex.conjCLE.contDiff.comp (c1 u t), fun u z => Star.star (g1 u z),
      hg1.star, fun u t x => ?_⟩
    have := deriv.star (𝕜 := ℝ) (f := fun x => f u (t, x)) (x := x)
    rw [d1] at this
    exact this

theorem gradedComponent_isJetPoly : ∀ (j m : ℕ), ∃ Ψ : SmoothNlsPath → ℝ × ℝ → ℂ, IsJetPoly Ψ ∧
    ∀ u t x, gradedComponent j m (slice u t) x = Ψ u (t, x) := by
  intro j
  induction j with
  | zero =>
    intro m
    by_cases hm : m = 1
    · subst hm
      refine ⟨fun u z => Star.star (spatialJet 0 u z), (IsJetPoly.jet 0).star, fun u t x => ?_⟩
      simp [gradedComponent_zero_one, spatialJet]
    · exact ⟨fun _ _ => 0, IsJetPoly.const 0, fun u t x => by
        simp [gradedComponent_zero_of_ne _ m hm]⟩
  | succ j ih =>
    intro m
    by_cases hm : m = 0
    · subst hm
      exact ⟨fun _ _ => 0, IsJetPoly.const 0, fun u t x => by simp [gradedComponent_grade_zero]⟩
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
      obtain ⟨Ψ, hΨ, eΨ⟩ := ih m
      obtain ⟨A, hA, eA⟩ := ih (m - 1)
      obtain ⟨B, hB, eB⟩ := ih (m + 1)
      obtain ⟨-, Ψ', hΨ', dΨ⟩ := hΨ.smooth_deriv
      have hu0 : IsJetPoly (spatialJet 0) := IsJetPoly.jet 0
      refine ⟨fun u z => -(Complex.I / (m : ℂ)) * Ψ' u z +
          Complex.I * Star.star (spatialJet 0 u z) * A u z -
          Complex.I * spatialJet 0 u z * B u z, ?_, fun u t x => ?_⟩
      · have := (IsJetPoly.const (-(Complex.I / (m : ℂ)))).mul hΨ'
        have h2 := ((IsJetPoly.const Complex.I).mul hu0.star).mul hA
        have h3 := ((IsJetPoly.const (-Complex.I)).mul hu0).mul hB
        have := (this.add h2).add h3
        convert this using 3 with u z
        ring
      · rw [gradedComponent_succ j m hm1]
        have hfun : (fun y => gradedComponent j m (slice u t) y) = fun y => Ψ u (t, y) :=
          funext fun y => eΨ u t y
        rw [hfun, dΨ u t x, eA u t x, eB u t x]
        simp [spatialJet, slice]

theorem continuous_density (j : ℕ) :
    Continuous (fun p : SmoothNlsPath × (ℝ × ℝ) =>
      density j (slice p.1 p.2.1) p.2.2) := by
  unfold density
  refine continuous_finsetSum _ fun m _ => ?_
  obtain ⟨Ψ, hΨ, e⟩ := gradedComponent_isJetPoly j m
  have : (fun p : SmoothNlsPath × (ℝ × ℝ) => ‖gradedComponent j m (slice p.1 p.2.1) p.2.2‖ ^ 2) =
      fun p => ‖Ψ p.1 p.2‖ ^ 2 := by
    funext p; rw [e p.1 p.2.1 p.2.2]
  rw [this]
  exact hΨ.continuous.norm.pow 2

/-- The reference energy is a jointly Borel function of the path and the spacetime point. -/
theorem measurable_pathDensity_uncurried (p a b : ℝ) :
    Measurable (fun q : SmoothNlsPath × (ℝ × ℝ) =>
      PositiveEnergy.energy p a b (evaluate q.2.1 q.1) q.2.2) := by
  unfold PositiveEnergy.energy
  refine Measurable.tsum fun j => ?_
  refine measurable_const.mul (ENNReal.measurable_ofReal.comp ?_)
  exact (continuous_density j).measurable

end NlsGge.InfiniteVolume.Nls
