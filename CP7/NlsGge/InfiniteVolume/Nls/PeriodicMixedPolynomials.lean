import NlsGge.InfiniteVolume.Nls.MixedDerivativeRectangles
import NlsGge.InfiniteVolume.Nls.BorelClassJets
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Finite differential polynomials for the actual normalized cubic equation.
These are derived identities on genuine smooth solutions, with no moment or
higher time-derivative identity assumed. -/
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open MeasureTheory NlsGge.InfiniteVolume
namespace NlsGge.InfiniteVolume.Nls

/-- Every spatial polynomial is jointly smooth on every smooth path. -/
theorem IsJetPoly.contDiff {Ψ : SmoothNlsPath → ℝ × ℝ → ℂ} (hΨ : IsJetPoly Ψ)
    (u : SmoothNlsPath) : ContDiff ℝ ∞ (Ψ u) := by
  induction hΨ with
  | jet k =>
    have he : spatialJet k u = u.mixedPartial ⟨k, fun _ => 1⟩ :=
      funext (spatialJet_eq_mixedPartial k u)
    rw [he]
    exact contDiff_mixedPartial u _
  | const c => exact contDiff_const
  | add _ _ hf hg => exact hf.add hg
  | mul _ _ hf hg => exact hf.mul hg
  | star _ hf => exact Complex.conjCLE.contDiff.comp hf

/-- Derivatives along the two coordinate lines are the actual directional
Frechet derivatives. -/
theorem deriv_coordinate_line (f : ℝ × ℝ → ℂ) (hf : ContDiff ℝ ∞ f) (t x : ℝ) :
    deriv (fun s => f (s, x)) t = fderiv ℝ f (t, x) (1, 0) ∧
    deriv (fun y => f (t, y)) x = fderiv ℝ f (t, x) (0, 1) := by
  exact ⟨((hf.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))).deriv,
    ((hf.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))).deriv⟩

/-- Schwarz's identity on a smooth spacetime function, in literal slice form. -/
theorem deriv_time_space_commute (f : ℝ × ℝ → ℂ) (hf : ContDiff ℝ ∞ f) (t x : ℝ) :
    deriv (fun s => deriv (fun y => f (s, y)) x) t =
      deriv (fun y => deriv (fun s => f (s, y)) t) x := by
  have hD := (hf.fderiv_right (by simp) : ContDiff ℝ ∞ (fderiv ℝ f)).differentiable (by simp)
  have hd (z v : ℝ × ℝ) :
      HasFDerivAt (fun q => fderiv ℝ f q v) ((fderiv ℝ (fderiv ℝ f) z).flip v) z := by
    simpa only [ContinuousLinearMap.comp_zero, zero_add] using
      ((hD z).hasFDerivAt.clm_apply (hasFDerivAt_const v z))
  simp_rw [(deriv_coordinate_line f hf _ _).1, (deriv_coordinate_line f hf _ _).2]
  have htx := ((hd (t, x) (0, 1)).comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))).deriv
  have hxt := ((hd (t, x) (1, 0)).comp_hasDerivAt x
    ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))).deriv
  change deriv (fun s => fderiv ℝ f (s, x) (0, 1)) t =
    fderiv ℝ (fderiv ℝ f) (t, x) (1, 0) (0, 1) at htx
  change deriv (fun y => fderiv ℝ f (t, y) (1, 0)) x =
    fderiv ℝ (fderiv ℝ f) (t, x) (0, 1) (1, 0) at hxt
  rw [htx, hxt]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)

/-- The equation solves for its first time derivative with coefficient 2. -/
theorem solution_time_derivative_poly (u : SmoothNlsPath) (hu : IsSolution u) (t x : ℝ) :
    deriv (fun s => u.toFun (s, x)) t =
      Complex.I * spatialJet 2 u (t, x) +
        (-2 * Complex.I) * spatialJet 0 u (t, x) * spatialJet 0 u (t, x) *
          star (spatialJet 0 u (t, x)) := by
  have he := hu t x
  change Complex.I * deriv (fun s => u.toFun (s, x)) t + spatialJet 2 u (t, x) -
    2 * spatialJet 0 u (t, x) ^ 2 * star (spatialJet 0 u (t, x)) = 0 at he
  linear_combination -Complex.I * he +
    deriv (fun s => u.toFun (s, x)) t * Complex.I_sq

/-- The time derivative of every spatial jet is a finite spatial polynomial.
Induction differentiates the cubic equation spatially, using Schwarz. -/
theorem spatialJet_time_derivative_poly (k : ℕ) :
    ∃ Ψ : SmoothNlsPath → ℝ × ℝ → ℂ, IsJetPoly Ψ ∧
      ∀ u : SmoothNlsPath, IsSolution u → ∀ t x : ℝ,
        deriv (fun s => spatialJet k u (s, x)) t = Ψ u (t, x) := by
  induction k with
  | zero =>
    refine ⟨fun u z => Complex.I * spatialJet 2 u z +
      (-2 * Complex.I) * spatialJet 0 u z * spatialJet 0 u z * star (spatialJet 0 u z),
      ((IsJetPoly.const Complex.I).mul (.jet 2)).add
        ((((IsJetPoly.const (-2 * Complex.I)).mul (.jet 0)).mul (.jet 0)).mul (.star (.jet 0))),
      fun u hu t x => ?_⟩
    exact solution_time_derivative_poly u hu t x
  | succ k ih =>
    obtain ⟨Ψ, hΨ, he⟩ := ih
    obtain ⟨-, Ψ', hΨ', hdΨ⟩ := hΨ.smooth_deriv
    refine ⟨Ψ', hΨ', fun u hu t x => ?_⟩
    have hfun : (fun s => spatialJet (k + 1) u (s, x)) =
        fun s => deriv (fun y => spatialJet k u (s, y)) x := by
      funext s
      simp only [spatialJet, iteratedDeriv_succ]
    rw [hfun, deriv_time_space_commute _ ((IsJetPoly.jet k).contDiff u)]
    have heq : (fun y => deriv (fun s => spatialJet k u (s, y)) t) =
        fun y => Ψ u (t, y) := funext (he u hu t)
    rw [heq, hdΨ]

/-- Time differentiation preserves finite spatial polynomials on solutions.
The finite product rule and conjugate equation are both explicit cases. -/
theorem IsJetPoly.time_derivative_poly
    {Ψ : SmoothNlsPath → ℝ × ℝ → ℂ} (hΨ : IsJetPoly Ψ) :
    ∃ Ψ' : SmoothNlsPath → ℝ × ℝ → ℂ, IsJetPoly Ψ' ∧
      ∀ u : SmoothNlsPath, IsSolution u → ∀ t x : ℝ,
        deriv (fun s => Ψ u (s, x)) t = Ψ' u (t, x) := by
  induction hΨ with
  | jet k => exact spatialJet_time_derivative_poly k
  | const c => exact ⟨fun _ _ => 0, .const 0, fun _ _ _ _ => deriv_const _ _⟩
  | @add f g hf hg ihf ihg =>
    obtain ⟨f', hf', hef⟩ := ihf
    obtain ⟨g', hg', heg⟩ := ihg
    refine ⟨fun u z => f' u z + g' u z, hf'.add hg', fun u hu t x => ?_⟩
    have hfd := (((hf.contDiff u).comp (contDiff_id.prodMk (contDiff_const (c := x)))).differentiable (by simp) t).hasDerivAt
    have hgd := (((hg.contDiff u).comp (contDiff_id.prodMk (contDiff_const (c := x)))).differentiable (by simp) t).hasDerivAt
    change HasDerivAt (fun s => f u (s, x)) (deriv (fun s => f u (s, x)) t) t at hfd
    change HasDerivAt (fun s => g u (s, x)) (deriv (fun s => g u (s, x)) t) t at hgd
    rw [hef u hu t x] at hfd
    rw [heg u hu t x] at hgd
    exact (hfd.add hgd).deriv
  | @mul f g hf hg ihf ihg =>
    obtain ⟨f', hf', hef⟩ := ihf
    obtain ⟨g', hg', heg⟩ := ihg
    refine ⟨fun u z => f' u z * g u z + f u z * g' u z,
      (hf'.mul hg).add (hf.mul hg'), fun u hu t x => ?_⟩
    have hfd := (((hf.contDiff u).comp (contDiff_id.prodMk (contDiff_const (c := x)))).differentiable (by simp) t).hasDerivAt
    have hgd := (((hg.contDiff u).comp (contDiff_id.prodMk (contDiff_const (c := x)))).differentiable (by simp) t).hasDerivAt
    change HasDerivAt (fun s => f u (s, x)) (deriv (fun s => f u (s, x)) t) t at hfd
    change HasDerivAt (fun s => g u (s, x)) (deriv (fun s => g u (s, x)) t) t at hgd
    rw [hef u hu t x] at hfd
    rw [heg u hu t x] at hgd
    exact (hfd.mul hgd).deriv
  | @star f hf ih =>
    obtain ⟨f', hf', hef⟩ := ih
    refine ⟨fun u z => Star.star (f' u z), hf'.star, fun u hu t x => ?_⟩
    rw [deriv.star, hef u hu t x]

/-- The literal iterated time derivative of every spatial derivative is a
finite spatial polynomial on the genuine solution locus. -/
theorem mixed_derivative_eq_spatial_poly (r m : ℕ) :
    ∃ Ψ : SmoothNlsPath → ℝ × ℝ → ℂ, IsJetPoly Ψ ∧
      ∀ u : SmoothNlsPath, IsSolution u → ∀ t x : ℝ,
        iteratedDeriv r (fun s => iteratedDeriv m (fun y => u.toFun (s, y)) x) t =
          Ψ u (t, x) := by
  induction r with
  | zero => exact ⟨spatialJet m, .jet m, fun _ _ _ _ => rfl⟩
  | succ r ih =>
    obtain ⟨Ψ, hΨ, he⟩ := ih
    obtain ⟨Ψ', hΨ', hder⟩ := hΨ.time_derivative_poly
    refine ⟨Ψ', hΨ', fun u hu t x => ?_⟩
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv r (fun s => iteratedDeriv m (fun y => u.toFun (s, y)) x) =
      fun s => Ψ u (s, x) := funext (fun s => he u hu s x)
    rw [heq, hder u hu t x]

/-- Coordinate differentiation preserves a finite spatial polynomial on the
solution locus. The two coordinates use the actual time and spatial derivatives. -/
theorem IsJetPoly.coordinate_derivative_poly
    {Ψ : SmoothNlsPath → ℝ × ℝ → ℂ} (hΨ : IsJetPoly Ψ) (i : Fin 2) :
    ∃ Ψ' : SmoothNlsPath → ℝ × ℝ → ℂ, IsJetPoly Ψ' ∧
      ∀ u : SmoothNlsPath, IsSolution u → ∀ z : ℝ × ℝ,
        fderiv ℝ (Ψ u) z (SmoothNlsPath.coordinateDirection i) = Ψ' u z := by
  fin_cases i
  · obtain ⟨Ψ', hΨ', he⟩ := hΨ.time_derivative_poly
    refine ⟨Ψ', hΨ', fun u hu z => ?_⟩
    change fderiv ℝ (Ψ u) z (1, 0) = _
    rw [← (deriv_coordinate_line _ (hΨ.contDiff u) z.1 z.2).1]
    exact he u hu z.1 z.2
  · obtain ⟨-, Ψ', hΨ', he⟩ := hΨ.smooth_deriv
    refine ⟨Ψ', hΨ', fun u _ z => ?_⟩
    change fderiv ℝ (Ψ u) z (0, 1) = _
    rw [← (deriv_coordinate_line _ (hΨ.contDiff u) z.1 z.2).2]
    exact he u z.1 z.2

/-- The coordinate-word convention of the admitted topology agrees with
successive coordinate Frechet differentiation. -/
theorem mixedPartial_cons (u : SmoothNlsPath) (k : ℕ) (i : Fin 2)
    (w : Fin k → Fin 2) (z : ℝ × ℝ) :
    u.mixedPartial ⟨k + 1, Fin.cons i w⟩ z =
      fderiv ℝ (u.mixedPartial ⟨k, w⟩) z (SmoothNlsPath.coordinateDirection i) := by
  have hd := ((u.contDiff.iteratedFDeriv_right (by simp) :
    ContDiff ℝ ∞ (iteratedFDeriv ℝ k u.toFun)).differentiable (by simp)).differentiableAt (x := z)
  exact hd.iteratedFDeriv_succ_apply_left'
    (m := fun j : Fin (k + 1) => SmoothNlsPath.coordinateDirection ((Fin.cons i w : Fin (k + 1) → Fin 2) j))


/-- Every coordinate word, including order zero and all permutations, is a
finite spatial polynomial on genuine smooth solutions. -/
theorem mixedPartial_eq_spatial_poly (α : SmoothNlsPath.JetIndex) :
    ∃ Ψ : SmoothNlsPath → ℝ × ℝ → ℂ, IsJetPoly Ψ ∧
      ∀ u : SmoothNlsPath, IsSolution u → ∀ z : ℝ × ℝ,
        u.mixedPartial α z = Ψ u z := by
  obtain ⟨k, w⟩ := α
  induction k with
  | zero => exact ⟨spatialJet 0, .jet 0, fun u _ z => by
      simp only [SmoothNlsPath.mixedPartial, iteratedFDeriv_zero_apply, spatialJet,
        iteratedDeriv_zero, slice]⟩
  | succ k ih =>
    obtain ⟨Ψ, hΨ, he⟩ := ih (Fin.tail w)
    obtain ⟨Ψ', hΨ', hder⟩ := hΨ.coordinate_derivative_poly (w 0)
    refine ⟨Ψ', hΨ', fun u hu z => ?_⟩
    have hw : w = Fin.cons (w 0) (Fin.tail w) := (Fin.cons_self_tail w).symm
    rw [hw, mixedPartial_cons]
    have heq : u.mixedPartial ⟨k, Fin.tail w⟩ = Ψ u := funext (he u hu)
    rw [heq]
    exact hder u hu z

end NlsGge.InfiniteVolume.Nls
