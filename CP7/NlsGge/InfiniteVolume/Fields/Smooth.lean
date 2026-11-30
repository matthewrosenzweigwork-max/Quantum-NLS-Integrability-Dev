import Mathlib

/-!
# DEF-SMOOTH: smooth local complex fields (CP7, spec `sections/03_local_spaces.tex`, def:DEF-SMOOTH)

For an open set `U ⊆ ℝ`, `SmoothField U` is `C^∞(U; ℂ)`, topologised by uniform convergence of every
derivative on every compact subset of `U`; the measurable structure is the Borel structure of that
topology.  The whole-line space `Ω = SmoothLocal = SmoothField ⊤` additionally carries the explicit
metric `smoothMetric` of the specification (the identification of its topology with the metric
topology is a separate theorem, not part of this definition file).

Representation convention: an element of `SmoothField U` is a function `ℝ → ℂ`, smooth on the open
set `U` and extended by `0` outside `U`.  This is a bijective encoding of `C^∞(U; ℂ)` (the
values outside `U` carry no information), chosen so that `iteratedDeriv` of a total function can be
used.  Equality of two fields is equality of their restrictions to `U` (`SmoothField.ext` is
equality of the zero extensions, equivalent by `zero_off`).

Complex values are kept as complex numbers (two real components, no reality constraint).
No completion is built in.
-/

open scoped ContDiff Topology

namespace NlsGge.InfiniteVolume

/-- `C^∞(U; ℂ)` for an open set `U ⊆ ℝ`, encoded as functions `ℝ → ℂ` smooth on `U` and
zero off `U`. -/
@[ext]
structure SmoothField (U : TopologicalSpace.Opens ℝ) where
  /-- the (zero-extended) function -/
  toFun : ℝ → ℂ
  /-- smoothness (`C^∞`) on the open set `U` -/
  contDiffOn : ContDiffOn ℝ ∞ toFun (U : Set ℝ)
  /-- normalisation of the encoding: zero outside `U` -/
  zero_off : ∀ x, x ∉ (U : Set ℝ) → toFun x = 0

/-- The whole-line space `Ω = C^∞(ℝ; ℂ)` (common specialisation used by every family). -/
abbrev SmoothLocal : Type := SmoothField ⊤

namespace SmoothField

variable {U : TopologicalSpace.Opens ℝ}

/-- Every derivative of a smooth field is continuous on `U`. -/
theorem continuousOn_iteratedDeriv (u : SmoothField U) (k : ℕ) :
    ContinuousOn (iteratedDeriv k u.toFun) (U : Set ℝ) := by
  have h := u.contDiffOn.continuousOn_iteratedDerivWithin (m := k)
    (by exact_mod_cast le_top) U.isOpen.uniqueDiffOn
  exact h.congr (fun x hx => (iteratedDerivWithin_of_isOpen U.isOpen hx).symm)

/-- The `k`-th derivative of `u`, as a continuous function on the subspace `U`. -/
noncomputable def jet (k : ℕ) (u : SmoothField U) : C((U : Set ℝ), ℂ) :=
  ⟨fun x => iteratedDeriv k u.toFun x,
    continuousOn_iff_continuous_domRestrict.mp (u.continuousOn_iteratedDeriv k)⟩

/-- Topology of uniform convergence of every derivative on every compact subset of `U`:
induced from the product over `k : ℕ` of the compact-open topologies on `C(U, ℂ)` via the
derivative maps `jet k`. -/
noncomputable instance instTopologicalSpace : TopologicalSpace (SmoothField U) :=
  TopologicalSpace.induced (fun u (k : ℕ) => u.jet k) inferInstance

/-- Borel sigma-field of the derivative-uniform-on-compacts topology (no completion). -/
noncomputable instance instMeasurableSpace : MeasurableSpace (SmoothField U) := borel _

instance instBorelSpace : BorelSpace (SmoothField U) := ⟨rfl⟩

/-- Restriction `r_V u = u|_V` from `C^∞(U)` to `C^∞(V)` for open `V ⊆ U`. -/
noncomputable def restrict {V : TopologicalSpace.Opens ℝ} (hVU : V ≤ U) (u : SmoothField U) :
    SmoothField V where
  toFun := (V : Set ℝ).indicator u.toFun
  contDiffOn := (u.contDiffOn.mono hVU).congr (fun _ hx => Set.indicator_of_mem hx _)
  zero_off _ hx := Set.indicator_of_notMem hx _

/-- Phase rotation `(R_θ u)(x) = e^{iθ} u(x)`. -/
noncomputable def phaseRotate (θ : ℝ) (u : SmoothField U) : SmoothField U where
  toFun x := Complex.exp (θ * Complex.I) * u.toFun x
  contDiffOn := contDiffOn_const.mul u.contDiffOn
  zero_off x hx := by simp [u.zero_off x hx]

/-- Translation `(τ_h u)(x) = u(x + h)` on the whole line. -/
noncomputable def translate (h : ℝ) (u : SmoothLocal) : SmoothLocal where
  toFun x := u.toFun (x + h)
  contDiffOn := by
    have hu : ContDiff ℝ ∞ u.toFun := contDiffOn_univ.mp (by simpa using u.contDiffOn)
    exact (hu.comp (contDiff_id.add contDiff_const)).contDiffOn
  zero_off _ hx := (hx (by simp)).elim

/-- A smooth function `ℝ → ℂ` is an element of `Ω`. -/
def ofContDiff (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) : SmoothLocal :=
  ⟨f, hf.contDiffOn, fun _ hx => (hx (by simp)).elim⟩

/-- The `n`-th local derivative-sup distance
`max_{0 ≤ k ≤ n} sup_{|x| ≤ n} |u^{(k)}(x) - v^{(k)}(x)|` of the specification. (The supremum is over
a nonempty bounded set for smooth `u, v`, so this `sSup` is the true maximum.) -/
noncomputable def derivSupDist (n : ℕ) (u v : SmoothLocal) : ℝ :=
  sSup ((fun p : ℕ × ℝ => ‖iteratedDeriv p.1 u.toFun p.2 - iteratedDeriv p.1 v.toFun p.2‖) ''
    {p : ℕ × ℝ | p.1 ≤ n ∧ |p.2| ≤ n})

/-- The explicit whole-line metric of def:DEF-SMOOTH:
`d(u,v) = ∑_{n ≥ 1} 2^{-n} min{1, max_{k ≤ n} sup_{|x| ≤ n} |u^{(k)} - v^{(k)}|}`
(the index `n+1` below runs over `n ≥ 1`; the series is bounded by a geometric series so the
`tsum` is the genuine sum). -/
noncomputable def smoothMetric (u v : SmoothLocal) : ℝ :=
  ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * min 1 (derivSupDist (n + 1) u v)

end SmoothField

end NlsGge.InfiniteVolume
