import NlsGge.InfiniteVolume.Fields.Smooth

/-!
# Smooth cubic NLS paths, evaluation and spacetime shifts

CP7 `sections/07_nls_dynamics.tex`, DEF-NS-SPACES / EVALUATION / SHIFTS.
Fields are the admitted `SmoothLocal`, without a new representation or topology.
Paths are raw pointwise complex functions of `(time, space)`, smooth over the reals.
The topology uses every coordinate of every derivative, including order zero.
The metric formula is recorded separately; its metric laws and agreement with the
jet topology are proof obligations, not instances supplied by this file.
-/

open scoped ContDiff Topology

namespace NlsGge.InfiniteVolume

/-- The source space `C^∞_loc(ℝ²; ℂ)`; first coordinate time, second space. -/
@[ext]
structure SmoothNlsPath where
  toFun : ℝ × ℝ → ℂ
  contDiff : ContDiff ℝ ∞ toFun

namespace SmoothNlsPath

/-- A coordinate word for an iterated derivative. Repeated permutations give the
same partial derivative on smooth functions. Order zero is included. -/
abbrev JetIndex := Σ k : ℕ, Fin k → Fin 2

/-- Coordinate directions in the time-space plane. -/
def coordinateDirection (i : Fin 2) : ℝ × ℝ :=
  if i = 0 then (1, 0) else (0, 1)

/-- The coordinate partial derivative indexed by the word `α`. -/
noncomputable def mixedPartial (α : JetIndex) (u : SmoothNlsPath) (z : ℝ × ℝ) : ℂ :=
  iteratedFDeriv ℝ α.1 u.toFun z (fun i => coordinateDirection (α.2 i))

/-- Each mixed derivative, as a continuous complex-valued function. -/
noncomputable def jet (α : JetIndex) (u : SmoothNlsPath) : C(ℝ × ℝ, ℂ) :=
  ⟨u.mixedPartial α, (continuous_eval_const _).comp
    (u.contDiff.continuous_iteratedFDeriv (by exact_mod_cast le_top))⟩

/-- Uniform convergence of all mixed derivatives on compact sets, via the
compact-open topology on each coordinate of the countable jet map. -/
noncomputable instance instTopologicalSpace : TopologicalSpace SmoothNlsPath :=
  TopologicalSpace.induced (fun u α => u.jet α) inferInstance

/-- The Borel sigma-algebra of the smooth local topology, without completion. -/
noncomputable instance instMeasurableSpace : MeasurableSpace SmoothNlsPath := borel _

instance instBorelSpace : BorelSpace SmoothNlsPath := ⟨rfl⟩

/-- The source seminorm distance: maximum of coordinate derivatives of order at
most `m` on the cube `[-m,m]²`. This is a real supremum over a nonempty bounded
set for smooth paths; its boundedness is a separate elementary obligation. -/
noncomputable def derivSupDist (m : ℕ) (u v : SmoothNlsPath) : ℝ :=
  sSup ((fun p : JetIndex × (ℝ × ℝ) => ‖u.mixedPartial p.1 p.2 - v.mixedPartial p.1 p.2‖) ''
    {p | p.1.1 ≤ m ∧ |p.2.1| ≤ m ∧ |p.2.2| ≤ m})

/-- The prescribed bounded-sum metric formula, indexed by `m = n+1 ≥ 1`. -/
noncomputable def smoothMetric (u v : SmoothNlsPath) : ℝ :=
  ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * min 1 (derivSupDist (n + 1) u v)

end SmoothNlsPath

namespace Nls

/-- Time evaluation `e_t(u) = u(t,·)` in the SAME admitted smooth field space. -/
def evaluate (t : ℝ) (u : SmoothNlsPath) : SmoothLocal :=
  SmoothField.ofContDiff (fun x => u.toFun (t, x))
    (u.contDiff.comp (contDiff_const.prodMk contDiff_id))

/-- `Θ_{s,y,θ} u(t,x) = exp(iθ) u(t+s,x+y)`. -/
noncomputable def pathShift (s y θ : ℝ) (u : SmoothNlsPath) : SmoothNlsPath where
  toFun z := Complex.exp (θ * Complex.I) * u.toFun (z.1 + s, z.2 + y)
  contDiff := contDiff_const.mul (u.contDiff.comp
    ((contDiff_fst.add contDiff_const).prodMk (contDiff_snd.add contDiff_const)))

/-- The pointwise cubic NLS locus: `i u_t + u_xx - 2 u² conjugate(u) = 0`.
Smoothness is carried by the path; no solution or energy assumption is built in. -/
def IsSolution (u : SmoothNlsPath) : Prop :=
  ∀ t x : ℝ, Complex.I * deriv (fun s => u.toFun (s, x)) t +
    iteratedDeriv 2 (fun y => u.toFun (t, y)) x -
      2 * u.toFun (t, x) ^ 2 * star (u.toFun (t, x)) = 0

end Nls
end NlsGge.InfiniteVolume
