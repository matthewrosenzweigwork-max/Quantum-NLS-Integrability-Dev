import NlsGge.InfiniteVolume.Hierarchy.Trajectory
import NlsGge.InfiniteVolume.Hierarchy.BorelClassShift

/-!



`NlsGge.InfiniteVolume.Hierarchy.action`; FiniteTimes × hierarchy field domain → same domain); crosswalk module 176
`Hierarchy/Action.lean`.  Definitions only.

No global choice and no fallback (rev2 trajectory pattern): the action is defined on the domain subtype through the
rev2 `trajectory` (inverse of the PROVED bijection `𝓗 ≃ 𝒟_H`), and its value lies in `𝒟_H` by the PROVED deterministic
shift invariance of `𝓗` (HI-12, `shift_mem_canonicalPathClass`) — no well-posedness branch.
Also the literal finite-support time vectors used by HI-04: `finTimes n t` (`t` on coordinates `0..n`, zero beyond) and
the coordinate vectors `coordTime j s = s e_j`.
-/

set_option autoImplicit false
noncomputable section
open scoped NNReal

namespace NlsGge.InfiniteVolume.Hierarchy

/-- the finite-support time vector with coordinates `t_0, …, t_n` and zero beyond -/
def finTimes (n : ℕ) (t : Fin (n + 1) → ℝ) : FiniteTimes :=
  ⟨fun i => if h : i < n + 1 then t ⟨i, h⟩ else 0, ⟨n, fun j hj => dif_neg (by omega)⟩⟩

/-- the coordinate time vector `s e_j` -/
def coordTime (j : ℕ) (s : ℝ) : FiniteTimes := finTimes j (Pi.single (Fin.last j) s)

/-- `Φ_h^H(v) = e₀ Θ_{h,0} 𝒯(v)` on the domain `𝒟_H` -/
def action (c : ℕ → ℝ≥0) (cminus cplus : ℝ) (hcm : 0 < cminus)
    (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) (aH : ℝ) (haH : 2 < aH)
    (h : FiniteTimes) (v : canonicalDomain c aH) : canonicalDomain c aH :=
  ⟨evaluateZero (shift h 0 (trajectory c cminus cplus hcm hc aH haH v)),
    shift h 0 (trajectory c cminus cplus hcm hc aH haH v),
    shift_mem_canonicalPathClass c aH h 0 (trajectory_mem c cminus cplus hcm hc aH haH v), rfl⟩

end NlsGge.InfiniteVolume.Hierarchy
