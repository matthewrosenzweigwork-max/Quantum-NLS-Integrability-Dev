import NlsGge.Birkhoff.W08Compact38b
import NlsGge.ThirdConsultation.PDE.OneSmoothing
import NlsGge.ThirdConsultation.PDE.BirkhoffRealization

/-!
# IN-LOCAL-GALERKIN, clause (I) (finite-section injectivity and Jacobian), concrete `T = Φ𝓕⁻¹`


`h²` ball, `T_N = P_N T|_{P_N h⁰}` is injective on the ball ∩ `P_N h⁰` for large `N`, its absolute real
Jacobian is `≥ 1/2` there and converges uniformly to one.  Realized from the checked W08 development at
the concrete inputs `actualBirkhoffInput38`, `actualOneSmoothingInput38`.  The inverse-branch clauses
(convex reference, IN-WEIGHTED-BIRKHOFF) are NOT here.
-/

set_option autoImplicit false

open Filter Topology
open NlsGge.Birkhoff NlsGge.ThirdConsultation.PDE

namespace NlsGge.Signed.Periodic

theorem local_galerkin_finite_section (R : ℝ) :
    (∃ N₀ : ℕ, ∀ N ≥ N₀, Set.InjOn (actualBirkhoffInput38.TN N) (ballV38 N R)) ∧
    (∀ᶠ N : ℕ in atTop, ∀ x ∈ ballV38 N R, (1 / 2 : ℝ) ≤ |actualBirkhoffInput38.detTN N x|) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ x ∈ ballV38 N R,
        |(|actualBirkhoffInput38.detTN N x| - 1)| < ε) := by
  obtain ⟨h1, h2, h3⟩ :=
    actualBirkhoffInput38.W08_localInject_determinant actualOneSmoothingInput38 R
  refine ⟨h1, ?_, fun ε hε => h2 ε hε⟩
  filter_upwards [h3] with N hN x hx
  obtain ⟨hne, hle⟩ := hN x hx
  have hpos : 0 < |actualBirkhoffInput38.detTN N x| := abs_pos.2 hne
  rw [inv_le_comm₀ hpos (by norm_num)] at hle
  linarith

end NlsGge.Signed.Periodic
