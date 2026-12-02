import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_009SectorEnergy
import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_008
import LiebLiniger.FixedPeriod.Atomic.S5.LLFP_S5_003

/-!
LLFP-A-010 definitions: the physical second-quantized one-body forms `dΓ(w(D))` on the whole Fock space
and the extended nonnegative trace of a density against such a form.

* `freq L m = 2π m / L` is the physical momentum of the Fourier mode `m` on the circle of period `L`
  (`D = -i ∂ₓ` acts on `e_m` by `freq L m`).
* `productMode L N m = L^{-N/2} ∏ᵢ e^{2π i mᵢ xᵢ / L}` is the normalized Fourier mode of
  `L²(T_L^N)` (`Measure.pi` of the unnormalized Haar measure, total mass `L^N`; `N = 0`: the constant `1`).
* `dGammaForm L w ψ = ∑_N ∑_{m : Fin N → ℤ} (∑ᵢ w(ξ_{mᵢ})) |⟨e_m, ψ_N⟩|²` in `ℝ≥0∞`: the extended quadratic form of the
  second quantization `dΓ(w(D))` of the nonnegative Fourier multiplier `w(D)`, restricted to the symmetric
  sectors of Fock space (on the `N`-particle sector `dΓ(w(D)) = ∑ᵢ w(Dᵢ)`; the vacuum has energy `0`). Its
  finite-energy set is the form domain; no real-valued divergent sum is used.
* `extendedTrace b Γ q = ∑_j q(√Γ b_j)` is `Tr(√Γ A √Γ)` for the nonnegative form `q = ⟨·, A ·⟩` in the
  Hilbert basis `b`; with `b` the eigenbasis of `Γ` this is the spectral expansion `∑_j g_j q(b_j)`.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal InnerProductSpace
namespace LiebLiniger.FixedPeriod.A010
open LiebLiniger.FixedPeriod.Quantum AddCircle

variable (L : ℝ) [Fact (0 < L)]

/-- Physical momentum `ξ_m = 2π m / L` of the `m`-th Fourier mode. -/
def freq (m : ℤ) : ℝ := 2 * Real.pi * (m : ℝ) / L

/-- The `N`-particle product character with the physical normalization `L^{-N/2}`. -/
def productCharacter (N : ℕ) (m : Fin N → ℤ) : C(Fin N → AddCircle L, ℂ) :=
  ⟨fun x => ((Real.sqrt L : ℂ) ^ N)⁻¹ * ∏ i, fourier (m i) (x i), by fun_prop⟩

/-- The normalized `N`-particle Fourier mode as a vector of the product Hilbert space. -/
def productMode (N : ℕ) (m : Fin N → ℤ) :
    ProductL2 (volume : Measure (AddCircle L)) (Fin N) :=
  ContinuousMap.toLp 2 (Measure.pi fun _ : Fin N => (volume : Measure (AddCircle L))) ℂ
    (productCharacter L N m)

/-- Extended quadratic form of `dΓ(w(D))` on Fock space. -/
def dGammaForm (w : ℝ → ℝ) (ψ : FockSpace (volume : Measure (AddCircle L))) : ℝ≥0∞ :=
  ∑' N : ℕ, ∑' m : Fin N → ℤ, ENNReal.ofReal ((∑ i, w (freq L (m i))) *
    ‖⟪productMode L N m, (ψ N : ProductL2 (volume : Measure (AddCircle L)) (Fin N))⟫_ℂ‖ ^ 2)

/-- Extended nonnegative trace of the density `Γ` against the nonnegative form `q`, computed in the
Hilbert basis `b`: `∑_j q(Γ^{1/2} b_j)`. -/
def extendedTrace {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis ι ℂ H) (Γ : H →L[ℂ] H) (q : H → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' j, q (CFC.sqrt Γ (b j))

end LiebLiniger.FixedPeriod.A010
