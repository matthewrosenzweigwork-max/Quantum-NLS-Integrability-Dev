import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_002Necessity

/-! LLFP-A-002 (`initial:eq:contact`, frozen source lines 1300-1303): the contact characterization
of the domain of `H_{ε,L}^{(2)} = -∂₁² - ∂₂² + 2ε δ(x₁ - x₂)` on the symmetric periodic two-particle
space.  See the evidence README for the exact definitions (Kato form domain, trace map, sector
chamber data) and what each exported theorem says. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory

namespace LiebLiniger.FixedPeriod.A002

variable (L : ℝ) [Fact (0 < L)]

/-- **LLFP-A-002, both directions.**  A vector lies in the domain of the two-particle
Hamiltonian iff it is symmetric and its chamber slices are `H²` with matching traces, finite total
`H²` norm and satisfy `(∂_{x₂}-∂_{x₁})ψ|_{x₂=x₁+0} = ε ψ|_{x₂=x₁+0}`. -/
theorem contact_characterization (ε : ℝ) (hε : 0 ≤ ε) (u : PhysicalTwoParticleL2 L) :
    u ∈ (hamOp L ε).domain ↔ IsSymmetric L u ∧
      ∃ β s h : ℤ → ℝ → ℂ, ChamberData L u β s h ∧ ContactCondition L ε β s := by
  constructor
  · intro hu
    obtain ⟨hs, β, s, h, hC, hcon, -⟩ := chamber_of_mem_domain L hε ⟨u, hu⟩
    exact ⟨hs, β, s, h, hC, hcon⟩
  · rintro ⟨hs, β, s, h, hC, hcon⟩
    exact (mem_domain_of_chamber L ε hs hC hcon).1

/-- The Hamiltonian acts as the free Laplacian `-(∂₁²+∂₂²)` on the chamber slices. -/
theorem hamOp_free_laplacian (ε : ℝ) (u : (hamOp L ε).domain) {β s h : ℤ → ℝ → ℂ}
    (hC : ChamberData L (u : PhysicalTwoParticleL2 L) β s h) (hcon : ContactCondition L ε β s)
    (M n : ℤ) :
    coef L (hamOp L ε u) (M - n, n) = sc L (lap L M (β M) (s M) (h M)) n := by
  have hus := ((mem_hamOp_domain_iff L ε u).1 u.2).1
  obtain ⟨hu', hform⟩ := mem_domain_of_chamber L ε hus hC hcon
  exact hform M n

/-- Packaged statement of the frozen contact-domain claim (necessity and sufficiency, with the
action of `H` as the free Laplacian off the contact set). -/
theorem contact_boundary_package (ε : ℝ) (hε : 0 ≤ ε) :
    (∀ u : (hamOp L ε).domain, IsSymmetric L (u : PhysicalTwoParticleL2 L) ∧
      ∃ β s h : ℤ → ℝ → ℂ, ChamberData L (u : PhysicalTwoParticleL2 L) β s h ∧
        ContactCondition L ε β s ∧
        ∀ M n, coef L (hamOp L ε u) (M - n, n) = sc L (lap L M (β M) (s M) (h M)) n) ∧
    (∀ (u : PhysicalTwoParticleL2 L), IsSymmetric L u → ∀ {β s h : ℤ → ℝ → ℂ},
      ChamberData L u β s h → ContactCondition L ε β s →
      ∃ hu : u ∈ (hamOp L ε).domain,
        ∀ M n, coef L (hamOp L ε ⟨u, hu⟩) (M - n, n) =
          sc L (lap L M (β M) (s M) (h M)) n) :=
  ⟨fun u => chamber_of_mem_domain L hε u,
    fun u hus _ _ _ hC hcon => mem_domain_of_chamber L ε hus hC hcon⟩

end LiebLiniger.FixedPeriod.A002
