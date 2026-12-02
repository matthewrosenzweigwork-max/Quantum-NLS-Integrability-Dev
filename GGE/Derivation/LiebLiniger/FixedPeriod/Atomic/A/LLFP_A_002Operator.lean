import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_002TorusMode

/-! LLFP-A-002, the operator `H_{ε,L}^{(2)}` on the symmetric torus `L²` as a `LinearPMap`.

`hamOp ε` has graph `{(u,f) : u ∈ H¹_sym, f ∈ L²_sym, f̂(p) = (k₁²+k₂²) û(p) + (2ε/L) Σ_n û(p₁+p₂-n,n)}`.
`kato_iff_domain` proves that its domain is exactly the Kato (form-representation) domain of the
closed form `formQ`, and `hamOp_eq_iff` that `H u = f` is exactly the form identity
`formQ u v = ⟨v,f⟩` for all `v ∈ H¹_sym`. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace LiebLiniger.FixedPeriod.A002
open LLFP.A009Reuse LiebLiniger.FixedPeriod.A009

variable (L : ℝ) [Fact (0 < L)]

theorem coef_zero (p : ℤ × ℤ) : coef L (0 : PhysicalTwoParticleL2 L) p = 0 := by
  unfold coef; exact inner_zero_right _

theorem trace_zero (M : ℤ) : trace L (0 : PhysicalTwoParticleL2 L) M = 0 := by
  unfold trace; simp [coef_zero]

theorem isSymmetric_zero : IsSymmetric L (0 : PhysicalTwoParticleL2 L) := by
  unfold IsSymmetric; exact map_zero _

theorem isH1_zero : IsH1 L (0 : PhysicalTwoParticleL2 L) := by
  unfold IsH1; simp [coef_zero]

theorem isSymmetric_add {u v : PhysicalTwoParticleL2 L} (hu : IsSymmetric L u)
    (hv : IsSymmetric L v) : IsSymmetric L (u + v) := by
  unfold IsSymmetric at *; rw [map_add, hu, hv]

theorem isSymmetric_smul (a : ℂ) {u : PhysicalTwoParticleL2 L} (hu : IsSymmetric L u) :
    IsSymmetric L (a • u) := by
  unfold IsSymmetric at *; rw [map_smul, hu]

/-- The graph of the Hamiltonian. -/
def hamGraph (ε : ℝ) : Submodule ℂ (PhysicalTwoParticleL2 L × PhysicalTwoParticleL2 L) where
  carrier := {x | IsSymmetric L x.1 ∧ IsH1 L x.1 ∧ IsSymmetric L x.2 ∧ ModeEq L ε x.1 x.2}
  zero_mem' := ⟨isSymmetric_zero L, isH1_zero L, isSymmetric_zero L, fun p => by
    simp [coef_zero, trace_zero]⟩
  add_mem' := by
    rintro ⟨u₁, f₁⟩ ⟨u₂, f₂⟩ ⟨hu₁, hh₁, hf₁, hm₁⟩ ⟨hu₂, hh₂, hf₂, hm₂⟩
    refine ⟨isSymmetric_add L hu₁ hu₂, isH1_add L hh₁ hh₂, isSymmetric_add L hf₁ hf₂, fun p => ?_⟩
    simp only [Prod.fst_add, Prod.snd_add] at *
    rw [coef_add, hm₁ p, hm₂ p, coef_add, trace_add L hh₁ hh₂]
    ring
  smul_mem' := by
    rintro a ⟨u, f⟩ ⟨hu, hh, hf, hm⟩
    refine ⟨isSymmetric_smul L a hu, isH1_smul L a hh, isSymmetric_smul L a hf, fun p => ?_⟩
    simp only [Prod.smul_fst, Prod.smul_snd] at *
    rw [coef_smul, hm p, coef_smul, trace_smul]
    ring

theorem hamGraph_vertical (ε : ℝ) :
    ∀ x ∈ hamGraph L ε, x.1 = 0 → x.2 = 0 := by
  rintro ⟨u, f⟩ hx h1
  simp only at h1
  subst h1
  apply eq_of_coef_eq
  intro p
  rw [hx.2.2.2 p]
  simp [coef_zero, trace_zero]

/-- The two-particle Lieb–Liniger Hamiltonian `-Δ + 2ε δ(x₁-x₂)` on the symmetric torus `L²`
(Kato operator of `formQ`, realised through the Fourier mode equation; see `kato_iff_domain`). -/
def hamOp (ε : ℝ) : PhysicalTwoParticleL2 L →ₗ.[ℂ] PhysicalTwoParticleL2 L :=
  (hamGraph L ε).toLinearPMap

theorem hamOp_graph (ε : ℝ) : (hamOp L ε).graph = hamGraph L ε :=
  Submodule.toLinearPMap_graph_eq _ (hamGraph_vertical L ε)

theorem mem_hamOp_domain_iff (ε : ℝ) (u : PhysicalTwoParticleL2 L) :
    u ∈ (hamOp L ε).domain ↔
      IsSymmetric L u ∧ IsH1 L u ∧ ∃ f, IsSymmetric L f ∧ ModeEq L ε u f := by
  rw [LinearPMap.mem_domain_iff, hamOp_graph]
  constructor
  · rintro ⟨f, hu, hh, hf, hm⟩
    exact ⟨hu, hh, f, hf, hm⟩
  · rintro ⟨hu, hh, f, hf, hm⟩
    exact ⟨f, hu, hh, hf, hm⟩

theorem hamOp_spec (ε : ℝ) (u : (hamOp L ε).domain) :
    IsSymmetric L (hamOp L ε u) ∧ ModeEq L ε (u : PhysicalTwoParticleL2 L) (hamOp L ε u) := by
  have := (hamOp L ε).mem_graph u
  rw [hamOp_graph] at this
  exact ⟨this.2.2.1, this.2.2.2⟩

theorem modeEq_unique (ε : ℝ) {u f f' : PhysicalTwoParticleL2 L} (h : ModeEq L ε u f)
    (h' : ModeEq L ε u f') : f = f' :=
  eq_of_coef_eq L fun p => by rw [h p, h' p]

theorem hamOp_eq_iff (ε : ℝ) (u : (hamOp L ε).domain) (f : PhysicalTwoParticleL2 L) :
    hamOp L ε u = f ↔ IsSymmetric L f ∧ ModeEq L ε (u : PhysicalTwoParticleL2 L) f := by
  constructor
  · rintro rfl; exact hamOp_spec L ε u
  · rintro ⟨hf, hm⟩
    exact modeEq_unique L ε (hamOp_spec L ε u).2 hm

/-- The domain of `hamOp` is the Kato domain of the form: `u ∈ H¹_sym` with a symmetric `f` such
that `formQ u v = ⟨v, f⟩` for all `v ∈ H¹_sym`. -/
theorem kato_iff_domain (ε : ℝ) (u : PhysicalTwoParticleL2 L) :
    InKatoDomain L ε u ↔ u ∈ (hamOp L ε).domain := by
  rw [mem_hamOp_domain_iff]
  constructor
  · rintro ⟨hus, hu, f, hfs, hK⟩
    exact ⟨hus, hu, f, hfs, mode_of_kato L ε hus hfs hK⟩
  · rintro ⟨hus, hu, f, hfs, hm⟩
    exact ⟨hus, hu, f, hfs, fun v _ hv => kato_of_mode L ε hu hv hm⟩

/-- `H u = f` iff the form identity holds against every test vector of `H¹_sym`. -/
theorem hamOp_eq_iff_form (ε : ℝ) (u : (hamOp L ε).domain) (f : PhysicalTwoParticleL2 L) :
    hamOp L ε u = f ↔ IsSymmetric L f ∧
      ∀ v, IsSymmetric L v → IsH1 L v → formQ L ε (u : PhysicalTwoParticleL2 L) v = ⟪v, f⟫_ℂ := by
  rw [hamOp_eq_iff]
  have hu := ((mem_hamOp_domain_iff L ε u).1 u.2)
  constructor
  · rintro ⟨hf, hm⟩
    exact ⟨hf, fun v _ hv => kato_of_mode L ε hu.2.1 hv hm⟩
  · rintro ⟨hf, hK⟩
    exact ⟨hf, mode_of_kato L ε hu.1 hf hK⟩

end LiebLiniger.FixedPeriod.A002
