import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_007
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Group.AddCircle

set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace LiebLiniger.FixedPeriod

/-- The literal cosine contact profile as a continuous function on the
physical circle, using its matching endpoint values. -/
def contactCircleProfile (L k C : ℝ) [Fact (0 < L)] : AddCircle L → ℝ :=
  AddCircle.liftIco L 0 (contactCosineProfile k L C)

theorem contactCircleProfile_continuous (L k C : ℝ) [Fact (0 < L)] :
    Continuous (contactCircleProfile L k C) := by
  apply AddCircle.liftIco_zero_continuous
  · exact contactCosineProfile_endpoints k L C
  · have hcont : Continuous (contactCosineProfile k L C) := by
      unfold contactCosineProfile
      fun_prop
    exact hcont.continuousOn

/-- The physical two-particle wave on the product torus, before normalization. -/
def contactTwoParticleWave (L k C : ℝ) [Fact (0 < L)] :
    (AddCircle L × AddCircle L) → ℂ :=
  fun xy => (contactCircleProfile L k C (xy.2 - xy.1) : ℝ)

theorem contactTwoParticleWave_continuous (L k C : ℝ) [Fact (0 < L)] :
    Continuous (contactTwoParticleWave L k C) := by
  unfold contactTwoParticleWave
  exact Complex.continuous_ofReal.comp
    ((contactCircleProfile_continuous L k C).comp
      (continuous_snd.sub continuous_fst))

/-- The continuous two-body contact wave on the physical product torus. -/
def contactTwoParticleContinuous (L k C : ℝ) [Fact (0 < L)] :
    C(AddCircle L × AddCircle L, ℂ) :=
  ⟨contactTwoParticleWave L k C, contactTwoParticleWave_continuous L k C⟩

/-- The actual finite-norm two-particle wave on the physical torus. -/
def contactTwoParticleLp (L k C : ℝ) [Fact (0 < L)] :
    Lp ℂ 2 (volume : Measure (AddCircle L × AddCircle L)) :=
  (ContinuousMap.toLp 2 (volume : Measure (AddCircle L × AddCircle L)) ℂ)
    (contactTwoParticleContinuous L k C)

/-- The physical product-circle volume is positive on every nonempty open set,
so the map from continuous waves to their L² classes is injective. -/
theorem contactTwoParticle_toLp_injective (L : ℝ) [Fact (0 < L)] :
    Function.Injective
      (ContinuousMap.toLp (E := ℂ) 2
        (volume : Measure (AddCircle L × AddCircle L)) ℂ) := by
  exact ContinuousMap.toLp_injective (E := ℂ) (p := 2) (𝕜 := ℂ)
    (volume : Measure (AddCircle L × AddCircle L))

/-- The actual diagonal value of the unnormalized physical wave. -/
theorem contactTwoParticleContinuous_at_zero (L k C : ℝ) [Fact (0 < L)] :
    contactTwoParticleContinuous L k C ((0 : AddCircle L), (0 : AddCircle L)) =
      ((C * Real.cos (k * L / 2) : ℝ) : ℂ) := by
  have h0 : (0 : ℝ) ∈ Set.Ico 0 L := ⟨le_refl _, Fact.out⟩
  have hval : contactCircleProfile L k C (0 : AddCircle L) =
      contactCosineProfile k L C 0 := by
    exact AddCircle.liftIco_zero_coe_apply (p := L)
      (f := contactCosineProfile k L C) h0
  change ((contactCircleProfile L k C ((0 : AddCircle L) - 0) : ℝ) : ℂ) = _
  simp only [sub_zero, hval, contactCosineProfile]
  have h : k * ((0 : ℝ) - L / 2) = -(k * L / 2) := by ring
  rw [h, Real.cos_neg]

theorem contact_cos_pos_of_root_interval (L k : ℝ) [Fact (0 < L)]
    (hk : k ∈ Set.Ioo 0 (Real.pi / L)) :
    0 < Real.cos (k * L / 2) := by
  have hL : 0 < L := Fact.out
  have htpi : k * L / 2 < Real.pi / 2 := by
    have h := (lt_div_iff₀ hL).mp hk.2
    nlinarith
  have htpos : 0 < k * L / 2 := div_pos (mul_pos hk.1 hL) (by norm_num)
  exact Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos], htpi⟩

theorem contactTwoParticleContinuous_ne_zero (L k : ℝ) [Fact (0 < L)]
    (hk : k ∈ Set.Ioo 0 (Real.pi / L)) :
    contactTwoParticleContinuous L k 1 ≠ 0 := by
  have hval : contactTwoParticleContinuous L k 1
      ((0 : AddCircle L), (0 : AddCircle L)) ≠ 0 := by
    rw [contactTwoParticleContinuous_at_zero]
    simp only [one_mul]
    exact_mod_cast (contact_cos_pos_of_root_interval L k hk).ne'
  intro hf
  apply hval
  rw [hf]
  rfl

theorem contactTwoParticleLp_ne_zero (L k : ℝ) [Fact (0 < L)]
    (hk : k ∈ Set.Ioo 0 (Real.pi / L)) :
    contactTwoParticleLp L k 1 ≠ 0 := by
  intro hf
  have hzero : contactTwoParticleContinuous L k 1 = 0 := by
    apply contactTwoParticle_toLp_injective L
    simpa only [contactTwoParticleLp, map_zero] using hf
  exact (contactTwoParticleContinuous_ne_zero L k hk) hzero

/-- The normalized actual two-particle L² vector associated with the
unique positive contact root. -/
def normalizedContactTwoParticleLp (L k : ℝ) [Fact (0 < L)] :
    Lp ℂ 2 (volume : Measure (AddCircle L × AddCircle L)) :=
  (‖contactTwoParticleLp L k 1‖⁻¹ : ℝ) • contactTwoParticleLp L k 1

theorem normalizedContactTwoParticleLp_norm (L k : ℝ) [Fact (0 < L)]
    (hk : k ∈ Set.Ioo 0 (Real.pi / L)) :
    ‖normalizedContactTwoParticleLp L k‖ = 1 := by
  have hnonzero : ‖contactTwoParticleLp L k 1‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (contactTwoParticleLp_ne_zero L k hk)
  simp only [normalizedContactTwoParticleLp, norm_smul, Real.norm_eq_abs,
    abs_inv, abs_norm, inv_mul_cancel₀ hnonzero]

/-- Varying the scalar contact amplitude is exactly scalar multiplication
of the original physical two-particle wave. -/
theorem contactCircleProfile_amplitude (L k C : ℝ) [Fact (0 < L)]
    (x : AddCircle L) :
    contactCircleProfile L k C x = C * contactCircleProfile L k 1 x := by
  simp only [contactCircleProfile, AddCircle.liftIco, Function.comp_apply,
    Set.domRestrict_apply, contactCosineProfile, one_mul]

theorem contactTwoParticleContinuous_amplitude (L k C : ℝ) [Fact (0 < L)] :
    contactTwoParticleContinuous L k C =
      (C : ℂ) • contactTwoParticleContinuous L k 1 := by
  ext x
  change ((contactCircleProfile L k C (x.2 - x.1) : ℝ) : ℂ) =
    (C : ℂ) • ((contactCircleProfile L k 1 (x.2 - x.1) : ℝ) : ℂ)
  rw [contactCircleProfile_amplitude]
  simp only [Complex.ofReal_mul]
  rfl

theorem contactTwoParticleLp_amplitude (L k C : ℝ) [Fact (0 < L)] :
    contactTwoParticleLp L k C =
      (C : ℂ) • contactTwoParticleLp L k 1 := by
  unfold contactTwoParticleLp
  rw [contactTwoParticleContinuous_amplitude]
  exact map_smul (ContinuousMap.toLp 2
    (volume : Measure (AddCircle L × AddCircle L)) ℂ)
    (C : ℂ) (contactTwoParticleContinuous L k 1)

/-- The exact contact root yields a positive amplitude for which the
physical two-particle torus wave has L² norm one, and the original
cosine contact profile retains the strictly positive source jump. -/
theorem exists_normalized_contactTwoParticleLp (ε L : ℝ)
    [Fact (0 < L)] (hε : 0 < ε) :
    ∃ k C : ℝ, k ∈ Set.Ioo 0 (Real.pi / L) ∧
      2 * k * Real.tan (k * L / 2) = ε ∧
      0 < C ∧ ‖contactTwoParticleLp L k C‖ = 1 ∧
      (deriv (contactCosineProfile k L C) 0 -
        deriv (contactCosineProfile k L C) L =
          ε * (C * Real.cos (k * L / 2)) ∧
        0 < deriv (contactCosineProfile k L C) 0 -
          deriv (contactCosineProfile k L C) L) := by
  have hL : 0 < L := Fact.out
  obtain ⟨k, ⟨hk, hroot⟩, _⟩ := contact_root_exists_unique ε L hε hL
  have hnonzero : ‖contactTwoParticleLp L k 1‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (contactTwoParticleLp_ne_zero L k hk)
  let C : ℝ := ‖contactTwoParticleLp L k 1‖⁻¹
  have hC : 0 < C := inv_pos.mpr (norm_pos_iff.mpr
    (contactTwoParticleLp_ne_zero L k hk))
  have hnorm : ‖contactTwoParticleLp L k C‖ = 1 := by
    rw [contactTwoParticleLp_amplitude]
    simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_inv, abs_norm, C, inv_mul_cancel₀ hnonzero]
  exact ⟨k, C, hk, hroot, hC, hnorm,
    contactCosineProfile_jump_contact ε L k C hε hL hk hroot hC⟩

/-- The endpoint-matched profile is invariant under negation on the
actual quotient circle, including the identified endpoint. -/
theorem contactCircleProfile_neg (L k C : ℝ) [Fact (0 < L)]
    (x : AddCircle L) :
    contactCircleProfile L k C (-x) = contactCircleProfile L k C x := by
  obtain ⟨t, ht, rfl⟩ := AddCircle.eq_coe_Ico x
  rcases eq_or_lt_of_le ht.1 with hzero | hpos
  · subst t
    simp
  · have hrev : L - t ∈ Set.Ico 0 L := by
      constructor
      · linarith [ht.2]
      · linarith
    have hneg : -((t : ℝ) : AddCircle L) = ((L - t : ℝ) : AddCircle L) := by
      rw [AddCircle.coe_sub, AddCircle.coe_period]
      simp
    rw [hneg]
    change AddCircle.liftIco L 0 (contactCosineProfile k L C)
      ((L - t : ℝ) : AddCircle L) =
        AddCircle.liftIco L 0 (contactCosineProfile k L C)
          ((t : ℝ) : AddCircle L)
    rw [AddCircle.liftIco_zero_coe_apply hrev,
        AddCircle.liftIco_zero_coe_apply ht]
    exact contactCosineProfile_reflection k L C t

/-- Exchange symmetry of the actual two-particle continuous wave on the torus. -/
theorem contactTwoParticleContinuous_swap (L k C : ℝ) [Fact (0 < L)]
    (x y : AddCircle L) :
    contactTwoParticleContinuous L k C (x, y) =
      contactTwoParticleContinuous L k C (y, x) := by
  change ((contactCircleProfile L k C (y - x) : ℝ) : ℂ) =
    ((contactCircleProfile L k C (x - y) : ℝ) : ℂ)
  have hxy : x - y = -(y - x) := by abel
  rw [hxy, contactCircleProfile_neg]

/-- A normalized two-particle contact wave on the actual product torus:
the state is continuous (hence periodic), is exchange symmetric, has unit
complex L² norm, and satisfies the original nonzero contact jump. -/
theorem exists_normalized_symmetric_contactWave (ε L : ℝ)
    [Fact (0 < L)] (hε : 0 < ε) :
    ∃ k C : ℝ, k ∈ Set.Ioo 0 (Real.pi / L) ∧
      2 * k * Real.tan (k * L / 2) = ε ∧ 0 < C ∧
      ‖contactTwoParticleLp L k C‖ = 1 ∧
      (∀ x y : AddCircle L,
        contactTwoParticleContinuous L k C (x, y) =
          contactTwoParticleContinuous L k C (y, x)) ∧
      (deriv (contactCosineProfile k L C) 0 -
        deriv (contactCosineProfile k L C) L =
          ε * (C * Real.cos (k * L / 2)) ∧
        0 < deriv (contactCosineProfile k L C) 0 -
          deriv (contactCosineProfile k L C) L) := by
  obtain ⟨k, C, hk, hr, hC, hn, hj⟩ :=
    exists_normalized_contactTwoParticleLp ε L hε
  exact ⟨k, C, hk, hr, hC, hn,
    contactTwoParticleContinuous_swap L k C, hj⟩

end LiebLiniger.FixedPeriod
end
