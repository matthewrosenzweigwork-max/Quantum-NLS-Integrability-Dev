import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_009RootForm

set_option autoImplicit false
noncomputable section
open MeasureTheory AddCircle
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace LiebLiniger.FixedPeriod
open LLFP.A009Reuse A009
variable (L : ℝ) [Fact (0 < L)]

/-- Translation in the indicated physical particle coordinate. -/
def physicalPartialShift (j : Fin 2) (z : AddCircle L × AddCircle L) (t : ℝ) :=
  if j = 0 then (z.1 + (t : AddCircle L), z.2) else (z.1, z.2 + (t : AddCircle L))

/-- The ordinary distributional identity for minus a second weak partial,
tested against every C^∞ periodic function, i.e. every continuous periodic `φ`
whose real-coordinate lift is C^∞ (`ContDiff ℝ ∞`, not the analytic class `ContDiff ℝ ⊤`
= `ContDiff ℝ ω`). Differentiation is of the smooth real-coordinate lift; the
representing vector must belong to physical L². -/
def HasPhysicalSecondWeakPartial (j : Fin 2) (u v : PhysicalTwoParticleL2 L) : Prop :=
  ∀ φ : C(AddCircle L × AddCircle L, ℂ),
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun z : ℝ × ℝ => φ ((z.1 : AddCircle L), (z.2 : AddCircle L))) →
    (∫ z, conj (φ z) * v z ∂volume.prod volume) =
      -(∫ z, conj (deriv (deriv (fun t : ℝ => φ (physicalPartialShift L j z t))) 0) *
        u z ∂volume.prod volume)

def physicalFourierTest (p : ℤ × ℤ) : C(AddCircle L × AddCircle L, ℂ) :=
  (1 / (L : ℂ)) • physicalProductCharacter L p

/-- Fourier tests are C^∞ (in fact analytic) on the real-coordinate lift. -/
theorem physicalFourierTest_smooth (p : ℤ × ℤ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : ℝ × ℝ =>
      physicalFourierTest L p ((z.1 : AddCircle L), (z.2 : AddCircle L))) := by
  simp only [physicalFourierTest, ContinuousMap.smul_apply, smul_eq_mul,
    physicalProductCharacter, ContinuousMap.coe_mk, fourier_coe_apply]
  have hfst : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : ℝ × ℝ => (z.1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_fst
  have hsnd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : ℝ × ℝ => (z.2 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_snd
  fun_prop

theorem fourier_const_second_deriv (n : ℤ) (d : ℂ) :
    deriv (deriv (fun t : ℝ => d * fourier n (t : AddCircle L))) 0 =
      -(physicalSecondFrequency L n : ℂ) * d := by
  let a : ℂ := 2 * Real.pi * Complex.I * n / L
  have hd : deriv (fun t : ℝ => d * fourier n (t : AddCircle L)) =
      fun t : ℝ => (d * a) * fourier n (t : AddCircle L) := by
    funext t
    convert ((hasDerivAt_fourier L n t).const_mul d).deriv using 1 <;> dsimp [a] <;> ring
  rw [hd, ((hasDerivAt_fourier L n 0).const_mul (d * a)).deriv]
  change (d * a) * (a * fourier n (0 : AddCircle L)) = _
  rw [fourier_eval_zero, mul_one]
  have ha : a ^ 2 = -(physicalSecondFrequency L n : ℂ) := by
    simp only [a, physicalSecondFrequency, Complex.ofReal_pow, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_intCast]
    ring_nf
    simp [Complex.I_sq]
  calc
    d * a * (2 * Real.pi * Complex.I * n / L) = a ^ 2 * d := by dsimp [a]; ring
    _ = _ := by rw [ha]

theorem physicalFourierTest_second_deriv (p : ℤ × ℤ) (j : Fin 2)
    (z : AddCircle L × AddCircle L) :
    deriv (deriv (fun t : ℝ => physicalFourierTest L p (physicalPartialShift L j z t))) 0 =
      -(physicalSecondFrequency L (if j = 0 then p.1 else p.2) : ℂ) *
        physicalFourierTest L p z := by
  have he : (fun t : ℝ => physicalFourierTest L p (physicalPartialShift L j z t)) =
      fun t : ℝ => physicalFourierTest L p z *
        fourier (if j = 0 then p.1 else p.2) (t : AddCircle L) := by
    funext t
    simp only [physicalFourierTest, ContinuousMap.smul_apply, smul_eq_mul,
      physicalProductCharacter, ContinuousMap.coe_mk, physicalPartialShift]
    split_ifs <;> simp only [fourier_apply, zsmul_add, toCircle_add, Circle.coe_mul] <;> ring
  rw [he, fourier_const_second_deriv]

/-- Actual Hilbert coefficients are precisely the distributional test pairings. -/
theorem physicalFourier_inner_eq_test (p : ℤ × ℤ) (u : PhysicalTwoParticleL2 L) :
    ⟪physicalTwoParticleFourierModeLp L p, u⟫_ℂ =
      ∫ z, conj (physicalFourierTest L p z) * u z ∂volume.prod volume := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [physicalTwoParticleFourierModeLp_ae L p] with z hz
  rw [hz]
  simp only [RCLike.inner_apply']
  rfl

/-- Smooth periodic Fourier tests force the correct second weak-derivative
coefficients. This is a proved necessary direction, without a spectral premise. -/
theorem HasPhysicalSecondWeakPartial.mem_secondPartialDomain
    {j : Fin 2} {u v : PhysicalTwoParticleL2 L}
    (h : HasPhysicalSecondWeakPartial L j u v) :
    u ∈ (physicalSecondPartialOperator L j).domain := by
  refine ⟨v, ?_⟩
  intro p
  simp only [physicalTwoParticleFourierBasis_apply]
  rw [physicalFourier_inner_eq_test, physicalFourier_inner_eq_test]
  have ht := h (physicalFourierTest L p) (physicalFourierTest_smooth L p)
  simp_rw [physicalFourierTest_second_deriv] at ht
  rw [ht]
  simp only [map_mul, map_neg, Complex.conj_ofReal, neg_mul, integral_neg]
  simp only [neg_neg, mul_assoc]
  rw [integral_const_mul]

/-- Both distributional second partials in L² imply finite fourth form energy. -/
theorem mem_physicalFourthFormDomain_of_weakPartials
    (u v₁ v₂ : PhysicalTwoParticleL2 L)
    (h₁ : HasPhysicalSecondWeakPartial L 0 u v₁)
    (h₂ : HasPhysicalSecondWeakPartial L 1 u v₂) :
    u ∈ physicalFourthFourierFormDomain L :=
  (physicalFourthFormDomain_iff_secondPartials L u).mpr
    ⟨h₁.mem_secondPartialDomain L, h₂.mem_secondPartialDomain L⟩

/-- The source contact wave cannot have both distributional second partials
represented by actual L² vectors. -/
theorem contact_no_two_L2_weak_secondPartials (k C : ℝ)
    (hk : k ∈ Set.Ioo 0 (Real.pi / L)) (hC : 0 < C) :
    ¬ ∃ v₁ v₂ : PhysicalTwoParticleL2 L,
      HasPhysicalSecondWeakPartial L 0 (contactTwoParticleLp L k C) v₁ ∧
      HasPhysicalSecondWeakPartial L 1 (contactTwoParticleLp L k C) v₂ := by
  rintro ⟨v₁, v₂, h₁, h₂⟩
  exact contact_not_mem_physicalFourthFourierFormDomain L k C hk hC
    (mem_physicalFourthFormDomain_of_weakPartials L _ v₁ v₂ h₁ h₂)

end LiebLiniger.FixedPeriod
