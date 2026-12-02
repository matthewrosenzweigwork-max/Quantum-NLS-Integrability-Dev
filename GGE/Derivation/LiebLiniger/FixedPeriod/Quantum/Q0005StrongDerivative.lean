import LiebLiniger.FixedPeriod.Quantum.Q0005AnchorConvergence

set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory
open scoped ComplexConjugate
namespace LiebLiniger.FixedPeriod.Quantum

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]
local notation "H" => Lp ℂ 2 μ

/-- The genuine Fock-space Weyl orbit difference quotient. -/
def coherentOrbitQuotient (f g : H) (t : ℝ) : FockSpace μ :=
  (t⁻¹ : ℝ) •
    (weylOperator μ t f (exponentialVector μ g) - exponentialVector μ g)

/-- For a fixed nonzero first parameter, the scalar product of physical
Weyl difference quotients converges as the second parameter tends to zero.
The limit is a first divided difference of the exact Gaussian derivative. -/
theorem coherentOrbitQuotient_fixed_inner_tendsto
    (f g : H) (s : ℝ) (hs : s ≠ 0) :
    Tendsto
      (fun t : ℝ => (inner ℂ (coherentOrbitQuotient μ f g s)
        (coherentOrbitQuotient μ f g t)).re)
      (𝓝[≠] (0 : ℝ))
      (𝓝 (((s⁻¹ : ℝ) •
        (deriv (coherentWeylCharacteristic μ f g) (-s) -
          deriv (coherentWeylCharacteristic μ f g) 0)).re)) := by
  have hh := (coherentWeylCharacteristic_increment_difference_tendsto μ f g s).const_smul (s⁻¹ : ℝ)
  have hr := (Complex.continuous_re.tendsto _).comp hh
  apply hr.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := by simpa using ht
  dsimp [coherentOrbitQuotient]
  rw [coherentWeyl_realQuotient_inner_characteristic μ s t hs ht0 f g]
  congr 1
  ring


/-- Strong differentiability of the actual Fock Weyl orbit at time zero on
all coherent vectors, obtained from its Gaussian covariance. No generator
or domain is postulated. This is an existence assertion for the genuine
norm limit in the full Fock Hilbert space. -/
theorem coherentOrbitQuotient_strong_limit (f g : H) :
    ∃ w : FockSpace μ,
      Tendsto (coherentOrbitQuotient μ f g)
        (𝓝[≠] (0 : ℝ)) (𝓝 w) := by
  let a : ℝ := Real.exp (‖g‖^2) *
    (‖f‖^2 + 4 * (inner ℂ f g).re^2)
  let b : ℝ → ℝ := fun s =>
    ((s⁻¹ : ℝ) •
      (deriv (coherentWeylCharacteristic μ f g) (-s) -
        deriv (coherentWeylCharacteristic μ f g) 0)).re
  have h_norm : Tendsto (fun t : ℝ => ‖coherentOrbitQuotient μ f g t‖^2)
      (𝓝[≠] (0 : ℝ)) (𝓝 a) := by
    simpa only [coherentOrbitQuotient, a] using
      coherentWeylQuotient_norm_sq_tendsto μ f g
  have hd : HasDerivAt (deriv (coherentWeylCharacteristic μ f g))
      (deriv (deriv (coherentWeylCharacteristic μ f g)) 0) 0 := by
    rw [(coherentWeylCharacteristic_deriv_hasDerivAt_zero μ f g).deriv]
    exact coherentWeylCharacteristic_deriv_hasDerivAt_zero μ f g
  have h_b : Tendsto b (𝓝[≠] (0 : ℝ)) (𝓝 a) := by
    have hh := derivative_neg_slope_re_tendsto
      (coherentWeylCharacteristic μ f g)
      (deriv (deriv (coherentWeylCharacteristic μ f g)) 0) hd
    have hval : -(deriv (deriv (coherentWeylCharacteristic μ f g)) 0).re = a := by
      rw [coherentWeylCharacteristic_secondDeriv_zero]
      simp only [Complex.ofReal_re, neg_neg]
      rfl
    rw [hval] at hh
    exact hh
  have h_inner : ∀ s : ℝ, s ≠ 0 →
      Tendsto (fun t : ℝ =>
          (inner ℂ (coherentOrbitQuotient μ f g s)
            (coherentOrbitQuotient μ f g t)).re)
        (𝓝[≠] (0 : ℝ)) (𝓝 (b s)) := by
    intro s hs
    exact coherentOrbitQuotient_fixed_inner_tendsto μ f g s hs
  exact exists_tendsto_of_norm_sq_and_iterated_inner
    (coherentOrbitQuotient μ f g) a b h_norm h_b h_inner


/-- The strong Weyl derivative on each coherent vector has exactly the
matrix elements of the physical creation-plus-annihilation field.
This statement does not yet identify its domain or its self-adjoint closure. -/
theorem coherentOrbitQuotient_strong_limit_matrix
    (f g : H) :
    ∃ w : FockSpace μ,
      Tendsto (coherentOrbitQuotient μ f g)
        (𝓝[≠] (0 : ℝ)) (𝓝 w) ∧
      ∀ h : H, inner ℂ (exponentialVector μ h) w =
        Complex.exp (inner ℂ h g) *
          (Complex.I * (inner ℂ f g + inner ℂ h f)) := by
  obtain ⟨w, hw⟩ := coherentOrbitQuotient_strong_limit μ f g
  refine ⟨w, hw, ?_⟩
  intro h
  have hc : Tendsto
      (fun t : ℝ => inner ℂ (exponentialVector μ h)
        (coherentOrbitQuotient μ f g t))
      (𝓝[≠] (0 : ℝ))
      (𝓝 (inner ℂ (exponentialVector μ h) w)) :=
    tendsto_const_nhds.inner hw
  have hd := (coherentWeyl_matrixElement_hasDerivAt μ f g h 0).tendsto_slope_zero
  have hd' : Tendsto
      (fun t : ℝ => inner ℂ (exponentialVector μ h)
        (coherentOrbitQuotient μ f g t))
      (𝓝[≠] (0 : ℝ))
      (𝓝 (Complex.exp (inner ℂ h g) *
        (Complex.I * (inner ℂ f g + inner ℂ h f)))) := by
    convert hd using 1
    · ext t
      simp only [zero_add]
      dsimp [coherentOrbitQuotient]
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right, inner_sub_right]
      simp [weylOperator_realParameter_zero]
    · simp
  exact tendsto_nhds_unique hc hd'


/-- Physical circle specialization of the actual Fock Weyl strong derivative.
The volume on AddCircle L is the unnormalized physical volume for every L>0. -/
theorem physicalCircle_coherentOrbitQuotient_strong_limit_matrix
    (L : ℝ) [Fact (0 < L)]
    (f g : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    ∃ w : FockSpace (volume : Measure (AddCircle L)),
      Tendsto (coherentOrbitQuotient (volume : Measure (AddCircle L)) f g)
        (𝓝[≠] (0 : ℝ)) (𝓝 w) ∧
      ∀ h : Lp ℂ 2 (volume : Measure (AddCircle L)),
        inner ℂ (exponentialVector (volume : Measure (AddCircle L)) h) w =
          Complex.exp (inner ℂ h g) *
            (Complex.I * (inner ℂ f g + inner ℂ h f)) :=
  coherentOrbitQuotient_strong_limit_matrix
    (volume : Measure (AddCircle L)) f g

end LiebLiniger.FixedPeriod.Quantum
