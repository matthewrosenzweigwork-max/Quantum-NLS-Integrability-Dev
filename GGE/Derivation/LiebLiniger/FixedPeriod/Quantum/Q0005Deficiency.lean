import LiebLiniger.FixedPeriod.Quantum.Q0005CoreSymmetry
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory
open scoped ComplexConjugate

namespace LiebLiniger.FixedPeriod.Quantum

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]
local notation "H" => Lp ℂ 2 μ

/-- Every scalar matrix coefficient of the actual Weyl group is
differentiable on the dense coherent span, and its derivative is the
matrix coefficient of the constructed infinitesimal Weyl operator. -/
theorem coherentSpanWeyl_matrix_hasDerivAt
    (f : H) (v : (Finsupp.linearCombination ℂ (exponentialVector μ)).range)
    (w : FockSpace μ) (s : ℝ) :
    HasDerivAt
      (fun t : ℝ => inner ℂ (weylOperator μ t f (v : FockSpace μ)) w)
      (inner ℂ (weylOperator μ s f (coherentSpanGenerator μ f v)) w) s := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hU := coherentSpanGenerator_all_times μ f v s
  have h' : Tendsto
      (fun t : ℝ => inner ℂ
        ((t⁻¹ : ℝ) • (weylOperator μ (s + t) f (v : FockSpace μ) -
           weylOperator μ s f (v : FockSpace μ))) w)
      (𝓝[≠] (0 : ℝ))
      (𝓝 (inner ℂ (weylOperator μ s f (coherentSpanGenerator μ f v)) w)) :=
    hU.inner (tendsto_const_nhds (x := w) (f := 𝓝[≠] (0 : ℝ)))
  apply h'.congr'
  filter_upwards [] with t
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ),
    inner_smul_real_left, inner_sub_left, smul_eq_mul]

/-- Orthogonality to the shifted generator's range forces scalar Weyl
matrix coefficients to satisfy a first-order real ODE. This reduction
uses the proved invariance of the coherent domain, not a Stone theorem. -/
theorem coherentSpanWeyl_matrix_eigen_ode
    (f : H) (w : FockSpace μ) (a : ℝ)
    (h : ∀ (v : (Finsupp.linearCombination ℂ
        (exponentialVector μ)).range),
      inner ℂ (coherentSpanGenerator μ f v) w =
        (a : ℂ) * inner ℂ (v : FockSpace μ) w)
    (v : (Finsupp.linearCombination ℂ (exponentialVector μ)).range)
    (s : ℝ) :
    HasDerivAt
      (fun t : ℝ => inner ℂ (weylOperator μ t f (v : FockSpace μ)) w)
      ((a : ℂ) * inner ℂ
        (weylOperator μ s f (v : FockSpace μ)) w) s := by
  obtain ⟨z, hz, hAz⟩ := coherentSpanGenerator_weyl_commute μ f s v
  have hder := coherentSpanWeyl_matrix_hasDerivAt μ f v w s
  convert hder using 1
  rw [← hAz, ← hz]
  exact (h z).symm


/-- The elementary integrating-factor argument for real-coefficient
complex-valued ODEs, with the precise real differentiability hypotheses. -/
theorem scalar_complex_linear_ode_solution
    (F : ℝ → ℂ) (a : ℝ)
    (hF : ∀ s : ℝ, HasDerivAt F ((a : ℂ) * F s) s)
    (t : ℝ) :
    F t = Real.exp (a * t) • F 0 := by
  let G : ℝ → ℂ := fun s => Real.exp (-(a * s)) • F s
  have hzero : ∀ s : ℝ, HasDerivAt G 0 s := by
    intro s
    have hlin : HasDerivAt (fun t : ℝ => -(a * t)) (-a) s := by
      convert ((hasDerivAt_id s).const_mul (-a)) using 1 <;> simp [neg_mul]
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (-(a * t)))
        (Real.exp (-(a * s)) * (-a)) s := by
      exact (hlin.exp)
    have hsc : HasDerivAt F (a • F s) s := by
      change HasDerivAt F ((a : ℂ) * F s) s
      exact hF s
    have hprod := hexp.smul hsc
    convert hprod using 1
    simp only [smul_smul, ← add_smul]
    convert (zero_smul ℝ (F s)).symm using 1
    ring_nf
  have hconst : G t = G 0 :=
    is_const_of_deriv_eq_zero
      (fun s => (hzero s).differentiableAt)
      (fun s => (hzero s).deriv) t 0
  have he : Real.exp (-(a * t)) • F t = F 0 := by
    simpa only [G, mul_zero, neg_zero, Real.exp_zero, one_smul] using hconst
  have hexp : Real.exp (a * t) * Real.exp (-(a * t)) = 1 := by
    rw [← Real.exp_add]
    simp
  calc
    F t = (Real.exp (a * t) * Real.exp (-(a * t))) • F t := by
      rw [hexp, one_smul]
    _ = Real.exp (a * t) • (Real.exp (-(a * t)) • F t) := by
      rw [smul_smul]
    _ = Real.exp (a * t) • F 0 := congrArg _ he


/-- A bounded solution of a real first-order ODE with nonzero real
growth rate vanishes. The proof selects one explicit time and uses
the elementary global lower bound for the exponential function. -/
theorem scalar_complex_linear_ode_bounded_zero
    (F : ℝ → ℂ) (a : ℝ) (ha : a ≠ 0)
    (hF : ∀ s : ℝ, HasDerivAt F ((a : ℂ) * F s) s)
    (C : ℝ) (hbounded : ∀ s : ℝ, ‖F s‖ ≤ C) :
    F 0 = 0 := by
  by_contra h0
  have hn : 0 < ‖F 0‖ := norm_pos_iff.mpr h0
  let q : ℝ := C / ‖F 0‖ + 1
  let t : ℝ := q / a
  have ht : a * t = q := by
    dsimp [t]
    exact mul_div_cancel₀ q ha
  have he : F t = Real.exp q • F 0 := by
    simpa only [ht] using scalar_complex_linear_ode_solution F a hF t
  have hnorm : ‖F t‖ = Real.exp q * ‖F 0‖ := by
    rw [he, norm_smul]
    simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos q)]
  have hexp : q + 1 ≤ Real.exp q := Real.add_one_le_exp q
  have hmul := mul_le_mul_of_nonneg_right hexp (le_of_lt hn)
  have hratio : C / ‖F 0‖ * ‖F 0‖ = C := by
    exact div_mul_cancel₀ C (ne_of_gt hn)
  have hub := hbounded t
  dsimp [q] at hmul
  rw [hnorm] at hub
  nlinarith

/-- A genuine Weyl-group deficiency eigenvector must have vanishing
matrix coefficients against every finite coherent combination.
This theorem is the main range-density input for essential
skew-adjointness, and its hypothesis is precisely range
orthogonality, not the desired conclusion. -/
theorem coherentSpanGenerator_shift_orthogonal_zero
    (f : H) (w : FockSpace μ) (a : ℝ) (ha : a ≠ 0)
    (h : ∀ (v : (Finsupp.linearCombination ℂ
        (exponentialVector μ)).range),
      inner ℂ (coherentSpanGenerator μ f v) w =
        (a : ℂ) * inner ℂ (v : FockSpace μ) w)
    (v : (Finsupp.linearCombination ℂ (exponentialVector μ)).range) :
    inner ℂ (v : FockSpace μ) w = 0 := by
  let F : ℝ → ℂ := fun t => inner ℂ
    (weylOperator μ t f (v : FockSpace μ)) w
  have hODE : ∀ s : ℝ, HasDerivAt F ((a : ℂ) * F s) s := by
    intro s
    exact coherentSpanWeyl_matrix_eigen_ode μ f w a h v s
  have hb : ∀ t : ℝ, ‖F t‖ ≤ ‖(v : FockSpace μ)‖ * ‖w‖ := by
    intro t
    calc
      ‖F t‖ ≤ ‖weylOperator μ t f (v : FockSpace μ)‖ * ‖w‖ :=
        norm_inner_le_norm _ _
      _ = ‖(v : FockSpace μ)‖ * ‖w‖ := by rw [norm_weylOperator]
  have hz := scalar_complex_linear_ode_bounded_zero F a ha hODE _ hb
  simpa only [F, weylOperator_realParameter_zero, one_apply_eq_self] using hz


/-- The shifted generator has trivial orthogonal annihilator on the
full original Fock space. This is the actual dense-range condition,
before taking closures or invoking the closed-operator theorems. -/
theorem coherentSpanGenerator_shift_weak_kernel_zero
    (f : H) (w : FockSpace μ) (a : ℝ) (ha : a ≠ 0)
    (h : ∀ (v : (Finsupp.linearCombination ℂ
        (exponentialVector μ)).range),
      inner ℂ (coherentSpanGenerator μ f v -
        a • (v : FockSpace μ)) w = 0) :
    w = 0 := by
  have heigen (v : (Finsupp.linearCombination ℂ
      (exponentialVector μ)).range) :
      inner ℂ (coherentSpanGenerator μ f v) w =
        (a : ℂ) * inner ℂ (v : FockSpace μ) w := by
    have hv : inner ℂ (coherentSpanGenerator μ f v) w =
        inner ℂ (a • (v : FockSpace μ)) w := by
      exact sub_eq_zero.mp (by simpa only [inner_sub_left] using h v)
    calc
      inner ℂ (coherentSpanGenerator μ f v) w =
          inner ℂ (a • (v : FockSpace μ)) w := hv
      _ = (a : ℂ) * inner ℂ (v : FockSpace μ) w := by
        rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
        rw [inner_smul_left]
        simp
  have hzero (g : H) :
      inner ℂ (exponentialVector μ g) w = 0 := by
    simpa only [coherentVectorInSpan] using
      coherentSpanGenerator_shift_orthogonal_zero μ f w a ha heigen
        (coherentVectorInSpan μ g)
  have hfun : (innerSL ℂ w : FockSpace μ →L[ℂ] ℂ) = 0 := by
    apply ContinuousLinearMap.ext_on
      (Submodule.dense_iff_topologicalClosure_eq_top.mpr
        (exponentialVector_total μ))
    rintro _ ⟨g, rfl⟩
    have hv := hzero g
    have hv' : inner ℂ w (exponentialVector μ g) = 0 := by
      simpa only [inner_conj_symm, map_zero] using congrArg conj hv
    simpa only [innerSL_apply_apply, zero_apply] using hv'
  have hww : inner ℂ w w = 0 := by
    have hh := congrArg (fun T : FockSpace μ →L[ℂ] ℂ => T w) hfun
    simpa only [innerSL_apply_apply, zero_apply] using hh
  exact inner_self_eq_zero.mp hww


/-- The exact complex-linear shifted infinitesimal Weyl operator from
the dense coherent span into the physical Fock Hilbert space. -/
def coherentSpanGeneratorShift (f : H) (a : ℝ) :
    (Finsupp.linearCombination ℂ (exponentialVector μ)).range
      →ₗ[ℂ] FockSpace μ :=
  coherentSpanGenerator μ f -
    (a : ℂ) • (Submodule.subtype
      ((Finsupp.linearCombination ℂ (exponentialVector μ)).range))

theorem coherentSpanGeneratorShift_apply (f : H) (a : ℝ)
    (v : (Finsupp.linearCombination ℂ (exponentialVector μ)).range) :
    coherentSpanGeneratorShift μ f a v =
      coherentSpanGenerator μ f v - a • (v : FockSpace μ) := by
  simp only [coherentSpanGeneratorShift, LinearMap.sub_apply,
    LinearMap.smul_apply, Submodule.subtype_apply]
  exact congrArg
    (fun z : FockSpace μ => coherentSpanGenerator μ f v - z)
    ((RCLike.real_smul_eq_coe_smul (K := ℂ) a
      (v : FockSpace μ)).symm)

/-- The physical coherent-domain generator has dense shifted range
for every nonzero real spectral shift. In particular, both
real shifts ±1 have dense range, establishing the genuine deficiency
criterion for essential skew-adjointness of the closure. -/
theorem coherentSpanGenerator_shift_dense_range
    (f : H) (a : ℝ) (ha : a ≠ 0) :
    Dense ((coherentSpanGeneratorShift μ f a).range :
      Set (FockSpace μ)) := by
  let K := (coherentSpanGeneratorShift μ f a).range
  have horth : Kᗮ = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro w hw
    have hweak :
        ∀ (v : (Finsupp.linearCombination ℂ
          (exponentialVector μ)).range),
          inner ℂ (coherentSpanGenerator μ f v -
            a • (v : FockSpace μ)) w = 0 := by
      intro v
      have hv : coherentSpanGeneratorShift μ f a v ∈ K := ⟨v, rfl⟩
      have hz := K.inner_right_of_mem_orthogonal hv hw
      simpa only [coherentSpanGeneratorShift_apply] using hz
    have hwzero := coherentSpanGenerator_shift_weak_kernel_zero μ f w a ha hweak
    simpa only [Submodule.mem_bot] using hwzero
  have hclosure : K.topologicalClosureᗮ = ⊥ := by
    simpa only [Submodule.orthogonal_closure] using horth
  have htop : K.topologicalClosure = ⊤ :=
    (Submodule.orthogonal_eq_bot_iff).mp hclosure
  exact Submodule.dense_iff_topologicalClosure_eq_top.mpr htop


/-- The two von Neumann resolvent-range conditions on the identical
Fock carrier, with no assumption about the existence of a Stone
generator or of a self-adjoint field. -/
theorem coherentSpanGenerator_two_shift_dense_ranges
    (f : H) :
    Dense ((coherentSpanGeneratorShift μ f (1 : ℝ)).range :
      Set (FockSpace μ)) ∧
    Dense ((coherentSpanGeneratorShift μ f (-1 : ℝ)).range :
      Set (FockSpace μ)) := by
  exact ⟨coherentSpanGenerator_shift_dense_range μ f 1 one_ne_zero,
    coherentSpanGenerator_shift_dense_range μ f (-1) (by norm_num)⟩

/-- The essential-skew-adjointness range criterion at every positive
physical period, with the unnormalized spatial volume. -/
theorem physicalCircle_coherentSpanGenerator_two_shift_dense_ranges
    (L : ℝ) [Fact (0 < L)]
    (f : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    Dense ((coherentSpanGeneratorShift
      (volume : Measure (AddCircle L)) f (1 : ℝ)).range :
      Set (FockSpace (volume : Measure (AddCircle L)))) ∧
    Dense ((coherentSpanGeneratorShift
      (volume : Measure (AddCircle L)) f (-1 : ℝ)).range :
      Set (FockSpace (volume : Measure (AddCircle L)))) :=
  coherentSpanGenerator_two_shift_dense_ranges
    (volume : Measure (AddCircle L)) f

end LiebLiniger.FixedPeriod.Quantum
