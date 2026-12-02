import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_002Contact
import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_002SliceBridge
import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_007PhysicalCircle

/-! LLFP-A-002, validation on the source's own contact wave (frozen Proposition on physical
fourth-derivative energy): the Bethe wave `ψ(x₁,x₂) = C cos(k(r - L/2))`, `r = (x₂-x₁) mod L`,
with `2k tan(kL/2) = ε`, lies in the domain of `H_{ε,L}^{(2)}` (by the sufficiency direction of the
characterization, with the explicit chamber data) and `Hψ = 2k²ψ`.  This checks the factor `2ε`,
the sign, and the contact condition `2β'(0+) = εβ(0)` against the source. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory Set intervalIntegral AddCircle
open scoped InnerProductSpace ComplexConjugate Real

namespace LiebLiniger.FixedPeriod.A002
open LLFP.A009Reuse LiebLiniger.FixedPeriod.A009

variable (L : ℝ) [Fact (0 < L)]

theorem sc_congr_Icc {f g : ℝ → ℂ} (hL : 0 < L) (h : ∀ r ∈ Icc (0 : ℝ) L, f r = g r) (n : ℤ) :
    sc L f n = sc L g n := by
  unfold sc
  congr 1
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [uIcc_of_le hL.le] at hr
  simp only [h r hr]

theorem integral_emode_neg_zero (hL : 0 < L) (M : ℤ) :
    ∫ x in (0 : ℝ)..L, emode L (-M) x = if M = 0 then (L : ℂ) else 0 := by
  by_cases hM : M = 0
  · subst hM
    simp [emode_zero_index]
  · rw [if_neg hM]
    have := ik_integral_emode hL.ne' M 0
    rw [emode_at_zero, sub_self] at this
    have hk : (Complex.I * (freq L M : ℂ)) ≠ 0 := by
      have : freq L M ≠ 0 := by
        unfold freq
        have : (M : ℝ) ≠ 0 := by exact_mod_cast hM
        have := Real.pi_pos
        positivity
      exact mul_ne_zero Complex.I_ne_zero (by exact_mod_cast this)
    exact (mul_eq_zero.mp this).resolve_left hk

theorem bethe_profile_apply (k C : ℝ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) L) :
    contactCircleProfile L k C (r : AddCircle L) = contactCosineProfile k L C r := by
  unfold contactCircleProfile
  by_cases h : r = L
  · rw [h]
    have : ((L : ℝ) : AddCircle L) = ((0 : ℝ) : AddCircle L) := by
      rw [AddCircle.coe_period]; simp
    rw [this, AddCircle.liftIco_zero_coe_apply ⟨le_rfl, Fact.out⟩]
    exact contactCosineProfile_endpoints k L C
  · exact AddCircle.liftIco_zero_coe_apply ⟨hr.1, lt_of_le_of_ne hr.2 h⟩

theorem bethe_slice_pt (k C : ℝ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) L) (x : ℝ) :
    contactTwoParticleContinuous L k C ((x : AddCircle L), (x : AddCircle L) + (r : AddCircle L)) =
      ((contactCosineProfile k L C r : ℝ) : ℂ) := by
  change ((contactCircleProfile L k C (((x : AddCircle L) + (r : AddCircle L)) - (x : AddCircle L)) : ℝ) : ℂ) = _
  rw [add_sub_cancel_left, bethe_profile_apply L k C hr]

theorem bethe_slice (k C : ℝ) (M : ℤ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) L) :
    sliceOf L (contactTwoParticleContinuous L k C) M r =
      (if M = 0 then (L : ℂ) else 0) * ((contactCosineProfile k L C r : ℝ) : ℂ) := by
  unfold sliceOf
  have : ∀ x ∈ uIcc (0 : ℝ) L, emode L (-M) x *
      contactTwoParticleContinuous L k C ((x : AddCircle L), (x : AddCircle L) + (r : AddCircle L)) =
      emode L (-M) x * ((contactCosineProfile k L C r : ℝ) : ℂ) := by
    intro x _
    rw [bethe_slice_pt L k C hr]
  rw [intervalIntegral.integral_congr this, intervalIntegral.integral_mul_const,
    integral_emode_neg_zero L Fact.out M]

/-- Explicit chamber data of the Bethe wave: only the sector `M = 0` is nonzero. -/
def betheBeta (k C : ℝ) (M : ℤ) (r : ℝ) : ℂ :=
  if M = 0 then (L : ℂ) * ((C * Real.cos (k * (r - L / 2)) : ℝ) : ℂ) else 0

def betheS (k C : ℝ) (M : ℤ) (r : ℝ) : ℂ :=
  if M = 0 then (L : ℂ) * ((-C * k * Real.sin (k * (r - L / 2)) : ℝ) : ℂ) else 0

def betheH (k C : ℝ) (M : ℤ) (r : ℝ) : ℂ :=
  if M = 0 then (L : ℂ) * ((-C * k ^ 2 * Real.cos (k * (r - L / 2)) : ℝ) : ℂ) else 0

theorem hasDerivAt_cosC (k C : ℝ) (r : ℝ) :
    HasDerivAt (fun t : ℝ => ((C * Real.cos (k * (t - L / 2)) : ℝ) : ℂ))
      (((-C * k * Real.sin (k * (r - L / 2)) : ℝ) : ℂ)) r :=
  (contactCosineProfile_hasDerivAt k L C r).ofReal_comp

theorem hasDerivAt_sinC (k C : ℝ) (r : ℝ) :
    HasDerivAt (fun t : ℝ => ((-C * k * Real.sin (k * (t - L / 2)) : ℝ) : ℂ))
      (((-C * k ^ 2 * Real.cos (k * (r - L / 2)) : ℝ) : ℂ)) r := by
  have hlin : HasDerivAt (fun t : ℝ => k * (t - L / 2)) k r := by
    simpa only [id_eq, mul_one] using
      (((hasDerivAt_id r).sub_const (L / 2)).const_mul k)
  have hs := (Real.hasDerivAt_sin (k * (r - L / 2))).comp r hlin
  have hr : HasDerivAt (fun t : ℝ => -C * k * Real.sin (k * (t - L / 2)))
      (-C * k ^ 2 * Real.cos (k * (r - L / 2))) r := by
    have h := hs.const_mul (-C * k)
    exact h.congr_deriv (by ring)
  exact hr.ofReal_comp

theorem isH2Rep_zero (hL : 0 < L) : IsH2Rep L (fun _ => 0) (fun _ => 0) (fun _ => 0) :=
  ⟨fun x _ => by simp, fun x _ => by simp,
    (MemLp.zero : MemLp (0 : ℝ → ℂ) 2 (volume.restrict (Ioc (0 : ℝ) L)))⟩

theorem bethe_h2rep (hL : 0 < L) (k C : ℝ) (M : ℤ) :
    IsH2Rep L (betheBeta L k C M) (betheS L k C M) (betheH L k C M) := by
  by_cases hM : M = 0
  · subst hM
    have e1 : betheBeta L k C 0 = fun r => (L : ℂ) * ((C * Real.cos (k * (r - L / 2)) : ℝ) : ℂ) := by
      funext r; simp [betheBeta]
    have e2 : betheS L k C 0 =
        fun r => (L : ℂ) * ((-C * k * Real.sin (k * (r - L / 2)) : ℝ) : ℂ) := by
      funext r; simp [betheS]
    have e3 : betheH L k C 0 =
        fun r => (L : ℂ) * ((-C * k ^ 2 * Real.cos (k * (r - L / 2)) : ℝ) : ℂ) := by
      funext r; simp [betheH]
    rw [e1, e2, e3]
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ => (L : ℂ) * ((C * Real.cos (k * (t - L / 2)) : ℝ) : ℂ))
        (f' := fun t : ℝ => (L : ℂ) * ((-C * k * Real.sin (k * (t - L / 2)) : ℝ) : ℂ))
        (a := 0) (b := x) (fun t _ => (hasDerivAt_cosC L k C t).const_mul (L : ℂ))
        (by
          have : Continuous (fun t : ℝ => (L : ℂ) * ((-C * k * Real.sin (k * (t - L / 2)) : ℝ) : ℂ)) := by
            fun_prop
          exact this.intervalIntegrable _ _)
      simp only [this]; ring
    · intro x hx
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ => (L : ℂ) * ((-C * k * Real.sin (k * (t - L / 2)) : ℝ) : ℂ))
        (f' := fun t : ℝ => (L : ℂ) * ((-C * k ^ 2 * Real.cos (k * (t - L / 2)) : ℝ) : ℂ))
        (a := 0) (b := x) (fun t _ => (hasDerivAt_sinC L k C t).const_mul (L : ℂ))
        (by
          have : Continuous (fun t : ℝ => (L : ℂ) * ((-C * k ^ 2 * Real.cos (k * (t - L / 2)) : ℝ) : ℂ)) := by
            fun_prop
          exact this.intervalIntegrable _ _)
      simp only [this]; ring
    · exact memLp_two_of_continuousOn hL
        (by fun_prop : Continuous (fun t : ℝ => (L : ℂ) *
          ((-C * k ^ 2 * Real.cos (k * (t - L / 2)) : ℝ) : ℂ))).continuousOn
  · have e1 : betheBeta L k C M = fun _ => 0 := by funext r; simp [betheBeta, hM]
    have e2 : betheS L k C M = fun _ => 0 := by funext r; simp [betheS, hM]
    have e3 : betheH L k C M = fun _ => 0 := by funext r; simp [betheH, hM]
    rw [e1, e2, e3]
    exact isH2Rep_zero L hL

theorem bethe_isSymmetric (k C : ℝ) : IsSymmetric L (contactTwoParticleLp L k C) := by
  unfold IsSymmetric
  apply Lp.ext
  have h1 := swapL_ae L (contactTwoParticleLp L k C)
  have hU : (contactTwoParticleLp L k C : AddCircle L × AddCircle L → ℂ) =ᵐ[volume.prod volume]
      contactTwoParticleContinuous L k C :=
    ContinuousMap.coeFn_toLp (p := 2) (volume : Measure (AddCircle L × AddCircle L)) (𝕜 := ℂ)
      (contactTwoParticleContinuous L k C)
  have h2 := (Measure.measurePreserving_swap (μ := (volume : Measure (AddCircle L)))
    (ν := (volume : Measure (AddCircle L)))).quasiMeasurePreserving.ae_eq_comp hU
  filter_upwards [h1, h2, hU] with z hz1 hz2 hz3
  rw [hz1]
  simp only [Function.comp] at hz2
  rw [hz2, hz3]
  exact (contactTwoParticleContinuous_swap L k C z.1 z.2).symm

/-- The source's Bethe contact wave lies in the domain of `H_{ε,L}^{(2)}` (sufficiency direction of
the characterization, with explicit chamber data) and is an eigenvector with eigenvalue `2k²`. -/
theorem bethe_wave_in_domain (ε k C : ℝ) (hε : 0 < ε) (hk : k ∈ Set.Ioo 0 (Real.pi / L))
    (hroot : 2 * k * Real.tan (k * L / 2) = ε) :
    ∃ hu : contactTwoParticleLp L k C ∈ (hamOp L ε).domain,
      hamOp L ε ⟨contactTwoParticleLp L k C, hu⟩ =
        ((2 * k ^ 2 : ℝ) : ℂ) • contactTwoParticleLp L k C := by
  have hL : 0 < L := Fact.out
  have hcoef : ∀ M n : ℤ, sc L (betheBeta L k C M) n =
      coef L (contactTwoParticleLp L k C) (M - n, n) := by
    intro M n
    have h1 := coef_toLp_eq_sc_slice L (contactTwoParticleContinuous L k C) M n
    change coef L (contactTwoParticleLp L k C) (M - n, n) = _ at h1
    rw [h1]
    refine sc_congr_Icc L hL (fun r hr => ?_) n
    rw [bethe_slice L k C M hr]
    by_cases hM : M = 0 <;> simp [betheBeta, contactCosineProfile, hM]
  have hmatch : ∀ M : ℤ, betheBeta L k C M L = betheBeta L k C M 0 := by
    intro M
    by_cases hM : M = 0
    · simp only [betheBeta, hM, if_true]
      have : k * (L - L / 2) = -(k * (0 - L / 2)) := by ring
      rw [this, Real.cos_neg]
    · simp [betheBeta, hM]
  have hzero : ∀ M : ℤ, M ≠ 0 → ∀ r, betheBeta L k C M r = 0 ∧ betheS L k C M r = 0 ∧
      betheH L k C M r = 0 := by
    intro M hM r; simp [betheBeta, betheS, betheH, hM]
  have hcos : 0 < Real.cos (k * L / 2) := by
    have htpi : k * L / 2 < Real.pi / 2 := by
      have h := (lt_div_iff₀ hL).mp hk.2
      nlinarith
    exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos, hk.1, hL], htpi⟩
  have hid : 2 * (-C * k * Real.sin (k * (0 - L / 2))) = ε * (C * Real.cos (k * (0 - L / 2))) := by
    have h0 : k * ((0 : ℝ) - L / 2) = -(k * L / 2) := by ring
    rw [h0, Real.sin_neg, Real.cos_neg, ← hroot, Real.tan_eq_sin_div_cos]
    field_simp
  have hcon : ContactCondition L ε (betheBeta L k C) (betheS L k C) := by
    intro M
    by_cases hM : M = 0
    · subst hM
      simp only [betheBeta, betheS, if_true, freq_zero, Complex.ofReal_zero, mul_zero, zero_mul,
        sub_zero]
      have := congrArg (fun r : ℝ => (L : ℂ) * (r : ℂ)) hid
      push_cast at this ⊢
      linear_combination this
    · simp [betheBeta, betheS, hM]
  have hC : ChamberData L (contactTwoParticleLp L k C) (betheBeta L k C) (betheS L k C)
      (betheH L k C) := by
    refine ⟨bethe_h2rep L hL k C, hcoef, hmatch, ?_, ?_, ?_⟩
    · refine summable_of_ne_finset_zero (s := {0}) fun M hM => ?_
      have hM' : M ≠ 0 := by simpa using hM
      have : ∀ r, ‖betheBeta L k C M r‖ ^ 2 = 0 := fun r => by simp [(hzero M hM' r).1]
      simp [this]
    · refine summable_of_ne_finset_zero (s := {0}) fun M hM => ?_
      have hM' : M ≠ 0 := by simpa using hM
      have : ∀ r, ‖betheS L k C M r‖ ^ 2 = 0 := fun r => by simp [(hzero M hM' r).2.1]
      simp [this]
    · refine summable_of_ne_finset_zero (s := {0}) fun M hM => ?_
      have hM' : M ≠ 0 := by simpa using hM
      have : ∀ r, ‖betheH L k C M r‖ ^ 2 = 0 := fun r => by simp [(hzero M hM' r).2.2]
      simp [this]
  obtain ⟨hu, hform⟩ := mem_domain_of_chamber L ε (bethe_isSymmetric L k C) hC hcon
  refine ⟨hu, eq_of_coef_eq L fun p => ?_⟩
  have key : ∀ M n : ℤ, coef L (hamOp L ε ⟨contactTwoParticleLp L k C, hu⟩) (M - n, n) =
      coef L (((2 * k ^ 2 : ℝ) : ℂ) • contactTwoParticleLp L k C) (M - n, n) := by
    intro M n
    rw [hform M n, coef_smul, ← hcoef M n]
    have hlap : lap L M (betheBeta L k C M) (betheS L k C M) (betheH L k C M) =
        fun r => ((2 * k ^ 2 : ℝ) : ℂ) * betheBeta L k C M r := by
      funext r
      by_cases hM : M = 0
      · subst hM
        simp only [lap, betheBeta, betheS, betheH, if_true, freq_zero, Complex.ofReal_zero]
        push_cast; ring
      · simp [lap, betheBeta, betheS, betheH, hM]
    rw [hlap, sc_const_mul]
  have := key (p.1 + p.2) p.2
  simpa using this

end LiebLiniger.FixedPeriod.A002
