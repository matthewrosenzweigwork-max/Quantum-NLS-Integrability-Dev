import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_004Integral

/-! LLFP-Q2-004, step 6: from d-mode exponential pairs to arbitrary vectors of Fock(PH).

The weak form `lam φ ψ = ∫ e^{2 i Re <f,z>} <φ, v_z> <v_z, ψ> dz` is a bounded
sesquilinear form (bound from the coherent-state resolution of identity); it agrees with
`exp(-eps ‖f‖²/2) <φ, B_eps(f) ψ>` on the total family of exponential vectors, hence
everywhere. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate BigOperators
namespace LiebLiniger.FixedPeriod.Quantum
variable {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] [IsFiniteMeasure μ]

private instance q2004SesqNormedSpace {d : ℕ} (e : Fin d → Lp ℂ 2 μ) :
    NormedSpace ℂ (IntrinsicFiniteModeFock μ e) := inferInstance

private instance q2004SesqInnerProduct {d : ℕ} (e : Fin d → Lp ℂ 2 μ) :
    InnerProductSpace ℂ (IntrinsicFiniteModeFock μ e) := inferInstance

private instance q2004SesqComplete {d : ℕ} (e : Fin d → Lp ℂ 2 μ) :
    CompleteSpace (IntrinsicFiniteModeFock μ e) := inferInstance

theorem q2004_continuous_pt {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (ε : ℝ) :
    Continuous fun z : Fin d → ℂ => ((scaledFiniteModePoint μ e ε z : oneParticleModeSpace μ e) :
      Lp ℂ 2 μ) := by
  change Continuous fun z : Fin d → ℂ => ∑ j, (z j / (Real.sqrt ε : ℂ)) • e j
  fun_prop

theorem q2004_continuous_coherent {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (ε : ℝ) :
    Continuous fun z : Fin d → ℂ => intrinsicScaledCoherentVector μ e ε z := by
  unfold intrinsicScaledCoherentVector
  have hG : Continuous fun z : Fin d → ℂ => scaledCoherentGaussian ε z := by
    unfold scaledCoherentGaussian
    fun_prop
  have hE : Continuous fun z : Fin d → ℂ =>
      intrinsicModeExponentialVector μ e (scaledFiniteModePoint μ e ε z) := by
    rw [← (q2004Inclusion μ e).isometry.comp_continuous_iff]
    have : (fun z : Fin d → ℂ => q2004Inclusion μ e
        (intrinsicModeExponentialVector μ e (scaledFiniteModePoint μ e ε z))) =
        fun z => exponentialVector μ ((scaledFiniteModePoint μ e ε z : oneParticleModeSpace μ e) :
          Lp ℂ 2 μ) := by
      funext z
      exact q2004Inclusion_exponential μ e _
    change Continuous (fun z : Fin d → ℂ => q2004Inclusion μ e
        (intrinsicModeExponentialVector μ e (scaledFiniteModePoint μ e ε z)))
    rw [this]
    exact (continuous_exponentialVector μ).comp (q2004_continuous_pt μ e ε)
  exact hG.smul hE

omit [IsFiniteMeasure μ] in
theorem q2004_continuous_character {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (f : Lp ℂ 2 μ) :
    Continuous fun z : Fin d → ℂ => q2004Character μ e f z := by
  unfold q2004Character
  change Continuous fun z : Fin d → ℂ => Complex.exp (2 * Complex.I *
    (((inner ℂ f (∑ j, z j • e j)).re : ℝ) : ℂ))
  fun_prop

omit [IsFiniteMeasure μ] in
theorem q2004_norm_character {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (f : Lp ℂ 2 μ)
    (z : Fin d → ℂ) : ‖q2004Character μ e f z‖ = 1 := by
  unfold q2004Character
  rw [Complex.norm_exp]
  simp

section Form
variable {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e) (ε : ℝ) (hε : 0 < ε)
  (f : Lp ℂ 2 μ)

/-- The weak form against the Husimi coherent vectors. -/
def q2004Lam (φ ψ : IntrinsicFiniteModeFock μ e) : ℂ :=
  ∫ z : Fin d → ℂ, q2004Character μ e f z *
    (inner ℂ φ (intrinsicScaledCoherentVector μ e ε z) *
      inner ℂ (intrinsicScaledCoherentVector μ e ε z) ψ)

include he hε

theorem q2004_integrable_sq (ψ : IntrinsicFiniteModeFock μ e) :
    Integrable (fun z : Fin d → ℂ =>
      ‖inner ℂ (intrinsicScaledCoherentVector μ e ε z) ψ‖ ^ 2) volume :=
  (intrinsicCoherent_resolution μ e he ε hε ψ).1

theorem q2004_integral_sq (ψ : IntrinsicFiniteModeFock μ e) :
    ∫ z : Fin d → ℂ, ‖inner ℂ (intrinsicScaledCoherentVector μ e ε z) ψ‖ ^ 2 = ‖ψ‖ ^ 2 :=
  (intrinsicCoherent_resolution μ e he ε hε ψ).2

theorem q2004_norm_integrand_le (φ ψ : IntrinsicFiniteModeFock μ e) (t : ℝ) (ht : 0 < t)
    (z : Fin d → ℂ) :
    ‖q2004Character μ e f z *
        (inner ℂ φ (intrinsicScaledCoherentVector μ e ε z) *
          inner ℂ (intrinsicScaledCoherentVector μ e ε z) ψ)‖ ≤
      (t * ‖inner ℂ (intrinsicScaledCoherentVector μ e ε z) φ‖ ^ 2 +
        ‖inner ℂ (intrinsicScaledCoherentVector μ e ε z) ψ‖ ^ 2 / t) / 2 := by
  rw [norm_mul, q2004_norm_character, one_mul, norm_mul, ← inner_conj_symm φ, RCLike.norm_conj]
  set a := ‖inner ℂ (intrinsicScaledCoherentVector μ e ε z) φ‖
  set b := ‖inner ℂ (intrinsicScaledCoherentVector μ e ε z) ψ‖
  have key : t * a ^ 2 + b ^ 2 / t - 2 * (a * b) = (t * a - b) ^ 2 / t := by
    field_simp
    ring
  have hnn : 0 ≤ (t * a - b) ^ 2 / t := by positivity
  linarith

theorem q2004_integrable_form (φ ψ : IntrinsicFiniteModeFock μ e) :
    Integrable (fun z : Fin d → ℂ => q2004Character μ e f z *
      (inner ℂ φ (intrinsicScaledCoherentVector μ e ε z) *
        inner ℂ (intrinsicScaledCoherentVector μ e ε z) ψ)) volume := by
  have hmeas : AEStronglyMeasurable (fun z : Fin d → ℂ => q2004Character μ e f z *
      (inner ℂ φ (intrinsicScaledCoherentVector μ e ε z) *
        inner ℂ (intrinsicScaledCoherentVector μ e ε z) ψ)) volume := by
    have hv := q2004_continuous_coherent μ e ε
    exact ((q2004_continuous_character μ e f).mul
      ((continuous_const.inner hv).mul (hv.inner continuous_const))).aestronglyMeasurable
  have hb : Integrable (fun z : Fin d → ℂ =>
      (1 * ‖inner ℂ (intrinsicScaledCoherentVector μ e ε z) φ‖ ^ 2 +
        ‖inner ℂ (intrinsicScaledCoherentVector μ e ε z) ψ‖ ^ 2 / 1) / 2) volume :=
    (((q2004_integrable_sq μ e he ε hε φ).const_mul 1).add
      ((q2004_integrable_sq μ e he ε hε ψ).div_const 1)).div_const 2
  exact hb.mono' hmeas (Filter.Eventually.of_forall fun z =>
    q2004_norm_integrand_le μ e he ε hε f φ ψ 1 one_pos z)

theorem q2004Lam_bound_t (φ ψ : IntrinsicFiniteModeFock μ e) (t : ℝ) (ht : 0 < t) :
    ‖q2004Lam μ e ε f φ ψ‖ ≤ (t * ‖φ‖ ^ 2 + ‖ψ‖ ^ 2 / t) / 2 := by
  unfold q2004Lam
  refine (norm_integral_le_integral_norm _).trans ?_
  have hint : Integrable (fun z : Fin d → ℂ =>
      (t * ‖inner ℂ (intrinsicScaledCoherentVector μ e ε z) φ‖ ^ 2 +
        ‖inner ℂ (intrinsicScaledCoherentVector μ e ε z) ψ‖ ^ 2 / t) / 2) volume :=
    (((q2004_integrable_sq μ e he ε hε φ).const_mul t).add
      ((q2004_integrable_sq μ e he ε hε ψ).div_const t)).div_const 2
  refine (integral_mono (q2004_integrable_form μ e he ε hε f φ ψ).norm hint
    (fun z => q2004_norm_integrand_le μ e he ε hε f φ ψ t ht z)).trans ?_
  rw [integral_div, integral_add ((q2004_integrable_sq μ e he ε hε φ).const_mul t)
    ((q2004_integrable_sq μ e he ε hε ψ).div_const t), integral_const_mul, integral_div,
    q2004_integral_sq μ e he ε hε φ, q2004_integral_sq μ e he ε hε ψ]

theorem q2004Lam_zero_left (ψ : IntrinsicFiniteModeFock μ e) :
    q2004Lam μ e ε f 0 ψ = 0 := by
  unfold q2004Lam
  simp

theorem q2004Lam_zero_right (φ : IntrinsicFiniteModeFock μ e) :
    q2004Lam μ e ε f φ 0 = 0 := by
  unfold q2004Lam
  simp

theorem q2004Lam_bound (φ ψ : IntrinsicFiniteModeFock μ e) :
    ‖q2004Lam μ e ε f φ ψ‖ ≤ ‖φ‖ * ‖ψ‖ := by
  by_cases hφ : φ = 0
  · subst hφ; simp [q2004Lam_zero_left μ e he ε hε f]
  by_cases hψ : ψ = 0
  · subst hψ; simp [q2004Lam_zero_right μ e he ε hε f]
  have hφ' : 0 < ‖φ‖ := norm_pos_iff.mpr hφ
  have hψ' : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ
  have h := q2004Lam_bound_t μ e he ε hε f φ ψ (‖ψ‖ / ‖φ‖) (div_pos hψ' hφ')
  refine h.trans (le_of_eq ?_)
  field_simp
  ring

theorem q2004Lam_add_right (φ ψ₁ ψ₂ : IntrinsicFiniteModeFock μ e) :
    q2004Lam μ e ε f φ (ψ₁ + ψ₂) = q2004Lam μ e ε f φ ψ₁ + q2004Lam μ e ε f φ ψ₂ := by
  unfold q2004Lam
  rw [← integral_add (q2004_integrable_form μ e he ε hε f φ ψ₁)
    (q2004_integrable_form μ e he ε hε f φ ψ₂)]
  congr 1
  funext z
  rw [inner_add_right]
  ring

theorem q2004Lam_smul_right (φ ψ : IntrinsicFiniteModeFock μ e) (c : ℂ) :
    q2004Lam μ e ε f φ (c • ψ) = c * q2004Lam μ e ε f φ ψ := by
  unfold q2004Lam
  rw [← integral_const_mul]
  congr 1
  funext z
  rw [inner_smul_right]
  ring

theorem q2004Lam_add_left (φ₁ φ₂ ψ : IntrinsicFiniteModeFock μ e) :
    q2004Lam μ e ε f (φ₁ + φ₂) ψ = q2004Lam μ e ε f φ₁ ψ + q2004Lam μ e ε f φ₂ ψ := by
  unfold q2004Lam
  rw [← integral_add (q2004_integrable_form μ e he ε hε f φ₁ ψ)
    (q2004_integrable_form μ e he ε hε f φ₂ ψ)]
  congr 1
  funext z
  rw [inner_add_left]
  ring

theorem q2004Lam_smul_left (φ ψ : IntrinsicFiniteModeFock μ e) (c : ℂ) :
    q2004Lam μ e ε f (c • φ) ψ = (starRingEnd ℂ) c * q2004Lam μ e ε f φ ψ := by
  unfold q2004Lam
  rw [← integral_const_mul]
  congr 1
  funext z
  rw [inner_smul_left]
  ring

end Form

/-- A closed-set density argument for (semi)linear scalar maps. -/
theorem q2004_ext_of_dense {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (σ : ℂ →+* ℂ) (S : Set E) (hS : (Submodule.span ℂ S).topologicalClosure = ⊤)
    (F G : E → ℂ) (hFa : ∀ x y, F (x + y) = F x + F y) (hGa : ∀ x y, G (x + y) = G x + G y)
    (hFs : ∀ (c : ℂ) x, F (c • x) = σ c * F x) (hGs : ∀ (c : ℂ) x, G (c • x) = σ c * G x)
    (hFc : Continuous F) (hGc : Continuous G) (h : ∀ s ∈ S, F s = G s) : F = G := by
  have hsub : (Submodule.span ℂ S : Set E) ⊆ {x | F x = G x} := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact h x hx
    | zero =>
      have h1 := hFs 0 0
      have h2 := hGs 0 0
      simp only [zero_smul, map_zero, zero_mul] at h1 h2
      exact h1.trans h2.symm
    | add x y _ _ hx hy => exact (hFa x y).trans ((congrArg₂ (· + ·) hx hy).trans (hGa x y).symm)
    | smul c x _ hx => exact (hFs c x).trans ((congrArg (fun t => σ c * t) hx).trans (hGs c x).symm)
  have hcl : IsClosed {x | F x = G x} := isClosed_eq hFc hGc
  funext x
  have hx : x ∈ (Submodule.span ℂ S).topologicalClosure := by rw [hS]; trivial
  have hcl' : ((Submodule.span ℂ S).topologicalClosure : Set E) ⊆ {x | F x = G x} := by
    rw [Submodule.topologicalClosure_coe]
    exact closure_minimal hsub hcl
  exact hcl' hx

/-- Boundedness plus additivity gives continuity of a scalar map. -/
theorem q2004_continuous_of_bound {E : Type*} [NormedAddCommGroup E] (F : E → ℂ)
    (hFa : ∀ x y, F (x + y) = F x + F y) (C : ℝ) (hC : ∀ x, ‖F x‖ ≤ C * ‖x‖) : Continuous F := by
  have := AddMonoidHomClass.continuous_of_bound (AddMonoidHom.mk' F hFa) C hC
  exact this

section Weak
variable {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e) (ε : ℝ) (hε : 0 < ε)
  (f : oneParticleModeSpace μ e)

include he hε

/-- The weak identity on all of Fock(PH): characteristic function through the Husimi
coherent resolution = exp(-eps ‖f‖²/2) times the d-mode Weyl matrix element. -/
theorem q2004_weak_identity (φ ψ : IntrinsicFiniteModeFock μ e) :
    q2004Lam μ e ε (f : Lp ℂ 2 μ) φ ψ =
      Complex.exp (-(ε : ℂ) * (‖(f : Lp ℂ 2 μ)‖ : ℂ) ^ 2 / 2) *
        inner ℂ φ (q2004ModeWeyl μ e ε f ψ) := by
  set c : ℂ := Complex.exp (-(ε : ℂ) * (‖(f : Lp ℂ 2 μ)‖ : ℂ) ^ 2 / 2) with hc
  -- Step 1: φ an exponential vector, ψ arbitrary (linear in ψ).
  have hstep1 : ∀ u : oneParticleModeSpace μ e,
      (fun ψ => q2004Lam μ e ε (f : Lp ℂ 2 μ) (intrinsicModeExponentialVector μ e u) ψ) =
      (fun ψ => c * inner ℂ (intrinsicModeExponentialVector μ e u) (q2004ModeWeyl μ e ε f ψ)) := by
    intro u
    apply q2004_ext_of_dense (RingHom.id ℂ) (Set.range (intrinsicModeExponentialVector μ e))
      (q2004_exponential_total μ e)
    · exact fun x y => q2004Lam_add_right μ e he ε hε _ _ x y
    · exact fun x y => by simp only [map_add, inner_add_right]; ring
    · exact fun c x => q2004Lam_smul_right μ e he ε hε _ _ x c
    · exact fun c' x => by simp only [map_smul, inner_smul_right, RingHom.id_apply]; ring
    · exact q2004_continuous_of_bound _ (fun x y => q2004Lam_add_right μ e he ε hε _ _ x y)
        ‖intrinsicModeExponentialVector μ e u‖ (fun x => by
          have := q2004Lam_bound μ e he ε hε (f : Lp ℂ 2 μ)
            (intrinsicModeExponentialVector μ e u) x
          linarith)
    · exact continuous_const.mul (continuous_const.inner (q2004ModeWeyl μ e ε f).continuous)
    · rintro _ ⟨w, rfl⟩
      exact q2004_weak_exponentials μ e he ε hε f u w
  -- Step 2: ψ arbitrary, φ arbitrary (antilinear in φ).
  have hstep2 : (fun φ => q2004Lam μ e ε (f : Lp ℂ 2 μ) φ ψ) =
      (fun φ => c * inner ℂ φ (q2004ModeWeyl μ e ε f ψ)) := by
    apply q2004_ext_of_dense (starRingEnd ℂ) (Set.range (intrinsicModeExponentialVector μ e))
      (q2004_exponential_total μ e)
    · exact fun x y => q2004Lam_add_left μ e he ε hε _ x y ψ
    · exact fun x y => by simp only [inner_add_left]; ring
    · exact fun c' x => q2004Lam_smul_left μ e he ε hε _ x ψ c'
    · exact fun c' x => by simp only [inner_smul_left]; ring
    · exact q2004_continuous_of_bound _ (fun x y => q2004Lam_add_left μ e he ε hε _ x y ψ)
        ‖ψ‖ (fun x => by
          have := q2004Lam_bound μ e he ε hε (f : Lp ℂ 2 μ) x ψ
          linarith)
    · exact continuous_const.mul (continuous_id.inner continuous_const)
    · rintro _ ⟨u, rfl⟩
      exact congrFun (hstep1 u) ψ
  exact congrFun hstep2 φ

end Weak

end LiebLiniger.FixedPeriod.Quantum
end
