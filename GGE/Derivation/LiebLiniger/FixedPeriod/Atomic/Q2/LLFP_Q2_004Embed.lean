import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_003PhysDensityH
import LiebLiniger.FixedPeriod.Quantum.WeylUnitary

/-! LLFP-Q2-004, step 2: the d-mode Fock space Fock(PH) as a closed subspace of the
physical Fock space, the d-mode Weyl operator as the compression of the accepted
physical `exponentialWeyl` to it, its coherent action, totality of the d-mode
exponential vectors, and invariance of Fock(PH) under B_eps(f), f in PH. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace LiebLiniger.FixedPeriod.Quantum
variable {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] [IsFiniteMeasure μ]

private instance q2004NormedSpace {d : ℕ} (e : Fin d → Lp ℂ 2 μ) :
    NormedSpace ℂ (IntrinsicFiniteModeFock μ e) := inferInstance

private instance q2004InnerProduct {d : ℕ} (e : Fin d → Lp ℂ 2 μ) :
    InnerProductSpace ℂ (IntrinsicFiniteModeFock μ e) := inferInstance

private instance q2004Complete {d : ℕ} (e : Fin d → Lp ℂ 2 μ) :
    CompleteSpace (IntrinsicFiniteModeFock μ e) := inferInstance

theorem q2004_memℓp {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (x : IntrinsicFiniteModeFock μ e) :
    Memℓp (fun n : ℕ => ((x n : symmetricSubspace μ (oneParticleModeSpace μ e) n) :
      SymmetricSector μ n)) 2 := by
  have h2 : 0 < (2 : ENNReal).toReal := by norm_num
  have h := lp.memℓp x
  rw [memℓp_gen_iff h2] at h ⊢
  exact h

/-- sector-wise inclusion Fock(PH) → Fock(H), as a plain function. -/
def q2004InclFun {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (x : IntrinsicFiniteModeFock μ e) :
    FockSpace μ :=
  ⟨fun n => ((x n : symmetricSubspace μ (oneParticleModeSpace μ e) n) :
      SymmetricSector μ n), q2004_memℓp μ e x⟩

theorem q2004InclFun_apply {d : ℕ} (e : Fin d → Lp ℂ 2 μ)
    (x : IntrinsicFiniteModeFock μ e) (n : ℕ) :
    q2004InclFun μ e x n = (x n : SymmetricSector μ n) := rfl

theorem q2004InclFun_norm {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (x : IntrinsicFiniteModeFock μ e) :
    ‖q2004InclFun μ e x‖ = ‖x‖ := by
  have h2 : 0 < (2 : ENNReal).toReal := by norm_num
  rw [lp.norm_eq_tsum_rpow h2, lp.norm_eq_tsum_rpow h2]
  rfl

def q2004Inclusion {d : ℕ} (e : Fin d → Lp ℂ 2 μ) :
    IntrinsicFiniteModeFock μ e →ₗᵢ[ℂ] FockSpace μ where
  toFun := q2004InclFun μ e
  map_add' x y := by
    apply lp.ext
    funext n
    rfl
  map_smul' c x := by
    apply lp.ext
    funext n
    rfl
  norm_map' := q2004InclFun_norm μ e

theorem q2004Inclusion_apply {d : ℕ} (e : Fin d → Lp ℂ 2 μ)
    (x : IntrinsicFiniteModeFock μ e) (n : ℕ) :
    q2004Inclusion μ e x n = (x n : SymmetricSector μ n) := rfl

theorem q2004Inclusion_exponential {d : ℕ} (e : Fin d → Lp ℂ 2 μ)
    (u : oneParticleModeSpace μ e) :
    q2004Inclusion μ e (intrinsicModeExponentialVector μ e u) =
      exponentialVector μ (u : Lp ℂ 2 μ) := by
  apply lp.ext
  funext n
  rfl


theorem q2004_exponential_smul {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (n : ℕ) (z : ℂ)
    (u : oneParticleModeSpace μ e) :
    exponentialInSymmetricSubspace μ (oneParticleModeSpace μ e) n (z • u) =
      z ^ n • exponentialInSymmetricSubspace μ (oneParticleModeSpace μ e) n u := by
  apply Subtype.ext
  change exponentialSector μ n (z • (u : Lp ℂ 2 μ)) = z ^ n • exponentialSector μ n (u : Lp ℂ 2 μ)
  exact exponentialSector_smul μ n z _

/-- Each coherent pairing along a complex line is its sector power series. -/
theorem q2004_hasSum_inner_exponential_smul {d : ℕ} (e : Fin d → Lp ℂ 2 μ)
    (φ : IntrinsicFiniteModeFock μ e) (u : oneParticleModeSpace μ e) (z : ℂ) :
    HasSum (fun n : ℕ => z ^ n *
        inner ℂ (φ n) (exponentialInSymmetricSubspace μ (oneParticleModeSpace μ e) n u))
      (inner ℂ φ (intrinsicModeExponentialVector μ e (z • u))) := by
  have h := lp.hasSum_inner (𝕜 := ℂ) φ (intrinsicModeExponentialVector μ e (z • u))
  have hterm : (fun n : ℕ => inner ℂ (φ n)
        (intrinsicModeExponentialVector μ e (z • u) n)) =
      (fun n : ℕ => z ^ n *
        inner ℂ (φ n) (exponentialInSymmetricSubspace μ (oneParticleModeSpace μ e) n u)) := by
    funext n
    rw [intrinsicModeExponentialVector_apply, q2004_exponential_smul, inner_smul_right]
  rw [← hterm]
  exact h

/-- Orthogonality to all d-mode exponentials kills every sector coefficient. -/
theorem q2004_exponential_orthogonal_coeff {d : ℕ} (e : Fin d → Lp ℂ 2 μ)
    (φ : IntrinsicFiniteModeFock μ e)
    (hφ : ∀ u : oneParticleModeSpace μ e, inner ℂ φ (intrinsicModeExponentialVector μ e u) = 0)
    (u : oneParticleModeSpace μ e) (n : ℕ) :
    inner ℂ (φ n) (exponentialInSymmetricSubspace μ (oneParticleModeSpace μ e) n u) = 0 := by
  let c : ℕ → ℂ := fun k => inner ℂ (φ k)
    (exponentialInSymmetricSubspace μ (oneParticleModeSpace μ e) k u)
  have ha : HasFPowerSeriesAt
      (fun z : ℂ => inner ℂ φ (intrinsicModeExponentialVector μ e (z • u)))
      (FormalMultilinearSeries.ofScalars ℂ c) 0 := by
    apply hasFPowerSeriesAt_iff.mpr
    exact Filter.Eventually.of_forall fun z => by
      simpa only [zero_add, FormalMultilinearSeries.coeff_ofScalars,
        smul_eq_mul, c] using q2004_hasSum_inner_exponential_smul μ e φ u z
  have hfun : (fun z : ℂ => inner ℂ φ (intrinsicModeExponentialVector μ e (z • u))) = 0 := by
    funext z
    exact hφ (z • u)
  rw [hfun] at ha
  have hc : c = 0 :=
    (FormalMultilinearSeries.ofScalars_series_eq_zero (E := ℂ)).mp ha.eq_zero
  exact congrFun hc n

omit [IsFiniteMeasure μ] in
/-- A symmetric-subspace vector orthogonal to all pure powers of vectors of K vanishes. -/
theorem q2004_sector_zero_of_pure_orthogonal (K : Submodule ℂ (Lp ℂ 2 μ)) (n : ℕ)
    (x : symmetricSubspace μ K n)
    (h : ∀ u : K, inner ℂ x (pureSymmetricInSubspace μ K n u) = 0) : x = 0 := by
  let S : Submodule ℂ (SymmetricSector μ n) :=
    Submodule.span ℂ (Set.range (fun u : K => pureSymmetricTensor μ n (u : Lp ℂ 2 μ)))
  have hmemS : (x : SymmetricSector μ n) ∈ Sᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    induction hv using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨u, rfl⟩ := hy
      exact inner_eq_zero_symm.mp (h u)
    | zero => exact inner_zero_left _
    | add y z _ _ hy hz => rw [inner_add_left, hy, hz, add_zero]
    | smul c y _ hy => rw [inner_smul_left, hy, mul_zero]
  have hclos : (x : SymmetricSector μ n) ∈ Sᗮᗮ := by
    have hle : symmetricSubspace μ K n ≤ Sᗮᗮ := by
      rw [Submodule.orthogonal_orthogonal_eq_closure]
      exact (symmetricSubspace_eq_purePowerSpan μ K n).le
    exact hle x.property
  have h0 : inner ℂ (x : SymmetricSector μ n) (x : SymmetricSector μ n) = 0 :=
    (Submodule.mem_orthogonal _ _).mp hclos _ hmemS
  exact Subtype.ext (inner_self_eq_zero.mp h0)

/-- Totality of the d-mode exponential vectors in Fock(PH). -/
theorem q2004_exponential_total {d : ℕ} (e : Fin d → Lp ℂ 2 μ) :
    (Submodule.span ℂ (Set.range (intrinsicModeExponentialVector μ e))).topologicalClosure =
      ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro φ hφ
  have hp (u : oneParticleModeSpace μ e) :
      inner ℂ φ (intrinsicModeExponentialVector μ e u) = 0 :=
    (Submodule.span ℂ (Set.range (intrinsicModeExponentialVector μ e))).inner_left_of_mem_orthogonal
      (Submodule.subset_span ⟨u, rfl⟩) hφ
  apply lp.ext
  funext n
  apply q2004_sector_zero_of_pure_orthogonal μ (oneParticleModeSpace μ e) n
  intro u
  have hc := q2004_exponential_orthogonal_coeff μ e φ hp u n
  change inner ℂ (φ n) ((factorialWeight n : ℂ) •
    pureSymmetricInSubspace μ (oneParticleModeSpace μ e) n u) = 0 at hc
  rw [inner_smul_right] at hc
  have hw : (factorialWeight n : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    exact inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (by exact_mod_cast n.factorial_pos)))
  exact (mul_eq_zero.mp hc).resolve_left hw

/-- The d-mode Weyl operator B_eps(f), f in PH: the compression to Fock(PH) of the accepted
physical Weyl operator `exponentialWeyl` (Q0-003/004/005) on the physical Fock space. -/
def q2004ModeWeyl {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (ε : ℝ) (f : oneParticleModeSpace μ e) :
    IntrinsicFiniteModeFock μ e →L[ℂ] IntrinsicFiniteModeFock μ e :=
  (ContinuousLinearMap.adjoint (q2004Inclusion μ e).toContinuousLinearMap).comp
    ((exponentialWeyl μ ε (f : Lp ℂ 2 μ)).comp (q2004Inclusion μ e).toContinuousLinearMap)

theorem q2004ModeWeyl_inner {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (ε : ℝ)
    (f : oneParticleModeSpace μ e) (x y : IntrinsicFiniteModeFock μ e) :
    inner ℂ x (q2004ModeWeyl μ e ε f y) =
      inner ℂ (q2004Inclusion μ e x) (exponentialWeyl μ ε (f : Lp ℂ 2 μ) (q2004Inclusion μ e y)) := by
  unfold q2004ModeWeyl
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  rfl

theorem q2004Inclusion_adjoint_comp {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (x : IntrinsicFiniteModeFock μ e) :
    ContinuousLinearMap.adjoint (q2004Inclusion μ e).toContinuousLinearMap
      (q2004Inclusion μ e x) = x := by
  apply ext_inner_left ℂ
  intro z
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact (q2004Inclusion μ e).inner_map_map z x

theorem q2004Inclusion_adjoint_smul {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (c : ℂ)
    (x : IntrinsicFiniteModeFock μ e) :
    ContinuousLinearMap.adjoint (q2004Inclusion μ e).toContinuousLinearMap
      (c • q2004Inclusion μ e x) = c • x := by
  rw [ContinuousLinearMap.map_smul, q2004Inclusion_adjoint_comp]

/-- Coherent action of the d-mode Weyl operator on d-mode exponential vectors. -/
theorem q2004ModeWeyl_exponential {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (ε : ℝ) (hε : 0 ≤ ε)
    (f w : oneParticleModeSpace μ e) :
    q2004ModeWeyl μ e ε f (intrinsicModeExponentialVector μ e w) =
      Complex.exp (-(ε : ℂ) * (‖(f : Lp ℂ 2 μ)‖ : ℂ) ^ 2 / 2 +
          Complex.I * (Real.sqrt ε : ℂ) * inner ℂ (f : Lp ℂ 2 μ) (w : Lp ℂ 2 μ)) •
        intrinsicModeExponentialVector μ e (w + (Complex.I * (Real.sqrt ε : ℂ)) • f) := by
  have h1 : q2004ModeWeyl μ e ε f (intrinsicModeExponentialVector μ e w) =
      ContinuousLinearMap.adjoint (q2004Inclusion μ e).toContinuousLinearMap
        (exponentialWeyl μ ε (f : Lp ℂ 2 μ) (exponentialVector μ (w : Lp ℂ 2 μ))) := by
    unfold q2004ModeWeyl
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      q2004Inclusion_exponential]
  have h : exponentialVector μ ((w : Lp ℂ 2 μ) + (Complex.I * (Real.sqrt ε : ℂ)) • (f : Lp ℂ 2 μ)) =
      q2004Inclusion μ e (intrinsicModeExponentialVector μ e (w + (Complex.I * (Real.sqrt ε : ℂ)) • f)) := by
    have h0 := (q2004Inclusion_exponential μ e (w + (Complex.I * (Real.sqrt ε : ℂ)) • f)).symm
    simpa only [Submodule.coe_add, Submodule.coe_smul] using h0
  have h2 := exponentialWeyl_exponentialVector μ ε hε (f : Lp ℂ 2 μ) (w : Lp ℂ 2 μ)
  refine h1.trans ?_
  refine (congrArg (fun v => ContinuousLinearMap.adjoint (q2004Inclusion μ e).toContinuousLinearMap v) h2).trans ?_
  refine (congrArg (fun v => ContinuousLinearMap.adjoint (q2004Inclusion μ e).toContinuousLinearMap
    (Complex.exp (-(ε : ℂ) * (‖(f : Lp ℂ 2 μ)‖ : ℂ) ^ 2 / 2 +
      Complex.I * (Real.sqrt ε : ℂ) * inner ℂ (f : Lp ℂ 2 μ) (w : Lp ℂ 2 μ)) • v)) h).trans ?_
  exact q2004Inclusion_adjoint_smul μ e _ _

/-- The d-mode Weyl operator is the unique bounded extension of its coherent action. -/
theorem q2004ModeWeyl_unique {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (ε : ℝ) (hε : 0 ≤ ε)
    (f : oneParticleModeSpace μ e) (T : IntrinsicFiniteModeFock μ e →L[ℂ] IntrinsicFiniteModeFock μ e)
    (hT : ∀ w : oneParticleModeSpace μ e, T (intrinsicModeExponentialVector μ e w) =
      Complex.exp (-(ε : ℂ) * (‖(f : Lp ℂ 2 μ)‖ : ℂ) ^ 2 / 2 +
          Complex.I * (Real.sqrt ε : ℂ) * inner ℂ (f : Lp ℂ 2 μ) (w : Lp ℂ 2 μ)) •
        intrinsicModeExponentialVector μ e (w + (Complex.I * (Real.sqrt ε : ℂ)) • f)) :
    T = q2004ModeWeyl μ e ε f := by
  apply ContinuousLinearMap.ext_on
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr (q2004_exponential_total μ e))
  rintro _ ⟨w, rfl⟩
  rw [hT, q2004ModeWeyl_exponential μ e ε hε]

/-- Fock(PH) is invariant under the physical B_eps(f), f in PH, and the d-mode Weyl operator is
the restriction of the physical one. -/
theorem q2004_inclusion_intertwines {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (ε : ℝ) (hε : 0 ≤ ε)
    (f : oneParticleModeSpace μ e) (x : IntrinsicFiniteModeFock μ e) :
    q2004Inclusion μ e (q2004ModeWeyl μ e ε f x) =
      exponentialWeyl μ ε (f : Lp ℂ 2 μ) (q2004Inclusion μ e x) := by
  have h : (q2004Inclusion μ e).toContinuousLinearMap.comp (q2004ModeWeyl μ e ε f) =
      (exponentialWeyl μ ε (f : Lp ℂ 2 μ)).comp (q2004Inclusion μ e).toContinuousLinearMap := by
    apply ContinuousLinearMap.ext_on
      (Submodule.dense_iff_topologicalClosure_eq_top.mpr (q2004_exponential_total μ e))
    rintro _ ⟨w, rfl⟩
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]
    rw [q2004ModeWeyl_exponential μ e ε hε, map_smul, q2004Inclusion_exponential,
      q2004Inclusion_exponential, exponentialWeyl_exponentialVector μ ε hε]
    rfl
  exact congrArg (fun T => T x) h

end LiebLiniger.FixedPeriod.Quantum
end
