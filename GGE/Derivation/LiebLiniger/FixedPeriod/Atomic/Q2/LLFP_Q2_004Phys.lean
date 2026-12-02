import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_004Factor
import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_004Sesq

/-! LLFP-Q2-004, step 14: for every `ψ` in the `N`-particle sector,
`<ψ, (B^K)_phys ψ> = <ψ, B_ε(f) ψ>`, i.e. the Q2-001 physical mode observable of the d-mode
Weyl operator is the diagonal sector block of the accepted physical `exponentialWeyl`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped TensorProduct InnerProductSpace ComplexConjugate BigOperators
namespace LiebLiniger.FixedPeriod.Quantum
variable {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] [IsFiniteMeasure μ]

private instance q2004PhysNormedSpace {d : ℕ} (e : Fin d → Lp ℂ 2 μ) :
    NormedSpace ℂ (IntrinsicFiniteModeFock μ e) := inferInstance

private instance q2004PhysInnerProduct {d : ℕ} (e : Fin d → Lp ℂ 2 μ) :
    InnerProductSpace ℂ (IntrinsicFiniteModeFock μ e) := inferInstance

/-- Pure powers `E_N(u)` are total in the `N`-particle sector. -/
theorem q2004_pure_total (N : ℕ) :
    (Submodule.span ℂ (Set.range (exponentialSector μ N))).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro ζ hζ
  have hp (u : Lp ℂ 2 μ) : inner ℂ ζ (exponentialSector μ N u) = 0 :=
    (Submodule.span ℂ (Set.range (exponentialSector μ N))).inner_left_of_mem_orthogonal
      (Submodule.subset_span ⟨u, rfl⟩) hζ
  have hall : ∀ u : Lp ℂ 2 μ, inner ℂ (lp.single (E := fun n : ℕ => SymmetricSector μ n) 2 N ζ)
      (exponentialVector μ u) = 0 := by
    intro u
    rw [lp.inner_single_left]
    exact hp u
  have hmem : lp.single (E := fun n : ℕ => SymmetricSector μ n) 2 N ζ ∈
      (Submodule.span ℂ (Set.range (exponentialVector μ)))ᗮ := by
    rw [Submodule.mem_orthogonal']
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, rfl⟩ := hx
      exact hall u
    | zero => exact inner_zero_right _
    | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_right, hx, mul_zero]
  have h0 : lp.single (E := fun n : ℕ => SymmetricSector μ n) 2 N ζ = 0 := by
    have hbot := (Submodule.topologicalClosure_eq_top_iff).mp (exponentialVector_total μ)
    rw [hbot] at hmem
    exact hmem
  have := congrArg (fun w : FockSpace μ => w N) h0
  simpa using this

/-- Both sectors-forms agree: the Q2-001 physical mode observable of the d-mode Weyl operator is
the `N`-th diagonal sector block of the physical `exponentialWeyl`. -/
theorem q2004_physical_sesq_eq {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (ε : ℝ) (hε : 0 ≤ ε)
    (f : oneParticleModeSpace μ e) (N : ℕ) (ζ' ζ : SymmetricSector μ N) :
    inner ℂ ζ' (physicalFixedNModeObservable μ e N (q2004ModeWeyl μ e ε f) ζ) =
      inner ℂ (lp.single (E := fun n : ℕ => SymmetricSector μ n) 2 N ζ')
        (exponentialWeyl μ ε (f : Lp ℂ 2 μ)
          (lp.single (E := fun n : ℕ => SymmetricSector μ n) 2 N ζ)) := by
  classical
  haveI := oneParticleModeSpace_hasOrthogonalProjection μ e
  let S2 := physicalFixedNModeObservable μ e N (q2004ModeWeyl μ e ε f)
  let S1 : SymmetricSector μ N →L[ℂ] SymmetricSector μ N :=
    (lp.evalCLM ℂ (fun n : ℕ => SymmetricSector μ n) 2 N).comp
      ((exponentialWeyl μ ε (f : Lp ℂ 2 μ)).comp
        (lp.singleContinuousLinearMap ℂ (fun n : ℕ => SymmetricSector μ n) 2 N))
  have hS1 : ∀ ζ' ζ : SymmetricSector μ N,
      inner ℂ (lp.single (E := fun n : ℕ => SymmetricSector μ n) 2 N ζ')
        (exponentialWeyl μ ε (f : Lp ℂ 2 μ)
          (lp.single (E := fun n : ℕ => SymmetricSector μ n) 2 N ζ)) = inner ℂ ζ' (S1 ζ) := by
    intro ζ' ζ
    rw [lp.inner_single_left]
    rfl
  -- pure powers
  have hpure : ∀ u' u : Lp ℂ 2 μ, inner ℂ (exponentialSector μ N u') (S2 (exponentialSector μ N u)) =
      inner ℂ (exponentialSector μ N u') (S1 (exponentialSector μ N u)) := by
    intro u' u
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.exists_add_mem_mem_orthogonal
      (K := oneParticleModeSpace μ e) u
    obtain ⟨p', hp', q', hq', rfl⟩ := Submodule.exists_add_mem_mem_orthogonal
      (K := oneParticleModeSpace μ e) u'
    rw [← hS1]
    exact q2004_pure_pairing_pq μ e N ε hε f ⟨p', hp'⟩ ⟨p, hp⟩ ⟨q', hq'⟩ ⟨q, hq⟩
  have hlin : ∀ (T : SymmetricSector μ N →L[ℂ] SymmetricSector μ N) (ζ' : SymmetricSector μ N),
      Continuous (fun ζ => inner ℂ ζ' (T ζ)) :=
    fun T ζ' => continuous_const.inner T.continuous
  have hanti : ∀ (T : SymmetricSector μ N →L[ℂ] SymmetricSector μ N) (ζ : SymmetricSector μ N),
      Continuous (fun ζ' => inner ℂ ζ' (T ζ)) :=
    fun T ζ => continuous_id.inner continuous_const
  have step1 : ∀ u' : Lp ℂ 2 μ, ∀ ζ : SymmetricSector μ N,
      inner ℂ (exponentialSector μ N u') (S2 ζ) = inner ℂ (exponentialSector μ N u') (S1 ζ) := by
    intro u'
    refine congrFun (q2004_ext_of_dense (RingHom.id ℂ) (Set.range (exponentialSector μ N))
      (q2004_pure_total μ N) (fun ζ => inner ℂ (exponentialSector μ N u') (S2 ζ))
      (fun ζ => inner ℂ (exponentialSector μ N u') (S1 ζ)) ?_ ?_ ?_ ?_ (hlin S2 _) (hlin S1 _) ?_)
    · intro x y; rw [map_add, inner_add_right]
    · intro x y; rw [map_add, inner_add_right]
    · intro c x; rw [map_smul]; exact inner_smul_right (𝕜 := ℂ) (exponentialSector μ N u') (S2 x) c
    · intro c x; rw [map_smul]; exact inner_smul_right (𝕜 := ℂ) (exponentialSector μ N u') (S1 x) c
    · rintro _ ⟨u, rfl⟩
      exact hpure u' u
  have step2 : ∀ ζ' ζ : SymmetricSector μ N, inner ℂ ζ' (S2 ζ) = inner ℂ ζ' (S1 ζ) := by
    intro ζ' ζ
    refine congrFun (q2004_ext_of_dense (starRingEnd ℂ) (Set.range (exponentialSector μ N))
      (q2004_pure_total μ N) (fun ζ' => inner ℂ ζ' (S2 ζ)) (fun ζ' => inner ℂ ζ' (S1 ζ))
      ?_ ?_ ?_ ?_ (hanti S2 _) (hanti S1 _) ?_) ζ'
    · intro x y; rw [inner_add_left]
    · intro x y; rw [inner_add_left]
    · intro c x; exact inner_smul_left (𝕜 := ℂ) x (S2 ζ) c
    · intro c x; exact inner_smul_left (𝕜 := ℂ) x (S1 ζ) c
    · rintro _ ⟨u', rfl⟩
      exact step1 u' ζ
  rw [hS1]
  exact step2 ζ' ζ


end LiebLiniger.FixedPeriod.Quantum
end
