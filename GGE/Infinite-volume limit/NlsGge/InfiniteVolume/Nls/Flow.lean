import NlsGge.InfiniteVolume.Nls.DomainInverse

/-! # The canonical-domain NLS inverse and flow

CP7 DEF-NS-FLOW; exact declarations reviewed by Terra in round 58.
-/
set_option autoImplicit false
noncomputable section
open NlsGge.InfiniteVolume

namespace NlsGge.InfiniteVolume.Nls

/-- The time-zero restriction has exactly one class preimage at every domain point. -/
theorem existsUnique_classPath_at_zero
    (p a b : ℝ) (hp : 2 < p) (hb : 0 < b) (ha₀ : p / 2 < a) (ha₁ : a < p - 1)
    (v : canonicalDomain p a b) :
    ∃! u : borelPathClass p a b, evaluate 0 u.val = v.val := by
  obtain ⟨-, hinj, -, -, hv, -⟩ :=
    borel_domain_and_trajectory_inverse_noMass p a b hp hb ha₀ ha₁
  refine ⟨⟨trajectory p a b v.val, (hv v.val v.property).1⟩,
    (hv v.val v.property).2, ?_⟩
  intro u hu
  apply Subtype.ext
  exact hinj u.property (hv v.val v.property).1
    (hu.trans (hv v.val v.property).2.symm)

/-- Ψ on D, chosen from the proved unique class preimage. No off-domain branch. -/
def trajectoryOnDomain
    (p a b : ℝ) (hp : 2 < p) (hb : 0 < b) (ha₀ : p / 2 < a) (ha₁ : a < p - 1)
    (v : canonicalDomain p a b) : borelPathClass p a b :=
  Classical.choose (existsUnique_classPath_at_zero p a b hp hb ha₀ ha₁ v)

/-- Full unique-preimage characterization of the domain-valued inverse. -/
theorem trajectoryOnDomain_characterization
    (p a b : ℝ) (hp : 2 < p) (hb : 0 < b) (ha₀ : p / 2 < a) (ha₁ : a < p - 1)
    (v : canonicalDomain p a b) :
    evaluate 0 (trajectoryOnDomain p a b hp hb ha₀ ha₁ v).val = v.val ∧
    ∀ u : borelPathClass p a b, evaluate 0 u.val = v.val →
      u = trajectoryOnDomain p a b hp hb ha₀ ha₁ v :=
  Classical.choose_spec (existsUnique_classPath_at_zero p a b hp hb ha₀ ha₁ v)

/-- The subtype inverse is the restriction of the already admitted inverse. -/
theorem trajectoryOnDomain_eq_trajectory
    (p a b : ℝ) (hp : 2 < p) (hb : 0 < b) (ha₀ : p / 2 < a) (ha₁ : a < p - 1)
    (v : canonicalDomain p a b) :
    (trajectoryOnDomain p a b hp hb ha₀ ha₁ v).val = trajectory p a b v.val := by
  exact (trajectory_eq_of_mem p a b hp hb ha₀ ha₁ _
    (trajectoryOnDomain p a b hp hb ha₀ ha₁ v).property _
    (trajectoryOnDomain_characterization p a b hp hb ha₀ ha₁ v).1).symm

/-- The other inverse identity, on the entire source path class. -/
theorem trajectoryOnDomain_evaluate_zero
    (p a b : ℝ) (hp : 2 < p) (hb : 0 < b) (ha₀ : p / 2 < a) (ha₁ : a < p - 1)
    (u : borelPathClass p a b) :
    trajectoryOnDomain p a b hp hb ha₀ ha₁
      ⟨evaluate 0 u.val, u.val, u.property, rfl⟩ = u := by
  apply Subtype.ext
  rw [trajectoryOnDomain_eq_trajectory]
  exact trajectory_eq_of_mem p a b hp hb ha₀ ha₁ u.val u.property _ rfl

/-- Trace-Borel measurability of precisely this subtype inverse. -/
theorem measurable_trajectoryOnDomain
    (p a b : ℝ) (hp : 2 < p) (hb : 0 < b) (ha₀ : p / 2 < a) (ha₁ : a < p - 1) :
    Measurable (trajectoryOnDomain p a b hp hb ha₀ ha₁) := by
  have he : (fun v : canonicalDomain p a b =>
      (trajectoryOnDomain p a b hp hb ha₀ ha₁ v).val) =
      fun v : canonicalDomain p a b => trajectory p a b v.val := by
    funext v
    exact trajectoryOnDomain_eq_trajectory p a b hp hb ha₀ ha₁ v
  have hm := (borel_domain_and_trajectory_inverse_noMass p a b hp hb ha₀ ha₁).2.2.2.1
  rw [← he] at hm
  exact hm.subtype_mk

/-- NS-04's literal range argument: e_t u = e_0(T_t u), with T_t u in the class. -/
theorem evaluate_trajectoryOnDomain_mem_domain
    (p a b : ℝ) (hp : 2 < p) (hb : 0 < b) (ha₀ : p / 2 < a) (ha₁ : a < p - 1)
    (t : ℝ) (v : canonicalDomain p a b) :
    evaluate t (trajectoryOnDomain p a b hp hb ha₀ ha₁ v).val ∈ canonicalDomain p a b := by
  let u := trajectoryOnDomain p a b hp hb ha₀ ha₁ v
  have hshift : pathShift t 0 0 u.val ∈ borelPathClass p a b := by
    have h := Set.mem_image_of_mem (pathShift t 0 0) u.property
    rw [(measurableSet_canonicalPathClass_and_shift_invariant p a b hp hb ha₀ ha₁).2.2.1 t 0 0] at h
    exact h
  refine ⟨pathShift t 0 0 u.val, hshift, ?_⟩
  apply SmoothField.ext
  funext x
  change Complex.exp ((0 : ℝ) * Complex.I) * u.val.toFun (0 + t, x + 0) =
    u.val.toFun (t, x)
  simp

/-- Φ_t(v) = e_t(Ψ(v)), with exactly the same domain as codomain. -/
def flow
    (p a b : ℝ) (hp : 2 < p) (hb : 0 < b) (ha₀ : p / 2 < a) (ha₁ : a < p - 1)
    (t : ℝ) (v : canonicalDomain p a b) : canonicalDomain p a b :=
  ⟨evaluate t (trajectoryOnDomain p a b hp hb ha₀ ha₁ v).val,
    evaluate_trajectoryOnDomain_mem_domain p a b hp hb ha₀ ha₁ t v⟩

/-- Exact defining formula using the admitted Ψ on domain points only. -/
theorem flow_val
    (p a b : ℝ) (hp : 2 < p) (hb : 0 < b) (ha₀ : p / 2 < a) (ha₁ : a < p - 1)
    (t : ℝ) (v : canonicalDomain p a b) :
    (flow p a b hp hb ha₀ ha₁ t v).val = evaluate t (trajectory p a b v.val) := by
  change evaluate t (trajectoryOnDomain p a b hp hb ha₀ ha₁ v).val = _
  rw [trajectoryOnDomain_eq_trajectory]

end NlsGge.InfiniteVolume.Nls
