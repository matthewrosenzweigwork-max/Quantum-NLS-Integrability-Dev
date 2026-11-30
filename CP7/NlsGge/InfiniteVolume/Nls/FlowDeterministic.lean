import NlsGge.InfiniteVolume.Nls.Flow

/-! Supporting deterministic identities for the reviewed canonical-domain flow.
These helpers use no canonical law or periodic-flow input. Full NS-04 acceptance
requires independent statement review and the open canonical-law argument.
-/
set_option autoImplicit false
noncomputable section
open NlsGge.InfiniteVolume

namespace NlsGge.InfiniteVolume.Nls

/-- Evaluation of a spacetime shift, on the literal smooth field carrier. -/
theorem evaluate_pathShift_field (t s y θ : ℝ) (u : SmoothNlsPath) :
    evaluate t (pathShift s y θ u) =
      SmoothField.phaseRotate θ (SmoothField.translate y (evaluate (t + s) u)) := by
  apply SmoothField.ext
  rfl

/-- Time-only shift evaluated at zero. -/
theorem evaluate_zero_timeShift (t : ℝ) (u : SmoothNlsPath) :
    evaluate 0 (pathShift t 0 0 u) = evaluate t u := by
  apply SmoothField.ext
  funext x
  change Complex.exp ((0 : ℝ) * Complex.I) * u.toFun (0 + t, x + 0) = _
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, zero_add, add_zero]
  rfl

variable (p a b : ℝ) (hp : 2 < p) (hb : 0 < b) (ha₀ : p / 2 < a) (ha₁ : a < p - 1)

include hp hb ha₀ ha₁ in
/-- The selected inverse path is always a member of the source class. -/
theorem trajectory_mem_of_domain (v : canonicalDomain p a b) :
    trajectory p a b v.val ∈ borelPathClass p a b :=
  (borel_domain_and_trajectory_inverse_noMass p a b hp hb ha₀ ha₁).2.2.2.2.1
    v.val v.property |>.1

/-- Variable-time evaluation composed with the trace-Borel inverse. -/
theorem measurable_flow :
    Measurable (fun z : ℝ × canonicalDomain p a b => flow p a b hp hb ha₀ ha₁ z.1 z.2) := by
  have hT := measurable_subtype_coe.comp (measurable_trajectoryOnDomain p a b hp hb ha₀ ha₁)
  exact (continuous_evaluate.measurable.comp
    (measurable_fst.prodMk (hT.comp measurable_snd))).subtype_mk

/-- The time-zero inverse identity, in the same domain subtype. -/
theorem flow_zero (v : canonicalDomain p a b) : flow p a b hp hb ha₀ ha₁ 0 v = v := by
  apply Subtype.ext
  exact (trajectoryOnDomain_characterization p a b hp hb ha₀ ha₁ v).1

/-- The source's pointwise shift identity for the inverse. -/
theorem trajectory_flow (t : ℝ) (v : canonicalDomain p a b) :
    trajectory p a b (flow p a b hp hb ha₀ ha₁ t v).val =
      pathShift t 0 0 (trajectory p a b v.val) := by
  apply trajectory_eq_of_mem p a b hp hb ha₀ ha₁
  · exact pathShift_mem_borelPathClass p a b t 0 0 _
      (trajectory_mem_of_domain p a b hp hb ha₀ ha₁ v)
  · rw [evaluate_zero_timeShift, flow_val]

/-- Addition in time gives the all-real-time group law. -/
theorem flow_add (s t : ℝ) (v : canonicalDomain p a b) :
    flow p a b hp hb ha₀ ha₁ (s + t) v =
      flow p a b hp hb ha₀ ha₁ s (flow p a b hp hb ha₀ ha₁ t v) := by
  apply Subtype.ext
  rw [flow_val, flow_val, trajectory_flow]
  apply SmoothField.ext
  funext x
  change (trajectory p a b v.val).toFun (s + t, x) =
    Complex.exp ((0 : ℝ) * Complex.I) * (trajectory p a b v.val).toFun (s + t, x + 0)
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, add_zero]

/-- Each orbit is the selected global smooth solution path. -/
theorem flow_orbit_solution (v : canonicalDomain p a b) :
    (∀ t : ℝ, (flow p a b hp hb ha₀ ha₁ t v).val = evaluate t (trajectory p a b v.val)) ∧
    IsSolution (trajectory p a b v.val) :=
  ⟨fun t => flow_val p a b hp hb ha₀ ha₁ t v,
    (trajectory_mem_of_domain p a b hp hb ha₀ ha₁ v).1⟩

/-- Spatial translations and phase rotations preserve the entire domain. -/
theorem spatial_phase_image_domain (y θ : ℝ) :
    (fun v : SmoothLocal => SmoothField.phaseRotate θ (SmoothField.translate y v)) ''
      canonicalDomain p a b = canonicalDomain p a b := by
  apply Set.Subset.antisymm
  · rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨pathShift 0 y θ u, pathShift_mem_borelPathClass p a b 0 y θ u hu, ?_⟩
    simp only [evaluate_pathShift_field, zero_add]
  · rintro _ ⟨u, hu, rfl⟩
    refine ⟨evaluate 0 (pathShift 0 (-y) (-θ) u),
      ⟨pathShift 0 (-y) (-θ) u, pathShift_mem_borelPathClass p a b 0 (-y) (-θ) u hu, rfl⟩, ?_⟩
    change SmoothField.phaseRotate θ (SmoothField.translate y
      (evaluate 0 (pathShift 0 (-y) (-θ) u))) = evaluate 0 u
    rw [← show evaluate 0 (pathShift 0 y θ (pathShift 0 (-y) (-θ) u)) =
      SmoothField.phaseRotate θ (SmoothField.translate y (evaluate 0 (pathShift 0 (-y) (-θ) u))) by
        simp only [evaluate_pathShift_field, zero_add]]
    rw [pathShift_comp]
    simp only [zero_add, add_neg_cancel, pathShift_zero]

include hp hb ha₀ ha₁ in
/-- The inverse transports the spatial-phase operation to the identical path shift. -/
theorem trajectory_spatial_phase (y θ : ℝ) (v : canonicalDomain p a b) :
    trajectory p a b (SmoothField.phaseRotate θ (SmoothField.translate y v.val)) =
      pathShift 0 y θ (trajectory p a b v.val) := by
  apply trajectory_eq_of_mem p a b hp hb ha₀ ha₁
  · exact pathShift_mem_borelPathClass p a b 0 y θ _
      (trajectory_mem_of_domain p a b hp hb ha₀ ha₁ v)
  · rw [evaluate_pathShift_field, zero_add,
      (borel_domain_and_trajectory_inverse_noMass p a b hp hb ha₀ ha₁).2.2.2.2.1 v.val v.property |>.2]

/-- On the same domain, the flow commutes with every spatial-phase operation. -/
theorem flow_spatial_phase (t y θ : ℝ) (v : canonicalDomain p a b) :
    ∃ w : canonicalDomain p a b,
      w.val = SmoothField.phaseRotate θ (SmoothField.translate y v.val) ∧
      (flow p a b hp hb ha₀ ha₁ t w).val =
        SmoothField.phaseRotate θ (SmoothField.translate y (flow p a b hp hb ha₀ ha₁ t v).val) := by
  have hm : SmoothField.phaseRotate θ (SmoothField.translate y v.val) ∈ canonicalDomain p a b := by
    exact (spatial_phase_image_domain p a b y θ).subset
      (Set.mem_image_of_mem _ v.property)
  refine ⟨⟨_, hm⟩, rfl, ?_⟩
  rw [flow_val, trajectory_spatial_phase p a b hp hb ha₀ ha₁, evaluate_pathShift_field,
    add_zero, flow_val]

end NlsGge.InfiniteVolume.Nls
