import NlsGge.Signed.SchurCoordinates

/-! CP7 FP-13 item (2)(a): the finite Schur map `Ψ_S(v) = v + ∑_{n∈S} (q_n(v, v̄) − v_n) e_n` on the `H¹` carrier
(modes outside the finite set `S` unchanged, modes in `S` replaced by the physical Schur coordinate `q_n`), its
coefficient formula, and real analyticity on an open neighbourhood of every closed `H¹` ball `‖v‖ ≤ R` provided every
`n ∈ S` satisfies `C R³ ≤ |n|` (`physical_schur_estimates`). `q_n` is auxiliary, NOT a Birkhoff coordinate. -/
set_option autoImplicit false
noncomputable section
open NlsGge.Schur NlsGge.Pilot NlsGge.SpectralFoundations
namespace NlsGge.Signed.Periodic

/-- The finite Schur map. -/
def schurMap (S : Finset ℤ) (v : SchurH1) : SchurH1 :=
  v + ∑ n ∈ S, (actualSchurQnCanonical38 n (v, actualH1Conj38 v) - (v : ℤ → ℂ) n) • actualH1ModeVector38 n

theorem schurH1_add (x y : SchurH1) (m : ℤ) : ((x + y : SchurH1) : ℤ → ℂ) m = (x : ℤ → ℂ) m + (y : ℤ → ℂ) m := rfl

theorem schurH1_smul (c : ℂ) (x : SchurH1) (m : ℤ) : ((c • x : SchurH1) : ℤ → ℂ) m = c * (x : ℤ → ℂ) m := rfl

theorem schurMap_apply (S : Finset ℤ) (v : SchurH1) (m : ℤ) :
    (schurMap S v : ℤ → ℂ) m =
      if m ∈ S then actualSchurQnCanonical38 m (v, actualH1Conj38 v) else (v : ℤ → ℂ) m := by
  classical
  have hsum : ∀ T : Finset ℤ, ((∑ n ∈ T, (actualSchurQnCanonical38 n (v, actualH1Conj38 v) - (v : ℤ → ℂ) n) •
      actualH1ModeVector38 n : SchurH1) : ℤ → ℂ) m =
      if m ∈ T then actualSchurQnCanonical38 m (v, actualH1Conj38 v) - (v : ℤ → ℂ) m else 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty => rfl
    | insert a T ha ih =>
      rw [Finset.sum_insert ha, schurH1_add, schurH1_smul, ih, actualH1ModeVector38_apply]
      by_cases hma : m = a
      · subst hma
        simp [ha]
      · simp [hma]
  unfold schurMap
  rw [schurH1_add, hsum S]
  by_cases hm : m ∈ S
  · simp [hm]
  · simp [hm]

/-- Coordinate evaluation on `H¹` as a real continuous linear map. -/
def schurCoordCLM (n : ℤ) : SchurH1 →L[ℝ] ℂ := by
  have : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
  let ev : lp (fun _ : ℤ => ℂ) 2 →L[ℂ] ℂ := lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 n
  let iso : SchurH1 →L[ℂ] lp (fun _ : ℤ => ℂ) 2 :=
    (weightedIsometry (sobolevModeWeight (1 : ℝ))).toContinuousLinearEquiv.toContinuousLinearMap
  exact (((Real.sqrt (sobolevModeWeight (1 : ℝ) n) : ℂ)⁻¹) • (ev.comp iso)).restrictScalars ℝ

theorem schurCoordCLM_apply (n : ℤ) (v : SchurH1) : schurCoordCLM n v = (v : ℤ → ℂ) n := by
  change (Real.sqrt (sobolevModeWeight (1 : ℝ) n) : ℂ)⁻¹ *
    ((weightedIsometry (sobolevModeWeight (1 : ℝ))) v) n = _
  rw [weightedIsometry_apply]
  simp only [weightedCoordinates]
  rw [← mul_assoc, inv_mul_cancel₀ (weightSqrt_ne_zero _ n), one_mul]

/-- `c ↦ c • e` as a real continuous linear map `ℂ → H¹`. -/
def schurSmulCLM (e : SchurH1) : ℂ →L[ℝ] SchurH1 :=
  ((LinearMap.toSpanSingleton ℂ SchurH1 e).toContinuousLinearMap).restrictScalars ℝ

theorem schurSmulCLM_apply (e : SchurH1) (c : ℂ) : schurSmulCLM e c = c • e := rfl

theorem schurMap_insert (S : Finset ℤ) (a : ℤ) (ha : a ∉ S) (v : SchurH1) :
    schurMap (insert a S) v = schurMap S v +
      (actualSchurQnCanonical38 a (v, actualH1Conj38 v) - (v : ℤ → ℂ) a) • actualH1ModeVector38 a := by
  classical
  unfold schurMap
  rw [Finset.sum_insert ha]
  abel

/-- Real analyticity of the finite Schur map near every closed `H¹` ball, once every replaced mode is high enough. -/
theorem schurMap_analytic :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → ∀ S : Finset ℤ, (∀ n ∈ S, C * R ^ 3 ≤ |(n : ℝ)|) →
      ∃ U : Set SchurH1, IsOpen U ∧ Metric.closedBall (0 : SchurH1) R ⊆ U ∧
        AnalyticOnNhd ℝ (schurMap S) U := by
  classical
  obtain ⟨C, hC, hB⟩ := physical_schur_estimates
  refine ⟨C, hC, fun R hR S => ?_⟩
  induction S using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨Set.univ, isOpen_univ, Set.subset_univ _, ?_⟩
    have : schurMap (∅ : Finset ℤ) = fun v => v := by funext v; simp [schurMap]
    rw [this]
    exact analyticOnNhd_id
  | insert a S ha ih =>
    intro hS
    obtain ⟨Us, hUs, hsub, hAs⟩ := ih (fun n hn => hS n (Finset.mem_insert_of_mem hn))
    obtain ⟨Ua, hUa, hsuba, hAa⟩ := (hB R hR a (hS a (Finset.mem_insert_self a S))).1
    refine ⟨Us ∩ Ua, hUs.inter hUa, Set.subset_inter hsub hsuba, ?_⟩
    have hfun : schurMap (insert a S) = fun v => schurMap S v +
        schurSmulCLM (actualH1ModeVector38 a)
          (actualSchurQnCanonical38 a (v, actualH1Conj38 v) - schurCoordCLM a v) := by
      funext v
      rw [schurMap_insert S a ha, schurSmulCLM_apply, schurCoordCLM_apply]
    rw [hfun]
    intro v hv
    have h1 : AnalyticAt ℝ (schurMap S) v := hAs v hv.1
    have h2 : AnalyticAt ℝ (fun v : SchurH1 => actualSchurQnCanonical38 a (v, actualH1Conj38 v)) v := hAa v hv.2
    have h3 : AnalyticAt ℝ (fun v : SchurH1 => schurCoordCLM a v) v := (schurCoordCLM a).analyticAt v
    have h4 : AnalyticAt ℝ (fun v : SchurH1 => actualSchurQnCanonical38 a (v, actualH1Conj38 v) - schurCoordCLM a v) v :=
      h2.sub h3
    exact h1.add ((schurSmulCLM (actualH1ModeVector38 a)).analyticAt _ |>.comp h4)

end NlsGge.Signed.Periodic
