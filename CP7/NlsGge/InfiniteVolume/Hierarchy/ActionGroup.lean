import NlsGge.InfiniteVolume.Hierarchy.Action
import NlsGge.InfiniteVolume.Hierarchy.DomainInverse

/-!
# `thm:HI-04` — commuting finite-support Borel action (hard-chain, round 78)


`NlsGge.InfiniteVolume.Hierarchy.action_group_commute_and_solve`, module 176.  Proof by the source route: the inverse
identities of HI-03 (`trajectory_evaluateZero`), the shift group laws (HI-11), the deterministic invariance (HI-12),
compatibility (`Φ_h v = (𝒯 v)_n(h_0..h_n, ·)` for `h` supported in `0..n`), and `𝒯 ∘ τ_y = Θ_{0,y} ∘ 𝒯`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped NNReal ContDiff

namespace NlsGge.InfiniteVolume.Hierarchy

open NlsGge.InfiniteVolume

variable (c : ℕ → ℝ≥0) (cminus cplus : ℝ) (hcm : 0 < cminus)
  (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) (aH : ℝ) (haH : 2 < aH)

/-- `𝒯(Φ_h v) = Θ_{h,0} 𝒯(v)` -/
theorem trajectory_action (h : FiniteTimes) (v : canonicalDomain c aH) :
    trajectory c cminus cplus hcm hc aH haH (action c cminus cplus hcm hc aH haH h v) =
      shift h 0 (trajectory c cminus cplus hcm hc aH haH v) :=
  trajectory_evaluateZero c cminus cplus hcm hc aH haH _
    (shift_mem_canonicalPathClass c aH h 0 (trajectory_mem c cminus cplus hcm hc aH haH v))

theorem action_zero (v : canonicalDomain c aH) : action c cminus cplus hcm hc aH haH 0 v = v := by
  apply Subtype.ext
  show evaluateZero (shift 0 0 (trajectory c cminus cplus hcm hc aH haH v)) = v.val
  rw [shift_zero, evaluateZero_trajectory]

theorem action_add (h k : FiniteTimes) (v : canonicalDomain c aH) :
    action c cminus cplus hcm hc aH haH (h + k) v =
      action c cminus cplus hcm hc aH haH h (action c cminus cplus hcm hc aH haH k v) := by
  apply Subtype.ext
  show evaluateZero (shift (h + k) 0 (trajectory c cminus cplus hcm hc aH haH v)) =
    evaluateZero (shift h 0 (trajectory c cminus cplus hcm hc aH haH (action c cminus cplus hcm hc aH haH k v)))
  rw [trajectory_action, shift_comp, add_zero]

theorem measurable_action :
    Measurable (fun p : FiniteTimes × canonicalDomain c aH => action c cminus cplus hcm hc aH haH p.1 p.2) := by
  have hT : Measurable (trajectory c cminus cplus hcm hc aH haH) :=
    (borel_domain_and_trajectory_inverse_noMass c cminus cplus hcm hc aH haH).2.2.2.1
  have h1 : Measurable (fun p : FiniteTimes × canonicalDomain c aH =>
      (((p.1, (0 : ℝ)) : FiniteTimes × ℝ), trajectory c cminus cplus hcm hc aH haH p.2)) :=
    (measurable_fst.prodMk measurable_const).prodMk (hT.comp measurable_snd)
  have h2 : Measurable (fun p : FiniteTimes × canonicalDomain c aH =>
      shift p.1 0 (trajectory c cminus cplus hcm hc aH haH p.2)) := by
    have h := measurable_shift.comp h1
    simpa only [Function.comp_def] using h
  have h3 : Measurable (fun p : FiniteTimes × canonicalDomain c aH =>
      evaluateZero (shift p.1 0 (trajectory c cminus cplus hcm hc aH haH p.2))) := by
    have h := continuous_evaluateZero.measurable.comp h2
    simpa only [Function.comp_def] using h
  have e : (fun p : FiniteTimes × canonicalDomain c aH => action c cminus cplus hcm hc aH haH p.1 p.2) =
      fun p => ⟨evaluateZero (shift p.1 0 (trajectory c cminus cplus hcm hc aH haH p.2)),
        (action c cminus cplus hcm hc aH haH p.1 p.2).2⟩ :=
    funext fun p => Subtype.ext rfl
  rw [e]
  exact h3.subtype_mk

/-- compatibility: for `h` supported in `0..n`, `Φ_h v = (𝒯 v)_n(h_0..h_n, ·)` -/
theorem evaluateZero_shift_finTimes (f : CompatiblePath) (n : ℕ) (t : Fin (n + 1) → ℝ) (x : ℝ) :
    (evaluateZero (shift (finTimes n t) 0 f)).toFun x = (f.val n).toFun (t, x) := by
  show rawShift (finTimes n t) 0 f 0 0 x = _
  have hsb : FiniteTimes.supportBound (finTimes n t) ≤ n :=
    supportBound_le (fun j hj => dif_neg (by omega))
  rw [rawShift_eq_at_level (finTimes n t) 0 f 0 n (Nat.zero_le n) hsb, map_zero, zero_add, add_zero]
  congr 2
  funext i
  show (if h : i.val < n + 1 then t ⟨i.val, h⟩ else 0) = t i
  rw [dif_pos i.isLt]

theorem action_finTimes_apply (v : canonicalDomain c aH) (n : ℕ) (t : Fin (n + 1) → ℝ) (x : ℝ) :
    (action c cminus cplus hcm hc aH haH (finTimes n t) v).val.toFun x =
      ((trajectory c cminus cplus hcm hc aH haH v).val n).toFun (t, x) :=
  evaluateZero_shift_finTimes _ n t x

theorem translate_trajectory (y : ℝ) (v : canonicalDomain c aH) :
    trajectory c cminus cplus hcm hc aH haH
      ⟨SmoothField.translate y v.val, translate_mem_canonicalDomain c aH y v.2⟩ =
      shift 0 y (trajectory c cminus cplus hcm hc aH haH v) := by
  have hf := shift_mem_canonicalPathClass c aH 0 y (trajectory_mem c cminus cplus hcm hc aH haH v)
  have e : (⟨SmoothField.translate y v.val, translate_mem_canonicalDomain c aH y v.2⟩ : canonicalDomain c aH) =
      ⟨evaluateZero (shift 0 y (trajectory c cminus cplus hcm hc aH haH v)),
        shift 0 y (trajectory c cminus cplus hcm hc aH haH v), hf, rfl⟩ := by
    apply Subtype.ext
    show SmoothField.translate y v.val = evaluateZero (shift 0 y (trajectory c cminus cplus hcm hc aH haH v))
    rw [evaluateZero_shift_space, evaluateZero_trajectory]
  rw [e]
  exact trajectory_evaluateZero c cminus cplus hcm hc aH haH _ hf

theorem finTimes_add (n : ℕ) (t t' : Fin (n + 1) → ℝ) : finTimes n (t + t') = finTimes n t + finTimes n t' := by
  apply Subtype.ext
  funext i
  show (if h : i < n + 1 then (t + t') ⟨i, h⟩ else (0 : ℝ)) =
    (if h : i < n + 1 then t ⟨i, h⟩ else (0 : ℝ)) + (if h : i < n + 1 then t' ⟨i, h⟩ else (0 : ℝ))
  split_ifs <;> simp

theorem coordTime_add (j : ℕ) (s t : ℝ) : coordTime j (s + t) = coordTime j s + coordTime j t := by
  unfold coordTime
  rw [Pi.single_add, finTimes_add]

theorem measurable_coordTime (j : ℕ) : Measurable (fun s : ℝ => coordTime j s) := by
  refine Measurable.subtype_mk ?_
  refine measurable_pi_iff.mpr fun i => ?_
  show Measurable (fun s : ℝ => if h : i < j + 1 then (Pi.single (Fin.last j) s : Fin (j + 1) → ℝ) ⟨i, h⟩ else (0 : ℝ))
  split_ifs with h
  · simp only [Pi.single_apply]
    split_ifs
    · exact measurable_id
    · exact measurable_const
  · exact measurable_const

/-- **`thm:HI-04`** -/
theorem action_group_commute_and_solve :
    -- jointly Borel
    Measurable (fun p : FiniteTimes × canonicalDomain c aH => action c cminus cplus hcm hc aH haH p.1 p.2) ∧
    -- identity, addition, and the trajectory identity
    (∀ v, action c cminus cplus hcm hc aH haH 0 v = v) ∧
    (∀ h k v, action c cminus cplus hcm hc aH haH (h + k) v =
      action c cminus cplus hcm hc aH haH h (action c cminus cplus hcm hc aH haH k v)) ∧
    (∀ h v, trajectory c cminus cplus hcm hc aH haH (action c cminus cplus hcm hc aH haH h v) =
      shift h 0 (trajectory c cminus cplus hcm hc aH haH v)) ∧
    -- each coordinate subgroup: Borel one-parameter group solving the normalized `j`-th equation
    (∀ j : ℕ,
      Measurable (fun p : ℝ × canonicalDomain c aH =>
        action c cminus cplus hcm hc aH haH (coordTime j p.1) p.2) ∧
      (∀ s t v, action c cminus cplus hcm hc aH haH (coordTime j (s + t)) v =
        action c cminus cplus hcm hc aH haH (coordTime j s) (action c cminus cplus hcm hc aH haH (coordTime j t) v)) ∧
      (∀ v t x, HasDerivAt (fun s => (action c cminus cplus hcm hc aH haH (coordTime j s) v).val.toFun x)
        (hiGenerator j (action c cminus cplus hcm hc aH haH (coordTime j t) v).val.toFun x) t)) ∧
    -- the coordinate groups commute pointwise
    (∀ i j s t v, action c cminus cplus hcm hc aH haH (coordTime i s)
        (action c cminus cplus hcm hc aH haH (coordTime j t) v) =
      action c cminus cplus hcm hc aH haH (coordTime j t) (action c cminus cplus hcm hc aH haH (coordTime i s) v)) ∧
    -- finite restrictions of orbits: smooth in time and space, solving every included equation
    (∀ v (n : ℕ),
      ContDiff ℝ ∞ (fun z : (Fin (n + 1) → ℝ) × ℝ =>
        (action c cminus cplus hcm hc aH haH (finTimes n z.1) v).val.toFun z.2) ∧
      ∀ (j : Fin (n + 1)) (t : Fin (n + 1) → ℝ) (x : ℝ),
        HasDerivAt (fun s => (action c cminus cplus hcm hc aH haH (finTimes n (Function.update t j s)) v).val.toFun x)
          (hiGenerator j.val (action c cminus cplus hcm hc aH haH (finTimes n t) v).val.toFun x) (t j)) ∧
    -- commutes with spatial translations
    (∀ h v y, (action c cminus cplus hcm hc aH haH h
        ⟨SmoothField.translate y v.val, translate_mem_canonicalDomain c aH y v.2⟩).val =
      SmoothField.translate y (action c cminus cplus hcm hc aH haH h v).val) := by
  -- orbit restriction facts
  have horbit : ∀ v (n : ℕ),
      ContDiff ℝ ∞ (fun z : (Fin (n + 1) → ℝ) × ℝ => (action c cminus cplus hcm hc aH haH (finTimes n z.1) v).val.toFun z.2) ∧
      ∀ (j : Fin (n + 1)) (t : Fin (n + 1) → ℝ) (x : ℝ),
        HasDerivAt (fun s => (action c cminus cplus hcm hc aH haH (finTimes n (Function.update t j s)) v).val.toFun x)
          (hiGenerator j.val (action c cminus cplus hcm hc aH haH (finTimes n t) v).val.toFun x) (t j) := by
    intro v n
    have hmem := trajectory_mem c cminus cplus hcm hc aH haH v
    have hsol := hmem.1.1
    refine ⟨?_, fun j t x => ?_⟩
    · have e : (fun z : (Fin (n + 1) → ℝ) × ℝ => (action c cminus cplus hcm hc aH haH (finTimes n z.1) v).val.toFun z.2) =
          ((trajectory c cminus cplus hcm hc aH haH v).val n).toFun := by
        funext z; exact action_finTimes_apply c cminus cplus hcm hc aH haH v n z.1 z.2
      rw [e]; exact ((trajectory c cminus cplus hcm hc aH haH v).val n).contDiff
    · have e1 : (fun s => (action c cminus cplus hcm hc aH haH (finTimes n (Function.update t j s)) v).val.toFun x) =
          fun s => ((trajectory c cminus cplus hcm hc aH haH v).val n).toFun (Function.update t j s, x) := by
        funext s; exact action_finTimes_apply c cminus cplus hcm hc aH haH v n _ x
      have e2 : (action c cminus cplus hcm hc aH haH (finTimes n t) v).val.toFun = levelSlice (trajectory c cminus cplus hcm hc aH haH v) n t := by
        funext x; exact action_finTimes_apply c cminus cplus hcm hc aH haH v n t x
      rw [e1, e2]
      exact hsol n j t x
  refine ⟨measurable_action c cminus cplus hcm hc aH haH, action_zero c cminus cplus hcm hc aH haH,
    action_add c cminus cplus hcm hc aH haH, trajectory_action c cminus cplus hcm hc aH haH,
    fun j => ⟨?_, fun s t v => by rw [coordTime_add, action_add], fun v t x => ?_⟩, ?_, horbit, ?_⟩
  · -- measurability of the coordinate subgroup
    have h2 : Measurable (fun p : ℝ × canonicalDomain c aH =>
        ((coordTime j p.1, p.2) : FiniteTimes × canonicalDomain c aH)) :=
      ((measurable_coordTime j).comp measurable_fst).prodMk measurable_snd
    have h3 := (measurable_action c cminus cplus hcm hc aH haH).comp h2
    simpa only [Function.comp_def] using h3
  · -- the `j`-th equation from the level-`j` orbit
    have h := (horbit v j).2 (Fin.last j) (Pi.single (Fin.last j) t) x
    have e : ∀ s : ℝ, Function.update (Pi.single (Fin.last j) t : Fin (j + 1) → ℝ) (Fin.last j) s =
        (Pi.single (Fin.last j) s : Fin (j + 1) → ℝ) := by
      intro s; simp [Pi.single, Function.update_idem]
    simp only [e] at h
    simpa [coordTime] using h
  · intro i j s t v
    rw [← action_add, ← action_add, add_comm]
  · intro h v y
    show evaluateZero (shift h 0 (trajectory c cminus cplus hcm hc aH haH
        ⟨SmoothField.translate y v.val, translate_mem_canonicalDomain c aH y v.2⟩)) =
      SmoothField.translate y (evaluateZero (shift h 0 (trajectory c cminus cplus hcm hc aH haH v)))
    rw [translate_trajectory, ← evaluateZero_shift_space, shift_comp, shift_comp, add_zero, zero_add,
      zero_add, add_zero]

end NlsGge.InfiniteVolume.Hierarchy
