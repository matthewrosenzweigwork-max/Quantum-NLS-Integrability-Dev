import NlsGge.InfiniteVolume.Hierarchy.TemporalWeightedWords

/-! # Transport between finite initial generator sets and Fin coordinates -/
set_option autoImplicit false
noncomputable section
open scoped ContDiff NNReal

namespace NlsGge.InfiniteVolume.Hierarchy.TimeBoxSupport

def rangeCoordinateEquiv (d : ℕ) : Fin d ≃ (Finset.range d) where
  toFun i := ⟨i.val, Finset.mem_range.mpr i.isLt⟩
  invFun j := ⟨j.val, Finset.mem_range.mp j.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A literal relabelling of real coordinates; no measure transport is used. -/
def rangeTimeMap (d : ℕ) : ((Finset.range d) → ℝ) →L[ℝ] (Fin d → ℝ) :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (rangeCoordinateEquiv d i))

def rangeTimePoint (d : ℕ) (t : Fin d → ℝ) : (Finset.range d) → ℝ :=
  fun j => t ((rangeCoordinateEquiv d).symm j)

theorem rangeTimeMap_point (d : ℕ) (t : Fin d → ℝ) :
    rangeTimeMap d (rangeTimePoint d t) = t := rfl

theorem rangeTimeMap_single (d : ℕ) (j : Fin d) :
    rangeTimeMap d (Pi.single (rangeCoordinateEquiv d j) 1) = Pi.single j 1 := by
  ext i
  change (Pi.single (rangeCoordinateEquiv d j) 1 : (Finset.range d) → ℝ)
    (rangeCoordinateEquiv d i) = (Pi.single j 1 : Fin d → ℝ) i
  simp only [Pi.single_apply, (rangeCoordinateEquiv d).injective.eq_iff]

theorem rangeTimeMap_update (d : ℕ) (t : (Finset.range d) → ℝ)
    (j : Finset.range d) (s : ℝ) :
    rangeTimeMap d (Function.update t j s) =
      Function.update (rangeTimeMap d t) ((rangeCoordinateEquiv d).symm j) s := by
  ext i
  change Function.update t j s (rangeCoordinateEquiv d i) = _
  by_cases h : rangeCoordinateEquiv d i = j
  · have hi : i = (rangeCoordinateEquiv d).symm j :=
      (Equiv.eq_symm_apply (rangeCoordinateEquiv d)).mpr h
    subst i
    simp
  · have hi : i ≠ (rangeCoordinateEquiv d).symm j := by
      intro hi
      apply h
      rw [hi, Equiv.apply_symm_apply]
    simp only [Function.update_of_ne h, Function.update_of_ne hi]
    rfl

theorem isJointSolution_range {d : ℕ} {u : (Fin d → ℝ) → ℝ → ℂ}
    (hu : CP7HI10Probe.IsJointSolution (fun j : Fin d => j.val) u) :
    CP7HI09Probe.IsJointSolution (Finset.range d) (fun t => u (rangeTimeMap d t)) := by
  refine ⟨hu.1.comp
    (((rangeTimeMap d).contDiff.comp contDiff_fst).prodMk contDiff_snd), ?_⟩
  intro j t x
  have h := hu.2 ((rangeCoordinateEquiv d).symm j) (rangeTimeMap d t) x
  simp_rw [rangeTimeMap_update]
  have hjval : ((rangeCoordinateEquiv d).symm j).val = j.val := rfl
  have hjt : rangeTimeMap d t ((rangeCoordinateEquiv d).symm j) = t j := by
    change t (rangeCoordinateEquiv d ((rangeCoordinateEquiv d).symm j)) = t j
    rw [Equiv.apply_symm_apply]
  simpa only [hjval, hjt] using h


/-- The actual finite derivative density is preserved under relabelling,
before any spatial or temporal integration. -/
theorem timeWordDensity_range {d : ℕ} {u : (Fin d → ℝ) → ℝ → ℂ}
    (hu : ContDiff ℝ ∞ (fun z : (Fin d → ℝ) × ℝ => u z.1 z.2))
    (c : ℕ → ℝ≥0) (aH : ℝ) (N r : ℕ) (v : Fin r → Fin d)
    (t : Fin d → ℝ) (x : ℝ) :
    timeWordDensity c aH (fun s => u (rangeTimeMap d s)) N r
      (fun i => Pi.single (rangeCoordinateEquiv d (v i)) 1) (rangeTimePoint d t) x =
        timeWordDensity c aH u N r (fun i => Pi.single (v i) 1) t x := by
  unfold timeWordDensity
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro m hm
  have hf : ContDiff ℝ ∞ (fun s =>
      (Real.sqrt (cutoffWeight c aH k) : ℂ) *
        NlsGge.Hierarchy.Positive.gradedComponent k m (u s) x) :=
    contDiff_const.mul
      ((TemporalSupport.contDiff_gradedComponent_joint (u := u) hu k m).comp
        (f := fun s : Fin d → ℝ => (s, x)) (contDiff_id.prodMk contDiff_const))
  have hd := congrArg (fun D => D
    (fun i => Pi.single (rangeCoordinateEquiv d (v i)) 1))
      ((rangeTimeMap d).iteratedFDeriv_comp_right hf (rangeTimePoint d t)
        (i := r) (by simp))
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    rangeTimeMap_point, rangeTimeMap_single] at hd
  exact congrArg (fun z : ℂ => ‖z‖ ^ 2) hd

theorem finite_weighted_fin_word_of_estimate (hMixed : mixedTemporalEstimateStatement)
    (d r : ℕ) (v : Fin r → Fin d) (aH cminus cplus : ℝ)
    (haH : 0 ≤ aH) (hcminus : 0 < cminus) (hcc : cminus ≤ cplus) :
    ∃ A M : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ c : ℕ → ℝ≥0, (∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) →
      ∀ u : (Fin d → ℝ) → ℝ → ℂ,
        CP7HI10Probe.IsJointSolution (fun j : Fin d => j.val) u →
      ∀ (N : ℕ) (t : Fin d → ℝ) (x : ℝ),
        ENNReal.ofReal (timeWordDensity c aH u N r (fun i => Pi.single (v i) 1) t x) ≤
        ENNReal.ofReal
          (C * (1 + ∑ a ∈ Finset.range (A + 1), ‖iteratedDeriv a (u t) x‖) ^ M) *
            positiveEnergy c aH 1 (u t) x := by
  obtain ⟨A, M, C, hC, hword⟩ := finite_weighted_word_of_estimate hMixed
    (Finset.range d) r (fun i => rangeCoordinateEquiv d (v i))
      aH cminus cplus haH hcminus hcc
  refine ⟨A, M, C, hC, fun c hc u hu N t x => ?_⟩
  have h := hword c hc (fun s => u (rangeTimeMap d s))
    (isJointSolution_range hu) N (rangeTimePoint d t) x
  rw [timeWordDensity_range hu.1 c aH N r v t x] at h
  simpa only [rangeTimeMap_point] using h

end NlsGge.InfiniteVolume.Hierarchy.TimeBoxSupport
