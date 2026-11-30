import NlsGge.InfiniteVolume.Hierarchy.Classes
import NlsGge.InfiniteVolume.Hierarchy.GeneratorsVariational
import NlsGge.InfiniteVolume.Hierarchy.GeneratorsJetPrincipal

/-!
# HI-12, part 1: `𝒢` is Borel (hard-chain, round 72)


smooth local spaces, so the equations are closed conditions; each mixed-jet condition is a countable union over `M` of a
countable intersection over `R` of closed sets.

* `continuous_levelJet`: `(f, z) ↦ ∂^α f_n (z)` is jointly continuous on `𝒞 × (ℝ^{n+1} × ℝ)` (HI-11);
* `levelSlice_iteratedDeriv`, `hiGenerator_levelSlice`: `P_j(f_n(t,·))(x)` is a fixed polynomial in the spatial jets of `f_n`
  at `(t,x)`, hence continuous in `(f, t, x)`;
* `hasDerivAt_levelTime`: the time derivative along coordinate `j` is the jet in direction `j`;
* `isClosed_componentSolution`, `measurableSet_hasMixedJetBounds`, `measurableSet_mixedJetClass`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set MvPolynomial
open scoped ENNReal NNReal ContDiff ComplexConjugate

namespace NlsGge.InfiniteVolume.Hierarchy

theorem continuous_levelJet (n : ℕ) (α : LevelPath.JetIndex n) :
    Continuous (fun p : CompatiblePath × ((Fin (n + 1) → ℝ) × ℝ) => (p.1.val n).jet α p.2) :=
  (LevelPath.continuous_jet_apply α).comp
    (((continuous_apply n).comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)

/-- the word `∂_x^k` -/
def spatialWord (n k : ℕ) : LevelPath.JetIndex n := ⟨k, fun _ => Fin.last (n + 1)⟩

/-- the word `∂_{t_j}` -/
def timeWord (n : ℕ) (j : Fin (n + 1)) : LevelPath.JetIndex n := ⟨1, fun _ => j.castSucc⟩

theorem levelSlice_smooth (f : CompatiblePath) (n : ℕ) (t : Fin (n + 1) → ℝ) :
    ContDiff ℝ ∞ (levelSlice f n t) :=
  (f.val n).contDiff.comp (contDiff_const.prodMk contDiff_id)

theorem levelSlice_iteratedDeriv (f : CompatiblePath) (n : ℕ) (t : Fin (n + 1) → ℝ) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (levelSlice f n t) x = (f.val n).jet (spatialWord n k) (t, x) := by
  unfold levelSlice
  rw [LevelPath.iteratedDeriv_spatial_slice]
  show _ = iteratedFDeriv ℝ k (f.val n).toFun (t, x) (fun _ => LevelPath.coordinateDirection (Fin.last (n + 1)))
  rw [LevelPath.coordinateDirection_last]

/-- the spatial jet vector of `f_n` at `(t,x)`, in the variables of the generator polynomials -/
def levelJets (f : CompatiblePath) (n : ℕ) (t : Fin (n + 1) → ℝ) (x : ℝ) : ℕ × Bool → ℂ := fun w =>
  if w.2 then conj ((f.val n).jet (spatialWord n w.1) (t, x)) else (f.val n).jet (spatialWord n w.1) (t, x)

theorem jets_levelSlice (f : CompatiblePath) (n : ℕ) (t : Fin (n + 1) → ℝ) (x : ℝ) :
    jets (levelSlice f n t) (cf (levelSlice f n t)) x = levelJets f n t x := by
  funext w
  rcases w with ⟨k, b⟩
  cases b
  · simp only [jets, levelJets, Bool.false_eq_true, if_false]
    exact levelSlice_iteratedDeriv f n t k x
  · simp only [jets, levelJets, if_true]
    have h := iteratedDeriv_conj (levelSlice f n t) (levelSlice_smooth f n t) k
    have h2 := congrFun h x
    rw [← levelSlice_iteratedDeriv]
    exact h2

theorem hiGenerator_levelSlice (f : CompatiblePath) (n j : ℕ) (t : Fin (n + 1) → ℝ) (x : ℝ) :
    hiGenerator j (levelSlice f n t) x =
      -((2 : ℂ) ^ (2 * j)) * eval (levelJets f n t x) (pABC (2 * j + 1)).2.1 := by
  rw [hiGenerator_eq_eval (levelSlice_smooth f n t), jets_levelSlice]

theorem continuous_levelJets (n : ℕ) (w : ℕ × Bool) :
    Continuous (fun p : CompatiblePath × ((Fin (n + 1) → ℝ) × ℝ) => levelJets p.1 n p.2.1 p.2.2 w) := by
  rcases w with ⟨k, b⟩
  cases b
  · simpa [levelJets] using continuous_levelJet n (spatialWord n k)
  · simp only [levelJets, if_true]
    exact Complex.continuous_conj.comp (continuous_levelJet n (spatialWord n k))

theorem continuous_hiGenerator_levelSlice (n j : ℕ) :
    Continuous (fun p : CompatiblePath × ((Fin (n + 1) → ℝ) × ℝ) =>
      hiGenerator j (levelSlice p.1 n p.2.1) p.2.2) := by
  simp only [hiGenerator_levelSlice]
  exact continuous_const.mul ((MvPolynomial.continuous_eval _).comp
    (continuous_pi fun w => continuous_levelJets n w))

theorem update_eq_line {n : ℕ} (t : Fin (n + 1) → ℝ) (j : Fin (n + 1)) (x s : ℝ) :
    ((Function.update t j s, x) : (Fin (n + 1) → ℝ) × ℝ) =
      (t, x) + (s - t j) • LevelPath.coordinateDirection (n := n) j.castSucc := by
  ext i
  · simp only [LevelPath.coordinateDirection, Fin.val_castSucc, Prod.fst_add, Prod.smul_fst, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    by_cases h : i = j
    · subst h; simp
    · have h' : ¬ (j.val = i.val) := fun e => h (Fin.ext e).symm
      simp [Function.update_of_ne h, h']
  · simp only [LevelPath.coordinateDirection, Fin.val_castSucc, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    have : ¬ (j.val = n + 1) := by have := j.isLt; omega
    simp [this]

theorem hasDerivAt_levelTime (f : CompatiblePath) (n : ℕ) (j : Fin (n + 1)) (t : Fin (n + 1) → ℝ) (x : ℝ) :
    HasDerivAt (fun s => (f.val n).toFun (Function.update t j s, x))
      ((f.val n).jet (timeWord n j) (t, x)) (t j) := by
  set v := LevelPath.coordinateDirection (n := n) j.castSucc with hv
  have hline : (fun s => (f.val n).toFun (Function.update t j s, x)) =
      fun s => (f.val n).toFun ((t, x) + (s - t j) • v) := by
    funext s; rw [update_eq_line]
  rw [hline]
  have hd : HasDerivAt (fun s : ℝ => (t, x) + (s - t j) • v) v (t j) := by
    have := ((hasDerivAt_id (t j)).sub_const (t j)).smul_const v
    simpa using this.const_add (t, x)
  have hf : HasFDerivAt (f.val n).toFun (fderiv ℝ (f.val n).toFun ((t, x) + (t j - t j) • v))
      ((t, x) + (t j - t j) • v) :=
    ((f.val n).contDiff.differentiable (by simp) _).hasFDerivAt
  have h := hf.comp_hasDerivAt (t j) hd
  simp only [sub_self, zero_smul, add_zero] at h
  have h' : HasDerivAt (fun s => (f.val n).toFun ((t, x) + (s - t j) • v))
      ((fderiv ℝ (f.val n).toFun (t, x)) v) (t j) := h
  convert h' using 1
  show iteratedFDeriv ℝ 1 (f.val n).toFun (t, x) (fun _ => LevelPath.coordinateDirection j.castSucc) = _
  rw [iteratedFDeriv_one_apply]

theorem isComponentSolution_iff (f : CompatiblePath) :
    IsComponentSolution f ↔ ∀ (n : ℕ) (j : Fin (n + 1)) (t : Fin (n + 1) → ℝ) (x : ℝ),
      (f.val n).jet (timeWord n j) (t, x) = hiGenerator j.val (levelSlice f n t) x := by
  constructor
  · intro h n j t x
    exact (hasDerivAt_levelTime f n j t x).unique (h n j t x)
  · intro h n j t x
    rw [← h n j t x]
    exact hasDerivAt_levelTime f n j t x

theorem isClosed_componentSolution : IsClosed {f : CompatiblePath | IsComponentSolution f} := by
  have e : {f : CompatiblePath | IsComponentSolution f} = ⋂ (n : ℕ) (j : Fin (n + 1)) (t : Fin (n + 1) → ℝ) (x : ℝ),
      {f | (f.val n).jet (timeWord n j) (t, x) = hiGenerator j.val (levelSlice f n t) x} := by
    ext f; simp only [mem_ofPred_eq, mem_iInter, isComponentSolution_iff]
  rw [e]
  refine isClosed_iInter fun n => isClosed_iInter fun j => isClosed_iInter fun t => isClosed_iInter fun x => ?_
  have hc : Continuous (fun f : CompatiblePath => ((f, (t, x)) : CompatiblePath × ((Fin (n + 1) → ℝ) × ℝ))) :=
    continuous_id.prodMk continuous_const
  exact isClosed_eq ((continuous_levelJet n (timeWord n j)).comp hc)
    ((continuous_hiGenerator_levelSlice n j.val).comp hc)

theorem measurableSet_setOf_imp {X : Type*} [MeasurableSpace X] {p : Prop} {Q : X → Prop}
    (h : p → MeasurableSet {x | Q x}) : MeasurableSet {x | p → Q x} := by
  by_cases hp : p
  · simpa [hp] using h hp
  · simp [hp]

theorem measurableSet_hasMixedJetBounds : MeasurableSet {f : CompatiblePath | HasMixedJetBounds f} := by
  have e : {f : CompatiblePath | HasMixedJetBounds f} = ⋂ (n : ℕ) (α : LevelPath.JetIndex n) (T : ℕ) (k : ℕ),
      {f | 1 ≤ T → 1 ≤ k → ∃ M : ℕ, ∀ R : ℕ, 1 ≤ R →
        ∀ t : Fin (n + 1) → ℝ, (∀ i, t i ∈ Icc (-(T : ℝ)) T) → ∀ x : ℝ, |x| ≤ R →
          (1 + x ^ 2) ^ (-(1 / (k : ℝ)) / 2) * ‖(f.val n).jet α (t, x)‖ ≤ M} := by
    ext f; simp only [mem_ofPred_eq, mem_iInter, HasMixedJetBounds]
  rw [e]
  refine MeasurableSet.iInter fun n => MeasurableSet.iInter fun α => MeasurableSet.iInter fun T =>
    MeasurableSet.iInter fun k => measurableSet_setOf_imp fun _ => measurableSet_setOf_imp fun _ => ?_
  have e2 : {f : CompatiblePath | ∃ M : ℕ, ∀ R : ℕ, 1 ≤ R →
        ∀ t : Fin (n + 1) → ℝ, (∀ i, t i ∈ Icc (-(T : ℝ)) T) → ∀ x : ℝ, |x| ≤ R →
          (1 + x ^ 2) ^ (-(1 / (k : ℝ)) / 2) * ‖(f.val n).jet α (t, x)‖ ≤ M} =
      ⋃ (M : ℕ), ⋂ (R : ℕ), {f | 1 ≤ R → ∀ t : Fin (n + 1) → ℝ, (∀ i, t i ∈ Icc (-(T : ℝ)) T) →
        ∀ x : ℝ, |x| ≤ R → (1 + x ^ 2) ^ (-(1 / (k : ℝ)) / 2) * ‖(f.val n).jet α (t, x)‖ ≤ M} := by
    ext f; simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
  rw [e2]
  refine MeasurableSet.iUnion fun M => MeasurableSet.iInter fun R => measurableSet_setOf_imp fun _ => ?_
  have e3 : {f : CompatiblePath | ∀ t : Fin (n + 1) → ℝ, (∀ i, t i ∈ Icc (-(T : ℝ)) T) →
        ∀ x : ℝ, |x| ≤ R → (1 + x ^ 2) ^ (-(1 / (k : ℝ)) / 2) * ‖(f.val n).jet α (t, x)‖ ≤ M} =
      ⋂ (t : Fin (n + 1) → ℝ) (_ : ∀ i, t i ∈ Icc (-(T : ℝ)) T) (x : ℝ) (_ : |x| ≤ R),
        {f | (1 + x ^ 2) ^ (-(1 / (k : ℝ)) / 2) * ‖(f.val n).jet α (t, x)‖ ≤ M} := by
    ext f; simp only [mem_ofPred_eq, mem_iInter]
  rw [e3]
  refine IsClosed.measurableSet (isClosed_iInter fun t => isClosed_iInter fun _ => isClosed_iInter fun x =>
    isClosed_iInter fun _ => isClosed_le ?_ continuous_const)
  have hc : Continuous (fun f : CompatiblePath => ((f, (t, x)) : CompatiblePath × ((Fin (n + 1) → ℝ) × ℝ))) :=
    continuous_id.prodMk continuous_const
  exact continuous_const.mul ((continuous_levelJet n α).comp hc).norm

/-- **`𝒢` is Borel** -/
theorem measurableSet_mixedJetClass : MeasurableSet mixedJetClass :=
  isClosed_componentSolution.measurableSet.inter measurableSet_hasMixedJetBounds

end NlsGge.InfiniteVolume.Hierarchy
