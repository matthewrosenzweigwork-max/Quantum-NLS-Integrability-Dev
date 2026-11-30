import NlsGge.InfiniteVolume.Hierarchy.BorelClassEquiv
import NlsGge.InfiniteVolume.Hierarchy.FiniteTimeUniquenessFinal

/-!
# HI-12, part 4: injectivity of time-zero evaluation on `𝓗` (hard-chain, round 73)

Source route (proof:HI-12, last paragraph): at each level `n` both paths solve all included equations, have the mixed-jet
bounds and the uniform radius-`1/2` box-energy bound (the characterization `mem_canonicalPathClass_iff`); compatibility
makes their zero fields equal; HI-08 gives `f_n = g_n`.

Transport: level `n` uses the times `Fin (n+1)`; HI-08 uses `J → ℝ` with `J = Finset.range (n+1)`.  `levelTransport`
is the coordinate relabelling (a continuous linear isomorphism), and `levelPathOnRange f n s x = f_n(transport s, x)`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal ContDiff

namespace NlsGge.InfiniteVolume.Hierarchy

/-- `s ↦ (i ↦ s_i)`: from `range (n+1) → ℝ` to `Fin (n+1) → ℝ` -/
def levelTransport (n : ℕ) : ((Finset.range (n + 1)) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
  ContinuousLinearMap.pi fun i : Fin (n + 1) =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : (Finset.range (n + 1)) => ℝ)
      ⟨i.val, Finset.mem_range.mpr i.isLt⟩

@[simp] theorem levelTransport_apply (n : ℕ) (s : (Finset.range (n + 1)) → ℝ) (i : Fin (n + 1)) :
    levelTransport n s i = s ⟨i.val, Finset.mem_range.mpr i.isLt⟩ := rfl

/-- the inverse relabelling -/
def levelTransportInv (n : ℕ) (t : Fin (n + 1) → ℝ) : (Finset.range (n + 1)) → ℝ :=
  fun j => t ⟨j.val, Finset.mem_range.mp j.2⟩

theorem levelTransport_inv (n : ℕ) (t : Fin (n + 1) → ℝ) : levelTransport n (levelTransportInv n t) = t := by
  funext i; rfl

/-- the level-`n` component on `range (n+1)`-indexed times -/
def levelPathOnRange (f : CompatiblePath) (n : ℕ) : ((Finset.range (n + 1)) → ℝ) → ℝ → ℂ :=
  fun s x => (f.val n).toFun (levelTransport n s, x)

theorem levelTransport_update (n : ℕ) (s : (Finset.range (n + 1)) → ℝ) (j : Finset.range (n + 1)) (r : ℝ) :
    levelTransport n (Function.update s j r) =
      Function.update (levelTransport n s) ⟨j.val, Finset.mem_range.mp j.2⟩ r := by
  funext i
  simp only [levelTransport_apply]
  by_cases h : i = ⟨j.val, Finset.mem_range.mp j.2⟩
  · subst h
    simp
  · have h' : (⟨i.val, Finset.mem_range.mpr i.isLt⟩ : Finset.range (n + 1)) ≠ j := by
      intro e; apply h; ext; simp [← e]
    rw [Function.update_of_ne h', Function.update_of_ne h]
    rfl

theorem levelPathOnRange_smooth (f : CompatiblePath) (n : ℕ) :
    ContDiff ℝ ∞ (fun z : ((Finset.range (n + 1)) → ℝ) × ℝ => levelPathOnRange f n z.1 z.2) :=
  (f.val n).contDiff.comp ((levelTransport n).contDiff.prodMap contDiff_id)

theorem isJointSolution_levelPathOnRange {f : CompatiblePath} (hf : IsComponentSolution f) (n : ℕ) :
    CP7HI08Probe.IsJointSolution (fun j : Finset.range (n + 1) => j.val) (levelPathOnRange f n) := by
  refine ⟨levelPathOnRange_smooth f n, fun j s x => ?_⟩
  have h := hf n ⟨j.val, Finset.mem_range.mp j.2⟩ (levelTransport n s) x
  have e : (fun r => levelPathOnRange f n (Function.update s j r) x) =
      fun r => (f.val n).toFun (Function.update (levelTransport n s) ⟨j.val, Finset.mem_range.mp j.2⟩ r, x) := by
    funext r; simp only [levelPathOnRange, levelTransport_update]
  rw [e]
  exact h

/-- the HI-08 coordinate directions transported to HI-11 directions -/
theorem levelTransport_direction (n : ℕ) (a : Option (Finset.range (n + 1))) :
    ((levelTransport n (CP7HI08Probe.coordinateDirection a).1, (CP7HI08Probe.coordinateDirection a).2) :
      (Fin (n + 1) → ℝ) × ℝ) =
      LevelPath.coordinateDirection (n := n)
        (match a with
          | some j => (⟨j.val, Finset.mem_range.mp j.2⟩ : Fin (n + 1)).castSucc
          | none => Fin.last (n + 1)) := by
  rcases a with _ | j
  · rw [LevelPath.coordinateDirection_last]
    simp only [CP7HI08Probe.coordinateDirection]
    ext i <;> simp
  · simp only [CP7HI08Probe.coordinateDirection, LevelPath.coordinateDirection]
    ext i
    · simp only [levelTransport_apply, Fin.val_castSucc]
      by_cases h : j.val = i.val
      · have : (⟨i.val, Finset.mem_range.mpr i.isLt⟩ : Finset.range (n + 1)) = j := Subtype.ext h.symm
        simp [this, h]
      · have : (⟨i.val, Finset.mem_range.mpr i.isLt⟩ : Finset.range (n + 1)) ≠ j :=
          fun e => h (by rw [← e])
        simp [this, h]
    · have : ¬ (j.val = n + 1) := by have := Finset.mem_range.mp j.2; omega
      simp [this]

/-- the HI-11 word of an HI-08 direction word -/
def transportWord (n : ℕ) {k : ℕ} (α : Fin k → Option (Finset.range (n + 1))) : LevelPath.JetIndex n :=
  ⟨k, fun i => match α i with
    | some j => (⟨j.val, Finset.mem_range.mp j.2⟩ : Fin (n + 1)).castSucc
    | none => Fin.last (n + 1)⟩

theorem mixedJet_levelPathOnRange (f : CompatiblePath) (n : ℕ) {k : ℕ} (α : Fin k → Option (Finset.range (n + 1)))
    (t : (Finset.range (n + 1)) → ℝ) (x : ℝ) :
    CP7HI08Probe.mixedJet (levelPathOnRange f n) α t x =
      (f.val n).jet (transportWord n α) (levelTransport n t, x) := by
  set Lm := (levelTransport n).prodMap (ContinuousLinearMap.id ℝ ℝ) with hLm
  have hcomp : (fun z : ((Finset.range (n + 1)) → ℝ) × ℝ => levelPathOnRange f n z.1 z.2) =
      (f.val n).toFun ∘ Lm := by
    funext z; rfl
  unfold CP7HI08Probe.mixedJet
  rw [hcomp, Lm.iteratedFDeriv_comp_right (f.val n).contDiff (t, x) (by exact_mod_cast le_top)]
  show iteratedFDeriv ℝ k (f.val n).toFun (Lm (t, x)) (fun i => Lm (CP7HI08Probe.coordinateDirection (α i))) =
    iteratedFDeriv ℝ k (f.val n).toFun (levelTransport n t, x) (fun i => LevelPath.coordinateDirection
      (match α i with
        | some j => (⟨j.val, Finset.mem_range.mp j.2⟩ : Fin (n + 1)).castSucc
        | none => Fin.last (n + 1)))
  congr 1
  funext i
  exact levelTransport_direction n (α i)

theorem mixedSubpolynomial_levelPathOnRange {f : CompatiblePath} (hf : HasMixedJetBounds f) (n : ℕ) :
    CP7HI08Probe.MixedSubpolynomial (levelPathOnRange f n) := by
  intro k α a b hab ε hε
  set T : ℕ := ⌈∑ i, (|a i| + |b i|)⌉₊ + 1 with hT
  have hk : 1 ≤ ⌈1 / ε⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have hkε : 1 / ((⌈1 / ε⌉₊ : ℕ) : ℝ) ≤ ε := by
    rw [div_le_iff₀ (by exact_mod_cast Nat.lt_of_lt_of_le one_pos hk)]
    have := Nat.le_ceil (1 / ε)
    rw [div_le_iff₀ hε] at this
    linarith
  obtain ⟨M, hM⟩ := hf n (transportWord n α) T ⌈1 / ε⌉₊ (by omega) hk
  refine ⟨M, fun t ht x => ?_⟩
  rw [mixedJet_levelPathOnRange]
  have hbox : ∀ i, levelTransport n t i ∈ Icc (-(T : ℝ)) T := by
    intro i
    set j : Finset.range (n + 1) := ⟨i.val, Finset.mem_range.mpr i.isLt⟩
    have h1 := ht.1 j
    have h2 := ht.2 j
    have hs : |a j| + |b j| ≤ ∑ i, (|a i| + |b i|) :=
      Finset.single_le_sum (f := fun i => |a i| + |b i|) (fun i _ => by positivity) (Finset.mem_univ j)
    have hc := Nat.le_ceil (∑ i, (|a i| + |b i|))
    have hT1 : (T : ℝ) = (⌈∑ i, (|a i| + |b i|)⌉₊ : ℝ) + 1 := by rw [hT]; push_cast; ring
    rw [levelTransport_apply]
    have := neg_abs_le (a j); have := le_abs_self (b j)
    have := abs_nonneg (a j); have := abs_nonneg (b j)
    constructor <;> linarith
  have hR : 1 ≤ ⌈|x|⌉₊ + 1 := by omega
  have hxR : |x| ≤ ((⌈|x|⌉₊ + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.le_ceil |x|]
  have hb := hM (⌈|x|⌉₊ + 1) hR (levelTransport n t) hbox x hxR
  set e : ℝ := 1 / ((⌈1 / ε⌉₊ : ℕ) : ℝ)
  have h1x : (1 : ℝ) ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg x]
  have hpos : 0 < (1 + x ^ 2) ^ (-e / 2) := Real.rpow_pos_of_pos (by linarith) _
  have hinv : (1 + x ^ 2) ^ (-e / 2) * (1 + x ^ 2) ^ (e / 2) = 1 := by
    rw [← Real.rpow_add (by linarith), show -e / 2 + e / 2 = 0 by ring, Real.rpow_zero]
  have hJ : ‖(f.val n).jet (transportWord n α) (levelTransport n t, x)‖ ≤ M * (1 + x ^ 2) ^ (e / 2) := by
    have hq : 0 ≤ (1 + x ^ 2) ^ (e / 2) := by positivity
    have := mul_le_mul_of_nonneg_right hb hq
    calc _ = (1 + x ^ 2) ^ (-e / 2) * ‖(f.val n).jet (transportWord n α) (levelTransport n t, x)‖ * (1 + x ^ 2) ^ (e / 2) := by
          rw [mul_comm ((1 + x ^ 2) ^ (-e / 2)), mul_assoc, hinv, mul_one]
      _ ≤ _ := this
  refine hJ.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le h1x (by linarith)) (Nat.cast_nonneg M))

theorem levelZero_eq (f : CompatiblePath) : ∀ (n : ℕ) (x : ℝ),
    (f.val n).toFun (0, x) = (f.val 0).toFun (0, x) := by
  intro n
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
    intro x
    have h := f.property n 0 x
    have e : (Fin.lastCases 0 (0 : Fin (n + 1) → ℝ) : Fin (n + 2) → ℝ) = 0 := by
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    rw [e] at h
    rw [h, ih]

theorem evaluateZero_apply (f : CompatiblePath) (x : ℝ) :
    (evaluateZero f).toFun x = (f.val 0).toFun (0, x) := rfl

/-- **time-zero evaluation is injective on `𝓗`** -/
theorem injOn_evaluateZero_canonicalPathClass (c : ℕ → ℝ≥0) (cminus cplus : ℝ) (hcm : 0 < cminus)
    (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) (aH : ℝ) (haH : 2 < aH) :
    Set.InjOn evaluateZero (canonicalPathClass c aH) := by
  intro f hf g hg hfg
  obtain ⟨hfG, hfE⟩ := (mem_canonicalPathClass_iff c aH f).mp hf
  obtain ⟨hgG, hgE⟩ := (mem_canonicalPathClass_iff c aH g).mp hg
  have hlevel : ∀ n, f.val n = g.val n := by
    intro n
    have henergy : ∃ rH : ℝ, 0 < rH ∧ ∀ a b : (Finset.range (n + 1)) → ℝ, a ≤ b → ∀ ε : ℝ, 0 < ε →
        ∃ Cu Cv : ℝ, ∀ L : ℝ, 1 ≤ L →
          CP7HI08Probe.boxEnergy c aH rH (levelPathOnRange f n) a b L ≤ ENNReal.ofReal (Cu * L ^ (1 + ε)) ∧
          CP7HI08Probe.boxEnergy c aH rH (levelPathOnRange g n) a b L ≤ ENNReal.ofReal (Cv * L ^ (1 + ε)) := by
      refine ⟨1 / 2, by norm_num, fun a b hab ε hε => ?_⟩
      set T : ℝ := ∑ i, (|a i| + |b i|) + 1 with hT
      have hT0 : 0 < T := by rw [hT]; positivity
      obtain ⟨Cu, hCu⟩ := hfE n T hT0 ε hε
      obtain ⟨Cv, hCv⟩ := hgE n T hT0 ε hε
      have hbox : ∀ t ∈ Icc a b, levelTransport n t ∈ {t : Fin (n + 1) → ℝ | ∀ i, t i ∈ Icc (-T) T} := by
        intro t ht i
        set j : Finset.range (n + 1) := ⟨i.val, Finset.mem_range.mpr i.isLt⟩
        have h1 := ht.1 j
        have h2 := ht.2 j
        have hs : |a j| + |b j| ≤ ∑ i, (|a i| + |b i|) :=
          Finset.single_le_sum (f := fun i => |a i| + |b i|) (fun i _ => by positivity) (Finset.mem_univ j)
        rw [levelTransport_apply]
        have := neg_abs_le (a j); have := le_abs_self (b j)
        have := abs_nonneg (a j); have := abs_nonneg (b j)
        constructor <;> linarith
      refine ⟨Cu, Cv, fun L hL => ⟨?_, ?_⟩⟩
      · refine le_trans (iSup₂_le fun t ht => ?_) (hCu L hL)
        exact le_iSup₂_of_le (f := fun t (_ : t ∈ {t : Fin (n + 1) → ℝ | ∀ i, t i ∈ Icc (-T) T}) =>
          ∫⁻ x in Icc (-L) L, positiveEnergy c aH (1 / 2) (levelSlice f n t) x) _ (hbox t ht) le_rfl
      · refine le_trans (iSup₂_le fun t ht => ?_) (hCv L hL)
        exact le_iSup₂_of_le (f := fun t (_ : t ∈ {t : Fin (n + 1) → ℝ | ∀ i, t i ∈ Icc (-T) T}) =>
          ∫⁻ x in Icc (-L) L, positiveEnergy c aH (1 / 2) (levelSlice g n t) x) _ (hbox t ht) le_rfl
    have hzero : ∀ x : ℝ, levelPathOnRange f n 0 x = levelPathOnRange g n 0 x := by
      intro x
      have h0 : levelTransport n 0 = 0 := map_zero _
      simp only [levelPathOnRange, h0]
      rw [levelZero_eq f n x, levelZero_eq g n x, ← evaluateZero_apply, ← evaluateZero_apply, hfg]
    have h := eq_of_same_zero_finite_times c cminus cplus hcm hc aH haH (Finset.range (n + 1))
      (levelPathOnRange f n) (levelPathOnRange g n) (isJointSolution_levelPathOnRange hfG.1 n)
      (isJointSolution_levelPathOnRange hgG.1 n) (mixedSubpolynomial_levelPathOnRange hfG.2 n)
      (mixedSubpolynomial_levelPathOnRange hgG.2 n) henergy hzero
    apply LevelPath.ext
    funext z
    obtain ⟨t, x⟩ := z
    have := h (levelTransportInv n t) x
    simpa only [levelPathOnRange, levelTransport_inv] using this
  exact Subtype.ext (funext hlevel)

end NlsGge.InfiniteVolume.Hierarchy
