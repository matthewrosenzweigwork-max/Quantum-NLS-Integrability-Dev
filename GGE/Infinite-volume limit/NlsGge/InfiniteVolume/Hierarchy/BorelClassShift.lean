import NlsGge.InfiniteVolume.Hierarchy.BorelClassEquiv

/-!
# HI-12, part 5: deterministic shift invariance `Θ_{h,y} 𝓗 = 𝓗` (hard-chain, round 74)

Source route (proof:HI-12): at output level `n` the shifted component is the level `m = max(n, supp h)` component along
the affine slice `t ↦ lift(t) + h`, translated by `y` in space.  Output time derivatives are input derivatives and `P_j`
commutes with spatial translation (equations); every shifted compact box lies in a larger input box and
`⟨x⟩ ≤ C_y ⟨x + y⟩` (mixed jets); translation covariance of the densities and an enlarged window `L + ⌈|y|⌉` (energy).
Equality follows from the inverse shift (HI-11 `shift_comp`, `shift_zero`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal ContDiff ComplexConjugate

namespace NlsGge.InfiniteVolume.Hierarchy

/-! ## translation covariance -/

theorem hiGenerator_translate {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (j : ℕ) (y x : ℝ) :
    hiGenerator j (fun z => u (z + y)) x = hiGenerator j u (x + y) := by
  have hu' : ContDiff ℝ ∞ (fun z => u (z + y)) := hu.comp (contDiff_id.add contDiff_const)
  have hj : jets (fun z => u (z + y)) (cf fun z => u (z + y)) x = jets u (cf u) (x + y) := by
    funext w
    rcases w with ⟨k, b⟩
    cases b
    · simp only [jets, Bool.false_eq_true, ↓reduceIte]
      exact congrFun (iteratedDeriv_comp_add_const k u y) x
    · simp only [jets, ↓reduceIte]
      exact congrFun (iteratedDeriv_comp_add_const k (cf u) y) x
  rw [hiGenerator_eq_eval hu', hiGenerator_eq_eval hu, hj]

theorem density_translate {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (k : ℕ) (y x : ℝ) :
    NlsGge.Hierarchy.Positive.density k (fun z => u (z + y)) x =
      NlsGge.Hierarchy.Positive.density k u (x + y) := by
  have hu' : ContDiff ℝ ∞ (fun z => u (z + y)) := hu.comp (contDiff_id.add contDiff_const)
  rw [NlsGge.Hierarchy.Positive.density_eq_eval_rhoPoly hu', NlsGge.Hierarchy.Positive.density_eq_eval_rhoPoly hu]
  congr 2
  funext v
  simp only [NlsGge.Hierarchy.Positive.realJet]
  rw [congrFun (iteratedDeriv_comp_add_const v.1 u y) x]

theorem truncatedEnergy_translate (c : ℕ → ℝ≥0) (aH rH : ℝ) (N : ℕ) {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (y x : ℝ) :
    truncatedEnergy c aH rH N (fun z => u (z + y)) x = truncatedEnergy c aH rH N u (x + y) := by
  unfold truncatedEnergy
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [density_translate hu]

theorem setLIntegral_translate_le (F : ℝ → ℝ≥0∞) (L L' y : ℝ) (h : L + |y| ≤ L') :
    ∫⁻ x in Icc (-L) L, F (x + y) ≤ ∫⁻ x in Icc (-L') L', F x := by
  rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc]
  calc ∫⁻ x, (Icc (-L) L).indicator (fun x => F (x + y)) x
      ≤ ∫⁻ x, (Icc (-L') L').indicator F (x + y) := by
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ Icc (-L) L
        · have hy : x + y ∈ Icc (-L') L' := by
            have := neg_abs_le y; have := le_abs_self y
            exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
          rw [indicator_of_mem hx, indicator_of_mem hy]
        · rw [indicator_of_notMem hx]; exact zero_le
    _ = ∫⁻ x, (Icc (-L') L').indicator F x := lintegral_add_right_eq_self _ y

/-! ## the shifted level -/

/-- the input level of the output level `n` -/
abbrev shLevel (h : FiniteTimes) (n : ℕ) : ℕ := max n (FiniteTimes.supportBound h)

theorem le_shLevel (h : FiniteTimes) (n : ℕ) : n ≤ shLevel h n := le_max_left _ _

/-- the input times `lift(t) + h` -/
def shTime (h : FiniteTimes) (n : ℕ) (t : Fin (n + 1) → ℝ) : Fin (shLevel h n + 1) → ℝ :=
  timeLift n (shLevel h n) t + fun i => h.val i.val

theorem shift_level_apply (h : FiniteTimes) (y : ℝ) (f : CompatiblePath) (n : ℕ) (t : Fin (n + 1) → ℝ) (x : ℝ) :
    ((shift h y f).val n).toFun (t, x) = (f.val (shLevel h n)).toFun (shTime h n t, x + y) :=
  rawShift_eq_at_level h y f n _ (le_max_left _ _) (le_max_right _ _) t x

theorem levelSlice_shift (h : FiniteTimes) (y : ℝ) (f : CompatiblePath) (n : ℕ) (t : Fin (n + 1) → ℝ) :
    levelSlice (shift h y f) n t = fun x => levelSlice f (shLevel h n) (shTime h n t) (x + y) := by
  funext x; exact shift_level_apply h y f n t x

theorem shTime_update (h : FiniteTimes) (n : ℕ) (t : Fin (n + 1) → ℝ) (j : Fin (n + 1)) (s : ℝ) :
    shTime h n (Function.update t j s) =
      Function.update (shTime h n t) ⟨j.val, by have := j.isLt; have := le_shLevel h n; omega⟩
        (s + h.val j.val) := by
  funext i
  obtain ⟨iv, hiv⟩ := i
  by_cases hij : iv = j.val
  · subst hij
    have hlt : j.val < n + 1 := j.isLt
    simp only [shTime, Pi.add_apply, timeLift_apply, dif_pos hlt, Function.update_self]
  · have hne : (⟨iv, hiv⟩ : Fin (shLevel h n + 1)) ≠ ⟨j.val, by have := j.isLt; have := le_shLevel h n; omega⟩ :=
      fun e => hij (by simpa using congrArg Fin.val e)
    rw [Function.update_of_ne hne]
    simp only [shTime, Pi.add_apply, timeLift_apply]
    split_ifs with hi
    · have : (⟨iv, hi⟩ : Fin (n + 1)) ≠ j := fun e => hij (by simpa using congrArg Fin.val e)
      rw [Function.update_of_ne this]
    · rfl

theorem shTime_apply_j (h : FiniteTimes) (n : ℕ) (t : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    shTime h n t ⟨j.val, by have := j.isLt; have := le_shLevel h n; omega⟩ = t j + h.val j.val := by
  simp only [shTime, Pi.add_apply, timeLift_apply, dif_pos j.isLt]

/-- **equations are preserved** -/
theorem isComponentSolution_shift (h : FiniteTimes) (y : ℝ) {f : CompatiblePath} (hf : IsComponentSolution f) :
    IsComponentSolution (shift h y f) := by
  intro n j t x
  set m := shLevel h n
  set j' : Fin (m + 1) := ⟨j.val, by have := j.isLt; have := le_shLevel h n; omega⟩ with hj'
  have hd := hf m j' (shTime h n t) (x + y)
  rw [shTime_apply_j] at hd
  have hd2 := hd.comp_add_const (t j) (h.val j.val)
  have e : (fun s => ((shift h y f).val n).toFun (Function.update t j s, x)) =
      fun s => (f.val m).toFun (Function.update (shTime h n t) j' (s + h.val j.val), x + y) := by
    funext s; rw [shift_level_apply, shTime_update]
  rw [e]
  convert hd2 using 1
  rw [levelSlice_shift, hiGenerator_translate (levelSlice_smooth f m (shTime h n t))]

/-! ## mixed jets -/

/-- output coordinate index `↦` input coordinate index -/
def liftIdx (h : FiniteTimes) (n : ℕ) (i : Fin (n + 2)) : Fin (shLevel h n + 2) :=
  if hi : i.val < n + 1 then ⟨i.val, by have := le_shLevel h n; omega⟩ else Fin.last (shLevel h n + 1)

theorem levelLift_coordinateDirection (h : FiniteTimes) (n : ℕ) (i : Fin (n + 2)) :
    levelLift n (shLevel h n) (LevelPath.coordinateDirection i) =
      LevelPath.coordinateDirection (liftIdx h n i) := by
  have hnm : n ≤ shLevel h n := le_shLevel h n
  by_cases hi : i.val < n + 1
  · simp only [liftIdx, dif_pos hi]
    ext j
    · simp only [levelLift, ContinuousLinearMap.coe_prodMap', Prod.map_fst, timeLift_apply,
        LevelPath.coordinateDirection]
      split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; simp_all; omega) | simp_all
    · simp only [levelLift, ContinuousLinearMap.coe_prodMap', Prod.map_snd, ContinuousLinearMap.coe_id', id,
        LevelPath.coordinateDirection]
      have h1 : ¬ (i.val = n + 1) := by omega
      have h2 : ¬ (i.val = shLevel h n + 1) := by omega
      simp [h1, h2]
  · have hin : i.val = n + 1 := by have := i.isLt; omega
    simp only [liftIdx, dif_neg hi]
    rw [LevelPath.coordinateDirection_last]
    ext j
    · simp only [levelLift, ContinuousLinearMap.coe_prodMap', Prod.map_fst, timeLift_apply,
        LevelPath.coordinateDirection]
      split_ifs with h1 h2 <;> first | rfl | (exfalso; omega) | simp_all
    · simp [levelLift, LevelPath.coordinateDirection, hin]

theorem jet_shift (h : FiniteTimes) (y : ℝ) (f : CompatiblePath) (n : ℕ) (α : LevelPath.JetIndex n)
    (t : Fin (n + 1) → ℝ) (x : ℝ) :
    ((shift h y f).val n).jet α (t, x) =
      (f.val (shLevel h n)).jet ⟨α.1, fun i => liftIdx h n (α.2 i)⟩ (shTime h n t, x + y) := by
  show (LevelPath.fullJet α.1 ((shift h y f).val n) (t, x)) (fun i => LevelPath.coordinateDirection (α.2 i)) =
    (LevelPath.fullJet α.1 (f.val (shLevel h n)) (shTime h n t, x + y))
      (fun i => LevelPath.coordinateDirection (liftIdx h n (α.2 i)))
  rw [show (shift h y f).val n = LevelPath.pullback (levelLift n (shLevel h n))
      ((fun i => h.val i.val), y) (f.val (shLevel h n)) from rfl, LevelPath.fullJet_pullback]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  exact levelLift_coordinateDirection h n (α.2 i)

theorem shTime_mem (h : FiniteTimes) (n : ℕ) {T S : ℝ} (hT : 0 ≤ T)
    (hS : ∑ i : Fin (shLevel h n + 1), |h.val i.val| ≤ S) (t : Fin (n + 1) → ℝ)
    (ht : ∀ i, t i ∈ Icc (-T) T) : ∀ i, shTime h n t i ∈ Icc (-(T + S)) (T + S) := by
  intro i
  have hhi : |h.val i.val| ≤ S :=
    le_trans (Finset.single_le_sum (f := fun i : Fin (shLevel h n + 1) => |h.val i.val|)
      (fun i _ => abs_nonneg _) (Finset.mem_univ i)) hS
  have hli : |timeLift n (shLevel h n) t i| ≤ T := by
    rw [timeLift_apply]
    split_ifs with hi
    · exact abs_le.mpr (ht ⟨i.val, hi⟩)
    · simpa using hT
  simp only [shTime, Pi.add_apply]
  have := abs_le.mp hli; have := abs_le.mp hhi
  constructor <;> linarith

theorem weight_shift_le (x y e : ℝ) (he : 0 ≤ e) (J : ℝ) (hJ : 0 ≤ J) :
    (1 + x ^ 2) ^ (-e) * J ≤ (2 * (1 + y ^ 2)) ^ e * ((1 + (x + y) ^ 2) ^ (-e) * J) := by
  have ha : 0 < (1 + x ^ 2) ^ e := Real.rpow_pos_of_pos (by positivity) e
  have hb : 0 < (1 + (x + y) ^ 2) ^ e := Real.rpow_pos_of_pos (by positivity) e
  have hK : (1 + (x + y) ^ 2) ^ e ≤ (2 * (1 + y ^ 2)) ^ e * (1 + x ^ 2) ^ e := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (by nlinarith [sq_nonneg (x - y), sq_nonneg (x * y)]) he
  rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
  have key : ((1 + x ^ 2) ^ e)⁻¹ ≤ (2 * (1 + y ^ 2)) ^ e * ((1 + (x + y) ^ 2) ^ e)⁻¹ := by
    rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ ha hb]
    linarith
  calc ((1 + x ^ 2) ^ e)⁻¹ * J ≤ ((2 * (1 + y ^ 2)) ^ e * ((1 + (x + y) ^ 2) ^ e)⁻¹) * J :=
        mul_le_mul_of_nonneg_right key hJ
    _ = _ := by ring

/-- **mixed-jet bounds are preserved** -/
theorem hasMixedJetBounds_shift (h : FiniteTimes) (y : ℝ) {f : CompatiblePath} (hf : HasMixedJetBounds f) :
    HasMixedJetBounds (shift h y f) := by
  intro n α T k hT hk
  set m := shLevel h n
  set S : ℕ := ⌈∑ i : Fin (m + 1), |h.val i.val|⌉₊
  set Y : ℕ := ⌈|y|⌉₊
  obtain ⟨M, hM⟩ := hf m ⟨α.1, fun i => liftIdx h n (α.2 i)⟩ (T + S) k (by omega) hk
  set e : ℝ := 1 / (k : ℝ) / 2
  have he : 0 ≤ e := by positivity
  refine ⟨⌈(2 * (1 + y ^ 2)) ^ e * M⌉₊, fun R hR t ht x hx => ?_⟩
  rw [jet_shift]
  have hbox := shTime_mem h n (T := T) (S := S) (by positivity) (by push_cast; exact Nat.le_ceil _) t ht
  have hbox' : ∀ i, shTime h n t i ∈ Icc (-((T + S : ℕ) : ℝ)) ((T + S : ℕ) : ℝ) := by
    intro i; push_cast; exact hbox i
  have hxy : |x + y| ≤ ((R + Y : ℕ) : ℝ) := by
    push_cast
    have := abs_add_le x y; have := Nat.le_ceil |y|
    linarith
  have hb := hM (R + Y) (by omega) (shTime h n t) hbox' (x + y) hxy
  have hneg : -(1 / (k : ℝ)) / 2 = -e := by ring
  rw [hneg] at hb ⊢
  calc (1 + x ^ 2) ^ (-e) * ‖(f.val m).jet ⟨α.1, fun i => liftIdx h n (α.2 i)⟩ (shTime h n t, x + y)‖
      ≤ (2 * (1 + y ^ 2)) ^ e * ((1 + (x + y) ^ 2) ^ (-e) *
          ‖(f.val m).jet ⟨α.1, fun i => liftIdx h n (α.2 i)⟩ (shTime h n t, x + y)‖) :=
        weight_shift_le x y e he _ (norm_nonneg _)
    _ ≤ (2 * (1 + y ^ 2)) ^ e * M := mul_le_mul_of_nonneg_left hb (by positivity)
    _ ≤ _ := Nat.le_ceil _

/-! ## energy -/

theorem levelBoxEnergy_shift_le (c : ℕ → ℝ≥0) (aH : ℝ) (h : FiniteTimes) (y : ℝ) (f : CompatiblePath)
    (n T L N : ℕ) :
    levelBoxEnergy c aH (shift h y f) n T L N ≤
      levelBoxEnergy c aH f (shLevel h n) (T + ⌈∑ i : Fin (shLevel h n + 1), |h.val i.val|⌉₊) (L + ⌈|y|⌉₊) N := by
  unfold levelBoxEnergy
  refine iSup₂_le fun t ht => ?_
  have hbox := shTime_mem h n (T := T) (S := ⌈∑ i : Fin (shLevel h n + 1), |h.val i.val|⌉₊)
    (by positivity) (Nat.le_ceil _) t ht
  have hbox' : shTime h n t ∈ {t : Fin (shLevel h n + 1) → ℝ | ∀ i,
      t i ∈ Icc (-((T + ⌈∑ i : Fin (shLevel h n + 1), |h.val i.val|⌉₊ : ℕ) : ℝ))
        ((T + ⌈∑ i : Fin (shLevel h n + 1), |h.val i.val|⌉₊ : ℕ) : ℝ)} := by
    intro i; push_cast; exact hbox i
  have e : (fun x => truncatedEnergy c aH (1 / 2) N (levelSlice (shift h y f) n t) x) =
      fun x => truncatedEnergy c aH (1 / 2) N (levelSlice f (shLevel h n) (shTime h n t)) (x + y) := by
    funext x
    rw [levelSlice_shift, truncatedEnergy_translate c aH (1 / 2) N (levelSlice_smooth _ _ _)]
  calc ∫⁻ x in Icc (-(L : ℝ)) L, truncatedEnergy c aH (1 / 2) N (levelSlice (shift h y f) n t) x
      = ∫⁻ x in Icc (-(L : ℝ)) L,
          truncatedEnergy c aH (1 / 2) N (levelSlice f (shLevel h n) (shTime h n t)) (x + y) := by
        rw [e]
    _ ≤ ∫⁻ x in Icc (-((L + ⌈|y|⌉₊ : ℕ) : ℝ)) ((L + ⌈|y|⌉₊ : ℕ) : ℝ),
          truncatedEnergy c aH (1 / 2) N (levelSlice f (shLevel h n) (shTime h n t)) x :=
        setLIntegral_translate_le _ _ _ _ (by push_cast; linarith [Nat.le_ceil |y|])
    _ ≤ _ := le_iSup₂_of_le (f := fun s (_ : s ∈ {t : Fin (shLevel h n + 1) → ℝ | ∀ i,
          t i ∈ Icc (-((T + ⌈∑ i : Fin (shLevel h n + 1), |h.val i.val|⌉₊ : ℕ) : ℝ))
            ((T + ⌈∑ i : Fin (shLevel h n + 1), |h.val i.val|⌉₊ : ℕ) : ℝ)}) =>
          ∫⁻ x in Icc (-((L + ⌈|y|⌉₊ : ℕ) : ℝ)) ((L + ⌈|y|⌉₊ : ℕ) : ℝ),
            truncatedEnergy c aH (1 / 2) N (levelSlice f (shLevel h n) s) x) _ hbox' le_rfl

theorem rpow_add_le_mul {L Y p : ℝ} (hL : 1 ≤ L) (hY : 0 ≤ Y) (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    (L + Y) ^ p ≤ (1 + Y) ^ 2 * L ^ p := by
  have hL0 : 0 ≤ L := by linarith
  have h1 : L + Y ≤ (1 + Y) * L := by nlinarith
  calc (L + Y) ^ p ≤ ((1 + Y) * L) ^ p := Real.rpow_le_rpow (by positivity) h1 (by linarith)
    _ = (1 + Y) ^ p * L ^ p := Real.mul_rpow (by positivity) hL0
    _ ≤ (1 + Y) ^ (2 : ℝ) * L ^ p :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by linarith) hp2) (by positivity)
    _ = (1 + Y) ^ 2 * L ^ p := by norm_cast

/-- **`𝓗` is preserved by every shift** -/
theorem shift_mem_canonicalPathClass (c : ℕ → ℝ≥0) (aH : ℝ) (h : FiniteTimes) (y : ℝ) {f : CompatiblePath}
    (hf : f ∈ canonicalPathClass c aH) : shift h y f ∈ canonicalPathClass c aH := by
  obtain ⟨⟨hS, hJ⟩, hE⟩ := hf
  refine ⟨⟨isComponentSolution_shift h y hS, hasMixedJetBounds_shift h y hJ⟩, fun n T k hT hk => ?_⟩
  set S : ℕ := ⌈∑ i : Fin (shLevel h n + 1), |h.val i.val|⌉₊
  set Y : ℕ := ⌈|y|⌉₊
  obtain ⟨M, hM⟩ := hE (shLevel h n) (T + S) k (by omega) hk
  refine ⟨M * (1 + Y) ^ 2, fun L N hL => ?_⟩
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hk0 : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
  have hp1 : (1 : ℝ) ≤ 1 + 1 / (k : ℝ) := by linarith
  have hp2 : 1 + 1 / (k : ℝ) ≤ 2 := by
    have : 1 / (k : ℝ) ≤ 1 := by rw [div_le_one (by exact_mod_cast Nat.lt_of_lt_of_le one_pos hk)]; exact_mod_cast hk
    linarith
  refine (levelBoxEnergy_shift_le c aH h y f n T L N).trans ((hM (L + Y) N (by omega)).trans ?_)
  apply ENNReal.ofReal_le_ofReal
  have hr := rpow_add_le_mul hL1 (Nat.cast_nonneg Y) hp1 hp2
  push_cast
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  calc (M : ℝ) * ((L : ℝ) + Y) ^ (1 + 1 / (k : ℝ)) ≤ M * ((1 + Y) ^ 2 * (L : ℝ) ^ (1 + 1 / (k : ℝ))) :=
        mul_le_mul_of_nonneg_left hr hM0
    _ = M * (1 + Y) ^ 2 * (L : ℝ) ^ (1 + 1 / (k : ℝ)) := by ring

/-- **`Θ_{h,y} 𝓗 = 𝓗`** -/
theorem shift_image_canonicalPathClass (c : ℕ → ℝ≥0) (aH : ℝ) (h : FiniteTimes) (y : ℝ) :
    shift h y '' canonicalPathClass c aH = canonicalPathClass c aH := by
  ext f
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact shift_mem_canonicalPathClass c aH h y hg
  · intro hf
    refine ⟨shift (-h) (-y) f, shift_mem_canonicalPathClass c aH (-h) (-y) hf, ?_⟩
    rw [shift_comp, add_neg_cancel, add_neg_cancel, shift_zero]

end NlsGge.InfiniteVolume.Hierarchy
