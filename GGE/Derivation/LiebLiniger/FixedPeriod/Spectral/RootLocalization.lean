import LiebLiniger.FixedPeriod.Spectral.GroundState
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Fin

/-! Literal finite-subsystem comparison for the fixed-period Bethe equations. -/
namespace LiebLiniger.FixedPeriod.Spectral

open scoped BigOperators

noncomputable section

/-- Increasing enumeration of an actual finite index subset. -/
def subsystemEnum {N : ℕ} (s : Finset (Fin N)) : Fin s.card ↪o Fin N :=
  s.orderEmbOfFin rfl

theorem subsystemEnum_mem {N : ℕ} (s : Finset (Fin N)) (a : Fin s.card) :
    subsystemEnum s a ∈ s := s.orderEmbOfFin_mem rfl a

/-- Local index of a retained original coordinate. -/
def subsystemIndex {N : ℕ} (s : Finset (Fin N)) (a : Fin N) (ha : a ∈ s) : Fin s.card :=
  (s.orderIsoOfFin rfl).symm ⟨a, ha⟩

theorem subsystemEnum_index {N : ℕ} (s : Finset (Fin N)) (a : Fin N) (ha : a ∈ s) :
    subsystemEnum s (subsystemIndex s a ha) = a := by
  exact congrArg Subtype.val ((s.orderIsoOfFin rfl).apply_symm_apply ⟨a, ha⟩)

theorem sum_subsystemEnum {N : ℕ} (s : Finset (Fin N)) (f : Fin N → ℝ) :
    (∑ b ∈ s, f b) = ∑ a, f (subsystemEnum s a) := by
  classical
  calc
    _ = ∑ b ∈ Finset.univ.image (subsystemEnum s), f b := by
      rw [show Finset.univ.image (subsystemEnum s) = s from s.image_orderEmbOfFin_univ rfl]
    _ = _ := Finset.sum_image (subsystemEnum s).injective.injOn

/-- The zero diagonal may be inserted in the interaction sum, with its value checked explicitly. -/
theorem betheResidual_eq_all {N : ℕ} (L ε : ℝ) (labels x : Fin N → ℝ) (a : Fin N) :
    betheResidual L ε labels x a =
      L * (x a - labels a) - 2 * ∑ b, Real.arctan (ε / (x a - x b)) := by
  classical
  unfold betheResidual
  rw [Finset.sum_erase Finset.univ (by simp)]

/-- The restricted residual is exactly the sum of the removed interactions. -/
theorem subsystem_residual_eq_removed {N : ℕ} (L ε : ℝ) (labels x : Fin N → ℝ)
    (hxroot : ∀ a, betheResidual L ε labels x a = 0)
    (s : Finset (Fin N)) (a : Fin s.card) :
    betheResidual L ε (fun b => labels (subsystemEnum s b)) (fun b => x (subsystemEnum s b)) a =
      2 * ∑ b ∈ Finset.univ \ s, Real.arctan (ε / (x (subsystemEnum s a) - x b)) := by
  classical
  have hz := hxroot (subsystemEnum s a)
  rw [betheResidual_eq_all] at hz ⊢
  have hs := Finset.sum_sdiff (f := fun b => Real.arctan (ε / (x (subsystemEnum s a) - x b)))
    (Finset.subset_univ s)
  rw [sum_subsystemEnum s] at hs
  linarith only [hz, hs]

/-- S1-021: removing a suffix makes the retained prefix residual nonpositive. -/
theorem prefix_residual_nonpos {N : ℕ} (L : ℝ) {ε : ℝ} (hε : 0 < ε)
    (labels x : Fin N → ℝ) (hx : StrictMono x)
    (hxroot : ∀ a, betheResidual L ε labels x a = 0) (i : Fin N)
    (a : Fin (Finset.Iic i).card) :
    betheResidual L ε (fun b => labels (subsystemEnum (Finset.Iic i) b))
      (fun b => x (subsystemEnum (Finset.Iic i) b)) a ≤ 0 := by
  classical
  rw [subsystem_residual_eq_removed L ε labels x hxroot]
  apply mul_nonpos_of_nonneg_of_nonpos (by norm_num)
  apply Finset.sum_nonpos
  intro b hb
  have ha : subsystemEnum (Finset.Iic i) a ≤ i :=
    Finset.mem_Iic.mp (subsystemEnum_mem (Finset.Iic i) a)
  have hib : i < b := by
    apply lt_of_not_ge
    intro hbi
    exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_Iic.mpr hbi)
  apply Real.arctan_le_zero.mpr
  exact div_nonpos_of_nonneg_of_nonpos hε.le (sub_nonpos.mpr (hx (ha.trans_lt hib)).le)

/-- S1-021: removing a prefix makes the retained suffix residual nonnegative. -/
theorem suffix_residual_nonneg {N : ℕ} (L : ℝ) {ε : ℝ} (hε : 0 < ε)
    (labels x : Fin N → ℝ) (hx : StrictMono x)
    (hxroot : ∀ a, betheResidual L ε labels x a = 0) (i : Fin N)
    (a : Fin (Finset.Ici i).card) :
    0 ≤ betheResidual L ε (fun b => labels (subsystemEnum (Finset.Ici i) b))
      (fun b => x (subsystemEnum (Finset.Ici i) b)) a := by
  classical
  rw [subsystem_residual_eq_removed L ε labels x hxroot]
  apply mul_nonneg (by norm_num)
  apply Finset.sum_nonneg
  intro b hb
  have ha : i ≤ subsystemEnum (Finset.Ici i) a :=
    Finset.mem_Ici.mp (subsystemEnum_mem (Finset.Ici i) a)
  have hbi : b < i := by
    apply lt_of_not_ge
    intro hib
    exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_Ici.mpr hib)
  apply Real.arctan_nonneg.mpr
  exact div_nonneg hε.le (sub_nonneg.mpr (hx (hbi.trans_le ha)).le)

/-- A literal change of labels changes only the linear term of the residual. -/
theorem betheResidual_change_labels {N : ℕ} (L ε : ℝ) (labels labels' x : Fin N → ℝ)
    (a : Fin N) : betheResidual L ε labels' x a =
      betheResidual L ε labels x a + L * (labels a - labels' a) := by
  unfold betheResidual
  ring

/-- Prefix comparison with an actual isolated constant-label solution. -/
theorem prefix_le_constant_solution {N : ℕ} {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε)
    (labels x : Fin N → ℝ) (hp : Monotone labels) (hx : StrictMono x)
    (hxroot : ∀ a, betheResidual L ε labels x a = 0) (i : Fin N)
    (y : Fin (Finset.Iic i).card → ℝ) (hy : StrictMono y)
    (hyroot : ∀ a, betheResidual L ε (fun _ => labels i) y a = 0) :
    ∀ a, x (subsystemEnum (Finset.Iic i) a) ≤ y a := by
  apply residual_comparison hL hε (fun _ => labels i) _ y
    (hx.comp (subsystemEnum (Finset.Iic i)).strictMono) hy
  intro a
  rw [hyroot a, betheResidual_change_labels L ε
    (fun b => labels (subsystemEnum (Finset.Iic i) b))]
  have hr := prefix_residual_nonpos L hε labels x hx hxroot i a
  have hp' := hp (Finset.mem_Iic.mp (subsystemEnum_mem (Finset.Iic i) a))
  have hmul := mul_nonpos_of_nonneg_of_nonpos hL.le (sub_nonpos.mpr hp')
  exact add_nonpos hr hmul

/-- Suffix comparison with an actual isolated constant-label solution. -/
theorem constant_solution_le_suffix {N : ℕ} {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε)
    (labels x : Fin N → ℝ) (hp : Monotone labels) (hx : StrictMono x)
    (hxroot : ∀ a, betheResidual L ε labels x a = 0) (i : Fin N)
    (y : Fin (Finset.Ici i).card → ℝ) (hy : StrictMono y)
    (hyroot : ∀ a, betheResidual L ε (fun _ => labels i) y a = 0) :
    ∀ a, y a ≤ x (subsystemEnum (Finset.Ici i) a) := by
  apply residual_comparison hL hε (fun _ => labels i) y _ hy
    (hx.comp (subsystemEnum (Finset.Ici i)).strictMono)
  intro a
  rw [hyroot a, betheResidual_change_labels L ε
    (fun b => labels (subsystemEnum (Finset.Ici i) b))]
  have hr := suffix_residual_nonneg L hε labels x hx hxroot i a
  have hp' := hp (Finset.mem_Ici.mp (subsystemEnum_mem (Finset.Ici i) a))
  have hmul := mul_nonneg hL.le (sub_nonneg.mpr hp')
  exact add_nonneg hr hmul

/-- The source upper one-sided estimate from an actual constant-prefix solution. -/
theorem prefix_root_upper_bound {N : ℕ} {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε)
    (labels x : Fin N → ℝ) (hp : Monotone labels) (hx : StrictMono x)
    (hxroot : ∀ a, betheResidual L ε labels x a = 0) (i : Fin N)
    (y : Fin (Finset.Iic i).card → ℝ) (hy : StrictMono y)
    (hyroot : ∀ a, betheResidual L ε (fun _ => labels i) y a = 0) :
    x i ≤ labels i + 2 * Real.sqrt (ε * (Finset.Iic i).card / L) := by
  let ai := subsystemIndex (Finset.Iic i) i (Finset.mem_Iic.mpr le_rfl)
  have hc := prefix_le_constant_solution hL hε labels x hp hx hxroot i y hy hyroot ai
  rw [subsystemEnum_index] at hc
  have hb := constant_label_root_bound hL hε (labels i) y hy hyroot ai
  have hu := le_abs_self (y ai - labels i)
  linarith only [hc, hb, hu]

/-- The source lower one-sided estimate from an actual constant-suffix solution. -/
theorem suffix_root_lower_bound {N : ℕ} {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε)
    (labels x : Fin N → ℝ) (hp : Monotone labels) (hx : StrictMono x)
    (hxroot : ∀ a, betheResidual L ε labels x a = 0) (i : Fin N)
    (y : Fin (Finset.Ici i).card → ℝ) (hy : StrictMono y)
    (hyroot : ∀ a, betheResidual L ε (fun _ => labels i) y a = 0) :
    labels i - 2 * Real.sqrt (ε * (Finset.Ici i).card / L) ≤ x i := by
  let ai := subsystemIndex (Finset.Ici i) i (Finset.mem_Ici.mpr le_rfl)
  have hc := constant_solution_le_suffix hL hε labels x hp hx hxroot i y hy hyroot ai
  rw [subsystemEnum_index] at hc
  have hb := constant_label_root_bound hL hε (labels i) y hy hyroot ai
  have hl := neg_abs_le (y ai - labels i)
  linarith only [hc, hb, hl]

/-- The global displacement estimate with the two actual auxiliary constant blocks supplied.
The independent existence theorem is responsible for producing these source solutions. -/
theorem global_displacement_from_constant_block_solutions {N : ℕ} {L ε : ℝ}
    (hL : 0 < L) (hε : 0 < ε) (labels x : Fin N → ℝ) (hp : Monotone labels)
    (hx : StrictMono x) (hxroot : ∀ a, betheResidual L ε labels x a = 0) (i : Fin N)
    (yp : Fin (Finset.Iic i).card → ℝ) (hyp : StrictMono yp)
    (hyproot : ∀ a, betheResidual L ε (fun _ => labels i) yp a = 0)
    (ys : Fin (Finset.Ici i).card → ℝ) (hys : StrictMono ys)
    (hysroot : ∀ a, betheResidual L ε (fun _ => labels i) ys a = 0) :
    |x i - labels i| ≤ 2 * Real.sqrt (ε * N / L) := by
  have hu := prefix_root_upper_bound hL hε labels x hp hx hxroot i yp hyp hyproot
  have hl := suffix_root_lower_bound hL hε labels x hp hx hxroot i ys hys hysroot
  have hrad (s : Finset (Fin N)) :
      Real.sqrt (ε * s.card / L) ≤ Real.sqrt (ε * N / L) := by
    apply Real.sqrt_le_sqrt
    apply div_le_div_of_nonneg_right _ hL.le
    apply mul_le_mul_of_nonneg_left _ hε.le
    have hs : s.card ≤ N := by simpa only [Fintype.card_fin] using Finset.card_le_univ s
    exact_mod_cast hs
  have hpRad := hrad (Finset.Iic i)
  have hsRad := hrad (Finset.Ici i)
  apply abs_le.mpr
  constructor <;> linarith only [hu, hl, hpRad, hsRad]

/-- The source two-level replacement uses the original labels to decide group membership. -/
def twoGroupLabels {N : ℕ} (labels : Fin N → ℝ) (p : ℝ) (a : Fin N) : ℝ :=
  if labels a ≤ p / 2 then p / 2 else p

theorem twoGroupLabels_majorizes {N : ℕ} (labels : Fin N → ℝ) (p : ℝ)
    (hmax : ∀ a, labels a ≤ p) : ∀ a, labels a ≤ twoGroupLabels labels p a := by
  intro a
  unfold twoGroupLabels
  split_ifs with h
  · exact h
  · exact hmax a

theorem twoGroupLabels_mono {N : ℕ} (labels : Fin N → ℝ) (hp : Monotone labels)
    {p : ℝ} (hp0 : 0 < p) : Monotone (twoGroupLabels labels p) := by
  intro a b hab
  have hpab := hp hab
  unfold twoGroupLabels
  split_ifs <;> linarith

/-- S1-024's comparison for an actual supplied two-group prefix solution. -/
theorem prefix_le_two_group_solution {N : ℕ} {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε)
    (labels x : Fin N → ℝ) (hp : Monotone labels) (hx : StrictMono x)
    (hxroot : ∀ a, betheResidual L ε labels x a = 0) (i : Fin N)
    (y : Fin (Finset.Iic i).card → ℝ) (hy : StrictMono y)
    (hyroot : ∀ a, betheResidual L ε
      (twoGroupLabels (fun b => labels (subsystemEnum (Finset.Iic i) b)) (labels i)) y a = 0) :
    ∀ a, x (subsystemEnum (Finset.Iic i) a) ≤ y a := by
  let q := fun b => labels (subsystemEnum (Finset.Iic i) b)
  have hmajor : ∀ a, q a ≤ twoGroupLabels q (labels i) a :=
    twoGroupLabels_majorizes q (labels i)
      (fun a => hp (Finset.mem_Iic.mp (subsystemEnum_mem (Finset.Iic i) a)))
  apply residual_comparison hL hε (twoGroupLabels q (labels i)) _ y
    (hx.comp (subsystemEnum (Finset.Iic i)).strictMono) hy
  intro a
  rw [hyroot a, betheResidual_change_labels L ε q]
  have hr := prefix_residual_nonpos L hε labels x hx hxroot i a
  have hmul := mul_nonpos_of_nonneg_of_nonpos hL.le (sub_nonpos.mpr (hmajor a))
  exact add_nonpos hr hmul

/-- The suffix's particle count is controlled by the original full second label moment. -/
theorem positive_suffix_count_moment {N : ℕ} {ε : ℝ} (hε : 0 < ε)
    (labels : Fin N → ℝ) (hp : Monotone labels) (i : Fin N) (hpi : 0 < labels i) :
    ε * ((Finset.Ici i).card : ℝ) * (labels i) ^ 2 ≤ ε * ∑ a, (labels a) ^ 2 := by
  have hterm (a : Fin N) (ha : a ∈ Finset.Ici i) : (labels i) ^ 2 ≤ (labels a) ^ 2 := by
    have hpa := hp (Finset.mem_Ici.mp ha)
    nlinarith only [hpi, hpa, sq_nonneg (labels a - labels i)]
  have hs : ((Finset.Ici i).card : ℝ) * (labels i) ^ 2 ≤ ∑ a, (labels a) ^ 2 := by
    calc
      _ = ∑ _a ∈ Finset.Ici i, (labels i) ^ 2 := by simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ a ∈ Finset.Ici i, (labels a) ^ 2 := Finset.sum_le_sum hterm
      _ ≤ ∑ a, (labels a) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun a _ _ => sq_nonneg (labels a))
  have hmul := mul_le_mul_of_nonneg_left hs hε.le
  simpa only [mul_assoc] using hmul

/-- S1-023's positive-label lower estimate from an actual constant-suffix solution. -/
theorem positive_label_lower_from_suffix_solution {N : ℕ} {L ε : ℝ}
    (hL : 0 < L) (hε : 0 < ε) (labels x : Fin N → ℝ) (hp : Monotone labels)
    (hx : StrictMono x) (hxroot : ∀ a, betheResidual L ε labels x a = 0)
    (i : Fin N) (hpi : 0 < labels i)
    (y : Fin (Finset.Ici i).card → ℝ) (hy : StrictMono y)
    (hyroot : ∀ a, betheResidual L ε (fun _ => labels i) y a = 0) :
    labels i - x i ≤ 2 * Real.sqrt ((ε * ∑ a, (labels a) ^ 2) / L) / labels i := by
  have hl := suffix_root_lower_bound hL hε labels x hp hx hxroot i y hy hyroot
  let A : ℝ := ε * (Finset.Ici i).card / L
  let H : ℝ := ε * ∑ a, (labels a) ^ 2
  have hA : 0 ≤ A := div_nonneg (mul_nonneg hε.le (Nat.cast_nonneg _)) hL.le
  have hH : 0 ≤ H := mul_nonneg hε.le (Finset.sum_nonneg (fun a _ => sq_nonneg (labels a)))
  have hcount := positive_suffix_count_moment hε labels hp i hpi
  have hdiv := div_le_div_of_nonneg_right hcount hL.le
  have hrad : A * (labels i) ^ 2 ≤ H / L := by
    dsimp only [A, H]
    convert hdiv using 1
    ring
  have hAsq := congrArg (fun z : ℝ => z * (labels i) ^ 2) (Real.sq_sqrt hA)
  have hHsq := Real.sq_sqrt (div_nonneg hH hL.le)
  have hprodnonneg := mul_nonneg (Real.sqrt_nonneg A) hpi.le
  have hHnonneg := Real.sqrt_nonneg (H / L)
  have hprod : Real.sqrt A * labels i ≤ Real.sqrt (H / L) := by
    nlinarith only [hrad, hAsq, hHsq, hprodnonneg, hHnonneg]
  apply (le_div_iff₀ hpi).2
  have hlmul := mul_le_mul_of_nonneg_right (show labels i - x i ≤ 2 * Real.sqrt A by
    dsimp only [A]
    linarith only [hl]) hpi.le
  change (labels i - x i) * labels i ≤ 2 * Real.sqrt (H / L)
  nlinarith only [hlmul, hprod]

/-- A finite arctangent tail bound at a strictly positive common separation. -/
theorem interaction_tail_bounds {N : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (x : Fin N → ℝ) (a : Fin N) (s : Finset (Fin N))
    (hgap : ∀ b ∈ s, δ ≤ x a - x b) :
    0 ≤ (∑ b ∈ s, Real.arctan (ε / (x a - x b))) ∧
      (∑ b ∈ s, Real.arctan (ε / (x a - x b))) ≤ ε * s.card / δ := by
  have hpos (b : Fin N) (hb : b ∈ s) : 0 < x a - x b := hδ.trans_le (hgap b hb)
  constructor
  · apply Finset.sum_nonneg
    intro b hb
    exact Real.arctan_nonneg.mpr (div_nonneg hε.le (hpos b hb).le)
  · calc
      _ ≤ ∑ _b ∈ s, ε / δ := by
        apply Finset.sum_le_sum
        intro b hb
        exact (Real.arctan_le_self (div_nonneg hε.le (hpos b hb).le)).trans
          (div_le_div_of_nonneg_left hε.le hδ (hgap b hb))
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- S1-025's separation from the two actual auxiliary constant blocks used in its proof. -/
theorem two_group_separation_of_constant_block_solutions {m totalN : ℕ} {L ε p : ℝ}
    (hL : 0 < L) (hε : 0 < ε) (hp0 : 0 < p) (hmN : m ≤ totalN)
    (labels y : Fin m → ℝ) (hp : Monotone labels) (hy : StrictMono y)
    (hyroot : ∀ a, betheResidual L ε (twoGroupLabels labels p) y a = 0)
    (hlarge : 16 * Real.sqrt (ε * totalN / L) ≤ p)
    (u b : Fin m) (hu : p / 2 < labels u) (hb : labels b ≤ p / 2)
    (ys : Fin (Finset.Ici u).card → ℝ) (hys : StrictMono ys)
    (hysroot : ∀ a, betheResidual L ε (fun _ => p) ys a = 0)
    (yp : Fin (Finset.Iic b).card → ℝ) (hyp : StrictMono yp)
    (hyproot : ∀ a, betheResidual L ε (fun _ => p / 2) yp a = 0) :
    p / 4 ≤ y u - y b := by
  have hlabelu : twoGroupLabels labels p u = p := by
    simp only [twoGroupLabels, not_le.mpr hu, ite_false]
  have hlabelb : twoGroupLabels labels p b = p / 2 := by
    simp only [twoGroupLabels, hb, ite_true]
  have hysroot' : ∀ a, betheResidual L ε (fun _ => twoGroupLabels labels p u) ys a = 0 := by
    simpa only [hlabelu] using hysroot
  have hyproot' : ∀ a, betheResidual L ε (fun _ => twoGroupLabels labels p b) yp a = 0 := by
    simpa only [hlabelb] using hyproot
  have hl := suffix_root_lower_bound hL hε (twoGroupLabels labels p) y
    (twoGroupLabels_mono labels hp hp0) hy hyroot u ys hys hysroot'
  have hh := prefix_root_upper_bound hL hε (twoGroupLabels labels p) y
    (twoGroupLabels_mono labels hp hp0) hy hyroot b yp hyp hyproot'
  rw [hlabelu] at hl
  rw [hlabelb] at hh
  have hrad (s : Finset (Fin m)) :
      Real.sqrt (ε * s.card / L) ≤ Real.sqrt (ε * totalN / L) := by
    apply Real.sqrt_le_sqrt
    apply div_le_div_of_nonneg_right _ hL.le
    apply mul_le_mul_of_nonneg_left _ hε.le
    have hs : s.card ≤ m := by simpa only [Fintype.card_fin] using Finset.card_le_univ s
    exact_mod_cast hs.trans hmN
  have hrads := hrad (Finset.Ici u)
  have hradp := hrad (Finset.Iic b)
  linarith only [hl, hh, hrads, hradp, hlarge]

/-- Indices assigned the upper label, decided from the original labels. -/
def upperGroup {N : ℕ} (labels : Fin N → ℝ) (p : ℝ) : Finset (Fin N) :=
  Finset.univ.filter (fun a => p / 2 < labels a)

/-- S1-026's exact upper-subsystem residual bound, with actual constant blocks supplied. -/
theorem upper_group_residual_bounds_from_constant_blocks {m totalN : ℕ} {L ε p : ℝ}
    (hL : 0 < L) (hε : 0 < ε) (hp0 : 0 < p) (hmN : m ≤ totalN)
    (labels y : Fin m → ℝ) (hp : Monotone labels) (hy : StrictMono y)
    (hyroot : ∀ a, betheResidual L ε (twoGroupLabels labels p) y a = 0)
    (hlarge : 16 * Real.sqrt (ε * totalN / L) ≤ p)
    (a : Fin (upperGroup labels p).card)
    (ys : Fin (Finset.Ici (subsystemEnum (upperGroup labels p) a)).card → ℝ)
    (hys : StrictMono ys) (hysroot : ∀ j, betheResidual L ε (fun _ => p) ys j = 0)
    (hprefix : ∀ b, labels b ≤ p / 2 →
      ∃ z : Fin (Finset.Iic b).card → ℝ, StrictMono z ∧
        ∀ j, betheResidual L ε (fun _ => p / 2) z j = 0) :
    0 ≤ betheResidual L ε (fun _ => p) (fun j => y (subsystemEnum (upperGroup labels p) j)) a ∧
      betheResidual L ε (fun _ => p) (fun j => y (subsystemEnum (upperGroup labels p) j)) a ≤
        8 * ε * totalN / p := by
  classical
  let s := upperGroup labels p
  let u := subsystemEnum s a
  have hu : p / 2 < labels u := (Finset.mem_filter.mp (subsystemEnum_mem s a)).2
  have hlabels : (fun j => twoGroupLabels labels p (subsystemEnum s j)) = (fun _ => p) := by
    funext j
    have hj : p / 2 < labels (subsystemEnum s j) :=
      (Finset.mem_filter.mp (subsystemEnum_mem s j)).2
    simp only [twoGroupLabels, not_le.mpr hj, ite_false]
  have hr := subsystem_residual_eq_removed L ε (twoGroupLabels labels p) y hyroot s a
  rw [hlabels] at hr
  have hgap (b : Fin m) (hb : b ∈ Finset.univ \ s) : p / 4 ≤ y u - y b := by
    have hblabel : labels b ≤ p / 2 := by
      by_contra h
      exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge h⟩)
    obtain ⟨z, hz, hzroot⟩ := hprefix b hblabel
    exact two_group_separation_of_constant_block_solutions hL hε hp0 hmN labels y hp hy
      hyroot hlarge u b hu hblabel ys hys hysroot z hz hzroot
  have htail := interaction_tail_bounds hε (div_pos hp0 (by norm_num)) y u
    (Finset.univ \ s) hgap
  have hcard : ((Finset.univ \ s).card : ℝ) ≤ (totalN : ℝ) := by
    have hm : (Finset.univ \ s).card ≤ m := by
      simpa only [Fintype.card_fin] using Finset.card_le_univ (Finset.univ \ s)
    exact_mod_cast hm.trans hmN
  change 0 ≤ betheResidual L ε (fun _ => p) (fun j => y (subsystemEnum s j)) a ∧ _
  rw [hr]
  constructor
  · exact mul_nonneg (by norm_num) htail.1
  · calc
      _ ≤ 2 * (ε * (Finset.univ \ s).card / (p / 4)) :=
        mul_le_mul_of_nonneg_left htail.2 (by norm_num)
      _ = 8 * ε * (Finset.univ \ s).card / p := by rw [div_div_eq_mul_div]; ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcard (mul_nonneg (by norm_num) hε.le)) hp0.le

/-- Comparison against an actual constant-label zero converts a residual bound to a root bound. -/
theorem constant_solution_bound_of_residual_upper {N : ℕ} {L ε p C : ℝ}
    (hL : 0 < L) (hε : 0 < ε) (w z : Fin N → ℝ) (hw : StrictMono w)
    (hz : StrictMono z) (hzroot : ∀ a, betheResidual L ε (fun _ => p + C / L) z a = 0)
    (hres : ∀ a, betheResidual L ε (fun _ => p) w a ≤ C) :
    ∀ a, w a ≤ p + C / L + 2 * Real.sqrt (ε * N / L) := by
  have hscale : L * (C / L) = C := mul_div_cancel₀ _ hL.ne'
  have hc : ∀ a, w a ≤ z a := by
    apply residual_comparison hL hε (fun _ => p + C / L) w z hw hz
    intro a
    rw [hzroot a, betheResidual_change_labels L ε (fun _ => p)]
    have hr := hres a
    nlinarith only [hr, hscale]
  intro a
  have hb := constant_label_root_bound hL hε (p + C / L) z hz hzroot a
  have ha := le_abs_self (z a - (p + C / L))
  linarith only [hc a, hb, ha]

/-- S1-027's shifted upper-group comparison, with all source constant systems supplied explicitly. -/
theorem upper_group_root_bound_from_constant_blocks {m totalN : ℕ} {L ε p : ℝ}
    (hL : 0 < L) (hε : 0 < ε) (hp0 : 0 < p) (hmN : m ≤ totalN)
    (labels y : Fin m → ℝ) (hp : Monotone labels) (hy : StrictMono y)
    (hyroot : ∀ a, betheResidual L ε (twoGroupLabels labels p) y a = 0)
    (hlarge : 16 * Real.sqrt (ε * totalN / L) ≤ p)
    (hsuffix : ∀ u, p / 2 < labels u →
      ∃ z : Fin (Finset.Ici u).card → ℝ, StrictMono z ∧
        ∀ a, betheResidual L ε (fun _ => p) z a = 0)
    (hprefix : ∀ b, labels b ≤ p / 2 →
      ∃ z : Fin (Finset.Iic b).card → ℝ, StrictMono z ∧
        ∀ a, betheResidual L ε (fun _ => p / 2) z a = 0)
    (z : Fin (upperGroup labels p).card → ℝ) (hz : StrictMono z)
    (hzroot : ∀ a, betheResidual L ε (fun _ => p + 8 * ε * totalN / (L * p)) z a = 0) :
    ∀ a, y (subsystemEnum (upperGroup labels p) a) ≤
      p + 8 * ε * totalN / (L * p) + 2 * Real.sqrt (ε * (upperGroup labels p).card / L) := by
  have heq : (8 * ε * totalN / p) / L = 8 * ε * totalN / (L * p) := by
    rw [div_div, mul_comm p L]
  have hzroot' : ∀ a, betheResidual L ε (fun _ => p + (8 * ε * totalN / p) / L) z a = 0 := by
    simpa only [heq] using hzroot
  have hres (a : Fin (upperGroup labels p).card) :
      betheResidual L ε (fun _ => p) (fun j => y (subsystemEnum (upperGroup labels p) j)) a ≤
        8 * ε * totalN / p := by
    have hu : p / 2 < labels (subsystemEnum (upperGroup labels p) a) :=
      (Finset.mem_filter.mp (subsystemEnum_mem (upperGroup labels p) a)).2
    obtain ⟨ys, hys, hysroot⟩ := hsuffix _ hu
    exact (upper_group_residual_bounds_from_constant_blocks hL hε hp0 hmN labels y hp hy
      hyroot hlarge a ys hys hysroot hprefix).2
  have hb := constant_solution_bound_of_residual_upper hL hε
    (fun j => y (subsystemEnum (upperGroup labels p) j)) z
    (hy.comp (subsystemEnum (upperGroup labels p)).strictMono) hz hzroot' hres
  simpa only [heq] using hb

/-- The local upper group contains exactly the original upper labels in the retained prefix. -/
theorem upperGroup_prefix_card {N : ℕ} (labels : Fin N → ℝ) (i : Fin N) :
    (upperGroup (fun a => labels (subsystemEnum (Finset.Iic i) a)) (labels i)).card =
      (Finset.univ.filter (fun a : Fin N => a ≤ i ∧ labels i / 2 < labels a)).card := by
  classical
  apply Finset.card_bij (fun a _ha => subsystemEnum (Finset.Iic i) a)
  · intro a ha
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, Finset.mem_Iic.mp (subsystemEnum_mem (Finset.Iic i) a),
      (Finset.mem_filter.mp ha).2⟩
  · intro a _ha b _hb hab
    exact (subsystemEnum (Finset.Iic i)).injective hab
  · intro b hb
    have hbi := (Finset.mem_filter.mp hb).2.1
    let a := subsystemIndex (Finset.Iic i) b (Finset.mem_Iic.mpr hbi)
    have hea : subsystemEnum (Finset.Iic i) a = b := subsystemEnum_index _ _ _
    refine ⟨a, ?_, hea⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    change labels i / 2 < labels (subsystemEnum (Finset.Iic i) a)
    rw [hea]
    exact (Finset.mem_filter.mp hb).2.2

/-- S1-028 transported to the actual local upper-subsystem cardinality. -/
theorem upperGroup_prefix_count_moment {N : ℕ} {ε : ℝ} (hε : 0 < ε)
    (labels : Fin N → ℝ) (i : Fin N) (hpi : 0 < labels i) :
    ε * ((upperGroup (fun a => labels (subsystemEnum (Finset.Iic i) a)) (labels i)).card : ℝ) ≤
      4 * (ε * ∑ a, (labels a) ^ 2) / (labels i) ^ 2 := by
  rw [upperGroup_prefix_card]
  exact upper_count_le_second_moment ε hε labels i hpi

/-- The original full quadratic label moment is invariant under reflected negation. -/
theorem label_second_moment_reflect {N : ℕ} (ε : ℝ) (labels : Fin N → ℝ) :
    ε * (∑ a : Fin N, (-labels a.rev) ^ 2) = ε * ∑ a, (labels a) ^ 2 := by
  simp only [neg_sq]
  exact congrArg (fun z : ℝ => ε * z) (Equiv.sum_comp Fin.revPerm (fun a => (labels a) ^ 2))

/-- The original labels on the enumerated prefix, without any replacement. -/
def prefixLabels {N : ℕ} (labels : Fin N → ℝ) (i : Fin N) : Fin (Finset.Iic i).card → ℝ :=
  fun a => labels (subsystemEnum (Finset.Iic i) a)

/-- S1-029's full positive-frequency estimate with the exact source auxiliary systems supplied.
Every additional vector solves a literal constant-label or two-group Bethe system; no displacement
or residual estimate is supplied as a hypothesis. -/
theorem positive_reciprocal_from_auxiliary_solutions {N : ℕ} {L ε : ℝ}
    (hL : 0 < L) (hε : 0 < ε) (labels x : Fin N → ℝ) (hp : Monotone labels)
    (hx : StrictMono x) (hxroot : ∀ a, betheResidual L ε labels x a = 0)
    (i : Fin N) (hpi : 0 < labels i) (hlarge : 16 * Real.sqrt (ε * N / L) ≤ labels i)
    (ys0 : Fin (Finset.Ici i).card → ℝ) (hys0 : StrictMono ys0)
    (hys0root : ∀ a, betheResidual L ε (fun _ => labels i) ys0 a = 0)
    (y : Fin (Finset.Iic i).card → ℝ) (hy : StrictMono y)
    (hyroot : ∀ a, betheResidual L ε (twoGroupLabels (prefixLabels labels i) (labels i)) y a = 0)
    (hsuffix : ∀ u, labels i / 2 < prefixLabels labels i u →
      ∃ z : Fin (Finset.Ici u).card → ℝ, StrictMono z ∧
        ∀ a, betheResidual L ε (fun _ => labels i) z a = 0)
    (hprefix : ∀ b, prefixLabels labels i b ≤ labels i / 2 →
      ∃ z : Fin (Finset.Iic b).card → ℝ, StrictMono z ∧
        ∀ a, betheResidual L ε (fun _ => labels i / 2) z a = 0)
    (z : Fin (upperGroup (prefixLabels labels i) (labels i)).card → ℝ) (hz : StrictMono z)
    (hzroot : ∀ a, betheResidual L ε (fun _ => labels i + 8 * ε * N / (L * labels i)) z a = 0) :
    |x i - labels i| ≤
      (8 * ε * N / L + 4 * Real.sqrt ((ε * ∑ a, (labels a) ^ 2) / L)) / labels i := by
  classical
  let q := prefixLabels labels i
  let ai := subsystemIndex (Finset.Iic i) i (Finset.mem_Iic.mpr le_rfl)
  have hai : subsystemEnum (Finset.Iic i) ai = i := subsystemEnum_index _ _ _
  have hqai : q ai = labels i := by change labels (subsystemEnum (Finset.Iic i) ai) = _; rw [hai]
  have hau : ai ∈ upperGroup q (labels i) := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, by rw [hqai]; linarith only [hpi]⟩
  let au := subsystemIndex (upperGroup q (labels i)) ai hau
  have hauEnum : subsystemEnum (upperGroup q (labels i)) au = ai := subsystemEnum_index _ _ _
  have hcomp := prefix_le_two_group_solution hL hε labels x hp hx hxroot i y hy hyroot ai
  rw [hai] at hcomp
  have hmN : (Finset.Iic i).card ≤ N := by
    simpa only [Fintype.card_fin] using Finset.card_le_univ (Finset.Iic i)
  have hqmono : Monotone q := hp.comp (subsystemEnum (Finset.Iic i)).monotone
  have hupper := upper_group_root_bound_from_constant_blocks hL hε hpi hmN q y hqmono hy
    hyroot hlarge hsuffix hprefix z hz hzroot au
  rw [hauEnum] at hupper
  have hu := hcomp.trans hupper
  let A : ℝ := ε * (upperGroup q (labels i)).card / L
  let H : ℝ := ε * ∑ a, (labels a) ^ 2
  have hA : 0 ≤ A := div_nonneg (mul_nonneg hε.le (Nat.cast_nonneg _)) hL.le
  have hH : 0 ≤ H := mul_nonneg hε.le (Finset.sum_nonneg (fun a _ => sq_nonneg (labels a)))
  have hcount := upperGroup_prefix_count_moment hε labels i hpi
  have hcountScaled := (le_div_iff₀ (sq_pos_of_pos hpi)).mp hcount
  have hcountScaled' : ε * ((upperGroup q (labels i)).card : ℝ) * (labels i) ^ 2 ≤ 4 * H :=
    hcountScaled
  have hrad : A * (labels i) ^ 2 ≤ 4 * (H / L) := by
    calc
      _ = (ε * ((upperGroup q (labels i)).card : ℝ) * (labels i) ^ 2) / L := by
        dsimp only [A]
        ring
      _ ≤ (4 * H) / L := div_le_div_of_nonneg_right hcountScaled' hL.le
      _ = _ := by ring
  have hAsq := congrArg (fun t : ℝ => t * (labels i) ^ 2) (Real.sq_sqrt hA)
  have hHsq := Real.sq_sqrt (div_nonneg hH hL.le)
  have hprodnonneg := mul_nonneg (Real.sqrt_nonneg A) hpi.le
  have hsqrtnonneg := Real.sqrt_nonneg (H / L)
  have hprod : Real.sqrt A * labels i ≤ 2 * Real.sqrt (H / L) := by
    nlinarith only [hrad, hAsq, hHsq, hprodnonneg, hsqrtnonneg]
  have huScaled := mul_le_mul_of_nonneg_right hu hpi.le
  have hdelta : (8 * ε * N / (L * labels i)) * labels i = 8 * ε * N / L := by
    rw [← div_div]
    exact div_mul_cancel₀ _ hpi.ne'
  have hl := positive_label_lower_from_suffix_solution hL hε labels x hp hx hxroot
    i hpi ys0 hys0 hys0root
  have hlScaled := (le_div_iff₀ hpi).mp hl
  have hmass : 0 ≤ 8 * ε * (N : ℝ) / L :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hε.le) (Nat.cast_nonneg _)) hL.le
  change |x i - labels i| ≤ (8 * ε * N / L + 4 * Real.sqrt (H / L)) / labels i
  apply abs_le.mpr
  constructor
  · have hlB : labels i - x i ≤ (8 * ε * N / L + 4 * Real.sqrt (H / L)) / labels i := by
      apply (le_div_iff₀ hpi).2
      nlinarith only [hlScaled, hmass, hsqrtnonneg]
    linarith only [hlB]
  · apply (le_div_iff₀ hpi).2
    change x i * labels i ≤
      (labels i + 8 * ε * N / (L * labels i) + 2 * Real.sqrt A) * labels i at huScaled
    nlinarith only [huScaled, hdelta, hprod]

/-- Reversed negation on the source ordered finite vectors. -/
def reflectedVector {N : ℕ} (x : Fin N → ℝ) : Fin N → ℝ := fun a => -x a.rev

/-- S1-030's negative-frequency branch with the reflected source auxiliary systems supplied. -/
theorem negative_reciprocal_from_auxiliary_solutions {N : ℕ} {L ε : ℝ}
    (hL : 0 < L) (hε : 0 < ε) (labels x : Fin N → ℝ) (hp : Monotone labels)
    (hx : StrictMono x) (hxroot : ∀ a, betheResidual L ε labels x a = 0)
    (i : Fin N) (hpi : labels i < 0) (hlarge : 16 * Real.sqrt (ε * N / L) ≤ |labels i|)
    (ys0 : Fin (Finset.Ici i.rev).card → ℝ) (hys0 : StrictMono ys0)
    (hys0root : ∀ a, betheResidual L ε (fun _ => -labels i) ys0 a = 0)
    (y : Fin (Finset.Iic i.rev).card → ℝ) (hy : StrictMono y)
    (hyroot : ∀ a, betheResidual L ε
      (twoGroupLabels (prefixLabels (reflectedVector labels) i.rev) (-labels i)) y a = 0)
    (hsuffix : ∀ u, -labels i / 2 < prefixLabels (reflectedVector labels) i.rev u →
      ∃ z : Fin (Finset.Ici u).card → ℝ, StrictMono z ∧
        ∀ a, betheResidual L ε (fun _ => -labels i) z a = 0)
    (hprefix : ∀ b, prefixLabels (reflectedVector labels) i.rev b ≤ -labels i / 2 →
      ∃ z : Fin (Finset.Iic b).card → ℝ, StrictMono z ∧
        ∀ a, betheResidual L ε (fun _ => -labels i / 2) z a = 0)
    (z : Fin (upperGroup (prefixLabels (reflectedVector labels) i.rev)
      (reflectedVector labels i.rev)).card → ℝ)
    (hz : StrictMono z)
    (hzroot : ∀ a, betheResidual L ε (fun _ => reflectedVector labels i.rev +
      8 * ε * N / (L * reflectedVector labels i.rev)) z a = 0) :
    |x i - labels i| ≤
      (8 * ε * N / L + 4 * Real.sqrt ((ε * ∑ a, (labels a) ^ 2) / L)) / |labels i| := by
  have hlabel : reflectedVector labels i.rev = -labels i := by
    simp only [reflectedVector, Fin.rev_rev]
  have hpR : Monotone (reflectedVector labels) := by
    intro a b hab
    exact neg_le_neg (hp (Fin.rev_le_rev.mpr hab))
  have hxR : StrictMono (reflectedVector x) := strictMono_reflect hx
  have hxRroot (a : Fin N) :
      betheResidual L ε (reflectedVector labels) (reflectedVector x) a = 0 := by
    have heq := betheResidual_reflect L ε labels x a
    rw [hxroot a.rev, neg_zero] at heq
    exact heq
  have hpos : 0 < reflectedVector labels i.rev := by rw [hlabel]; exact neg_pos.mpr hpi
  have hlargeR : 16 * Real.sqrt (ε * N / L) ≤ reflectedVector labels i.rev := by
    rw [hlabel]
    simpa only [abs_of_neg hpi] using hlarge
  have hys0root' : ∀ a,
      betheResidual L ε (fun _ => reflectedVector labels i.rev) ys0 a = 0 := by
    simpa only [hlabel] using hys0root
  have hyroot' : ∀ a, betheResidual L ε
      (twoGroupLabels (prefixLabels (reflectedVector labels) i.rev) (reflectedVector labels i.rev))
        y a = 0 := by simpa only [hlabel] using hyroot
  have hsuffix' : ∀ u, reflectedVector labels i.rev / 2 <
      prefixLabels (reflectedVector labels) i.rev u →
      ∃ z : Fin (Finset.Ici u).card → ℝ, StrictMono z ∧
        ∀ a, betheResidual L ε (fun _ => reflectedVector labels i.rev) z a = 0 := by
    simpa only [hlabel] using hsuffix
  have hprefix' : ∀ b, prefixLabels (reflectedVector labels) i.rev b ≤
      reflectedVector labels i.rev / 2 →
      ∃ z : Fin (Finset.Iic b).card → ℝ, StrictMono z ∧
        ∀ a, betheResidual L ε (fun _ => reflectedVector labels i.rev / 2) z a = 0 := by
    simpa only [hlabel] using hprefix
  have hb := positive_reciprocal_from_auxiliary_solutions hL hε (reflectedVector labels)
    (reflectedVector x) hpR hxR hxRroot i.rev hpos hlargeR ys0 hys0 hys0root'
    y hy hyroot' hsuffix' hprefix' z hz hzroot
  simp only [reflectedVector, Fin.rev_rev] at hb
  rw [label_second_moment_reflect, neg_sub_neg, abs_sub_comm] at hb
  simpa only [abs_of_neg hpi] using hb

end

end LiebLiniger.FixedPeriod.Spectral
