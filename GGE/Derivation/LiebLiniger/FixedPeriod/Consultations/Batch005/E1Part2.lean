/-
Batch005 E1, Part 2 of 5 (support-only, not rooted, no node credit). Status: all 10 heads PROVED (standard axioms only).
Pieces: B4-0012-302, B4-0012-303, B4-0012-304, B4-0012-314, B4-0012-315, B4-0012-316, B4-0012-317, B4-0012-318, B4-0012-324, B4-0012-346.
`E1Statements.lean` (monolithic reference) is NOT imported: it declares the same `LLFPB4_B5_*` names as the parts.
Auxiliary lemmas must be named `LLFPB5_aux_E1P2_*` and lie between `-- AUX-BEGIN` / `-- AUX-END` lines.
-/
import Mathlib
import LiebLiniger.FixedPeriod.Consultations.Batch004b.P1Part09
import LiebLiniger.FixedPeriod.Atomic.EXT.LLFP_EXT_BetheHamNRestrictForm
import LiebLiniger.FixedPeriod.Atomic.EXT.LLFP_EXT_BetheHamNBridgeCarrier
import LiebLiniger.FixedPeriod.Atomic.EXT.LLFP_EXT_BetheChiSector
import LiebLiniger.FixedPeriod.Atomic.EXT.LLFP_EXT_BetheChiNorm
import LiebLiniger.FixedPeriod.Consultations.Batch005.E1Part1

noncomputable section
open scoped BigOperators ComplexConjugate InnerProductSpace NNReal
open MeasureTheory
open LiebLiniger.FixedPeriod.EXT
namespace LiebLiniger.FixedPeriod.Quantum

-- B4-0012-302
-- AUX-BEGIN LLFPB4_B5_signed_wave_ae_sorted
theorem LLFPB5_aux_E1P2_ae_inj (N : ℕ) (L : ℝ) :
    ∀ᵐ y ∂transferCoordinateMeasure L N, Function.Injective y := by
  have hrestrict : transferCoordinateMeasure L N =
      (Measure.pi fun _ : Fin N => (volume : Measure ℝ)).restrict
        (Set.univ.pi fun _ => Set.Icc (-L / 2) (L / 2)) := by
    unfold transferCoordinateMeasure transferIntervalMeasure
    rw [Measure.restrict_pi_pi]
  have hdiag : ∀ i j : Fin N, i ≠ j → ∀ᵐ y ∂(Measure.pi fun _ : Fin N => (volume : Measure ℝ)),
      y i ≠ y j := by
    intro i j hij
    have hker : (LinearMap.ker ((LinearMap.proj i : (Fin N → ℝ) →ₗ[ℝ] ℝ) -
        LinearMap.proj j) : Set (Fin N → ℝ)) = {y | y i = y j} := by
      ext y
      simp [sub_eq_zero]
    have hne : (LinearMap.ker ((LinearMap.proj i : (Fin N → ℝ) →ₗ[ℝ] ℝ) -
        LinearMap.proj j)) ≠ ⊤ := by
      intro htop
      have : (Pi.single i (1 : ℝ) : Fin N → ℝ) ∈ LinearMap.ker
          ((LinearMap.proj i : (Fin N → ℝ) →ₗ[ℝ] ℝ) - LinearMap.proj j) := by
        rw [htop]; trivial
      simp [hij.symm] at this
    have h0 := Measure.addHaar_submodule (volume : Measure (Fin N → ℝ)) _ hne
    rw [hker] at h0
    exact measure_eq_zero_iff_ae_notMem.1 h0
  have h2 : ∀ᵐ y ∂(Measure.pi fun _ : Fin N => (volume : Measure ℝ)),
      ∀ i j, i ≠ j → y i ≠ y j := by
    rw [ae_all_iff]; intro i
    rw [ae_all_iff]; intro j
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun y h => absurd hij h
    · filter_upwards [hdiag i j hij] with y hy _ using hy
  rw [hrestrict]
  exact ae_restrict_of_ae (by
    filter_upwards [h2] with y hy
    exact fun i j hij => by_contra fun hne => hy i j hne hij)
-- AUX-END LLFPB4_B5_signed_wave_ae_sorted
theorem LLFPB4_B5_signed_wave_ae_sorted
    {N : ℕ} (L ε : ℝ) (K : Fin N → ℂ) :
    BetheChi.betheChi ε K =ᵐ[transferCoordinateMeasure L N]
      LLFPB4_wave (Complex.I * (ε : ℂ)) K := by
  filter_upwards [LLFPB5_aux_E1P2_ae_inj N L] with x hx
  have hs : StrictMono (LLFPB4_sort x) :=
    (Tuple.monotone_sort x).strictMono_of_injective (hx.comp (Tuple.sort x).injective)
  unfold LLFPB4_wave
  rw [← BetheChi.betheChi_comp_perm ε K x (Tuple.sort x)]
  change BetheChi.betheChi ε K (LLFPB4_sort x) = LLFPB4_chi (Complex.I * (ε : ℂ)) K (LLFPB4_sort x)
  generalize LLFPB4_sort x = y at hs
  unfold BetheChi.betheChi LLFPB4_chi
  refine Finset.sum_congr rfl fun P _ => ?_
  have hcf : BetheChi.chamberFactor ε (K ∘ P) y = ∏ a : Fin N,
      ∏ b ∈ Finset.univ.filter (fun b => a < b),
        (K (P b) - K (P a) - Complex.I * (ε : ℂ)) := by
    unfold BetheChi.chamberFactor
    rw [Finset.prod_comm' (t' := Finset.univ) (s' := fun l => Finset.univ.filter (fun b => l < b))
      (by intro j l; simp)]
    refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun b hb => ?_
    have hab : a < b := (Finset.mem_filter.1 hb).2
    have : Real.sign (y b - y a) = 1 := Real.sign_of_pos (sub_pos.2 (hs hab))
    simp [this]
  unfold LLFPB4_amp BetheChi.planeWave
  rw [hcf]
  try rfl

-- B4-0012-303
theorem LLFPB4_B5_interval_sector_exact
    {N : ℕ} (L ε : ℝ) (K : Fin N → ℂ) :
    BetheChi.betheChiSector L ε K =
      LLFPB4_intervalChi L (Complex.I * (ε : ℂ)) K := by
  apply Subtype.ext
  apply MeasureTheory.Lp.ext
  have h1 : (BetheChi.betheChiSector L ε K : ProductL2 (transferIntervalMeasure L) (Fin N))
      =ᵐ[transferCoordinateMeasure L N] BetheChi.betheChi ε K :=
    BetheChi.betheChiLp_coeFn L ε K
  have h2 := LLFPB4_intervalChi_coeFn L (Complex.I * (ε : ℂ)) K
  have h3 := LLFPB4_B5_signed_wave_ae_sorted L ε K
  exact h1.trans (h3.trans h2.symm)

-- B4-0012-304
theorem LLFPB4_B5_circle_normalized_exact
    {N : ℕ} (L : ℝ) [Fact (0 < L)] (ε : ℝ) (K : Fin N → ℂ) :
    BetheChi.betheChiCircleSector L ε K = LLFPB4_circleChi L ε K ∧
    BetheChi.betheNormalizedCircleSector L ε K = LLFPB4_betheVec L ε K := by
  have h1 : BetheChi.betheChiCircleSector L ε K = LLFPB4_circleChi L ε K := by
    unfold BetheChi.betheChiCircleSector LLFPB4_circleChi
    rw [LLFPB4_B5_interval_sector_exact]
  refine ⟨h1, ?_⟩
  unfold BetheChi.betheNormalizedCircleSector LLFPB4_betheVec
  rw [h1]

-- B4-0012-314
theorem LLFPB4_B5_sorted_wave_regular_reuse
    {N : ℕ} (h : ℂ) (K : Fin N → ℂ) :
    Continuous (LLFPB4_wave h K) ∧
    (∀ (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ),
      LLFPB4_wave h K (x ∘ σ) = LLFPB4_wave h K x) ∧
    LipschitzWith 1 (@LLFPB4_sort N) := by
  exact ⟨(LLFPB4_wave_continuous_symmetric h K).1, (LLFPB4_wave_continuous_symmetric h K).2,
    LLFPB4_sort_lipschitz N⟩

-- B4-0012-315
-- AUX-BEGIN LLFPB4_B5_sorted_box_face_values
theorem LLFPB5_aux_E1P2_exists_rho (n : ℕ) (L : ℝ) (a : Fin (n + 1)) (x : Fin (n + 1) → ℝ)
    (hx : ∀ j, -L / 2 ≤ x j ∧ x j ≤ L / 2) :
    ∃ ρ : Equiv.Perm (Fin (n + 1)), ρ 0 = a ∧
      Monotone (Function.update x a (-L / 2) ∘ ρ) := by
  set x' := Function.update x a (-L / 2) with hx'
  have hlow : ∀ j, -L / 2 ≤ x' j := by
    intro j
    by_cases hj : j = a
    · rw [hx', hj, Function.update_self]
    · rw [hx', Function.update_of_ne hj]; exact (hx j).1
  set ρ0 := Tuple.sort x' with hρ0
  have hmono : Monotone (x' ∘ ρ0) := Tuple.monotone_sort x'
  set i0 := ρ0.symm a with hi0
  have hyi0 : (x' ∘ ρ0) i0 = -L / 2 := by
    simp [hi0, hx']
  have hy0 : (x' ∘ ρ0) 0 = -L / 2 := by
    apply le_antisymm
    · calc (x' ∘ ρ0) 0 ≤ (x' ∘ ρ0) i0 := hmono (Fin.zero_le _)
        _ = -L / 2 := hyi0
    · exact hlow _
  have hcomp : x' ∘ ((Equiv.swap (0 : Fin (n + 1)) i0).trans ρ0) = x' ∘ ρ0 := by
    funext i
    simp only [Function.comp, Equiv.trans_apply]
    rw [Equiv.swap_apply_def]
    split_ifs with h1 h2
    · subst h1; exact hyi0.trans hy0.symm
    · subst h2; exact hy0.trans hyi0.symm
    · rfl
  refine ⟨(Equiv.swap (0 : Fin (n + 1)) i0).trans ρ0, ?_, ?_⟩
  · simp [hi0]
  · rw [hcomp]; exact hmono

theorem LLFPB5_aux_E1P2_cyc_vector (n : ℕ) (L : ℝ) (a : Fin (n + 1)) (x : Fin (n + 1) → ℝ)
    (hx : ∀ j, -L / 2 ≤ x j ∧ x j ≤ L / 2) (ρ : Equiv.Perm (Fin (n + 1))) (hρ0 : ρ 0 = a)
    (hmono : Monotone (Function.update x a (-L / 2) ∘ ρ)) :
    (∀ j, (Function.update x a (L / 2) ∘ ((LLFPB4_B5_cycle n).trans ρ)) j =
      (Function.update x a (-L / 2) ∘ ρ) (LLFPB4_B5_cycle n j) +
        if j.val = n then L else 0) ∧
    Monotone (Function.update x a (L / 2) ∘ ((LLFPB4_B5_cycle n).trans ρ)) := by
  set x' := Function.update x a (-L / 2) with hx'
  set x'' := Function.update x a (L / 2) with hx''
  have hLnn : 0 ≤ L := by linarith [(hx a).1, (hx a).2]
  have hupp : ∀ j, x' j ≤ L / 2 := by
    intro j
    by_cases hj : j = a
    · rw [hx', hj, Function.update_self]; linarith
    · rw [hx', Function.update_of_ne hj]; exact (hx j).2
  have hform : ∀ j, (x'' ∘ ((LLFPB4_B5_cycle n).trans ρ)) j =
      (x' ∘ ρ) (LLFPB4_B5_cycle n j) + if j.val = n then L else 0 := by
    intro j
    simp only [Function.comp, Equiv.trans_apply]
    by_cases hj : j.val = n
    · have hjl : j = Fin.last n := Fin.ext hj
      rw [hjl, LLFPB5_aux_E1P1_cycle_last, hρ0, if_pos (by simp)]
      simp [hx', hx'']
      ring
    · rw [if_neg hj, add_zero]
      have hne : ρ (LLFPB4_B5_cycle n j) ≠ a := by
        intro h
        rw [← hρ0] at h
        have h2 := ρ.injective h
        have : (LLFPB4_B5_cycle n j).val = 0 := by rw [h2]; rfl
        have hlt : j.val < n := lt_of_le_of_ne (Nat.lt_succ_iff.1 j.isLt) hj
        have h3 := (LLFPB4_B5_cycle_apply_inverse n j).2.2
        rw [if_pos hlt] at h3
        omega
      rw [hx'', hx', Function.update_of_ne hne, Function.update_of_ne hne]
  refine ⟨hform, ?_⟩
  intro i j hij
  have hi := hform i
  have hj := hform j
  rw [hi, hj]
  have hu0 : (x' ∘ ρ) 0 = -L / 2 := by simp [hρ0, hx']
  by_cases hjn : j.val = n
  · have hjl : j = Fin.last n := Fin.ext hjn
    have hj' : (if j.val = n then L else 0) = L := if_pos hjn
    have hcj : LLFPB4_B5_cycle n j = 0 := by rw [hjl]; exact LLFPB5_aux_E1P1_cycle_last n
    rw [hj', hcj, hu0]
    by_cases hin : i.val = n
    · rw [Fin.ext (hin.trans hjn.symm)]
      have hj'' : (if j.val = n then L else 0) = L := hj'
      rw [hj', hcj, hu0]
    · rw [if_neg hin, add_zero]
      have := hupp (ρ (LLFPB4_B5_cycle n i))
      simp only [Function.comp]
      linarith
  · have hin : i.val ≠ n := by
      have : i.val ≤ j.val := hij
      omega
    rw [if_neg hin, if_neg hjn, add_zero, add_zero]
    apply hmono
    have h1 := (LLFPB4_B5_cycle_apply_inverse n i).2.2
    have h2 := (LLFPB4_B5_cycle_apply_inverse n j).2.2
    have hjl : j.val < n := lt_of_le_of_ne (Nat.lt_succ_iff.1 j.isLt) hjn
    have hil : i.val < n := lt_of_le_of_ne (Nat.lt_succ_iff.1 i.isLt) hin
    rw [if_pos hil] at h1
    rw [if_pos hjl] at h2
    show (LLFPB4_B5_cycle n i).val ≤ (LLFPB4_B5_cycle n j).val
    rw [h1, h2]
    exact Nat.succ_le_succ hij

theorem LLFPB5_aux_E1P2_cast_cyc (n : ℕ) (L : ℝ) (u v : Fin (n + 1) → ℝ)
    (h : ∀ j, v j = u (LLFPB4_B5_cycle n j) + if j.val = n then L else 0) :
    (fun j => (v j : ℂ)) = LLFPB4_B5_cyclicX n L (fun j => (u j : ℂ)) := by
  funext j
  rw [h j]
  unfold LLFPB4_B5_cyclicX
  by_cases hj : j.val = n
  · simp [hj]
  · simp [hj]
theorem LLFPB5_aux_E1P2_face_sorts (n : ℕ) (L : ℝ) (hL : 0 < L) (a : Fin (n + 1))
    (x : Fin (n + 1) → ℝ) (hx : ∀ j, j ≠ a → -L / 2 < x j ∧ x j < L / 2)
    (hd : ∀ i j, i ≠ a → j ≠ a → x i = x j → i = j) :
    ∃ ρ : Equiv.Perm (Fin (n + 1)),
      Tuple.sort (Function.update x a (-L / 2)) = ρ ∧
      Tuple.sort (Function.update x a (L / 2)) = (LLFPB4_B5_cycle n).trans ρ ∧
      LLFPB4_sort (Function.update x a (-L / 2)) = Function.update x a (-L / 2) ∘ ρ ∧
      LLFPB4_sort (Function.update x a (L / 2)) =
        Function.update x a (L / 2) ∘ ((LLFPB4_B5_cycle n).trans ρ) ∧
      (∀ j, (Function.update x a (L / 2) ∘ ((LLFPB4_B5_cycle n).trans ρ)) j =
        (Function.update x a (-L / 2) ∘ ρ) (LLFPB4_B5_cycle n j) +
          if j.val = n then L else 0) := by
  have hx1 : ∀ j, -L / 2 ≤ Function.update x a 0 j ∧ Function.update x a 0 j ≤ L / 2 := by
    intro j
    by_cases hj : j = a
    · rw [hj, Function.update_self]
      constructor <;> linarith
    · rw [Function.update_of_ne hj]
      exact ⟨(hx j hj).1.le, (hx j hj).2.le⟩
  have e1 : Function.update (Function.update x a 0) a (-L / 2) = Function.update x a (-L / 2) :=
    Function.update_idem _ _ _
  have e2 : Function.update (Function.update x a 0) a (L / 2) = Function.update x a (L / 2) :=
    Function.update_idem _ _ _
  obtain ⟨ρ, hρ0, hmono⟩ := LLFPB5_aux_E1P2_exists_rho n L a _ hx1
  obtain ⟨hform, hmono''⟩ := LLFPB5_aux_E1P2_cyc_vector n L a _ hx1 ρ hρ0 hmono
  rw [e1] at hmono
  rw [e1, e2] at hform
  rw [e2] at hmono''
  have hinj1 : Function.Injective (Function.update x a (-L / 2)) := by
    intro i j hij
    by_cases hi : i = a <;> by_cases hj : j = a
    · rw [hi, hj]
    · rw [hi, Function.update_self, Function.update_of_ne hj] at hij
      exfalso; linarith [(hx j hj).1]
    · rw [hj, Function.update_self, Function.update_of_ne hi] at hij
      exfalso; linarith [(hx i hi).1]
    · rw [Function.update_of_ne hi, Function.update_of_ne hj] at hij
      exact hd i j hi hj hij
  have hinj2 : Function.Injective (Function.update x a (L / 2)) := by
    intro i j hij
    by_cases hi : i = a <;> by_cases hj : j = a
    · rw [hi, hj]
    · rw [hi, Function.update_self, Function.update_of_ne hj] at hij
      exfalso; linarith [(hx j hj).2]
    · rw [hj, Function.update_self, Function.update_of_ne hi] at hij
      exfalso; linarith [(hx i hi).2]
    · rw [Function.update_of_ne hi, Function.update_of_ne hj] at hij
      exact hd i j hi hj hij
  refine ⟨ρ, ?_, ?_, ?_, ?_, hform⟩
  · symm
    rw [Tuple.eq_sort_iff]
    exact ⟨hmono, fun i j hij heq => absurd (ρ.injective (hinj1 heq)) (ne_of_lt hij)⟩
  · symm
    rw [Tuple.eq_sort_iff]
    exact ⟨hmono'', fun i j hij heq =>
      absurd (((LLFPB4_B5_cycle n).trans ρ).injective (hinj2 heq)) (ne_of_lt hij)⟩
  · exact (Tuple.comp_sort_eq_comp_iff_monotone.2 hmono).symm
  · exact (Tuple.comp_sort_eq_comp_iff_monotone.2 hmono'').symm
theorem LLFPB5_aux_E1P2_dChi_eq {N : ℕ} (h : ℂ) (K : Fin N → ℂ) (p : Fin N) (x : Fin N → ℝ) :
    LLFPB4_B5_dChi h K p x = LLFPB4_B5_dEntire h K p (fun j => (x j : ℂ)) := rfl
-- AUX-END LLFPB4_B5_sorted_box_face_values
theorem LLFPB4_B5_sorted_box_face_values
    (n : ℕ) (L ε : ℝ) (hL : 0 < L) (hε : 0 < ε)
    (k : Fin (n + 1) → ℝ) (hB : LLFPB4_B5_BetheEq L ε k)
    (a : Fin (n + 1)) (x : Fin (n + 1) → ℝ)
    (hx : ∀ j, -L / 2 ≤ x j ∧ x j ≤ L / 2) :
    LLFPB4_wave (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ))
        (Function.update x a (-L / 2)) =
    LLFPB4_wave (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ))
        (Function.update x a (L / 2)) := by
  obtain ⟨ρ, hρ0, hmono⟩ := LLFPB5_aux_E1P2_exists_rho n L a x hx
  obtain ⟨hform, hmono''⟩ := LLFPB5_aux_E1P2_cyc_vector n L a x hx ρ hρ0 hmono
  have hs1 : LLFPB4_sort (Function.update x a (-L / 2)) = Function.update x a (-L / 2) ∘ ρ :=
    (Tuple.comp_sort_eq_comp_iff_monotone.2 hmono).symm
  have hs2 : LLFPB4_sort (Function.update x a (L / 2)) =
      Function.update x a (L / 2) ∘ ((LLFPB4_B5_cycle n).trans ρ) :=
    (Tuple.comp_sort_eq_comp_iff_monotone.2 hmono'').symm
  unfold LLFPB4_wave
  rw [hs1, hs2]
  have hmatch := LLFPB4_B5_entire_cyclic_matching n L ε hε k hB
    (fun j => (((Function.update x a (-L / 2) ∘ ρ) j : ℝ) : ℂ))
  have hz : (fun j => (((Function.update x a (L / 2) ∘ ((LLFPB4_B5_cycle n).trans ρ)) j : ℝ) : ℂ)) =
      LLFPB4_B5_cyclicX n L (fun j => (((Function.update x a (-L / 2) ∘ ρ) j : ℝ) : ℂ)) := by
    funext j
    rw [hform j]
    unfold LLFPB4_B5_cyclicX
    by_cases hj : j.val = n
    · simp [hj]
    · simp [hj]
  show LLFPB4_B5_entireChi _ _ (fun j => (((Function.update x a (-L / 2) ∘ ρ) j : ℝ) : ℂ)) =
    LLFPB4_B5_entireChi _ _ (fun j => (((Function.update x a (L / 2) ∘ ((LLFPB4_B5_cycle n).trans ρ)) j : ℝ) : ℂ))
  rw [hz]
  exact hmatch

-- B4-0012-316
-- NEW: a measurable chamberwise derivative; its values on ties are immaterial.
def LLFPB4_B5_boxGrad {N : ℕ} (h : ℂ) (K : Fin N → ℂ)
    (p : Fin N) (x : Fin N → ℝ) : ℂ :=
  LLFPB4_B5_dChi h K ((Tuple.sort x).symm p) (LLFPB4_sort x)
theorem LLFPB4_B5_sorted_box_face_gradients
    (n : ℕ) (L ε : ℝ) (hL : 0 < L) (hε : 0 < ε)
    (k : Fin (n + 1) → ℝ) (hB : LLFPB4_B5_BetheEq L ε k)
    (a p : Fin (n + 1)) (x : Fin (n + 1) → ℝ)
    (hx : ∀ j, j ≠ a → -L / 2 < x j ∧ x j < L / 2)
    (hd : ∀ i j, i ≠ a → j ≠ a → x i = x j → i = j) :
    LLFPB4_B5_boxGrad (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ)) p
        (Function.update x a (-L / 2)) =
    LLFPB4_B5_boxGrad (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ)) p
        (Function.update x a (L / 2)) := by
  obtain ⟨ρ, hsort1, hsort2, hs1, hs2, hform⟩ := LLFPB5_aux_E1P2_face_sorts n L hL a x hx hd
  unfold LLFPB4_B5_boxGrad
  rw [hsort1, hsort2, hs1, hs2]
  have hz := LLFPB5_aux_E1P2_cast_cyc n L (Function.update x a (-L / 2) ∘ ρ)
    (Function.update x a (L / 2) ∘ ((LLFPB4_B5_cycle n).trans ρ)) hform
  have h313 := LLFPB4_B5_cyclic_gradient_matching n L ε hε k hB (ρ.symm p)
    (fun j => (((Function.update x a (-L / 2) ∘ ρ) j : ℝ) : ℂ))
  rw [LLFPB5_aux_E1P2_dChi_eq, LLFPB5_aux_E1P2_dChi_eq, hz, Equiv.symm_trans_apply]
  exact h313

-- B4-0012-317
-- NEW: closed physical box, ordinary product Lebesgue measure.
def LLFPB4_B5_box (L : ℝ) (N : ℕ) : Set (Fin N → ℝ) :=
  {x | ∀ j, -L / 2 ≤ x j ∧ x j ≤ L / 2}
theorem LLFPB4_B5_wave_box_lipschitz
    {N : ℕ} (L : ℝ) (hL : 0 < L) (h : ℂ) (K : Fin N → ℂ) :
    ∃ C : ℝ≥0, LipschitzOnWith C (LLFPB4_wave h K) (LLFPB4_B5_box L N) := by
  have hbox : LLFPB4_B5_box L N = Set.univ.pi fun _ : Fin N => Set.Icc (-L / 2) (L / 2) := by
    ext x
    simp only [LLFPB4_B5_box, Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
  have hcomp : IsCompact (LLFPB4_B5_box L N) := by
    rw [hbox]; exact isCompact_univ_pi fun _ => isCompact_Icc
  have hconv : Convex ℝ (LLFPB4_B5_box L N) := by
    rw [hbox]; exact convex_pi fun _ _ => convex_Icc _ _
  have hcd : ContDiff ℝ 1 (LLFPB4_chi h K : (Fin N → ℝ) → ℂ) := by
    unfold LLFPB4_chi
    refine ContDiff.sum fun σ _ => contDiff_const.mul ?_
    refine Complex.contDiff_exp.comp (contDiff_const.mul (ContDiff.sum fun a _ => contDiff_const.mul ?_))
    exact Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ a)
  obtain ⟨C, hC⟩ := hcd.contDiffOn.exists_lipschitzOnWith (by norm_num) hconv hcomp
  refine ⟨C * 1, ?_⟩
  have hmaps : Set.MapsTo (LLFPB4_sort (n := N)) (LLFPB4_B5_box L N) (LLFPB4_B5_box L N) := by
    intro x hx j
    exact hx _
  exact hC.comp (LLFPB4_sort_lipschitz N).lipschitzOnWith hmaps

-- B4-0012-318
-- AUX-BEGIN LLFPB4_B5_periodic_continuous_descent
theorem LLFPB5_aux_E1P2_box_compact {N : ℕ} (L : ℝ) : IsCompact (LLFPB4_B5_box L N) := by
  have hbox : LLFPB4_B5_box L N = Set.univ.pi fun _ : Fin N => Set.Icc (-L / 2) (L / 2) := by
    ext x
    simp only [LLFPB4_B5_box, Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_implies,
      Set.mem_Icc]
  rw [hbox]
  exact isCompact_univ_pi fun _ => isCompact_Icc

theorem LLFPB5_aux_E1P2_rep_coe (L : ℝ) [Fact (0 < L)] (t : ℝ) (ht : t ∈ Set.Icc (-L / 2) (L / 2)) :
    ((AddCircle.equivIco L (-L / 2) (t : AddCircle L) : Set.Ico (-L / 2) (-L / 2 + L)) : ℝ) =
      if t = L / 2 then -L / 2 else t := by
  have hL : 0 < L := Fact.out
  split_ifs with h
  · have h1 : ((t : ℝ) : AddCircle L) = ((-L / 2 : ℝ) : AddCircle L) := by
      have e : -L / 2 + L = L / 2 := by ring
      have := AddCircle.coe_add_period L (-L / 2)
      rw [e] at this
      rw [h]
      exact this
    rw [h1, AddCircle.equivIco_coe_eq (x := -L / 2) ⟨le_rfl, by linarith⟩]
  · rw [AddCircle.equivIco_coe_eq (x := t) ⟨ht.1, by
      have := lt_of_le_of_ne ht.2 h
      linarith⟩]

theorem LLFPB5_aux_E1P2_face_reduce {N : ℕ} (L : ℝ) (f : (Fin N → ℝ) → ℂ)
    (hface : ∀ (a : Fin N) (x : Fin N → ℝ),
      (∀ j, -L / 2 ≤ x j ∧ x j ≤ L / 2) →
      f (Function.update x a (-L / 2)) = f (Function.update x a (L / 2)))
    (hL : 0 < L) (s : Finset (Fin N)) :
    ∀ y ∈ LLFPB4_B5_box L N,
      f (fun j => if j ∈ s ∧ y j = L / 2 then -L / 2 else y j) = f y := by
  induction s using Finset.induction_on with
  | empty => intro y hy; simp
  | insert a s ha ih =>
    intro y hy
    set y1 : Fin N → ℝ := fun j => if j = a ∧ y j = L / 2 then -L / 2 else y j with hy1
    have hy1box : y1 ∈ LLFPB4_B5_box L N := by
      intro j
      by_cases hj : j = a ∧ y j = L / 2
      · simp only [hy1, if_pos hj]
        constructor <;> linarith
      · simp only [hy1, if_neg hj]
        exact hy j
    have h1 : f y1 = f y := by
      by_cases hya : y a = L / 2
      · have e1 : y1 = Function.update y a (-L / 2) := by
          funext j
          by_cases hj : j = a
          · subst hj; simp [hy1, hya]
          · simp [hy1, hj, Function.update_of_ne hj]
        have e2 : y = Function.update y a (L / 2) := by
          rw [← hya, Function.update_eq_self]
        rw [e1]
        conv_rhs => rw [e2]
        exact hface a y hy
      · have e1 : y1 = y := by
          funext j
          by_cases hj : j = a
          · subst hj; simp [hy1, hya]
          · simp [hy1, hj]
        rw [e1]
    have h2 : (fun j => if j ∈ insert a s ∧ y j = L / 2 then -L / 2 else y j) =
        (fun j => if j ∈ s ∧ y1 j = L / 2 then -L / 2 else y1 j) := by
      funext j
      by_cases hj : j = a
      · subst hj
        have : j ∉ s := ha
        simp [hy1, this]
      · have hy1j : y1 j = y j := by simp [hy1, hj]
        simp [hy1j, hj]
    rw [h2, ih y1 hy1box, h1]
-- AUX-END LLFPB4_B5_periodic_continuous_descent
theorem LLFPB4_B5_periodic_continuous_descent
    {N : ℕ} (L : ℝ) [Fact (0 < L)] (f : (Fin N → ℝ) → ℂ)
    (hf : Continuous f)
    (hface : ∀ (a : Fin N) (x : Fin N → ℝ),
      (∀ j, -L / 2 ≤ x j ∧ x j ≤ L / 2) →
      f (Function.update x a (-L / 2)) = f (Function.update x a (L / 2))) :
    ∃ F : (Fin N → AddCircle L) → ℂ, Continuous F ∧
      ∀ x ∈ LLFPB4_B5_box L N, F (fun j => (x j : AddCircle L)) = f x := by
  have hL : 0 < L := Fact.out
  set rep : AddCircle L → ℝ := fun z => (AddCircle.equivIco L (-L / 2) z : ℝ) with hrep
  have hIco : ∀ z, rep z ∈ Set.Ico (-L / 2) (-L / 2 + L) :=
    fun z => (AddCircle.equivIco L (-L / 2) z).2
  have hF : ∀ x ∈ LLFPB4_B5_box L N,
      f (fun j => rep ((x j : ℝ) : AddCircle L)) = f x := by
    intro x hx
    have h1 : (fun j => rep ((x j : ℝ) : AddCircle L)) =
        fun j => if j ∈ (Finset.univ : Finset (Fin N)) ∧ x j = L / 2 then -L / 2 else x j := by
      funext j
      have := LLFPB5_aux_E1P2_rep_coe L (x j) ⟨(hx j).1, (hx j).2⟩
      simp only [hrep, this]
      simp
    rw [h1]
    exact LLFPB5_aux_E1P2_face_reduce L f hface hL Finset.univ x hx
  refine ⟨fun z => f (fun j => rep (z j)), ?_, fun x hx => hF x hx⟩
  let ι : LLFPB4_B5_box L N → (Fin N → AddCircle L) := fun b j => ((b.1 j : ℝ) : AddCircle L)
  have hιc : Continuous ι :=
    continuous_pi fun j => (AddCircle.continuous_mk' _).comp
      ((continuous_apply j).comp continuous_subtype_val)
  have : CompactSpace (LLFPB4_B5_box L N) :=
    isCompact_iff_compactSpace.1 (LLFPB5_aux_E1P2_box_compact L)
  have hιsurj : Function.Surjective ι := by
    intro z
    refine ⟨⟨fun j => rep (z j), fun j => ⟨(hIco (z j)).1, by
      have := (hIco (z j)).2
      linarith⟩⟩, ?_⟩
    funext j
    show ((AddCircle.equivIco L (-L / 2) (z j) : ℝ) : AddCircle L) = z j
    exact AddCircle.coe_equivIco
  have hq := (hιc.isClosedMap).isQuotientMap hιc hιsurj
  rw [hq.continuous_iff]
  have hcomp : ((fun z : Fin N → AddCircle L => f (fun j => rep (z j))) ∘ ι) =
      fun b : LLFPB4_B5_box L N => f b.1 := by
    funext b
    exact hF b.1 b.2
  rw [hcomp]
  exact hf.comp continuous_subtype_val

-- B4-0012-324
-- NEW: finite set of ordering chambers incident to a configuration.
def LLFPB4_B5_incident {N : ℕ} (x : Fin N → ℝ) : Finset (Equiv.Perm (Fin N)) :=
  Finset.univ.filter (fun σ => Monotone (x ∘ σ))
theorem LLFPB4_B5_single_collision_two_chambers
    (n : ℕ) (x : Fin (n + 2) → ℝ) (σ : Equiv.Perm (Fin (n + 2)))
    (p : Fin (n + 2)) (hp : p.val + 1 < n + 2)
    (hσ : Monotone (x ∘ σ))
    (hx : ∀ i j : Fin (n + 2), x (σ i) = x (σ j) ↔
      i = j ∨ (i = p ∧ j = ⟨p.val + 1, hp⟩) ∨
        (i = ⟨p.val + 1, hp⟩ ∧ j = p)) :
    LLFPB4_B5_incident x =
      {σ, (LLFPB4_adjacentSwap p hp).trans σ} ∧
    (LLFPB4_B5_incident x).card = 2 := by
  have hq : (⟨p.val + 1, hp⟩ : Fin (n + 2)) ≠ p := by
    intro h
    have := congrArg Fin.val h
    simp at this
  have htie : x (σ p) = x (σ ⟨p.val + 1, hp⟩) := (hx _ _).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hxs : x ∘ ((LLFPB4_adjacentSwap p hp).trans σ) = x ∘ σ := by
    funext i
    simp only [Function.comp, Equiv.trans_apply, LLFPB4_adjacentSwap]
    rw [Equiv.swap_apply_def]
    split_ifs with h1 h2
    · subst h1; exact htie.symm
    · subst h2; exact htie
    · rfl
  have hne : σ ≠ (LLFPB4_adjacentSwap p hp).trans σ := by
    intro h
    have h2 := congrArg (fun τ : Equiv.Perm (Fin (n + 2)) => τ p) h
    simp only [Equiv.trans_apply, LLFPB4_adjacentSwap, Equiv.swap_apply_left] at h2
    exact hq (σ.injective h2).symm
  have hset : LLFPB4_B5_incident x = {σ, (LLFPB4_adjacentSwap p hp).trans σ} := by
    ext τ
    simp only [LLFPB4_B5_incident, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hτ
      have e1 := Tuple.comp_sort_eq_comp_iff_monotone.2 hτ
      have e2 := Tuple.comp_sort_eq_comp_iff_monotone.2 hσ
      have e : ∀ i, x (τ i) = x (σ i) := fun i => congrFun (e1.trans e2.symm) i
      have hρ : ∀ i, x (σ (σ.symm (τ i))) = x (σ i) := by
        intro i
        rw [σ.apply_symm_apply]
        exact e i
      have hρi : ∀ i, σ.symm (τ i) = i ∨ (σ.symm (τ i) = p ∧ i = ⟨p.val + 1, hp⟩) ∨
          (σ.symm (τ i) = ⟨p.val + 1, hp⟩ ∧ i = p) := fun i => (hx _ _).1 (hρ i)
      have hinj : ∀ a b, σ.symm (τ a) = σ.symm (τ b) → a = b :=
        fun a b h => τ.injective (σ.symm.injective h)
      have hτσ : ∀ i, τ i = σ (σ.symm (τ i)) := fun i => (σ.apply_symm_apply _).symm
      by_cases hρp : σ.symm (τ p) = p
      · left
        have hall : ∀ i, σ.symm (τ i) = i := by
          intro i
          rcases hρi i with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact h
          · exact absurd (h2.symm.trans (hinj _ _ (h1.trans hρp.symm))) hq
          · rw [h2] at h1
            exact absurd (h1.symm.trans hρp) hq
        ext i
        rw [hτσ i, hall i]
      · right
        have hρpq : σ.symm (τ p) = ⟨p.val + 1, hp⟩ := by
          rcases hρi p with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact absurd h hρp
          · exact absurd h1 hρp
          · exact h1
        have hall : ∀ i, σ.symm (τ i) = LLFPB4_adjacentSwap p hp i := by
          intro i
          unfold LLFPB4_adjacentSwap
          by_cases hi : i = p
          · rw [hi, Equiv.swap_apply_left]; exact hρpq
          · by_cases hi' : i = ⟨p.val + 1, hp⟩
            · rw [hi', Equiv.swap_apply_right]
              rcases hρi i with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exfalso
                rw [hi'] at h
                exact hq (hinj _ _ (h.trans hρpq.symm))
              · rw [hi'] at h1
                exact h1
              · exact absurd h2 hi
            · rw [Equiv.swap_apply_of_ne_of_ne hi hi']
              rcases hρi i with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact h
              · exact absurd h2 hi'
              · exact absurd h2 hi
        ext i
        simp only [Equiv.trans_apply]
        rw [hτσ i, hall i]
    · rintro (rfl | rfl)
      · exact hσ
      · rw [hxs]; exact hσ
  refine ⟨hset, ?_⟩
  rw [hset]
  exact Finset.card_pair hne

-- B4-0012-346
theorem LLFPB4_B5_generic_retained_outer_face
    (N : ℕ) (L : ℝ) (hL : 0 < L) :
    ∀ᵐ y ∂transferCoordinateMeasure L N,
      Function.Injective y ∧ ∀ j : Fin N, -L / 2 < y j ∧ y j < L / 2 := by
  have hrestrict : transferCoordinateMeasure L N =
      (Measure.pi fun _ : Fin N => (volume : Measure ℝ)).restrict
        (Set.univ.pi fun _ => Set.Icc (-L / 2) (L / 2)) := by
    unfold transferCoordinateMeasure transferIntervalMeasure
    rw [Measure.restrict_pi_pi]
  have hpt : ∀ (j : Fin N) (c : ℝ), ∀ᵐ y ∂(Measure.pi fun _ : Fin N => (volume : Measure ℝ)),
      y j ≠ c := by
    intro j c
    have := Measure.pi_hyperplane (fun _ : Fin N => (volume : Measure ℝ)) j c
    exact measure_eq_zero_iff_ae_notMem.1 this
  have hdiag : ∀ i j : Fin N, i ≠ j → ∀ᵐ y ∂(Measure.pi fun _ : Fin N => (volume : Measure ℝ)),
      y i ≠ y j := by
    intro i j hij
    have hker : (LinearMap.ker ((LinearMap.proj i : (Fin N → ℝ) →ₗ[ℝ] ℝ) -
        LinearMap.proj j) : Set (Fin N → ℝ)) = {y | y i = y j} := by
      ext y
      simp [sub_eq_zero]
    have hne : (LinearMap.ker ((LinearMap.proj i : (Fin N → ℝ) →ₗ[ℝ] ℝ) -
        LinearMap.proj j)) ≠ ⊤ := by
      intro htop
      have : (Pi.single i (1 : ℝ) : Fin N → ℝ) ∈ LinearMap.ker ((LinearMap.proj i : (Fin N → ℝ) →ₗ[ℝ] ℝ) -
          LinearMap.proj j) := by rw [htop]; trivial
      simp [Pi.single_apply, hij, hij.symm] at this
    have h0 := Measure.addHaar_submodule (volume : Measure (Fin N → ℝ)) _ hne
    rw [hker] at h0
    exact measure_eq_zero_iff_ae_notMem.1 h0
  have hall : ∀ᵐ y ∂(Measure.pi fun _ : Fin N => (volume : Measure ℝ)),
      (∀ j, y j ≠ -L / 2 ∧ y j ≠ L / 2) ∧ Function.Injective y := by
    have h1 : ∀ᵐ y ∂(Measure.pi fun _ : Fin N => (volume : Measure ℝ)),
        ∀ j, y j ≠ -L / 2 ∧ y j ≠ L / 2 := by
      rw [ae_all_iff]
      intro j
      filter_upwards [hpt j (-L / 2), hpt j (L / 2)] with y h1 h2
      exact ⟨h1, h2⟩
    have h2 : ∀ᵐ y ∂(Measure.pi fun _ : Fin N => (volume : Measure ℝ)),
        ∀ i j, i ≠ j → y i ≠ y j := by
      rw [ae_all_iff]; intro i
      rw [ae_all_iff]; intro j
      by_cases hij : i = j
      · exact Filter.Eventually.of_forall fun y h => absurd hij h
      · filter_upwards [hdiag i j hij] with y hy _ using hy
    filter_upwards [h1, h2] with y hy1 hy2
    exact ⟨hy1, fun i j hij => by_contra fun hne => hy2 i j hne hij⟩
  rw [hrestrict, ae_restrict_iff' (MeasurableSet.univ_pi fun _ => measurableSet_Icc)]
  filter_upwards [hall] with y ⟨h1, h2⟩ hy
  refine ⟨h2, fun j => ?_⟩
  have hj := hy j (Set.mem_univ j)
  exact ⟨lt_of_le_of_ne hj.1 (h1 j).1.symm, lt_of_le_of_ne hj.2 (h1 j).2⟩

end LiebLiniger.FixedPeriod.Quantum
