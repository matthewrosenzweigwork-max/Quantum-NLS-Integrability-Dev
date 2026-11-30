import NlsGge.InfiniteVolume.Hierarchy.UniquenessSkeletonA
import NlsGge.InfiniteVolume.Hierarchy.UniquenessPerTime

/-!
# HI-01 conditional skeleton, part C (hard-chain, round 59) — NOT a root: setup

* `hi14_on_interval`: HI-01's hypotheses (global joint smoothness, the equation, growth through `5j−3`)
  give HI-14's hypotheses on `J = [a,b]`; hence its conclusion (under `HI14Statement`).
* `comparison_reduced`: from `hi01ComparisonEnergy`, a radius `0 < r ≤ 1` and an exponent `1 ≤ q' < 2` with the
  same integrated bound (radius decrease by positivity, `positiveEnergy_mono_radius`; `L^q ≤ L^{q'}`).
* `energyL`, `measurable_energyL`, `ae_energyL_lt_top`: `E_L(t)` is measurable and a.e. finite on `J`.
* `cell_energy_le_X`: for `E_L(t) < ⊤`, every unit-cell energy of `u(t)` and `v(t)` is `≤ X_L(t) = 1 + L + E_L(t)`.
* `cell_jet_bound`: the growth hypothesis gives `‖∂^m u(t,x)‖ ≤ C 10^{η/2} L^η` on the cells for `m < d`.
* `B_le`, `hB_eventually`: with `η D₀ = 1/(4d)`, `B_L ≤ K_B L` and `h_L B_L ≤ 1` for all large `L`.
* `log_CL_le`: `log C_L ≤ A₁(1 + log X)` for `C_L ≤ K L`, `C_L ≥ 1`, `L ≤ X`.
* `parameters`: `γ = (2−q')/(8d)`, `κ = 1/2`, `S = L^{1−γ}`, `H = L^γ`: `1 ≤ S ≤ L`, `L/S = H`, `2d ≤ κH` eventually.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace NlsGge.InfiniteVolume.Hierarchy.UniquenessSkeleton

open NlsGge.InfiniteVolume.Hierarchy UniquenessGeneric

/-- HI-01's hypotheses give HI-14's on `[a,b]` -/
theorem hi14_on_interval (hHI14 : HI14Statement) (j : ℕ) (hj : 1 ≤ j) {u v : ℝ → ℝ → ℂ}
    (hu : hi01IsHierarchySolution j u) (hv : hi01IsHierarchySolution j v)
    (hg : ∀ m : ℕ, m ≤ 5 * j - 3 → hi01SubpolynomialGrowth u m ∧ hi01SubpolynomialGrowth v m)
    {a b : ℝ} (hab : a ≤ b) : ∃ cj : ℝ, 0 < cj ∧
      ∃ χ ϑ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ ContDiff ℝ ∞ ϑ ∧
        NlsGge.InfiniteVolume.Analysis.IsGevrey (3 / 2) χ ∧
        (∀ x, χ x ∈ Set.Icc 0 1) ∧ (∀ x, ϑ x ∈ Set.Icc 0 1) ∧
        (∀ x ∈ Set.Icc (-1) 1, χ x = 1) ∧ tsupport χ ⊆ Set.Icc (-2) 2 ∧
        (∀ x ∈ Set.Icc (-3) 3, ϑ x = 1) ∧ tsupport ϑ ⊆ Set.Icc (-4) 4 ∧
        ∃ CL : ℕ → ℝ, (∀ L, 1 ≤ CL L) ∧
          (∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ L : ℕ, 1 ≤ L → CL L ≤ K * (L : ℝ) ^ ε) ∧
          ∀ L : ℕ, 1 ≤ L → ∀ S : ℝ, 1 ≤ S → S ≤ L →
            ∃ y : ℝ → ℝ, ContDiffOn ℝ 1 y (Set.Icc a b) ∧ ∀ t ∈ Set.Icc a b,
              let f := hi14LocalizedDifference χ L S u v t
              0 ≤ y t ∧
              cj * hi14LineSobolevNormSq j f ≤ y t ∧ y t ≤ CL L * hi14LineSobolevNormSq j f ∧
              |derivWithin y (Set.Icc a b) t| ≤
                CL L * y t + CL L / S * Real.sqrt (y t) * Real.sqrt (hi14LineSobolevNormSq (3 * j - 1) f) +
                  CL L * (L : ℝ)⁻¹ * Real.exp (-((L : ℝ) / S))
      := by
  obtain ⟨cj, hcj, h⟩ := hHI14 j hj
  have hsm : ∃ δ : ℝ, 0 < δ ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => u p.1 p.2) (Set.Ioo (a - δ) (b + δ) ×ˢ Set.univ) ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => v p.1 p.2) (Set.Ioo (a - δ) (b + δ) ×ˢ Set.univ) ∧
      ∀ t ∈ Set.Ioo (a - δ) (b + δ), ∀ x : ℝ,
        HasDerivAt (fun s => u s x) (hiGenerator j (u t) x) t ∧
        HasDerivAt (fun s => v s x) (hiGenerator j (v t) x) t :=
    ⟨1, one_pos, hu.1.contDiffOn, hv.1.contDiffOn, fun t _ x => ⟨hu.2 t x, hv.2 t x⟩⟩
  have hgr : ∀ m : ℕ, m ≤ 5 * j - 3 → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ t ∈ Set.Icc a b, ∀ x : ℝ,
      ‖iteratedDeriv m (u t) x‖ ≤ C * (1 + x ^ 2) ^ (ε / 2) ∧
      ‖iteratedDeriv m (v t) x‖ ≤ C * (1 + x ^ 2) ^ (ε / 2) := by
    intro m hm ε hε
    obtain ⟨Cu, hCu⟩ := (hg m hm).1 (|a| + |b| + 1) (by positivity) ε hε
    obtain ⟨Cv, hCv⟩ := (hg m hm).2 (|a| + |b| + 1) (by positivity) ε hε
    refine ⟨max Cu Cv, fun t ht x => ?_⟩
    have hT : |t| ≤ |a| + |b| + 1 := by
      rw [abs_le]; constructor <;> cases abs_cases a <;> cases abs_cases b <;> linarith [ht.1, ht.2]
    have hp : 0 ≤ (1 + x ^ 2) ^ (ε / 2) := by positivity
    exact ⟨(hCu t x hT).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp),
      (hCv t x hT).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hp)⟩
  exact ⟨cj, hcj, h a b hab u v hsm hgr⟩

/-- radius `r ≤ 1` and exponent `q' ≥ 1` -/
theorem comparison_reduced {c : ℕ → ℝ≥0} {aH : ℝ} {u v : ℝ → ℝ → ℂ} (hE : hi01ComparisonEnergy c aH u v) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∃ q : ℝ, 1 ≤ q ∧ q < 2 ∧ ∀ a b : ℝ, a ≤ b → ∃ C : ℝ, 0 ≤ C ∧ ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L →
        ∫⁻ t in Set.Icc a b, ∫⁻ x in Set.Icc (-3 * (L : ℝ)) (3 * (L : ℝ)),
          (positiveEnergy c aH r (u t) x + positiveEnergy c aH r (v t) x) ≤ ENNReal.ofReal (C * (L : ℝ) ^ q) := by
  obtain ⟨rH, hrH, q, hq, hb⟩ := hE
  refine ⟨min rH 1, lt_min hrH one_pos, min_le_right _ _, max q 1, le_max_right _ _, max_lt hq (by norm_num),
    fun a b hab => ?_⟩
  obtain ⟨C, L₀, hC⟩ := hb a b hab
  refine ⟨max C 0, le_max_right _ _, max L₀ 1, fun L hL => ?_⟩
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast le_trans (le_max_right L₀ 1) hL
  have hmono : ∀ (w : ℝ → ℂ) x, positiveEnergy c aH (min rH 1) w x ≤ positiveEnergy c aH rH w x :=
    fun w x => positiveEnergy_mono_radius c aH (le_of_lt (lt_min hrH one_pos)) (min_le_left _ _) w x
  calc ∫⁻ t in Set.Icc a b, ∫⁻ x in Set.Icc (-3 * (L : ℝ)) (3 * (L : ℝ)),
        (positiveEnergy c aH (min rH 1) (u t) x + positiveEnergy c aH (min rH 1) (v t) x)
      ≤ ∫⁻ t in Set.Icc a b, ∫⁻ x in Set.Icc (-3 * (L : ℝ)) (3 * (L : ℝ)),
        (positiveEnergy c aH rH (u t) x + positiveEnergy c aH rH (v t) x) :=
        lintegral_mono fun t => lintegral_mono fun x => add_le_add (hmono _ x) (hmono _ x)
    _ ≤ ENNReal.ofReal (C * (L : ℝ) ^ q) := hC L (le_trans (le_max_left _ _) hL)
    _ ≤ ENNReal.ofReal (max C 0 * (L : ℝ) ^ max q 1) := by
        apply ENNReal.ofReal_le_ofReal
        have h1 : (L : ℝ) ^ q ≤ (L : ℝ) ^ max q 1 := Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)
        have h2 : 0 ≤ (L : ℝ) ^ q := by positivity
        calc C * (L : ℝ) ^ q ≤ max C 0 * (L : ℝ) ^ q := mul_le_mul_of_nonneg_right (le_max_left _ _) h2
          _ ≤ _ := mul_le_mul_of_nonneg_left h1 (le_max_right _ _)

/-- `E_L(t)` -/
def energyL (c : ℕ → ℝ≥0) (aH r : ℝ) (u v : ℝ → ℝ → ℂ) (L : ℕ) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Set.Icc (-3 * (L : ℝ)) (3 * (L : ℝ)), (positiveEnergy c aH r (u t) x + positiveEnergy c aH r (v t) x)

theorem measurable_energyL {j : ℕ} {u v : ℝ → ℝ → ℂ} (hu : hi01IsHierarchySolution j u)
    (hv : hi01IsHierarchySolution j v) (c : ℕ → ℝ≥0) (aH r : ℝ) (L : ℕ) :
    Measurable (energyL c aH r u v L) := by
  have hmu := measurable_slice_positiveEnergy (F := fun p : ℝ × ℝ => u p.1 p.2) hu.1 c aH r
  have hmv := measurable_slice_positiveEnergy (F := fun p : ℝ × ℝ => v p.1 p.2) hv.1 c aH r
  exact (hmu.add hmv).lintegral_prod_right'

theorem ae_energyL_lt_top {c : ℕ → ℝ≥0} {aH r : ℝ} {u v : ℝ → ℝ → ℂ} {j : ℕ}
    (hu : hi01IsHierarchySolution j u) (hv : hi01IsHierarchySolution j v) {a b C : ℝ} {L : ℕ}
    (hb : ∫⁻ t in Set.Icc a b, energyL c aH r u v L t ≤ ENNReal.ofReal C) :
    ∀ᵐ t ∂(volume.restrict (Set.Icc a b)), energyL c aH r u v L t < ⊤ :=
  ae_lt_top (measurable_energyL hu hv c aH r L) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb)

theorem cell_subset (L i : ℕ) (hi : i < 4 * L) : cell L i ⊆ Set.Icc (-3 * (L : ℝ)) (3 * (L : ℝ)) := by
  intro x hx
  rw [cell, mem_Icc] at hx
  have hi' : (i : ℝ) + 1 ≤ 4 * L := by exact_mod_cast hi
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  rw [mem_Icc]; constructor <;> linarith [hx.1, hx.2]

/-- every cell energy is `≤ X_L(t)` when `E_L(t) < ⊤` -/
theorem cell_energy_le_X {c : ℕ → ℝ≥0} {aH r : ℝ} {u v : ℝ → ℝ → ℂ} {L : ℕ} {t : ℝ}
    (hfin : energyL c aH r u v L t < ⊤) (i : ℕ) (hi : i < 4 * L) :
    ∫⁻ x in cell L i, positiveEnergy c aH r (u t) x ≤
        ENNReal.ofReal (1 + L + (energyL c aH r u v L t).toReal) ∧
      ∫⁻ x in cell L i, positiveEnergy c aH r (v t) x ≤
        ENNReal.ofReal (1 + L + (energyL c aH r u v L t).toReal) := by
  have hE : energyL c aH r u v L t ≤ ENNReal.ofReal (1 + L + (energyL c aH r u v L t).toReal) := by
    rw [← ENNReal.ofReal_toReal hfin.ne]
    apply ENNReal.ofReal_le_ofReal
    rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    have : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    linarith
  have hsub := cell_subset L i hi
  constructor
  · refine le_trans ?_ hE
    calc ∫⁻ x in cell L i, positiveEnergy c aH r (u t) x
        ≤ ∫⁻ x in Set.Icc (-3 * (L : ℝ)) (3 * (L : ℝ)), positiveEnergy c aH r (u t) x := lintegral_mono_set hsub
      _ ≤ energyL c aH r u v L t := lintegral_mono fun x => le_self_add
  · refine le_trans ?_ hE
    calc ∫⁻ x in cell L i, positiveEnergy c aH r (v t) x
        ≤ ∫⁻ x in Set.Icc (-3 * (L : ℝ)) (3 * (L : ℝ)), positiveEnergy c aH r (v t) x := lintegral_mono_set hsub
      _ ≤ energyL c aH r u v L t := lintegral_mono fun x => le_add_self

/-- jets of order `< d` on the cells -/
theorem cell_jet_bound {u v : ℝ → ℝ → ℂ} {a b : ℝ} (d : ℕ) {η : ℝ} (hη : 0 < η)
    (hgr : ∀ m < d, ∃ C : ℝ, ∀ t ∈ Set.Icc a b, ∀ x : ℝ,
      ‖iteratedDeriv m (u t) x‖ ≤ C * (1 + x ^ 2) ^ (η / 2) ∧
      ‖iteratedDeriv m (v t) x‖ ≤ C * (1 + x ^ 2) ^ (η / 2)) :
    ∃ Cm : ℝ, 0 ≤ Cm ∧ ∀ L : ℕ, 1 ≤ L → ∀ t ∈ Set.Icc a b, ∀ i < 4 * L, ∀ m < d, ∀ x ∈ cell L i,
      ‖iteratedDeriv m (u t) x‖ ≤ Cm * 10 ^ (η / 2) * (L : ℝ) ^ η ∧
      ‖iteratedDeriv m (v t) x‖ ≤ Cm * 10 ^ (η / 2) * (L : ℝ) ^ η := by
  choose! C hC using hgr
  refine ⟨∑ m ∈ Finset.range d, max (C m) 0, Finset.sum_nonneg fun m _ => le_max_right _ _,
    fun L hL t ht i hi m hm x hx => ?_⟩
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hxL : |x| ≤ 2 * L + 1 := by
    have hx' := hx
    rw [cell, mem_Icc] at hx'
    have hi' : (i : ℝ) + 1 ≤ 4 * L := by exact_mod_cast hi
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    rw [abs_le]
    constructor <;> linarith [hx'.1, hx'.2]
  have hCm : max (C m) 0 ≤ ∑ m ∈ Finset.range d, max (C m) 0 :=
    Finset.single_le_sum (f := fun m => max (C m) 0) (fun m _ => le_max_right _ _) (Finset.mem_range.mpr hm)
  have hp : 0 ≤ (1 + x ^ 2) ^ (η / 2) := by positivity
  have hg := growth_on_cells (C := ∑ m ∈ Finset.range d, max (C m) 0) hL1 hxL hη.le
    (Finset.sum_nonneg fun m _ => le_max_right _ _)
  obtain ⟨h1, h2⟩ := hC m hm t ht x
  have hle : C m * (1 + x ^ 2) ^ (η / 2) ≤ (∑ m ∈ Finset.range d, max (C m) 0) * (1 + x ^ 2) ^ (η / 2) :=
    mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hCm) hp
  exact ⟨h1.trans (hle.trans hg), h2.trans (hle.trans hg)⟩

/-- `B_L ≤ K_B L^{η D₀}` -/
theorem B_le {A₀ Cm η : ℝ} (hA₀ : 0 ≤ A₀) (hCm : 0 ≤ Cm) (hη : 0 < η) (D₀ : ℕ) {L : ℝ} (hL : 1 ≤ L) :
    A₀ * (1 + Cm * 10 ^ (η / 2) * L ^ η) ^ D₀ + 1 ≤
      (A₀ * (1 + Cm * 10 ^ (η / 2)) ^ D₀ + 1) * L ^ (η * D₀) := by
  have h1 : 1 ≤ L ^ (η * D₀) := Real.one_le_rpow hL (by positivity)
  rcases Nat.eq_zero_or_pos D₀ with hD | hD
  · subst hD; simp
  have hb := one_add_pow_le_of_subpoly (K := Cm * 10 ^ (η / 2)) (by positivity) hL
    (ε := η * D₀) (by positivity) D₀
  have hdiv : η * D₀ / D₀ = η := by field_simp
  rw [hdiv] at hb
  nlinarith [mul_le_mul_of_nonneg_left hb hA₀]

/-- `h_L B_L ≤ 1` for all large `L`, when `B_L ≤ K L^{1/(4d)}` and `X ≥ L` -/
theorem hB_eventually {r K : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hK : 0 ≤ K) {d : ℕ} (hd : 1 ≤ d) :
    ∀ᶠ L : ℕ in atTop, ∀ X : ℝ, (L : ℝ) ≤ X → ∀ B : ℝ, 0 ≤ B → B ≤ K * (L : ℝ) ^ (1 / (4 * (d : ℝ))) →
      r * X ^ (-(1 / (2 * (d : ℝ)))) * B ≤ 1 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have ht := (tendsto_natCast_rpow_neg (e := -(1 / (4 * (d : ℝ)))) (by
    have : 0 < 1 / (4 * (d : ℝ)) := by positivity
    linarith)).const_mul K
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (ge_mem_nhds one_pos), eventually_ge_atTop 1] with L hL hL1 X hLX B hB0 hB
  have hL1' : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hL0 : (0 : ℝ) < L := by linarith
  have hX0 : 0 < X := by linarith
  have h1 : X ^ (-(1 / (2 * (d : ℝ)))) ≤ (L : ℝ) ^ (-(1 / (2 * (d : ℝ)))) :=
    Real.rpow_le_rpow_of_nonpos hL0 hLX (by
      have : 0 ≤ 1 / (2 * (d : ℝ)) := by positivity
      linarith)
  have h2 : (L : ℝ) ^ (-(1 / (2 * (d : ℝ)))) * (L : ℝ) ^ (1 / (4 * (d : ℝ))) = (L : ℝ) ^ (-(1 / (4 * (d : ℝ)))) := by
    rw [← Real.rpow_add hL0]; congr 1; field_simp; ring
  have hXp : 0 ≤ X ^ (-(1 / (2 * (d : ℝ)))) := by positivity
  calc r * X ^ (-(1 / (2 * (d : ℝ)))) * B ≤ 1 * (L : ℝ) ^ (-(1 / (2 * (d : ℝ)))) * (K * (L : ℝ) ^ (1 / (4 * (d : ℝ)))) := by
        gcongr
    _ = K * (L : ℝ) ^ (-(1 / (4 * (d : ℝ)))) := by rw [← h2]; ring
    _ ≤ 1 := hL

/-- `log C_L ≤ A₁(1 + log X)` -/
theorem log_CL_le {CL K L X : ℝ} (hCL : 1 ≤ CL) (hK : CL ≤ K * L) (hL : 1 ≤ L) (hLX : L ≤ X) :
    Real.log CL ≤ (|Real.log K| + 1) * (1 + Real.log X) := by
  have hL0 : 0 < L := by linarith
  have hK0 : 0 < K := by
    by_contra h; push_neg at h; nlinarith
  have h1 := Real.log_le_log (by linarith) hK
  rw [Real.log_mul hK0.ne' hL0.ne'] at h1
  have h2 : Real.log L ≤ Real.log X := Real.log_le_log hL0 hLX
  have hlX : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  nlinarith [le_abs_self (Real.log K), abs_nonneg (Real.log K)]

/-- the parameters `S = L^{1−γ}`, `H = L^γ` -/
theorem parameters {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {L : ℝ} (hL : 1 ≤ L) :
    1 ≤ L ^ (1 - γ) ∧ L ^ (1 - γ) ≤ L ∧ L / L ^ (1 - γ) = L ^ γ ∧ 0 ≤ L ^ γ := by
  have hL0 : 0 < L := by linarith
  refine ⟨Real.one_le_rpow hL (by linarith), ?_, ?_, by positivity⟩
  · calc L ^ (1 - γ) ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
      _ = L := Real.rpow_one L
  · rw [div_eq_iff (Real.rpow_pos_of_pos hL0 _).ne', ← Real.rpow_add hL0]; simp

end NlsGge.InfiniteVolume.Hierarchy.UniquenessSkeleton
