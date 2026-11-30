import Mathlib
import NlsGge.InfiniteVolume.PositiveEnergy.Comparison.Spatial
import NlsGge.InfiniteVolume.PositiveEnergy.Comparison.MOHelpers
import NlsGge.Hierarchy.Positive.TopGrades

/-!
# MO-10: individual weighted integrability (`thm:MO-10`)

Export `NlsGge.InfiniteVolume.PositiveEnergy.individual_weighted_norms`

(a one-line form of the Hölder + AM-GM step), `ρ_{2s} ≥ |u|^{2s+2}` (IN-TOP-GRADES), the finite-cell
block estimate of MO-09 multiplied by the sup of `χ_y²` on `I_n` (`≤ e^{6λ} χ_y²` on `J_n`), and
summation over `n ∈ ℤ` with the bounded overlap `3` of the padded cells (`MOHelpers`).  No `sorry`.
-/
set_option autoImplicit false

noncomputable section
open scoped ContDiff ENNReal NNReal
open MeasureTheory NlsGge.Hierarchy.Positive

namespace NlsGge.InfiniteVolume.PositiveEnergy

/-! ### Basic facts on the spatial weight -/

lemma chiWeight_continuous (lam y : ℝ) : Continuous (chiWeight lam y) := by
  unfold chiWeight
  fun_prop

lemma chiWeight_pos (lam y x : ℝ) : 0 < chiWeight lam y x := Real.exp_pos _

lemma chiWeight_translate (lam y x : ℝ) : chiWeight lam y x = chiWeight lam 0 (x - y) := by
  simp [chiWeight]

lemma lintegral_chi_translate (lam y : ℝ) :
    ∫⁻ x, ENNReal.ofReal (chiWeight lam y x ^ 2) = chiMass lam := by
  unfold chiMass
  simp_rw [chiWeight_translate lam y]
  exact lintegral_sub_right_eq_self (fun x => ENNReal.ofReal (chiWeight lam 0 x ^ 2)) y

lemma density_nonneg' (u : ℝ → ℂ) (j : ℕ) (x : ℝ) : 0 ≤ density j u x := by
  unfold density; exact Finset.sum_nonneg fun m _ => by positivity

/-- `m_λ = ∫ χ_0² < ⊤`. -/
lemma chiMass_lt_top {lam : ℝ} (hlam : 0 < lam) : chiMass lam < ⊤ := by
  unfold chiMass
  have hK : ∀ x : ℝ, chiWeight lam 0 x ^ 2 ≤ (1 / (2 * lam ^ 2)) * (1 + x ^ 2)⁻¹ := by
    intro x
    have hs : 0 < Real.sqrt (1 + (x - 0) ^ 2) := Real.sqrt_pos.2 (by positivity)
    set t : ℝ := 2 * lam * Real.sqrt (1 + (x - 0) ^ 2) with ht
    have htpos : 0 < t := by positivity
    have hexp : t ^ 2 / 2 ≤ Real.exp t := by
      have := Real.pow_div_factorial_le_exp t htpos.le 2
      simpa [Nat.factorial] using this
    have hsq : Real.sqrt (1 + (x - 0) ^ 2) ^ 2 = 1 + x ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]; ring
    have hc : chiWeight lam 0 x ^ 2 = (Real.exp t)⁻¹ := by
      unfold chiWeight
      rw [← Real.exp_nat_mul, ← Real.exp_neg, ht]
      congr 1; push_cast; ring
    rw [hc]
    have h1 : (Real.exp t)⁻¹ ≤ (t ^ 2 / 2)⁻¹ := inv_anti₀ (by positivity) hexp
    refine h1.trans (le_of_eq ?_)
    have : t ^ 2 = 4 * lam ^ 2 * (1 + x ^ 2) := by
      rw [ht, mul_pow, mul_pow, hsq]; ring
    rw [this]
    field_simp
    ring
  have hint : Integrable (fun x : ℝ => (1 / (2 * lam ^ 2)) * (1 + x ^ 2)⁻¹) :=
    (integrable_inv_one_add_sq).const_mul _
  calc ∫⁻ x, ENNReal.ofReal (chiWeight lam 0 x ^ 2)
      ≤ ∫⁻ x, ENNReal.ofReal ((1 / (2 * lam ^ 2)) * (1 + x ^ 2)⁻¹) :=
        lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hK x)
    _ < ⊤ := hint.lintegral_lt_top

/-! ### Part 2: the mass bound -/

lemma mass_le_chiMass_add (lam y : ℝ) {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) {s : ℕ} (_hs : 1 ≤ s) :
    massIntegral lam y u ≤ chiMass lam + weightedIntegral lam y u s := by
  have hχ : Continuous fun x => chiWeight lam y x ^ 2 := (chiWeight_continuous lam y).pow 2
  have hcd : Continuous fun x => density s u x := Comparison.density_continuous hu s
  have hpt : ∀ x, ENNReal.ofReal (chiWeight lam y x ^ 2 * ‖u x‖ ^ 2) ≤
      ENNReal.ofReal (chiWeight lam y x ^ 2) +
        ENNReal.ofReal (chiWeight lam y x ^ 2 * density s u x) := by
    intro x
    have hχ0 : 0 ≤ chiWeight lam y x ^ 2 := by positivity
    have htop := (top_two_grades.2.2.1 u hu s x)
    have h1 : ‖u x‖ ^ 2 ≤ 1 + ‖u x‖ ^ (2 * s + 2) := by
      set t : ℝ := ‖u x‖ ^ 2 with ht
      have ht0 : 0 ≤ t := by positivity
      have hpow : ‖u x‖ ^ (2 * s + 2) = t ^ (s + 1) := by rw [ht, ← pow_mul]; ring_nf
      rw [hpow]
      rcases le_total t 1 with h | h
      · have : 0 ≤ t ^ (s + 1) := by positivity
        linarith
      · have : t ≤ t ^ (s + 1) := by
          calc t = t ^ 1 := (pow_one t).symm
            _ ≤ t ^ (s + 1) := pow_le_pow_right₀ h (by omega)
        linarith
    rw [← ENNReal.ofReal_add hχ0 (mul_nonneg hχ0 (density_nonneg' u s x))]
    refine ENNReal.ofReal_le_ofReal ?_
    calc chiWeight lam y x ^ 2 * ‖u x‖ ^ 2 ≤ chiWeight lam y x ^ 2 * (1 + density s u x) :=
          mul_le_mul_of_nonneg_left (by linarith) hχ0
      _ = _ := by ring
  unfold massIntegral weightedIntegral
  calc ∫⁻ x, ENNReal.ofReal (chiWeight lam y x ^ 2 * ‖u x‖ ^ 2)
      ≤ ∫⁻ x, (ENNReal.ofReal (chiWeight lam y x ^ 2) +
          ENNReal.ofReal (chiWeight lam y x ^ 2 * density s u x)) := lintegral_mono hpt
    _ = (∫⁻ x, ENNReal.ofReal (chiWeight lam y x ^ 2)) +
          ∫⁻ x, ENNReal.ofReal (chiWeight lam y x ^ 2 * density s u x) :=
        lintegral_add_left (f := fun x => ENNReal.ofReal (chiWeight lam y x ^ 2))
          (ENNReal.measurable_ofReal.comp hχ.measurable) _
    _ = chiMass lam + _ := by rw [lintegral_chi_translate]

/-! ### Part 3: the cell estimate and summation -/

lemma lintegral_Icc_ofReal {g : ℝ → ℝ} (hg : Continuous g) (hnn : ∀ x, 0 ≤ g x) {a b : ℝ}
    (hab : a ≤ b) :
    ∫⁻ x in Set.Icc a b, ENNReal.ofReal (g x) = ENNReal.ofReal (∫ x in a..b, g x) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (hg.integrableOn_Icc) (Filter.Eventually.of_forall hnn),
    intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]

lemma lintegral_Ioo_ofReal {g : ℝ → ℝ} (hg : Continuous g) (hnn : ∀ x, 0 ≤ g x) {a b : ℝ}
    (hab : a ≤ b) :
    ∫⁻ x in Set.Ioo a b, ENNReal.ofReal (g x) = ENNReal.ofReal (∫ x in a..b, g x) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
      ((hg.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self) (Filter.Eventually.of_forall hnn),
    intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]

/-- the cell estimate with the spatial weight (real form). -/
lemma cell_bound {lam : ℝ} (hlam : 0 < lam) (y : ℝ) {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u)
    {wj ws C0 : ℝ} (hwj : 0 ≤ wj) (hws : 0 ≤ ws) (hC0 : 0 ≤ C0) {j s : ℕ} (n : ℤ)
    (hblock : wj * (∫ x in (n : ℝ)..((n : ℝ) + 1), density j u x) ≤
      C0 * ((∫ x in ((n : ℝ) - 1)..((n : ℝ) + 2), ‖u x‖ ^ 2) +
        ws * (∫ x in ((n : ℝ) - 1)..((n : ℝ) + 2), density s u x))) :
    (∫ x in (n : ℝ)..((n : ℝ) + 1), wj * (chiWeight lam y x ^ 2 * density j u x)) ≤
      Real.exp (6 * lam) * C0 *
        ((∫ x in ((n : ℝ) - 1)..((n : ℝ) + 2), chiWeight lam y x ^ 2 * ‖u x‖ ^ 2) +
          ws * (∫ x in ((n : ℝ) - 1)..((n : ℝ) + 2), chiWeight lam y x ^ 2 * density s u x)) := by
  have hχc : Continuous fun x => chiWeight lam y x ^ 2 := (chiWeight_continuous lam y).pow 2
  have hdj : Continuous fun x => density j u x := Comparison.density_continuous hu j
  have hds : Continuous fun x => density s u x := Comparison.density_continuous hu s
  have hun : Continuous fun x => ‖u x‖ ^ 2 := hu.continuous.norm.pow 2
  have hn1 : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have hn2 : (n : ℝ) - 1 ≤ (n : ℝ) + 2 := by linarith
  -- a maximizer of `χ²` on `I_n`
  obtain ⟨xn, hxn, hmax⟩ := (isCompact_Icc (a := (n : ℝ)) (b := (n : ℝ) + 1)).exists_isMaxOn
    (Set.nonempty_Icc.2 hn1) hχc.continuousOn
  set M : ℝ := chiWeight lam y xn ^ 2 with hM
  have hM0 : 0 ≤ M := by positivity
  have hpt : ∀ x ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1), chiWeight lam y x ^ 2 ≤ M := fun x hx => hmax hx
  have hJ : ∀ x ∈ Set.Icc ((n : ℝ) - 1) ((n : ℝ) + 2), M ≤ Real.exp (6 * lam) * chiWeight lam y x ^ 2 := by
    intro x hx
    apply Comparison.chiWeight_sq_le hlam y
    rw [abs_le]
    constructor <;> linarith [hxn.1, hxn.2, hx.1, hx.2]
  have hρj0 : ∀ x, 0 ≤ density j u x := density_nonneg' u j
  have hρs0 : ∀ x, 0 ≤ density s u x := density_nonneg' u s
  -- step 1
  have s1 : (∫ x in (n : ℝ)..((n : ℝ) + 1), wj * (chiWeight lam y x ^ 2 * density j u x)) ≤
      M * (wj * ∫ x in (n : ℝ)..((n : ℝ) + 1), density j u x) := by
    have : M * (wj * ∫ x in (n : ℝ)..((n : ℝ) + 1), density j u x) =
        ∫ x in (n : ℝ)..((n : ℝ) + 1), M * (wj * density j u x) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [this]
    refine intervalIntegral.integral_mono_on hn1
      ((continuous_const.mul (hχc.mul hdj)).intervalIntegrable _ _)
      ((continuous_const.mul (continuous_const.mul hdj)).intervalIntegrable _ _) fun x hx => ?_
    have h1 := hpt x hx
    have h2 := hρj0 x
    calc wj * (chiWeight lam y x ^ 2 * density j u x) = wj * density j u x * chiWeight lam y x ^ 2 := by ring
      _ ≤ wj * density j u x * M := mul_le_mul_of_nonneg_left h1 (mul_nonneg hwj h2)
      _ = M * (wj * density j u x) := by ring
  -- step 2
  have s2 : M * (wj * ∫ x in (n : ℝ)..((n : ℝ) + 1), density j u x) ≤
      M * (C0 * ((∫ x in ((n : ℝ) - 1)..((n : ℝ) + 2), ‖u x‖ ^ 2) +
        ws * (∫ x in ((n : ℝ) - 1)..((n : ℝ) + 2), density s u x))) :=
    mul_le_mul_of_nonneg_left hblock hM0
  -- step 3
  have s3 : M * (C0 * ((∫ x in ((n : ℝ) - 1)..((n : ℝ) + 2), ‖u x‖ ^ 2) +
        ws * (∫ x in ((n : ℝ) - 1)..((n : ℝ) + 2), density s u x))) ≤
      Real.exp (6 * lam) * C0 *
        ((∫ x in ((n : ℝ) - 1)..((n : ℝ) + 2), chiWeight lam y x ^ 2 * ‖u x‖ ^ 2) +
          ws * (∫ x in ((n : ℝ) - 1)..((n : ℝ) + 2), chiWeight lam y x ^ 2 * density s u x)) := by
    have i1 : M * (∫ x in ((n : ℝ) - 1)..((n : ℝ) + 2), ‖u x‖ ^ 2) ≤
        Real.exp (6 * lam) * (∫ x in ((n : ℝ) - 1)..((n : ℝ) + 2), chiWeight lam y x ^ 2 * ‖u x‖ ^ 2) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on hn2 ((continuous_const.mul hun).intervalIntegrable _ _)
        ((continuous_const.mul (hχc.mul hun)).intervalIntegrable _ _) fun x hx => by
          calc M * ‖u x‖ ^ 2 ≤ (Real.exp (6 * lam) * chiWeight lam y x ^ 2) * ‖u x‖ ^ 2 :=
                mul_le_mul_of_nonneg_right (hJ x hx) (by positivity)
            _ = _ := by ring
    have i2 : M * (∫ x in ((n : ℝ) - 1)..((n : ℝ) + 2), density s u x) ≤
        Real.exp (6 * lam) * (∫ x in ((n : ℝ) - 1)..((n : ℝ) + 2), chiWeight lam y x ^ 2 * density s u x) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on hn2 ((continuous_const.mul hds).intervalIntegrable _ _)
        ((continuous_const.mul (hχc.mul hds)).intervalIntegrable _ _) fun x hx => by
          calc M * density s u x ≤ (Real.exp (6 * lam) * chiWeight lam y x ^ 2) * density s u x :=
                mul_le_mul_of_nonneg_right (hJ x hx) (hρs0 x)
            _ = _ := by ring
    calc M * (C0 * ((∫ x in ((n : ℝ) - 1)..((n : ℝ) + 2), ‖u x‖ ^ 2) +
          ws * (∫ x in ((n : ℝ) - 1)..((n : ℝ) + 2), density s u x)))
        = C0 * ((M * ∫ x in ((n : ℝ) - 1)..((n : ℝ) + 2), ‖u x‖ ^ 2) +
          ws * (M * ∫ x in ((n : ℝ) - 1)..((n : ℝ) + 2), density s u x)) := by ring
      _ ≤ C0 * (Real.exp (6 * lam) * (∫ x in ((n : ℝ) - 1)..((n : ℝ) + 2), chiWeight lam y x ^ 2 * ‖u x‖ ^ 2) +
          ws * (Real.exp (6 * lam) * ∫ x in ((n : ℝ) - 1)..((n : ℝ) + 2), chiWeight lam y x ^ 2 * density s u x)) :=
          mul_le_mul_of_nonneg_left (add_le_add i1 (mul_le_mul_of_nonneg_left i2 hws)) hC0
      _ = _ := by ring
  exact s1.trans (s2.trans s3)

lemma weight_nonneg_real {p a b : ℝ} (hb : 0 < b) (j : ℕ) :
    0 ≤ b ^ (2 * j) / ((j.factorial : ℝ) ^ p * ((j : ℝ) + 1) ^ a) := by positivity

lemma weight_mul_weightedIntegral {p a b : ℝ} (hb : 0 < b) (lam y : ℝ) (u : ℝ → ℂ) (j : ℕ) :
    weight p a b j * weightedIntegral lam y u j =
      ∫⁻ x, ENNReal.ofReal (b ^ (2 * j) / ((j.factorial : ℝ) ^ p * ((j : ℝ) + 1) ^ a) *
        (chiWeight lam y x ^ 2 * density j u x)) := by
  unfold weight weightedIntegral
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_mul (weight_nonneg_real hb j)]

/-- the global bound (real constant chosen from the MO-09 block constant). -/
lemma global_individual_bound {p b a lam : ℝ} (hp : 2 ≤ p) (hb : 0 < b) (ha : 0 ≤ a)
    (hlam : 0 < lam) {j s : ℕ} (hj : j < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : ℝ → ℂ) (y : ℝ), ContDiff ℝ ∞ u →
      weight p a b j * weightedIntegral lam y u j ≤
        ENNReal.ofReal C * (massIntegral lam y u + weight p a b s * weightedIntegral lam y u s) := by
  obtain ⟨C0, hC0⟩ := finite_block_on_padded_cell hp hb ha s (by omega) j hj
  set C1 : ℝ := max C0 0 with hC1
  have hC10 : 0 ≤ C1 := le_max_right _ _
  refine ⟨3 * (Real.exp (6 * lam) * C1), by positivity, fun u y hu => ?_⟩
  set wj : ℝ := b ^ (2 * j) / ((j.factorial : ℝ) ^ p * ((j : ℝ) + 1) ^ a) with hwj
  set ws : ℝ := b ^ (2 * s) / ((s.factorial : ℝ) ^ p * ((s : ℝ) + 1) ^ a) with hws
  have hwj0 : 0 ≤ wj := weight_nonneg_real hb j
  have hws0 : 0 ≤ ws := weight_nonneg_real hb s
  have hχc : Continuous fun x => chiWeight lam y x ^ 2 := (chiWeight_continuous lam y).pow 2
  have hdj : Continuous fun x => density j u x := Comparison.density_continuous hu j
  have hds : Continuous fun x => density s u x := Comparison.density_continuous hu s
  have hun : Continuous fun x => ‖u x‖ ^ 2 := hu.continuous.norm.pow 2
  have hρj0 := density_nonneg' u j
  have hρs0 := density_nonneg' u s
  -- cell inequality in `ℝ≥0∞`
  set f : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (wj * (chiWeight lam y x ^ 2 * density j u x)) with hf
  set g : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (chiWeight lam y x ^ 2 * ‖u x‖ ^ 2) +
    ENNReal.ofReal (ws * (chiWeight lam y x ^ 2 * density s u x)) with hg
  have hgm : Measurable g := by
    refine Measurable.add (ENNReal.measurable_ofReal.comp (hχc.mul hun).measurable)
      (ENNReal.measurable_ofReal.comp (continuous_const.mul (hχc.mul hds)).measurable)
  have hcell : ∀ n : ℤ, ∫⁻ x in Set.Icc (n : ℝ) ((n : ℝ) + 1), f x ≤
      ENNReal.ofReal (Real.exp (6 * lam) * C1) *
        ∫⁻ x in Set.Ioo ((n : ℝ) - 1) ((n : ℝ) + 2), g x := by
    intro n
    have hn1 : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
    have hn2 : (n : ℝ) - 1 ≤ (n : ℝ) + 2 := by linarith
    have hblock : wj * (∫ x in (n : ℝ)..((n : ℝ) + 1), density j u x) ≤
        C1 * ((∫ x in ((n : ℝ) - 1)..((n : ℝ) + 2), ‖u x‖ ^ 2) +
          ws * (∫ x in ((n : ℝ) - 1)..((n : ℝ) + 2), density s u x)) := by
      refine (hC0 n u hu).trans ?_
      have hnn : 0 ≤ (∫ x in ((n : ℝ) - 1)..((n : ℝ) + 2), ‖u x‖ ^ 2) +
          ws * (∫ x in ((n : ℝ) - 1)..((n : ℝ) + 2), density s u x) := by
        have i1 : 0 ≤ ∫ x in ((n : ℝ) - 1)..((n : ℝ) + 2), ‖u x‖ ^ 2 :=
          intervalIntegral.integral_nonneg hn2 fun x _ => by positivity
        have i2 : 0 ≤ ∫ x in ((n : ℝ) - 1)..((n : ℝ) + 2), density s u x :=
          intervalIntegral.integral_nonneg hn2 fun x _ => hρs0 x
        positivity
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hnn
    have hreal := cell_bound hlam y hu hwj0 hws0 hC10 n hblock
    have hA : 0 ≤ ∫ x in ((n : ℝ) - 1)..((n : ℝ) + 2), chiWeight lam y x ^ 2 * ‖u x‖ ^ 2 :=
      intervalIntegral.integral_nonneg hn2 fun x _ => by positivity
    have hB : 0 ≤ ∫ x in ((n : ℝ) - 1)..((n : ℝ) + 2), chiWeight lam y x ^ 2 * density s u x :=
      intervalIntegral.integral_nonneg hn2 fun x _ => mul_nonneg (by positivity) (hρs0 x)
    have hL : ∫⁻ x in Set.Icc (n : ℝ) ((n : ℝ) + 1), f x =
        ENNReal.ofReal (∫ x in (n : ℝ)..((n : ℝ) + 1),
          wj * (chiWeight lam y x ^ 2 * density j u x)) :=
      lintegral_Icc_ofReal (continuous_const.mul (hχc.mul hdj))
        (fun x => mul_nonneg hwj0 (mul_nonneg (by positivity) (hρj0 x))) hn1
    have hR : ∫⁻ x in Set.Ioo ((n : ℝ) - 1) ((n : ℝ) + 2), g x =
        ENNReal.ofReal (∫ x in ((n : ℝ) - 1)..((n : ℝ) + 2), chiWeight lam y x ^ 2 * ‖u x‖ ^ 2) +
          ENNReal.ofReal (ws * ∫ x in ((n : ℝ) - 1)..((n : ℝ) + 2),
            chiWeight lam y x ^ 2 * density s u x) := by
      have hadd : ∫⁻ x in Set.Ioo ((n : ℝ) - 1) ((n : ℝ) + 2), g x =
          (∫⁻ x in Set.Ioo ((n : ℝ) - 1) ((n : ℝ) + 2),
            ENNReal.ofReal (chiWeight lam y x ^ 2 * ‖u x‖ ^ 2)) +
          ∫⁻ x in Set.Ioo ((n : ℝ) - 1) ((n : ℝ) + 2),
            ENNReal.ofReal (ws * (chiWeight lam y x ^ 2 * density s u x)) :=
        lintegral_add_left (f := fun x => ENNReal.ofReal (chiWeight lam y x ^ 2 * ‖u x‖ ^ 2))
          (ENNReal.measurable_ofReal.comp (hχc.mul hun).measurable) _
      have hcA : Continuous fun x => chiWeight lam y x ^ 2 * ‖u x‖ ^ 2 := hχc.mul hun
      have hcB : Continuous fun x => ws * (chiWeight lam y x ^ 2 * density s u x) :=
        continuous_const.mul (hχc.mul hds)
      have hnA : ∀ x, 0 ≤ chiWeight lam y x ^ 2 * ‖u x‖ ^ 2 := fun x => by positivity
      have hnB : ∀ x, 0 ≤ ws * (chiWeight lam y x ^ 2 * density s u x) := fun x =>
        mul_nonneg hws0 (mul_nonneg (by positivity) (hρs0 x))
      rw [hadd, lintegral_Ioo_ofReal hcA hnA hn2, lintegral_Ioo_ofReal hcB hnB hn2,
        intervalIntegral.integral_const_mul]
    rw [hL, hR, ← ENNReal.ofReal_add hA (mul_nonneg hws0 hB), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by
      have := hreal
      rw [intervalIntegral.integral_const_mul] at this ⊢
      linarith [this])
  have hglob := Comparison.lintegral_le_of_cells (f := f) hgm (ENNReal.ofReal (Real.exp (6 * lam) * C1)) hcell
  have hfeq : weight p a b j * weightedIntegral lam y u j = ∫⁻ x, f x :=
    weight_mul_weightedIntegral hb lam y u j
  have hgeq : massIntegral lam y u + weight p a b s * weightedIntegral lam y u s = ∫⁻ x, g x := by
    have hadd : ∫⁻ x, g x = (∫⁻ x, ENNReal.ofReal (chiWeight lam y x ^ 2 * ‖u x‖ ^ 2)) +
        ∫⁻ x, ENNReal.ofReal (ws * (chiWeight lam y x ^ 2 * density s u x)) :=
      lintegral_add_left (f := fun x => ENNReal.ofReal (chiWeight lam y x ^ 2 * ‖u x‖ ^ 2))
        (ENNReal.measurable_ofReal.comp (hχc.mul hun).measurable) _
    rw [hadd]
    unfold massIntegral
    congr 1
    exact weight_mul_weightedIntegral hb lam y u s
  rw [hfeq, hgeq]
  calc ∫⁻ x, f x ≤ 3 * ENNReal.ofReal (Real.exp (6 * lam) * C1) * ∫⁻ x, g x := hglob
    _ = ENNReal.ofReal (3 * (Real.exp (6 * lam) * C1)) * ∫⁻ x, g x := by
        have h3 : ENNReal.ofReal (3 * (Real.exp (6 * lam) * C1)) =
            3 * ENNReal.ofReal (Real.exp (6 * lam) * C1) := by
          rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
          simp
        rw [h3]

/-! ### The target theorem -/

lemma coe_ne_zero_of_delta {δ : ℝ} (hδ : 0 < δ) {c : ℝ≥0} (h : δ ≤ (c : ℝ)) : (c : ℝ≥0∞) ≠ 0 := by
  have : (0 : ℝ) < (c : ℝ) := lt_of_lt_of_le hδ h
  exact ENNReal.coe_ne_zero.2 (by
    intro h0; rw [h0] at this; simp at this)

lemma weight_ne_zero {p a b : ℝ} (hb : 0 < b) (s : ℕ) : weight p a b s ≠ 0 := by
  unfold weight
  exact (ENNReal.ofReal_pos.2 (by positivity)).ne'

lemma term_le_sparseEnergy (c : ℕ → ℝ≥0) (p a b lam y : ℝ) (u : ℝ → ℂ) (s : ℕ) :
    (c s : ℝ≥0∞) * (weight p a b s * weightedIntegral lam y u s) ≤ sparseEnergy c p a b lam y u := by
  unfold sparseEnergy
  calc (c s : ℝ≥0∞) * (weight p a b s * weightedIntegral lam y u s)
      = (c s : ℝ≥0∞) * weight p a b s * weightedIntegral lam y u s := (mul_assoc _ _ _).symm
    _ ≤ _ := ENNReal.le_tsum (f := fun k : ℕ => (c k : ℝ≥0∞) * weight p a b k *
      weightedIntegral lam y u k) s

/-- **MO-10** (`thm:MO-10`): individual weighted integrability. -/
theorem individual_weighted_norms {p b a lam : ℝ} (hp : 2 ≤ p) (hb : 0 < b) (ha : 0 ≤ a)
    (hlam : 0 < lam) (δ : ℝ) (hδ : 0 < δ) :
    -- (1) every individual weighted integral is finite once the sparse energy is finite
    (∀ (c : ℕ → ℝ≥0) (u : ℝ → ℂ) (y : ℝ), ContDiff ℝ ∞ u →
        (∀ N : ℕ, ∃ s : ℕ, N ≤ s ∧ δ ≤ (c s : ℝ)) →
        sparseEnergy c p a b lam y u < ⊤ →
        ∀ j : ℕ, weight p a b j * weightedIntegral lam y u j < ⊤) ∧
    -- (2) the mass bound at every strong index `s ≥ 1`
    (∀ (c : ℕ → ℝ≥0) (u : ℝ → ℂ) (y : ℝ), ContDiff ℝ ∞ u →
        ∀ s : ℕ, 1 ≤ s → δ ≤ (c s : ℝ) →
        massIntegral lam y u ≤
          chiMass lam + sparseEnergy c p a b lam y u / ((c s : ℝ≥0∞) * weight p a b s)) ∧
    -- (3) for every strong `s > j`: a finite constant times (mass + E_c / c_s)
    (∀ j s : ℕ, j < s → ∃ C : ℝ, ∀ (c : ℕ → ℝ≥0) (u : ℝ → ℂ) (y : ℝ), ContDiff ℝ ∞ u →
        δ ≤ (c s : ℝ) →
        weight p a b j * weightedIntegral lam y u j ≤
          ENNReal.ofReal C *
            (massIntegral lam y u + sparseEnergy c p a b lam y u / (c s : ℝ≥0∞))) := by
  have part2 : ∀ (c : ℕ → ℝ≥0) (u : ℝ → ℂ) (y : ℝ), ContDiff ℝ ∞ u →
      ∀ s : ℕ, 1 ≤ s → δ ≤ (c s : ℝ) →
      massIntegral lam y u ≤
        chiMass lam + sparseEnergy c p a b lam y u / ((c s : ℝ≥0∞) * weight p a b s) := by
    intro c u y hu s hs hcs
    have h1 := mass_le_chiMass_add lam y hu hs
    have hc0 := coe_ne_zero_of_delta hδ hcs
    have hw0 := weight_ne_zero (p := p) (a := a) hb s
    have hden0 : (c s : ℝ≥0∞) * weight p a b s ≠ 0 := mul_ne_zero hc0 hw0
    have hdentop : (c s : ℝ≥0∞) * weight p a b s ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
    have h2 : weightedIntegral lam y u s ≤
        sparseEnergy c p a b lam y u / ((c s : ℝ≥0∞) * weight p a b s) := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl hden0) (Or.inl hdentop)]
      have := term_le_sparseEnergy c p a b lam y u s
      calc weightedIntegral lam y u s * ((c s : ℝ≥0∞) * weight p a b s)
          = (c s : ℝ≥0∞) * (weight p a b s * weightedIntegral lam y u s) := by ring
        _ ≤ _ := this
    exact h1.trans (by gcongr)
  have part3 : ∀ j s : ℕ, j < s → ∃ C : ℝ, ∀ (c : ℕ → ℝ≥0) (u : ℝ → ℂ) (y : ℝ), ContDiff ℝ ∞ u →
      δ ≤ (c s : ℝ) →
      weight p a b j * weightedIntegral lam y u j ≤
        ENNReal.ofReal C *
          (massIntegral lam y u + sparseEnergy c p a b lam y u / (c s : ℝ≥0∞)) := by
    intro j s hj
    obtain ⟨C, hC0, hC⟩ := global_individual_bound hp hb ha hlam hj
    refine ⟨C, fun c u y hu hcs => ?_⟩
    have hc0 := coe_ne_zero_of_delta hδ hcs
    have h1 := hC u y hu
    have h2 : weight p a b s * weightedIntegral lam y u s ≤
        sparseEnergy c p a b lam y u / (c s : ℝ≥0∞) := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl ENNReal.coe_ne_top)]
      have := term_le_sparseEnergy c p a b lam y u s
      calc weight p a b s * weightedIntegral lam y u s * (c s : ℝ≥0∞)
          = (c s : ℝ≥0∞) * (weight p a b s * weightedIntegral lam y u s) := by ring
        _ ≤ _ := this
    exact h1.trans (by gcongr)
  refine ⟨?_, part2, part3⟩
  intro c u y hu hstrong hE j
  obtain ⟨s, hs1, hsδ⟩ := hstrong (j + 1)
  obtain ⟨C, hC⟩ := part3 j s (by omega)
  have hc0 := coe_ne_zero_of_delta hδ hsδ
  have hw0 := weight_ne_zero (p := p) (a := a) hb s
  have hmass : massIntegral lam y u < ⊤ := by
    refine lt_of_le_of_lt (part2 c u y hu s (by omega) hsδ) ?_
    exact ENNReal.add_lt_top.2 ⟨chiMass_lt_top hlam,
      ENNReal.div_lt_top hE.ne (mul_ne_zero hc0 hw0)⟩
  refine lt_of_le_of_lt (hC c u y hu hsδ) ?_
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.add_lt_top.2 ⟨hmass, ENNReal.div_lt_top hE.ne hc0⟩)

end NlsGge.InfiniteVolume.PositiveEnergy
