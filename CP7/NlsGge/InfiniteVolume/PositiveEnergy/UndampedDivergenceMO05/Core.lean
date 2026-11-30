import NlsGge.InfiniteVolume.PositiveEnergy.UndampedDivergenceMO05.Basic
import NlsGge.Hierarchy.Positive.Coercivity

/-!
# MO-05 helper (hard-chain): the deterministic finite-cutoff argument

`proof:MO-05`: "At every finite upper cutoff,
`∑_{j=J₀}^J |β_j| ∫φρ_{2j} = Y_J + ∑_{j=J₀}^J |β_j| R_{j,φ,L}(u)`. The last sum converges to a finite
real value whereas `Y_J` tends to infinity. The left side is nonnegative and increasing. Monotone
convergence proves `∫φ ∑_{j≥J₀}|β_j|ρ_{2j} = ∞`. Since `0 ≤ φ ≤ ‖φ‖_∞` and its support lies in the
interval, the unweighted interval energy is infinite."

Everything here is for ONE fixed smooth field; the finite-cutoff identity is used before any
infinite limit, and no difference of infinite energies is formed.  The remainder is the literal
`localizedRemainder` (MO-15 definitions file, copied verbatim below as `remainder` would duplicate
it, so we state the hypothesis directly on its defining integral).
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace NlsGge.InfiniteVolume.PositiveEnergy.MO05

open NlsGge.Hierarchy.Positive

/-- `R_{j,φ,L}(u) = ∫₀ᴸ φ (ρ_{2j}(u) - |u^{(j)}|²)`, the integrand of MO-15's `localizedRemainder`
(literally the same expression; MO-15's file is not imported here so the helper stays independent of
the unadmitted MO-15 definitions module). -/
noncomputable def remainderIntegral (j : ℕ) (φ : ℝ → ℝ) (L : ℝ) (u : ℝ → ℂ) : ℝ :=
  ∫ x in (0 : ℝ)..L, φ x * (density j u x - ‖iteratedDeriv j u x‖ ^ 2)

/-- Finite-cutoff identity `∫₀ᴸ φρ_{2j} = ∫₀ᴸ φ|u^{(j)}|² + R_j`, with all integrals genuine. -/
theorem integral_density_eq {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (L : ℝ) (j : ℕ) :
    (∫ x in (0 : ℝ)..L, φ x * density j u x) =
      (∫ x in (0 : ℝ)..L, φ x * ‖iteratedDeriv j u x‖ ^ 2) + remainderIntegral j φ L u := by
  have h1 : Continuous fun x => φ x * density j u x := hφ.mul (continuous_density hu j)
  have h2 : Continuous fun x => φ x * ‖iteratedDeriv j u x‖ ^ 2 :=
    hφ.mul ((hu.continuous_iteratedDeriv j (by exact_mod_cast le_top)).norm.pow 2)
  unfold remainderIntegral
  rw [← intervalIntegral.integral_add (h2.intervalIntegrable _ _)]
  · congr 1; funext x; ring
  · exact ((hφ.mul ((continuous_density hu j).sub
      ((hu.continuous_iteratedDeriv j (by exact_mod_cast le_top)).norm.pow 2)))).intervalIntegrable _ _

/-- Deterministic divergence: if the localized derivative traces diverge and the weighted
remainders are absolutely summable, the weighted localized energy series is infinite. -/
theorem weighted_localized_energy_eq_top {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hφ0 : ∀ x, 0 ≤ φ x) {L : ℝ} (hL : 0 ≤ L)
    (a : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j) (J₀ : ℕ)
    (htrace : Tendsto (fun J : ℕ => ∑ j ∈ Finset.Icc J₀ J,
      a j * ∫ x in (0 : ℝ)..L, φ x * ‖iteratedDeriv j u x‖ ^ 2) atTop atTop)
    (hrem : ∑' j : ℕ, ENNReal.ofReal (a j * |remainderIntegral j φ L u|) ≠ ⊤) :
    ∑' j : ℕ, (if J₀ ≤ j then ENNReal.ofReal (a j) else 0) *
      ∫⁻ x in Ioc 0 L, ENNReal.ofReal (φ x * density j u x) = ⊤ := by
  set M := (∑' j : ℕ, ENNReal.ofReal (a j * |remainderIntegral j φ L u|)).toReal with hM
  -- the lintegrals are the (nonnegative) real integrals
  have hA : ∀ j, ∫⁻ x in Ioc 0 L, ENNReal.ofReal (φ x * density j u x) =
      ENNReal.ofReal (∫ x in (0 : ℝ)..L, φ x * density j u x) := by
    intro j
    rw [intervalIntegral.integral_of_le hL]
    have hc : Continuous fun x => φ x * density j u x := hφ.mul (continuous_density hu j)
    exact (ofReal_integral_eq_lintegral_ofReal
      ((hc.integrableOn_Icc (a := 0) (b := L)).mono_set Ioc_subset_Icc_self)
      (Eventually.of_forall fun x => mul_nonneg (hφ0 x) (density_nonneg j u x))).symm
  have hAnn : ∀ j, 0 ≤ ∫ x in (0 : ℝ)..L, φ x * density j u x := fun j =>
    intervalIntegral.integral_nonneg hL fun x _ => mul_nonneg (hφ0 x) (density_nonneg j u x)
  -- partial remainder sums are bounded by `M`
  have hRbound : ∀ J : ℕ, ∑ j ∈ Finset.Icc J₀ J, a j * |remainderIntegral j φ L u| ≤ M := by
    intro J
    rw [hM, ← ENNReal.ofReal_le_iff_le_toReal hrem,
      ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (ha j) (abs_nonneg _))]
    exact ENNReal.sum_le_tsum _
  apply ENNReal.eq_top_of_forall_nnreal_le
  intro r
  obtain ⟨J, hJ⟩ := (htrace.eventually_ge_atTop ((r : ℝ) + M)).exists
  calc (r : ℝ≥0∞) = ENNReal.ofReal (r : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
    _ ≤ ENNReal.ofReal (∑ j ∈ Finset.Icc J₀ J, a j * ∫ x in (0 : ℝ)..L, φ x * density j u x) := by
        apply ENNReal.ofReal_le_ofReal
        have hid : ∑ j ∈ Finset.Icc J₀ J, a j * ∫ x in (0 : ℝ)..L, φ x * density j u x =
            (∑ j ∈ Finset.Icc J₀ J, a j * ∫ x in (0 : ℝ)..L, φ x * ‖iteratedDeriv j u x‖ ^ 2) +
              ∑ j ∈ Finset.Icc J₀ J, a j * remainderIntegral j φ L u := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [integral_density_eq hu hφ L j]; ring
        have hlow : -(∑ j ∈ Finset.Icc J₀ J, a j * |remainderIntegral j φ L u|) ≤
            ∑ j ∈ Finset.Icc J₀ J, a j * remainderIntegral j φ L u := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_le_sum fun j _ => ?_
          have := neg_abs_le (remainderIntegral j φ L u)
          nlinarith [ha j]
        linarith [hRbound J]
    _ = ∑ j ∈ Finset.Icc J₀ J, (if J₀ ≤ j then ENNReal.ofReal (a j) else 0) *
          ∫⁻ x in Ioc 0 L, ENNReal.ofReal (φ x * density j u x) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (ha j) (hAnn j))]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [if_pos (Finset.mem_Icc.mp hj).1, hA j, ENNReal.ofReal_mul (ha j)]
    _ ≤ _ := ENNReal.sum_le_tsum _

/-- The localized energy integral of the absolute tail splits into the weighted series. -/
theorem lintegral_mul_absoluteEnergy (β : ℕ → ℝ) (J₀ : ℕ) (u : SmoothLocal)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (S : Set ℝ) :
    ∫⁻ x in S, ENNReal.ofReal (φ x) * absoluteEnergy β 0 J₀ u x =
      ∑' j : ℕ, (if J₀ ≤ j then ENNReal.ofReal |β j| else 0) *
        ∫⁻ x in S, ENNReal.ofReal (φ x) * ENNReal.ofReal (density j u.toFun x) := by
  simp_rw [absoluteEnergy_zero_eq_energyPhi, energyPhi, ← ENNReal.tsum_mul_left]
  rw [lintegral_tsum]
  · refine tsum_congr fun j => ?_
    rw [← lintegral_const_mul']
    · congr 1; funext x; ring
    · split_ifs <;> simp
  · intro j
    exact (hφ.measurable.ennreal_ofReal.mul (measurable_const.mul
      (continuous_density (smoothLocal_contDiff u) j).measurable.ennreal_ofReal)).aemeasurable

/-- Removing a bounded nonnegative weight supported in `I`. -/
theorem setLIntegral_eq_top_of_weighted {E : ℝ → ℝ≥0∞} {φ : ℝ → ℝ} {C : ℝ}
    {I S : Set ℝ} (hI : MeasurableSet I) (hφC : ∀ x, φ x ≤ C)
    (hφI : Function.support φ ⊆ I)
    (htop : ∫⁻ x in S, ENNReal.ofReal (φ x) * E x = ⊤) :
    ∫⁻ x in I, E x = ⊤ := by
  have hle : ∫⁻ x in S, ENNReal.ofReal (φ x) * E x ≤ ENNReal.ofReal C * ∫⁻ x in I, E x := by
    calc ∫⁻ x in S, ENNReal.ofReal (φ x) * E x
        ≤ ∫⁻ x in S, ENNReal.ofReal C * I.indicator E x := by
          refine lintegral_mono fun x => ?_
          by_cases hx : x ∈ I
          · rw [indicator_of_mem hx]
            exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hφC x)) le_rfl
          · have : φ x = 0 := Function.notMem_support.mp fun h => hx (hφI h)
            simp [this]
      _ = ENNReal.ofReal C * ∫⁻ x in S, I.indicator E x := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal C * ∫⁻ x, I.indicator E x := by
          exact mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _)
      _ = ENNReal.ofReal C * ∫⁻ x in I, E x := by rw [lintegral_indicator hI]
  rw [htop, top_le_iff, ENNReal.mul_eq_top] at hle
  rcases hle with ⟨_, h⟩ | ⟨h, _⟩
  · exact h
  · exact absurd h ENNReal.ofReal_ne_top

end NlsGge.InfiniteVolume.PositiveEnergy.MO05
