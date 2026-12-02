import LiebLiniger.FixedPeriod.Spectral.ExponentialFloorLaw
import LiebLiniger.FixedPeriod.Spectral.RemainderBounds
import LiebLiniger.FixedPeriod.Spectral.FreePartition

/-!
LLFP-S5-005, layer 1: the free (action-product) side.  Under `P_W = fullWeightActionLaw` the admissible
occupation configuration `n^ε(E) : ℤ →₀ ℕ` takes the value `n` with probability
`freeOccupationBoltzmann n / Z^0` (`Z^0 = freePartition`), and every nonnegative occupation observable integrates
against this law.  Uses `LLFP_S5_004` (`fullWeightActionLaw_map_occupation`, a.e. finite support) and
`LLFP_S5_002` (`free_partition_finite`).
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace LiebLiniger.FixedPeriod.S5005
open LiebLiniger.FixedPeriod.Spectral NlsGge NlsGge.Weights

/-- The countable configuration carrier carries its discrete sigma algebra (as in `RemainderBounds`). -/
local instance cfgMeasurableSpace : MeasurableSpace (ℤ →₀ ℕ) := ⊤

local instance cfgDiscreteMeasurableSpace : DiscreteMeasurableSpace (ℤ →₀ ℕ) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- Splitting an infinite product of factors `≤ 1` whose second factor is `1` off a finite set. -/
theorem tprod_mul_of_finite_support (a b : ℤ → ℝ≥0∞) (ha : ∀ m, a m ≤ 1) (hb : ∀ m, b m ≤ 1)
    (S : Finset ℤ) (hS : ∀ m, m ∉ S → b m = 1) (hB : ∏ m ∈ S, b m ≠ 0) :
    ∏' m, (a m * b m) = (∏' m, a m) * ∏ m ∈ S, b m := by
  classical
  have hab : ∀ m, a m * b m ≤ 1 := fun m => by
    calc a m * b m ≤ 1 * 1 := mul_le_mul' (ha m) (hb m)
      _ = 1 := one_mul 1
  rw [ENNReal.tprod_eq_iInf_prod hab, ENNReal.tprod_eq_iInf_prod ha]
  set B := ∏ m ∈ S, b m with hBdef
  have hBle : B ≤ 1 := Finset.prod_le_one (fun m _ => hb m)
  have hBtop : B ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hBle
  have hbs : ∀ s : Finset ℤ, ∏ m ∈ s ∪ S, b m = B := fun s => by
    symm
    apply Finset.prod_subset Finset.subset_union_right
    intro m _ hm
    exact hS m hm
  have hsplit : ∀ s : Finset ℤ, ∏ m ∈ s ∪ S, (a m * b m) = (∏ m ∈ s ∪ S, a m) * B := fun s => by
    rw [Finset.prod_mul_distrib, hbs]
  have hanti : ∀ (f : ℤ → ℝ≥0∞), (∀ m, f m ≤ 1) → ∀ s t : Finset ℤ, s ⊆ t →
      ∏ m ∈ t, f m ≤ ∏ m ∈ s, f m := fun f hf s t hst => by
    rw [← Finset.prod_sdiff hst, mul_comm]
    exact mul_le_of_le_one_right' (Finset.prod_le_one (fun m _ => hf m))
  apply le_antisymm
  · -- `≤`: every finite set is dominated by a finite set containing `S`
    have key : ∀ t : Finset ℤ, (⨅ s : Finset ℤ, ∏ m ∈ s, (a m * b m)) ≤ (∏ m ∈ t, a m) * B := fun t => by
      calc (⨅ s : Finset ℤ, ∏ m ∈ s, (a m * b m)) ≤ ∏ m ∈ t ∪ S, (a m * b m) := iInf_le _ _
        _ = (∏ m ∈ t ∪ S, a m) * B := hsplit t
        _ ≤ (∏ m ∈ t, a m) * B :=
          mul_le_mul_left (hanti a ha t (t ∪ S) Finset.subset_union_left) B
    set Lh := ⨅ s : Finset ℤ, ∏ m ∈ s, (a m * b m) with hL
    have h2 : B⁻¹ * Lh ≤ ⨅ t : Finset ℤ, ∏ m ∈ t, a m := by
      apply le_iInf
      intro t
      calc B⁻¹ * Lh ≤ B⁻¹ * ((∏ m ∈ t, a m) * B) := mul_le_mul_right (key t) _
        _ = ∏ m ∈ t, a m := by
          rw [mul_comm (∏ m ∈ t, a m) B, ← mul_assoc, ENNReal.inv_mul_cancel hB hBtop, one_mul]
    calc Lh = B * (B⁻¹ * Lh) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel hB hBtop, one_mul]
      _ ≤ B * ⨅ t : Finset ℤ, ∏ m ∈ t, a m := mul_le_mul_right h2 B
      _ = _ := mul_comm _ _
  · -- `≥`
    apply le_iInf
    intro s
    calc (⨅ t : Finset ℤ, ∏ m ∈ t, a m) * B ≤ (∏ m ∈ s ∪ S, a m) * B :=
          mul_le_mul_left (iInf_le _ _) B
      _ = ∏ m ∈ s ∪ S, (a m * b m) := (hsplit s).symm
      _ ≤ ∏ m ∈ s, (a m * b m) := hanti (fun m => a m * b m) hab s (s ∪ S) Finset.subset_union_left

variable {c : ℕ → ℝ}

/-- The geometric mass of the full-weight floor coordinate: `(1 - r_m) r_m ^ k`, with `r_m = freeModeRatio`. -/
theorem geometric_coordinate_singleton (b : CoefficientBounds c) (L ε : ℝ) (hε : 0 < ε) (m : ℤ) (k : ℕ) :
    geometricMeasure (fullWeightGeometricSuccess b L ε hε m) {k} =
      ENNReal.ofReal (1 - freeModeRatio c L ε m) * ENNReal.ofReal (freeModeRatio c L ε m) ^ k := by
  have hp : fullWeightGeometricSuccess b L ε hε m ≠ 0 := exponentialFloorSuccess_ne_zero _ _ _ _
  rw [geometricMeasure_singleton hp]
  have hr : (1 : ℝ) - ((fullWeightGeometricSuccess b L ε hε m : unitInterval) : ℝ) =
      freeModeRatio c L ε m := by
    change 1 - (1 - Real.exp (-ε * weight c (2 * Real.pi * (m : ℝ) / L))) = _
    rw [sub_sub_cancel]
    rfl
  have hp' : ((fullWeightGeometricSuccess b L ε hε m : unitInterval) : ℝ) =
      1 - freeModeRatio c L ε m := by
    linarith
  rw [hr, hp', ENNReal.ofReal_mul (pow_nonneg (freeModeRatio_pos c L ε m).le _),
    ENNReal.ofReal_pow (freeModeRatio_pos c L ε m).le, mul_comm]

/-- Exact probability of the full occupation vector `⇑n` under `P_W`. -/
theorem free_mass_occupation (b : CoefficientBounds c) (L ε : ℝ) (hε : 0 < ε) (n : ℤ →₀ ℕ) :
    fullWeightActionLaw b L {E : ℤ → ℝ | occupation ε E = ⇑n} =
      (∏' m : ℤ, ENNReal.ofReal (1 - freeModeRatio c L ε m)) * freeOccupationBoltzmann c L ε n := by
  have hmeas : Measurable (fun E : ℤ → ℝ => occupation ε E) := occupation_map_measurable ε
  have h1 : fullWeightActionLaw b L {E : ℤ → ℝ | occupation ε E = ⇑n} =
      (fullWeightActionLaw b L).map (fun E => occupation ε E) {⇑n} := by
    rw [Measure.map_apply hmeas (measurableSet_singleton _)]
    rfl
  rw [h1, fullWeightActionLaw_map_occupation b L ε hε]
  unfold fullWeightGeometricLaw
  rw [Measure.infinitePi_singleton]
  simp_rw [geometric_coordinate_singleton b L ε hε]
  rw [freeOccupationBoltzmann_eq_product]
  have hone : ∀ m, m ∉ n.support → ENNReal.ofReal (freeModeRatio c L ε m) ^ n m = 1 := fun m hm => by
    rw [Finsupp.notMem_support_iff.mp hm, pow_zero]
  have hle : ∀ m, ENNReal.ofReal (freeModeRatio c L ε m) ^ n m ≤ 1 := fun m =>
    pow_le_one' (by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (freeModeRatio_lt_one b L ε hε m).le) _
  have hale : ∀ m, ENNReal.ofReal (1 - freeModeRatio c L ε m) ≤ 1 := fun m => by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith [freeModeRatio_pos c L ε m])
  refine tprod_mul_of_finite_support _ _ hale hle n.support hone ?_
  rw [Finset.prod_ne_zero_iff]
  intro m _
  exact pow_ne_zero _ (by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact freeModeRatio_pos c L ε m)

/-- The vacuum mass is `1 / Z^0`. -/
theorem free_mass_vacuum (b : CoefficientBounds c) (L ε : ℝ) (hL : 0 < L) (hε : 0 < ε) :
    (∏' m : ℤ, ENNReal.ofReal (1 - freeModeRatio c L ε m)) = (freePartition c L ε)⁻¹ := by
  have hmeas : Measurable (fun E : ℤ → ℝ => occupation ε E) := occupation_map_measurable ε
  have hset (n : ℤ →₀ ℕ) : MeasurableSet {E : ℤ → ℝ | occupation ε E = ⇑n} :=
    hmeas (measurableSet_singleton _)
  have hU : MeasurableSet (⋃ n : ℤ →₀ ℕ, {E : ℤ → ℝ | occupation ε E = ⇑n}) :=
    MeasurableSet.iUnion hset
  have hdisj : Pairwise (Function.onFun Disjoint
      (fun n : ℤ →₀ ℕ => {E : ℤ → ℝ | occupation ε E = ⇑n})) := by
    intro n n' hne
    rw [Function.onFun, Set.disjoint_left]
    intro E h h'
    exact hne (DFunLike.coe_injective (h.symm.trans h'))
  have hfull : fullWeightActionLaw b L (⋃ n : ℤ →₀ ℕ, {E : ℤ → ℝ | occupation ε E = ⇑n}) = 1 := by
    refine (prob_compl_eq_zero_iff hU).mp (ae_iff.mp ?_)
    filter_upwards [occupation_finite_support_ae b L hL ε] with E hE
    exact Set.mem_iUnion.mpr ⟨Finsupp.ofSupportFinite (occupation ε E) hE, rfl⟩
  rw [measure_iUnion hdisj hset, tsum_congr (fun n => free_mass_occupation b L ε hε n)] at hfull
  rw [ENNReal.tsum_mul_left, ← (free_partition_finite b L ε hL hε).2] at hfull
  exact ENNReal.eq_inv_of_mul_eq_one_left hfull

/-- `P_W(n^ε = n) = freeOccupationBoltzmann n / Z^0`, for the admissible configuration `n^ε`. -/
theorem free_mass_config (b : CoefficientBounds c) (L ε : ℝ) (hL : 0 < L) (hε : 0 < ε) (n : ℤ →₀ ℕ) :
    fullWeightActionLaw b L {E : ℤ → ℝ | admissibleOccupationConfiguration b L hL ε E = n} =
      freeOccupationBoltzmann c L ε n * (freePartition c L ε)⁻¹ := by
  have hae : {E : ℤ → ℝ | admissibleOccupationConfiguration b L hL ε E = n} =ᵐ[fullWeightActionLaw b L]
      {E : ℤ → ℝ | occupation ε E = ⇑n} := by
    filter_upwards [admissibleActionSet_ae b L] with E hE
    apply propext
    constructor
    · intro h
      funext m
      rw [← admissibleOccupationConfiguration_apply b L hL ε E hE m, h]
    · intro h
      ext m
      rw [admissibleOccupationConfiguration_apply b L hL ε E hE m, h]
  rw [measure_congr hae, free_mass_occupation b L ε hε, free_mass_vacuum b L ε hL hε, mul_comm]

/-- Every nonnegative occupation observable: `E[f(n^ε)] = ∑ₙ f(n) freeOccupationBoltzmann(n) / Z^0`. -/
theorem lintegral_comp_config (b : CoefficientBounds c) (L ε : ℝ) (hL : 0 < L) (hε : 0 < ε)
    (f : (ℤ →₀ ℕ) → ℝ≥0∞) :
    ∫⁻ E, f (admissibleOccupationConfiguration b L hL ε E) ∂fullWeightActionLaw b L =
      ∑' n : ℤ →₀ ℕ, f n * (freeOccupationBoltzmann c L ε n * (freePartition c L ε)⁻¹) := by
  have hmeas := admissibleOccupationConfiguration_measurable b L hL ε
  rw [← lintegral_map (measurable_of_countable f) hmeas, lintegral_countable']
  refine tsum_congr fun n => ?_
  rw [Measure.map_apply hmeas (measurableSet_singleton _)]
  change f n * fullWeightActionLaw b L {E : ℤ → ℝ | admissibleOccupationConfiguration b L hL ε E = n} = _
  rw [free_mass_config b L ε hL hε]

end LiebLiniger.FixedPeriod.S5005
