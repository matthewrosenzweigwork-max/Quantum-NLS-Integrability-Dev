import LiebLiniger.FixedPeriod.Spectral.FullWeight
import LiebLiniger.FixedPeriod.Spectral.GenericOccupationPartition
import LiebLiniger.FixedPeriod.Spectral.GaussianLatticeSummability
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finsupp.ToDFinsupp
import Mathlib.Data.Fin.Tuple.Basic

/-! The source free geometric partition function and its full occupation sum.
All nonnegative sums/products are formed in ENNReal before proving finiteness. -/
set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Spectral

open NlsGge NlsGge.Weights Filter
open scoped ENNReal BigOperators Topology

variable {c : ℕ → ℝ}

/-- The first two terms of the full positive hierarchy, with the zero mode retained. -/
lemma fullWeight_quadratic_lower (b : CoefficientBounds c) (r : ℝ) :
    c 0 + c 1 * r ^ 2 ≤ weight c r := by
  have h := partialWeight_le_weight b.lower b.upper c b.lower_pos b.lower_le b.le_upper 1 r
  simpa [partialWeight, weightTerm, coefficient, Finset.sum_range_succ] using h

/-- The unchanged source one-mode geometric ratio. -/
def freeModeRatio (c : ℕ → ℝ) (L ε : ℝ) (m : ℤ) : ℝ :=
  Real.exp (-ε * weight c (2 * Real.pi * (m : ℝ) / L))

lemma freeModeRatio_pos (c : ℕ → ℝ) (L ε : ℝ) (m : ℤ) :
    0 < freeModeRatio c L ε m := Real.exp_pos _

lemma freeModeRatio_lt_one (b : CoefficientBounds c) (L ε : ℝ)
    (hε : 0 < ε) (m : ℤ) : freeModeRatio c L ε m < 1 := by
  apply Real.exp_lt_one_iff.mpr
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos hε)
    (weight_pos b.lower b.upper c b.lower_pos b.lower_le b.le_upper _)

lemma freeModeRatio_neg (c : ℕ → ℝ) (L ε : ℝ) (m : ℤ) :
    freeModeRatio c L ε (-m) = freeModeRatio c L ε m := by
  simp only [freeModeRatio, Int.cast_neg, mul_neg, neg_div, weight_even]

/-- The source quadratic lower bound gives a summable Gaussian lattice majorant. -/
theorem freeModeRatio_summable (b : CoefficientBounds c) (L ε : ℝ)
    (hL : 0 < L) (hε : 0 < ε) : Summable (freeModeRatio c L ε) := by
  have hA : 0 < 2 * Real.pi / L := by positivity
  have hc : 0 < c 1 := b.lower_pos.trans_le (b.lower_le 1)
  have hs := quadratic_exponential_lattice_summable (weight c) (c 0) (c 1)
    (2 * Real.pi / L) ε hc hA hε (fullWeight_quadratic_lower b)
  change Summable (fun m : ℤ => Real.exp (-ε * weight c (2 * Real.pi * (m : ℝ) / L)))
  simpa only [div_mul_eq_mul_div₀] using hs

/-- The exact local logarithm estimate used outside a finite set of modes. -/
lemma neg_log_one_sub_le_twice {q : ℝ} (hq : 0 ≤ q) (hsmall : q ≤ 1 / 2) :
    0 ≤ -Real.log (1 - q) ∧ -Real.log (1 - q) ≤ 2 * q :=
  GenericOccupationPartition.neg_log_one_sub_le_twice hq hsmall

/-- The logarithms are summable before any infinite-product identity is used. -/
theorem freeModeLog_summable (b : CoefficientBounds c) (L ε : ℝ)
    (hL : 0 < L) (hε : 0 < ε) :
    Summable (fun m : ℤ => -Real.log (1 - freeModeRatio c L ε m)) :=
  GenericOccupationPartition.summable_mode_log (freeModeRatio c L ε)
    (fun m => (freeModeRatio_pos c L ε m).le) (freeModeRatio_summable b L ε hL hε)

/-- The original infinite geometric product, not a finite-label approximation. -/
def freePartition (c : ℕ → ℝ) (L ε : ℝ) : ℝ≥0∞ :=
  ∏' m : ℤ, ENNReal.ofReal ((1 - freeModeRatio c L ε m)⁻¹)

/-- Its actual finite-occupation Boltzmann summand. -/
def freeOccupationBoltzmann (c : ℕ → ℝ) (L ε : ℝ) (n : ℤ →₀ ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-ε * ∑ m ∈ n.support,
    weight c (2 * Real.pi * (m : ℝ) / L) * (n m : ℝ)))

/-- Product convergence is realized by a finite positive exponential of the
summable mode logarithms. In particular the ENNReal product is finite. -/
theorem freePartition_product_finite (b : CoefficientBounds c) (L ε : ℝ)
    (hL : 0 < L) (hε : 0 < ε) : freePartition c L ε < ⊤ ∧ 1 ≤ freePartition c L ε :=
  GenericOccupationPartition.geometric_product_finite (freeModeRatio c L ε)
    (fun m => (freeModeRatio_pos c L ε m).le) (freeModeRatio_lt_one b L ε hε)
    (freeModeRatio_summable b L ε hL hε)

/-- Finite products of nonnegative series, delegated to the checked scalar leaf. -/
lemma ennreal_tsum_fin_product {α : Type*} (N : ℕ) (f : Fin N → α → ℝ≥0∞) :
    (∑' g : Fin N → α, ∏ i, f i (g i)) = ∏ i, ∑' a, f i a :=
  GenericOccupationPartition.ennreal_tsum_fin_product N f

lemma ennreal_tsum_fintype_product {ι α : Type*} [Fintype ι] (f : ι → α → ℝ≥0∞) :
    (∑' g : ι → α, ∏ i, f i (g i)) = ∏ i, ∑' a, f i a :=
  GenericOccupationPartition.ennreal_tsum_fintype_product f

/-- Positive multiplicities enumerate nonzero coordinates exactly. -/
def positiveMultiplicityEquiv : ℕ ≃ {n : ℕ // n ≠ 0} :=
  GenericOccupationPartition.positiveMultiplicityEquiv

/-- The same exact-support decomposition on the full occupation carrier. -/
lemma ennreal_finsupp_sum_by_support (Q : ℤ → ℝ≥0∞) :
    (∑' n : ℤ →₀ ℕ, ∏ m ∈ n.support, Q m ^ n m) =
      ∑' s : Finset ℤ, ∏ m ∈ s, ∑' k : {n : ℕ // n ≠ 0}, Q m ^ k.1 :=
  GenericOccupationPartition.ennreal_finsupp_sum_by_support Q

/-- The infinite geometric-product identity with all finite occupations retained. -/
theorem ennreal_geometric_finsupp_product (Q : ℤ → ℝ≥0∞) :
    (∏' m : ℤ, (1 - Q m)⁻¹) = ∑' n : ℤ →₀ ℕ, ∏ m ∈ n.support, Q m ^ n m :=
  GenericOccupationPartition.ennreal_geometric_finsupp_product Q

/-- The source exponential of the finite occupation energy is the exact
product of the geometric ratios, including the vacuum empty product. -/
lemma freeOccupationBoltzmann_eq_product (c : ℕ → ℝ) (L ε : ℝ) (n : ℤ →₀ ℕ) :
    freeOccupationBoltzmann c L ε n =
      ∏ m ∈ n.support, ENNReal.ofReal (freeModeRatio c L ε m) ^ n m := by
  unfold freeOccupationBoltzmann
  rw [Finset.mul_sum, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg
    (fun m _ => (Real.exp_pos _).le)]
  apply Finset.prod_congr rfl
  intro m _hm
  rw [← ENNReal.ofReal_pow (freeModeRatio_pos c L ε m).le]
  congr 1
  unfold freeModeRatio
  rw [← Real.exp_nat_mul]
  congr 1
  ring

/-- S5-002: the original infinite free geometric partition product is finite
and equals the sum over all finitely supported occupation configurations. -/
theorem free_partition_finite (b : CoefficientBounds c) (L ε : ℝ)
    (hL : 0 < L) (hε : 0 < ε) :
    freePartition c L ε < ⊤ ∧
      freePartition c L ε = ∑' n : ℤ →₀ ℕ, freeOccupationBoltzmann c L ε n := by
  refine ⟨(freePartition_product_finite b L ε hL hε).1, ?_⟩
  have hf (m : ℤ) : ENNReal.ofReal ((1 - freeModeRatio c L ε m)⁻¹) =
      (1 - ENNReal.ofReal (freeModeRatio c L ε m))⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (sub_pos.mpr (freeModeRatio_lt_one b L ε hε m)),
      ENNReal.ofReal_sub _ (freeModeRatio_pos c L ε m).le, ENNReal.ofReal_one]
  calc
    freePartition c L ε = ∏' m : ℤ, (1 - ENNReal.ofReal (freeModeRatio c L ε m))⁻¹ :=
      tprod_congr hf
    _ = ∑' n : ℤ →₀ ℕ, ∏ m ∈ n.support, ENNReal.ofReal (freeModeRatio c L ε m) ^ n m :=
      ennreal_geometric_finsupp_product _
    _ = _ := tsum_congr (fun n => (freeOccupationBoltzmann_eq_product c L ε n).symm)

end LiebLiniger.FixedPeriod.Spectral
