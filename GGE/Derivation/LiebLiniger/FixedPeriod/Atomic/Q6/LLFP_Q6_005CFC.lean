import LiebLiniger.FixedPeriod.Atomic.Q6.Q6005CFCTrace
import LiebLiniger.FixedPeriod.Atomic.Q6.Q6005TensorContinuity

/-! LLFP-Q6-005, frozen source lines 1191--1199. The rank-one operator
is formed from the original unnormalized tensor in the physical closed
symmetric L² sector. All traces and trace norms use the actual CFC absolute
value. Trace-class finiteness precedes every use of a real trace norm. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace Topology ENNReal
namespace LiebLiniger.FixedPeriod.RankOneTensor
open Quantum TraceCompression
variable {X ι : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]

def physicalRankOneTensor (k : ℕ) (u : Lp ℂ 2 μ) :
    SymmetricSector μ k →L[ℂ] SymmetricSector μ k :=
  InnerProductSpace.rankOne ℂ (pureSymmetricTensor μ k u) (pureSymmetricTensor μ k u)

/-- Positivity, finiteness and the exact trace/norm of the same physical
operator. This also includes the zero vector and the vacuum sector. -/
theorem physicalRankOneTensor_trace (k : ℕ)
    (b : HilbertBasis ι ℂ (SymmetricSector μ k)) (u : Lp ℂ 2 μ) :
    (physicalRankOneTensor μ k u).IsPositive ∧
      IsTraceClass b (physicalRankOneTensor μ k u) ∧
      diagonalTrace b (physicalRankOneTensor μ k u) = ((‖u‖ ^ (2*k) : ℝ) : ℂ) ∧
      traceNorm b (physicalRankOneTensor μ k u) = ‖u‖ ^ (2*k) := by
  obtain ⟨hp, hf, ht, hn⟩ := rankOne_self_trace b (pureSymmetricTensor μ k u)
  have he : ‖pureSymmetricTensor μ k u‖ ^ 2 = ‖u‖ ^ (2*k) := by
    rw [pureSymmetricTensor_norm, ← pow_mul]
    congr 1
    omega
  dsimp only [physicalRankOneTensor]
  refine ⟨hp, hf, ?_, ?_⟩
  · simpa only [he] using ht
  · unfold traceNorm
    rw [hn, he, ENNReal.toReal_ofReal (pow_nonneg (norm_nonneg _) _)]

/-- The exact local Lipschitz estimate in the original Schatten-one norm,
with its source constant and exponent and no tensor normalization change. -/
theorem physicalRankOneTensor_traceNorm_difference (k : ℕ) (hk : 1 ≤ k)
    (b : HilbertBasis ι ℂ (SymmetricSector μ k)) (u v : Lp ℂ 2 μ) :
    IsTraceClass b (physicalRankOneTensor μ k u - physicalRankOneTensor μ k v) ∧
      traceNorm b (physicalRankOneTensor μ k u - physicalRankOneTensor μ k v) ≤
        2 * (k : ℝ) * max ‖u‖ ‖v‖ ^ (2*k-1) * ‖u-v‖ := by
  obtain ⟨hf, hb⟩ := rankOne_self_traceNorm_difference b
    (pureSymmetricTensor μ k u) (pureSymmetricTensor μ k v)
  refine ⟨hf, hb.trans ?_⟩
  rw [pureSymmetricTensor_norm, pureSymmetricTensor_norm]
  let M : ℝ := max ‖u‖ ‖v‖
  have hM : 0 ≤ M := (norm_nonneg u).trans (le_max_left _ _)
  have hpow : ‖u‖ ^ k + ‖v‖ ^ k ≤ 2 * M ^ k := by
    have hu := pow_le_pow_left₀ (norm_nonneg u) (le_max_left ‖u‖ ‖v‖) k
    have hv := pow_le_pow_left₀ (norm_nonneg v) (le_max_right ‖u‖ ‖v‖) k
    change ‖u‖ ^ k ≤ M ^ k at hu
    change ‖v‖ ^ k ≤ M ^ k at hv
    linarith
  have hdiff := pureSymmetricTensor_norm_sub_le μ k hk u v
  have he : k + (k-1) = 2*k-1 := by omega
  calc
    _ ≤ (2 * M ^ k) * ((k : ℝ) * M ^ (k-1) * ‖u-v‖) :=
      mul_le_mul hpow hdiff (norm_nonneg _)
        (mul_nonneg (by norm_num) (pow_nonneg hM _))
    _ = 2 * (k : ℝ) * (M ^ k * M ^ (k-1)) * ‖u-v‖ := by ring
    _ = 2 * (k : ℝ) * M ^ (2*k-1) * ‖u-v‖ := by rw [← pow_add, he]

/-- Pointwise continuity in the actual trace norm, not merely in operator
norm, weak topology, or a finite-dimensional compression. -/
theorem physicalRankOneTensor_traceNorm_continuous (k : ℕ) (hk : 1 ≤ k)
    (b : HilbertBasis ι ℂ (SymmetricSector μ k)) (v : Lp ℂ 2 μ) :
    Tendsto (fun u => traceNorm b
      (physicalRankOneTensor μ k u - physicalRankOneTensor μ k v)) (𝓝 v) (𝓝 0) := by
  have hc : Continuous (fun u : Lp ℂ 2 μ =>
      2 * (k : ℝ) * max ‖u‖ ‖v‖ ^ (2*k-1) * ‖u-v‖) := by fun_prop
  have hl : Tendsto (fun u : Lp ℂ 2 μ =>
      2 * (k : ℝ) * max ‖u‖ ‖v‖ ^ (2*k-1) * ‖u-v‖) (𝓝 v) (𝓝 0) := by
    simpa only [sub_self, norm_zero, mul_zero] using hc.tendsto v
  exact squeeze_zero (fun _ => ENNReal.toReal_nonneg)
    (fun u => (physicalRankOneTensor_traceNorm_difference μ k hk b u v).2) hl

/-- The complete original Q6-005 assertion on the actual symmetric Hilbert
sector, including its quantitative continuity estimate. The Hilbert basis
only represents the basis-independent actual trace; no countability,
finite-dimensionality or source-dependent norm is assumed. -/
theorem physical_rankOne_tensor_whole (k : ℕ) (hk : 1 ≤ k)
    (b : HilbertBasis ι ℂ (SymmetricSector μ k)) :
    (∀ u : Lp ℂ 2 μ,
      (physicalRankOneTensor μ k u).IsPositive ∧
      IsTraceClass b (physicalRankOneTensor μ k u) ∧
      diagonalTrace b (physicalRankOneTensor μ k u) = ((‖u‖ ^ (2*k) : ℝ) : ℂ) ∧
      traceNorm b (physicalRankOneTensor μ k u) = ‖u‖ ^ (2*k)) ∧
    (∀ u v : Lp ℂ 2 μ,
      IsTraceClass b (physicalRankOneTensor μ k u - physicalRankOneTensor μ k v) ∧
      traceNorm b (physicalRankOneTensor μ k u - physicalRankOneTensor μ k v) ≤
        2 * (k : ℝ) * max ‖u‖ ‖v‖ ^ (2*k-1) * ‖u-v‖) ∧
    (∀ v : Lp ℂ 2 μ,
      Tendsto (fun u => traceNorm b
        (physicalRankOneTensor μ k u - physicalRankOneTensor μ k v)) (𝓝 v) (𝓝 0)) := by
  exact ⟨physicalRankOneTensor_trace μ k b,
    physicalRankOneTensor_traceNorm_difference μ k hk b,
    physicalRankOneTensor_traceNorm_continuous μ k hk b⟩

end LiebLiniger.FixedPeriod.RankOneTensor
end
