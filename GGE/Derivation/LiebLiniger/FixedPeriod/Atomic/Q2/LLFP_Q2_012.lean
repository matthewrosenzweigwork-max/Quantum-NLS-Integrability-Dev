import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_012Tail
import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_011

/-! LLFP-Q2-012: the countable-coordinate law is supported on the `ℓ²` ball of squared radius `M`.

Source (frozen TeX line 1021, the proof of the product-law support statement after the d-mode
limit): let `μ` be a probability on `ℕ → ℂ` whose first `d` coordinates have laws `ν_d`. If every
finite radial power satisfies `∫ (∑_{j<d} ‖u_j‖²)^r dν_d ≤ M^r` for `d ≥ 1` and `r ≥ 1`, then
`∑_j ‖u_j‖² ≤ M` holds `μ`-almost surely.

Hypotheses. The moment hypothesis is exactly the finite-dimensional bound that LLFP-Q2-009
(`llfpQ2009_limit_radial_moment`) gives for each d-mode limit law, including its integrability
conjunct. Integrability is part of the hypothesis: a Bochner integral of a non-integrable function
is `0`, so the bound alone would be vacuous. The hypothesis is stated for `r ≥ 1` (positive
integers, as in the source); the Q2-009 output for all `r ∈ ℕ` implies it. `M ≥ 0` is real.

Route. The marginal identity transports each tail `{a < ∑_{j<d} ‖u_j‖²}` to the finite-dimensional
law (`LLFP_Q2_012Tail`), which gives probability zero for every `a > M`. Taking countably many
`a = M + 1/(k+1)` and countably many `d` (countable intersection of full-measure sets) gives
full measure for the bound `∑_{j<d} ‖u_j‖² ≤ M` for every `d`. These partial sums are finite sums,
so no divergent real `tsum` appears before the bound is established. Summability and the bound
on the infinite sum then follow from the partial-sum bound.

Scope. Only `≤ M` is proved. Equality is not claimed. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace LiebLiniger.FixedPeriod.Quantum

namespace LLFPQ2012

/-- The coordinate projection `ℕ → ℂ ↦ ℂ^d`, first `d` coordinates. -/
lemma measurable_proj (d : ℕ) : Measurable (fun z : ℕ → ℂ => fun i : Fin d => z i) :=
  measurable_pi_iff.2 fun _ => measurable_pi_apply _

/-- The marginal identity transports each finite-dimensional tail to the countable law. -/
lemma measure_partial_gt_eq_marginal {μ : ProbabilityMeasure (ℕ → ℂ)}
    {ν : (d : ℕ) → ProbabilityMeasure (Fin d → ℂ)} {d : ℕ}
    (hμ : μ.map (fun z : ℕ → ℂ => fun i : Fin d => z i) = ν d) (a : ℝ) :
    (μ : Measure (ℕ → ℂ)) {u : ℕ → ℂ | a < ∑ j : Fin d, ‖u j‖ ^ 2} =
      (ν d : Measure (Fin d → ℂ)) {z | a < radialSq z} := by
  have hB : MeasurableSet {z : Fin d → ℂ | a < radialSq z} :=
    measurableSet_lt measurable_const (continuous_radialSq d).measurable
  calc (μ : Measure (ℕ → ℂ)) {u : ℕ → ℂ | a < ∑ j : Fin d, ‖u j‖ ^ 2}
      = (μ : Measure (ℕ → ℂ)) ((fun z : ℕ → ℂ => fun i : Fin d => z i) ⁻¹'
          {z : Fin d → ℂ | a < radialSq z}) := rfl
    _ = ((μ : Measure (ℕ → ℂ)).map (fun z : ℕ → ℂ => fun i : Fin d => z i))
          {z : Fin d → ℂ | a < radialSq z} :=
        (Measure.map_apply (measurable_proj d) hB).symm
    _ = ((μ.map (fun z : ℕ → ℂ => fun i : Fin d => z i) : ProbabilityMeasure (Fin d → ℂ)) :
          Measure (Fin d → ℂ)) {z | a < radialSq z} := by
        rw [ProbabilityMeasure.toMeasure_map]
    _ = (ν d : Measure (Fin d → ℂ)) {z | a < radialSq z} := by rw [hμ]

/-- Almost surely, every finite partial squared sum is at most `M`. -/
theorem ae_partial_sq_le {M : ℝ} (hM : 0 ≤ M) (μ : ProbabilityMeasure (ℕ → ℂ))
    (ν : (d : ℕ) → ProbabilityMeasure (Fin d → ℂ))
    (hμ : ∀ d : ℕ, μ.map (fun z : ℕ → ℂ => fun i : Fin d => z i) = ν d)
    (hint : ∀ d : ℕ, 1 ≤ d → ∀ r : ℕ, 1 ≤ r →
      Integrable (fun z : Fin d → ℂ => (∑ j, ‖z j‖ ^ 2) ^ r) (ν d : Measure (Fin d → ℂ)))
    (hmom : ∀ d : ℕ, 1 ≤ d → ∀ r : ℕ, 1 ≤ r →
      ∫ z, (∑ j, ‖z j‖ ^ 2) ^ r ∂(ν d : Measure (Fin d → ℂ)) ≤ M ^ r) :
    ∀ᵐ u ∂(μ : Measure (ℕ → ℂ)), ∀ d : ℕ, ∑ j : Fin d, ‖u j‖ ^ 2 ≤ M := by
  have hnull : ∀ d k : ℕ,
      (μ : Measure (ℕ → ℂ)) {u : ℕ → ℂ | M + 1 / ((k : ℝ) + 1) < ∑ j : Fin d, ‖u j‖ ^ 2} = 0 := by
    intro d k
    have hpos : 0 < 1 / ((k : ℝ) + 1) := by positivity
    have ha : M < M + 1 / ((k : ℝ) + 1) := by linarith
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · -- the empty coordinate sum is `0 < M + 1/(k+1)`, so the tail set is empty
      have hempty : {u : ℕ → ℂ | M + 1 / ((k : ℝ) + 1) < ∑ j : Fin 0, ‖u j‖ ^ 2} = ∅ := by
        ext u
        simp only [Set.mem_ofPred_eq, Finset.univ_eq_empty, Finset.sum_empty, Set.mem_empty_iff_false,
          iff_false, not_lt]
        linarith
      rw [hempty, measure_empty]
    · rw [measure_partial_gt_eq_marginal (hμ d) (M + 1 / ((k : ℝ) + 1))]
      exact measure_radialSq_gt_eq_zero hM ha (ν d) (hint d hd) (hmom d hd)
  have hae : ∀ᵐ u ∂(μ : Measure (ℕ → ℂ)), ∀ d k : ℕ,
      ¬ (M + 1 / ((k : ℝ) + 1) < ∑ j : Fin d, ‖u j‖ ^ 2) := by
    rw [ae_all_iff]
    intro d
    rw [ae_all_iff]
    intro k
    exact measure_eq_zero_iff_ae_notMem.1 (hnull d k)
  filter_upwards [hae] with u hu d
  by_contra hlt
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 (not_le.1 hlt))
  exact hu d k (by linarith)

/-- **LLFP-Q2-012 (radial support bound).** Let `μ` be a probability on `ℕ → ℂ` whose first `d`
coordinates have laws `ν_d` for every `d`. If every finite radial power `(∑_{j<d} ‖u_j‖²)^r`,
`d ≥ 1`, `r ≥ 1`, is `ν_d`-integrable with `∫ (∑_{j<d} ‖z_j‖²)^r dν_d ≤ M^r`, then `μ`-almost
surely `∑_j ‖u_j‖² ≤ M`. In particular `u` is square-summable and `∑' j, ‖u j‖² ≤ M`. -/
theorem llfpQ2012_countable_radial_bound {M : ℝ} (hM : 0 ≤ M)
    (ν : (d : ℕ) → ProbabilityMeasure (Fin d → ℂ))
    (μ : ProbabilityMeasure (ℕ → ℂ))
    (hμ : ∀ d : ℕ, μ.map (fun z : ℕ → ℂ => fun i : Fin d => z i) = ν d)
    (hint : ∀ d : ℕ, 1 ≤ d → ∀ r : ℕ, 1 ≤ r →
      Integrable (fun z : Fin d → ℂ => (∑ j, ‖z j‖ ^ 2) ^ r) (ν d : Measure (Fin d → ℂ)))
    (hmom : ∀ d : ℕ, 1 ≤ d → ∀ r : ℕ, 1 ≤ r →
      ∫ z, (∑ j, ‖z j‖ ^ 2) ^ r ∂(ν d : Measure (Fin d → ℂ)) ≤ M ^ r) :
    ∀ᵐ u ∂(μ : Measure (ℕ → ℂ)), Summable (fun j => ‖u j‖ ^ 2) ∧ ∑' j, ‖u j‖ ^ 2 ≤ M := by
  filter_upwards [ae_partial_sq_le hM μ ν hμ hint hmom] with u hu
  have hnn : ∀ j, 0 ≤ ‖u j‖ ^ 2 := fun j => sq_nonneg _
  have hpart : ∀ n : ℕ, ∑ i ∈ Finset.range n, ‖u i‖ ^ 2 ≤ M := fun n => by
    rw [← Fin.sum_univ_eq_sum_range (fun i => ‖u i‖ ^ 2) n]
    exact hu n
  exact ⟨summable_of_sum_range_le hnn hpart, Real.tsum_le_of_sum_range_le hnn hpart⟩

/-- **LLFP-Q2-012 (with the Q2-011 extension).** For a consistent family `ν` of finite-dimensional
probabilities (the Q2-010 packaging, as in LLFP-Q2-011), the projective extension exists and is
unique. Every probability `μ` on `ℕ → ℂ` with these marginals satisfies the bound of
`llfpQ2012_countable_radial_bound` almost surely. -/
theorem llfpQ2012_consistent_radial_bound {M : ℝ} (hM : 0 ≤ M)
    (ν : (d : ℕ) → ProbabilityMeasure (Fin d → ℂ))
    (hν : ∀ (d e : ℕ) (h : d ≤ e),
      ν d = (ν e).map (fun z : Fin e → ℂ => fun i : Fin d => z (Fin.castLE h i)))
    (hint : ∀ d : ℕ, 1 ≤ d → ∀ r : ℕ, 1 ≤ r →
      Integrable (fun z : Fin d → ℂ => (∑ j, ‖z j‖ ^ 2) ^ r) (ν d : Measure (Fin d → ℂ)))
    (hmom : ∀ d : ℕ, 1 ≤ d → ∀ r : ℕ, 1 ≤ r →
      ∫ z, (∑ j, ‖z j‖ ^ 2) ^ r ∂(ν d : Measure (Fin d → ℂ)) ≤ M ^ r) :
    (∃! μ : ProbabilityMeasure (ℕ → ℂ),
      ∀ d : ℕ, μ.map (fun z : ℕ → ℂ => fun i : Fin d => z i) = ν d) ∧
    ∀ μ : ProbabilityMeasure (ℕ → ℂ),
      (∀ d : ℕ, μ.map (fun z : ℕ → ℂ => fun i : Fin d => z i) = ν d) →
        ∀ᵐ u ∂(μ : Measure (ℕ → ℂ)), Summable (fun j => ‖u j‖ ^ 2) ∧ ∑' j, ‖u j‖ ^ 2 ≤ M :=
  ⟨LLFPQ2011.llfpQ2011_projective_extension ν hν,
    fun μ hμ => llfpQ2012_countable_radial_bound hM ν μ hμ hint hmom⟩

end LLFPQ2012

end LiebLiniger.FixedPeriod.Quantum
