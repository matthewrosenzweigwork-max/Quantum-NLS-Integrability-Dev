import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_007
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! LLFP-Q2-008: tightness and a diagonal weakly convergent subsequence of d-mode Husimi
probabilities.

For each mode count `d` and each normalized `N`-particle state `ψ`, the d-mode Husimi probability
is the accepted LLFP-Q2-003 intrinsic law `intrinsicPositiveHusimiMeasure` of the accepted
LLFP-Q2-001 reduced operator `intrinsicFixedNReducedOperator` on the orthonormal frame `e` of `d`
modes. Here it is packaged as a `ProbabilityMeasure (Fin d → ℂ)` (LLFP-Q2-007 gives normalization).

Route (source, LLFP-Q2-008 at lines 1002–1025): the accepted radial bound with `r = 1` gives
`∫ ‖z‖² dη_l ≤ ε_l (N_l + d)`. The hypotheses `ε_l → 0` and `ε_l N_l → M` make this uniformly
bounded in `l`. Markov's inequality then gives uniform tightness on the finite-dimensional space
`ℂ^d` (compact closed balls). Prokhorov extracts a weakly convergent subsequence for each `d`.
The diagonal extraction over all `d` is done at once by Tychonoff's theorem on the countable
product `∏ₖ ProbabilityMeasure (Fin (k+1) → ℂ)`, which is compact and first countable, so
sequential compactness gives a single strictly increasing `φ`. This is the standard diagonal
argument in packaged form.

Only finite-dimensional spaces are used. No norm-tightness of infinite-dimensional states is
asserted. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate
namespace LiebLiniger.FixedPeriod.Quantum

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] [IsFiniteMeasure μ]

/-- The d-mode Husimi probability of a normalized N-particle state at scale `ε`: the LLFP-Q2-003
intrinsic Husimi law of the LLFP-Q2-001 reduced operator, as a probability measure on `ℂ^d`. -/
def llfpQ2008HusimiProb {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e) (ε : ℝ)
    (hε : 0 < ε) (N : ℕ) (ψ : SymmetricSector μ N) (hψ : ‖ψ‖ = 1) :
    ProbabilityMeasure (Fin d → ℂ) :=
  ⟨intrinsicPositiveHusimiMeasure μ e ε (intrinsicFixedNReducedOperator μ e he N ψ),
    llfpQ2007_husimi_isProbability μ ε hε e he N ψ hψ⟩

/-- The radial function `z ↦ ‖z‖²`, written as `∑ j, ‖z j‖²`. -/
theorem llfpQ2008_integrable {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e) (ε : ℝ)
    (hε : 0 < ε) (N : ℕ) (ψ : SymmetricSector μ N) :
    Integrable (fun z : Fin d → ℂ => ∑ j, ‖z j‖ ^ 2)
      (intrinsicPositiveHusimiMeasure μ e ε (intrinsicFixedNReducedOperator μ e he N ψ)) := by
  rw [intrinsicFixedNReducedOperator_eq_occupationOperator, occupationOperator_husimi_eq μ ε hε e he]
  have h := fixedNStateHusimiMeasure_radial_integrable μ e he ε hε N 1 ψ
  simp only [pow_one] at h
  exact h

/-- The first moment of the d-mode Husimi probability is at most `ε (N + d)`, from the accepted
LLFP-Q2-007 radial bound with `r = 1`. -/
theorem llfpQ2008_moment_le {d : ℕ} (hd : 1 ≤ d) (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e)
    (ε : ℝ) (hε : 0 < ε) (N : ℕ) (ψ : SymmetricSector μ N) (hψ : ‖ψ‖ = 1) :
    ∫ z : Fin d → ℂ, ∑ j, ‖z j‖ ^ 2
        ∂(intrinsicPositiveHusimiMeasure μ e ε (intrinsicFixedNReducedOperator μ e he N ψ)) ≤
      ε * ((N + d : ℕ) : ℝ) := by
  have h := llfpQ2007_husimi_radial_bound μ ε hε e he N ψ hψ hd 1
  simpa only [pow_one, add_tsub_cancel_right] using h

/-- A uniform bound for `ε_l (N_l + d)` over all `l`, from `ε_l → 0` and `ε_l N_l → M`. -/
theorem llfpQ2008_uniform_bound (ε : ℕ → ℝ) (N : ℕ → ℕ) (M : ℝ)
    (hε0 : Tendsto ε atTop (𝓝 0)) (hM : Tendsto (fun l => ε l * (N l : ℝ)) atTop (𝓝 M))
    (d : ℕ) : ∃ C : ℝ, ∀ l, ε l * ((N l + d : ℕ) : ℝ) ≤ C := by
  obtain ⟨B1, hB1⟩ := hM.bddAbove_range
  obtain ⟨B2, hB2⟩ := hε0.bddAbove_range
  refine ⟨B1 + B2 * d, fun l => ?_⟩
  have h1 : ε l * (N l : ℝ) ≤ B1 := hB1 (Set.mem_range_self l)
  have h2 : ε l ≤ B2 := hB2 (Set.mem_range_self l)
  have h3 : ε l * (d : ℝ) ≤ B2 * d := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg d)
  push_cast
  nlinarith [h1, h3]

/-- Markov's inequality for the radial function on `ℂ^d`: the mass outside a closed ball of radius
`√R` is at most `t`, once `max C 0 ≤ R t` and `∫ ‖z‖² dν ≤ C`. -/
theorem llfpQ2008_compl_closedBall_le {d : ℕ} (ν : Measure (Fin d → ℂ)) [IsFiniteMeasure ν]
    (C : ℝ) (hint : Integrable (fun z : Fin d → ℂ => ∑ j, ‖z j‖ ^ 2) ν)
    (hC : ∫ z, ∑ j, ‖z j‖ ^ 2 ∂ν ≤ C) (t R : ℝ) (hRpos : 0 < R)
    (hR : max C 0 ≤ R * t) :
    ν (Metric.closedBall (0 : Fin d → ℂ) (Real.sqrt R))ᶜ ≤ ENNReal.ofReal t := by
  have hnn : 0 ≤ᵐ[ν] (fun z : Fin d → ℂ => ∑ j, ‖z j‖ ^ 2) :=
    Filter.Eventually.of_forall fun z => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hmarkov := mul_meas_ge_le_integral_of_nonneg hnn hint R
  have hreal : ν.real {z : Fin d → ℂ | R ≤ ∑ j, ‖z j‖ ^ 2} ≤ t := by
    have hle : R * ν.real {z : Fin d → ℂ | R ≤ ∑ j, ‖z j‖ ^ 2} ≤ R * t :=
      hmarkov.trans (hC.trans ((le_max_left C 0).trans hR))
    exact le_of_mul_le_mul_left hle hRpos
  have hsub : (Metric.closedBall (0 : Fin d → ℂ) (Real.sqrt R))ᶜ ⊆
      {z : Fin d → ℂ | R ≤ ∑ j, ‖z j‖ ^ 2} := by
    intro z hz
    simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hz
    have hS : ‖z‖ ^ 2 ≤ ∑ j, ‖z j‖ ^ 2 := by
      have hz' : ‖z‖ ≤ Real.sqrt (∑ j, ‖z j‖ ^ 2) := by
        refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => ?_
        calc ‖z j‖ = Real.sqrt (‖z j‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
          _ ≤ Real.sqrt (∑ j, ‖z j‖ ^ 2) :=
            Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j => ‖z j‖ ^ 2)
              (fun i _ => sq_nonneg _) (Finset.mem_univ j))
      calc ‖z‖ ^ 2 ≤ (Real.sqrt (∑ j, ‖z j‖ ^ 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz' 2
        _ = ∑ j, ‖z j‖ ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)
    have hR2 : R < ‖z‖ ^ 2 := by
      have hm := mul_self_lt_mul_self (Real.sqrt_nonneg R) hz
      rw [Real.mul_self_sqrt hRpos.le] at hm
      nlinarith [hm]
    show R ≤ ∑ j, ‖z j‖ ^ 2
    exact (hR2.trans_le hS).le
  calc ν (Metric.closedBall (0 : Fin d → ℂ) (Real.sqrt R))ᶜ
      ≤ ν {z : Fin d → ℂ | R ≤ ∑ j, ‖z j‖ ^ 2} := measure_mono hsub
    _ = ENNReal.ofReal (ν.real {z : Fin d → ℂ | R ≤ ∑ j, ‖z j‖ ^ 2}) := by
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ ≤ ENNReal.ofReal t := ENNReal.ofReal_le_ofReal hreal

/-- Uniform tightness: a uniform bound on the radial first moment gives, for every positive
`δ`, one compact set of mass at least `1 - δ` for all `l`. -/
theorem llfpQ2008_tight_of_moment {d : ℕ} (C : ℝ) (ν : ℕ → Measure (Fin d → ℂ))
    [∀ l, IsFiniteMeasure (ν l)]
    (hint : ∀ l, Integrable (fun z : Fin d → ℂ => ∑ j, ‖z j‖ ^ 2) (ν l))
    (hC : ∀ l, ∫ z, ∑ j, ‖z j‖ ^ 2 ∂(ν l) ≤ C) (δ : ℝ≥0∞) (hδ : 0 < δ) :
    ∃ K : Set (Fin d → ℂ), IsCompact K ∧ ∀ l, ν l Kᶜ ≤ δ := by
  by_cases htop : δ = ⊤
  · exact ⟨∅, isCompact_empty, fun l => by simp [htop]⟩
  have ht : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' htop
  have hRpos : 0 < max C 0 / δ.toReal + 1 := by
    have := div_nonneg (le_max_right C 0) ht.le
    linarith
  have hR : max C 0 ≤ (max C 0 / δ.toReal + 1) * δ.toReal := by
    rw [add_mul, div_mul_cancel₀ _ ht.ne', one_mul]
    linarith
  refine ⟨Metric.closedBall 0 (Real.sqrt (max C 0 / δ.toReal + 1)), isCompact_closedBall _ _,
    fun l => ?_⟩
  refine (llfpQ2008_compl_closedBall_le (ν l) C (hint l) (hC l) δ.toReal _ hRpos hR).trans ?_
  exact (ENNReal.ofReal_toReal htop).le

/-- Prokhorov: a family of probability measures on `ℂ^d` with uniformly small tails has compact
closure in the weak topology. -/
theorem llfpQ2008_isCompact_closure {d : ℕ} (η : ℕ → ProbabilityMeasure (Fin d → ℂ))
    (htight : ∀ δ : ℝ≥0∞, 0 < δ → ∃ K : Set (Fin d → ℂ), IsCompact K ∧
      ∀ l, (η l : Measure (Fin d → ℂ)) Kᶜ ≤ δ) :
    IsCompact (closure (Set.range η)) := by
  refine isCompact_closure_of_isTightMeasureSet ?_
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro δ hδ
  obtain ⟨K, hK, hKδ⟩ := htight δ hδ
  refine ⟨K, hK, ?_⟩
  rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
  exact hKδ l

/-- **LLFP-Q2-008 (general frames).** Let `ε_l > 0`, `ε_l → 0` and `ε_l N_l → M`. Let
`ψ_l ∈ Sym^{N_l}` be unit vectors, and for each `d` let `e d` be an orthonormal family of `d`
modes. Then there is one strictly increasing `φ` such that for every `d ≥ 1` the d-mode Husimi
probabilities of `ψ_{φ(l)}` converge weakly on `ℂ^d` (the `ProbabilityMeasure` topology). -/
theorem llfpQ2008_diagonal_weak_limit (ε : ℕ → ℝ) (hε : ∀ l, 0 < ε l)
    (hε0 : Tendsto ε atTop (𝓝 0)) (N : ℕ → ℕ) (M : ℝ)
    (hM : Tendsto (fun l => ε l * (N l : ℝ)) atTop (𝓝 M))
    (ψ : ∀ l, SymmetricSector μ (N l)) (hψ : ∀ l, ‖ψ l‖ = 1)
    (e : ∀ d : ℕ, Fin d → Lp ℂ 2 μ) (he : ∀ d, Orthonormal ℂ (e d)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ d : ℕ, 1 ≤ d → ∃ ν : ProbabilityMeasure (Fin d → ℂ),
      Tendsto (fun l => llfpQ2008HusimiProb μ (e d) (he d) (ε (φ l)) (hε (φ l)) (N (φ l))
        (ψ (φ l)) (hψ (φ l))) atTop (𝓝 ν) := by
  -- the sequence of all dimensions `k + 1`, indexed by `k`
  let u : ℕ → ∀ k : ℕ, ProbabilityMeasure (Fin (k + 1) → ℂ) := fun l k =>
    llfpQ2008HusimiProb μ (e (k + 1)) (he (k + 1)) (ε l) (hε l) (N l) (ψ l) (hψ l)
  have hK : ∀ k : ℕ, IsCompact (closure (Set.range fun l => u l k)) := by
    intro k
    obtain ⟨C, hC⟩ := llfpQ2008_uniform_bound ε N M hε0 hM (k + 1)
    refine llfpQ2008_isCompact_closure (fun l => u l k) fun δ hδ =>
      llfpQ2008_tight_of_moment C (fun l => (u l k : Measure (Fin (k + 1) → ℂ)))
        (fun l => llfpQ2008_integrable μ (e (k + 1)) (he (k + 1)) (ε l) (hε l) (N l) (ψ l))
        (fun l => (llfpQ2008_moment_le μ (by omega) (e (k + 1)) (he (k + 1)) (ε l) (hε l)
          (N l) (ψ l) (hψ l)).trans (hC l)) δ hδ
  have hmem : ∀ l, u l ∈ Set.pi Set.univ (fun k => closure (Set.range fun l' => u l' k)) :=
    fun l k _ => subset_closure ⟨l, rfl⟩
  obtain ⟨a, -, φ, hφ, hlim⟩ := (isCompact_univ_pi hK).tendsto_subseq hmem
  refine ⟨φ, hφ, fun d hd => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  exact ⟨a k, tendsto_pi_nhds.1 hlim k⟩

end LiebLiniger.FixedPeriod.Quantum
end
