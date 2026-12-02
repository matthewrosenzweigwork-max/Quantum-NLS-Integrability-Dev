import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
A source-facing finite spectral truncation identity for original LLFP-A-014.

A faithful reference density has positive eigenvalues exp(-cost j);
the weights w i j represent squared overlaps between its eigenbasis
and the state eigenbasis. The physical identification of those objects
and the infinite-dimensional Umegaki trace remain separate obligations.

The relative spectral truncation is written directly as the double
sum of p_i * w_ij * (log p_i + cost_j). It is NOT defined as the
difference of the two cross/entropy quantities.
-/

set_option autoImplicit false
noncomputable section

namespace LLFP.A014

/-- Finite cross entropy for an interacting density population p
and a generally noncommuting reference spectral basis. -/
def spectralCrossCutoff
    (p : ℕ → ℝ) (w : ℕ → ℕ → ℝ) (cost : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, p i * w i j * cost j

/-- Finite contribution of the state's entropy, with the same overlap truncation. -/
def spectralEntropyCutoff
    (p : ℕ → ℝ) (w : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n,
    ∑ j ∈ Finset.range n, (-(p i * Real.log (p i))) * w i j

/-- Direct finite spectral matrix-element expression of the relative logarithm.
This is defined without using the cross-entropy-minus-entropy formula. -/
def spectralRelativeCutoff
    (p : ℕ → ℝ) (w : ℕ → ℕ → ℝ) (cost : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n,
    ∑ j ∈ Finset.range n, p i * w i j * (Real.log (p i) + cost j)

/-- Exact finite double-spectral-truncation identity, without commutativity. -/
theorem spectralRelativeCutoff_eq
    (p : ℕ → ℝ) (w : ℕ → ℕ → ℝ) (cost : ℕ → ℝ) (n : ℕ) :
    spectralRelativeCutoff p w cost n =
      spectralCrossCutoff p w cost n - spectralEntropyCutoff p w n := by
  unfold spectralRelativeCutoff spectralCrossCutoff spectralEntropyCutoff
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- The entropy portion of a partial spectral trace is bounded by the
full finite state-entropy budget, using only Bessel's row inequality. -/
theorem spectralEntropyCutoff_le
    (p : ℕ → ℝ) (w : ℕ → ℕ → ℝ) (n : ℕ) (H : ℝ)
    (hrow : ∀ i, (∑ j ∈ Finset.range n, w i j) ≤ 1)
    (hentropy_nonneg : ∀ i, 0 ≤ -(p i * Real.log (p i)))
    (hentropy_bound :
      (∑ i ∈ Finset.range n, -(p i * Real.log (p i))) ≤ H) :
    spectralEntropyCutoff p w n ≤ H := by
  unfold spectralEntropyCutoff
  calc
    (∑ i ∈ Finset.range n,
        ∑ j ∈ Finset.range n, (-(p i * Real.log (p i))) * w i j)
      = ∑ i ∈ Finset.range n,
          (-(p i * Real.log (p i))) * (∑ j ∈ Finset.range n, w i j) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [Finset.mul_sum]
    _ ≤ ∑ i ∈ Finset.range n, -(p i * Real.log (p i)) := by
      apply Finset.sum_le_sum
      intro i hi
      simpa using (mul_le_mul_of_nonneg_left (hrow i) (hentropy_nonneg i))
    _ ≤ H := hentropy_bound

/-- Cross-entropy unboundedness gives unbounded finite relative spectral
matrix-element traces whenever the state's entropy remains finite. -/
theorem spectralRelativeCutoff_unbounded
    (p : ℕ → ℝ) (w : ℕ → ℕ → ℝ) (cost : ℕ → ℝ) (H : ℝ)
    (hrow : ∀ n i, (∑ j ∈ Finset.range n, w i j) ≤ 1)
    (hentropy_nonneg : ∀ i, 0 ≤ -(p i * Real.log (p i)))
    (hentropy_bound :
      ∀ n, (∑ i ∈ Finset.range n, -(p i * Real.log (p i))) ≤ H)
    (hcross : ∀ R : ℝ, ∃ n, R ≤ spectralCrossCutoff p w cost n) :
    ∀ R : ℝ, ∃ n, R ≤ spectralRelativeCutoff p w cost n := by
  intro R
  obtain ⟨n, hn⟩ := hcross (R + H)
  refine ⟨n, ?_⟩
  have he := spectralEntropyCutoff_le p w n H (hrow n)
    hentropy_nonneg (hentropy_bound n)
  rw [spectralRelativeCutoff_eq]
  linarith


/-- The spectral Shannon entropy summand is nonnegative for a
density-matrix eigenpopulation in the interval [0,1], including p=0. -/
theorem spectralPopulation_entropy_nonneg
    (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ -(x * Real.log x) := by
  by_cases hx : x = 0
  · simp [hx]
  have hpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx)
  have hlog : Real.log x ≤ 0 := by
    simpa using (Real.log_le_log hpos hx1)
  exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hx0 hlog)

/-- Nonnegativity of the finite cross entropy when the free logarithmic
cost and all squared-overlap weights are nonnegative. -/
theorem spectralCrossCutoff_nonneg
    (p : ℕ → ℝ) (w : ℕ → ℕ → ℝ) (cost : ℕ → ℝ) (n : ℕ)
    (hp : ∀ i, 0 ≤ p i) (hw : ∀ i j, 0 ≤ w i j)
    (hcost : ∀ j, 0 ≤ cost j) :
    0 ≤ spectralCrossCutoff p w cost n := by
  unfold spectralCrossCutoff
  apply Finset.sum_nonneg
  intro i hi
  apply Finset.sum_nonneg
  intro j hj
  exact mul_nonneg (mul_nonneg (hp i) (hw i j)) (hcost j)

/-- Increasing the two spectral cutoffs cannot decrease the cross entropy.
This is the order-theoretic ingredient needed for an actual infinite limit,
rather than an unbounded subsequence. -/
theorem spectralCrossCutoff_mono
    (p : ℕ → ℝ) (w : ℕ → ℕ → ℝ) (cost : ℕ → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hw : ∀ i j, 0 ≤ w i j)
    (hcost : ∀ j, 0 ≤ cost j) :
    Monotone (spectralCrossCutoff p w cost) := by
  intro n m hnm
  have hterm : ∀ i j, 0 ≤ p i * w i j * cost j := by
    intro i j
    exact mul_nonneg (mul_nonneg (hp i) (hw i j)) (hcost j)
  unfold spectralCrossCutoff
  calc
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, p i * w i j * cost j)
      ≤ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range m, p i * w i j * cost j := by
        apply Finset.sum_le_sum
        intro i hi
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnm)
        intro j hj hjnot
        exact hterm i j
    _ ≤ ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, p i * w i j * cost j := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnm)
        intro i hi hinot
        apply Finset.sum_nonneg
        intro j hj
        exact hterm i j

/-- With nonnegative coefficients, unbounded finite cross entropy has
the genuine limit +infinity along the increasing square cutoffs. -/
theorem spectralCrossCutoff_tendsto_atTop
    (p : ℕ → ℝ) (w : ℕ → ℕ → ℝ) (cost : ℕ → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hw : ∀ i j, 0 ≤ w i j)
    (hcost : ∀ j, 0 ≤ cost j)
    (hcross : ∀ R : ℝ, ∃ n, R ≤ spectralCrossCutoff p w cost n) :
    Filter.Tendsto (spectralCrossCutoff p w cost) Filter.atTop Filter.atTop := by
  apply Filter.tendsto_atTop.2
  intro R
  obtain ⟨n, hn⟩ := hcross R
  refine Filter.eventually_atTop.2 ⟨n, ?_⟩
  intro m hnm
  exact le_trans hn ((spectralCrossCutoff_mono p w cost hp hw hcost) hnm)

/-- The directly defined noncommuting finite relative-logarithm traces
tend to +infinity, not just along a subsequence. The finite state
entropy is used only as an upper bound on the negative contribution. -/
theorem spectralRelativeCutoff_tendsto_atTop
    (p : ℕ → ℝ) (w : ℕ → ℕ → ℝ) (cost : ℕ → ℝ) (H : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hw : ∀ i j, 0 ≤ w i j)
    (hcost : ∀ j, 0 ≤ cost j)
    (hrow : ∀ n i, (∑ j ∈ Finset.range n, w i j) ≤ 1)
    (hp_le_one : ∀ i, p i ≤ 1)
    (hentropy_bound :
      ∀ n, (∑ i ∈ Finset.range n, -(p i * Real.log (p i))) ≤ H)
    (hcross : ∀ R : ℝ, ∃ n, R ≤ spectralCrossCutoff p w cost n) :
    Filter.Tendsto (spectralRelativeCutoff p w cost) Filter.atTop Filter.atTop := by
  apply Filter.tendsto_atTop.2
  intro R
  have hcross_lim :=
    spectralCrossCutoff_tendsto_atTop p w cost hp hw hcost hcross
  filter_upwards [(Filter.tendsto_atTop.1 hcross_lim (R + H))] with n hn
  have he := spectralEntropyCutoff_le p w n H (hrow n)
    (fun i => spectralPopulation_entropy_nonneg (p i) (hp i) (hp_le_one i))
    (hentropy_bound n)
  rw [spectralRelativeCutoff_eq]
  linarith


/-- A finite von Neumann entropy of the state, expressed by summability
of its spectral Shannon entropy, supplies a single bound on every
finite partial sum. No cutoff-dependent entropy assumption is needed. -/
theorem spectralEntropyBound_of_summable
    (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (hentropy : Summable (fun i => -(p i * Real.log (p i)))) :
    ∀ n, (∑ i ∈ Finset.range n, -(p i * Real.log (p i))) ≤
      ∑' i, -(p i * Real.log (p i)) := by
  intro n
  exact hentropy.sum_le_tsum (Finset.range n)
    (fun i hi => spectralPopulation_entropy_nonneg (p i) (hp i) (hp1 i))

/-- A finite state spectral entropy and divergent nonnegative
noncommuting cross entropy imply that the direct finite relative
spectral logarithm tends to +infinity. -/
theorem spectralRelativeCutoff_tendsto_of_finiteEntropy
    (p : ℕ → ℝ) (w : ℕ → ℕ → ℝ) (cost : ℕ → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (hw : ∀ i j, 0 ≤ w i j)
    (hcost : ∀ j, 0 ≤ cost j)
    (hrow : ∀ n i, (∑ j ∈ Finset.range n, w i j) ≤ 1)
    (hentropy : Summable (fun i => -(p i * Real.log (p i))))
    (hcross : ∀ R : ℝ, ∃ n, R ≤ spectralCrossCutoff p w cost n) :
    Filter.Tendsto (spectralRelativeCutoff p w cost) Filter.atTop Filter.atTop := by
  exact spectralRelativeCutoff_tendsto_atTop p w cost
    (∑' i, -(p i * Real.log (p i))) hp hw hcost hrow hp1
    (spectralEntropyBound_of_summable p hp hp1 hentropy) hcross

/-- A faithful reference eigenpopulation gives nonnegative logarithmic
spectral cost, as required for monotone cross-entropy truncations. -/
theorem faithfulSpectrum_neg_log_nonneg
    (q : ℝ) (hq : 0 < q) (hq1 : q ≤ 1) :
    0 ≤ -Real.log q := by
  have h : Real.log q ≤ 0 := by
    simpa using (Real.log_le_log hq hq1)
  linarith

/-- Extended relative entropy divergence for faithful spectral weights.
This theorem works with two noncommuting spectral bases, represented by
their squared-overlap matrix, and directly defined finite log traces.
Identification with Umegaki relative entropy for concrete operators
is a separate whole-node obligation. -/
theorem faithfulSpectrum_relativeCutoff_tendsto
    (p q : ℕ → ℝ) (w : ℕ → ℕ → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (hq : ∀ j, 0 < q j) (hq1 : ∀ j, q j ≤ 1)
    (hw : ∀ i j, 0 ≤ w i j)
    (hrow : ∀ n i, (∑ j ∈ Finset.range n, w i j) ≤ 1)
    (hentropy : Summable (fun i => -(p i * Real.log (p i))))
    (hcross : ∀ R : ℝ, ∃ n,
      R ≤ spectralCrossCutoff p w (fun j => -Real.log (q j)) n) :
    Filter.Tendsto (spectralRelativeCutoff p w (fun j => -Real.log (q j)))
      Filter.atTop Filter.atTop := by
  exact spectralRelativeCutoff_tendsto_of_finiteEntropy p w
    (fun j => -Real.log (q j)) hp hp1 hw
    (fun j => faithfulSpectrum_neg_log_nonneg (q j) (hq j) (hq1 j))
    hrow hentropy hcross

/-- Pointwise logarithm of the exactly normalized Boltzmann population:
the partition-function term is additive and the energy coefficient
retains its original normalization. -/
theorem boltzmann_log_cost
    (β E Z : ℝ) (hZ : 0 < Z) :
    -Real.log (Real.exp (-β * E) / Z) =
      β * E + Real.log Z := by
  rw [Real.log_div (ne_of_gt (Real.exp_pos _)) (ne_of_gt hZ),
      Real.log_exp]
  ring


/-- A normalized Boltzmann population is strictly positive at every
finite spectral level, for a strictly positive partition function. -/
theorem boltzmann_population_pos (β E Z : ℝ) (hZ : 0 < Z) :
    0 < Real.exp (-β * E) / Z :=
  div_pos (Real.exp_pos _) hZ

/-- Each normalized Boltzmann eigenpopulation lies at most one if
the partition function dominates the corresponding Boltzmann weight. -/
theorem boltzmann_population_le_one
    (β E Z : ℝ) (hZ : 0 < Z)
    (hweight : Real.exp (-β * E) ≤ Z) :
    Real.exp (-β * E) / Z ≤ 1 := by
  apply (div_le_iff₀ hZ).2
  simpa using hweight

/-- A concrete Boltzmann reference spectrum yields the same relative
spectral trace divergence with the *actual* free cost β E_j + log Z.
This remains a spectral theorem; identifying the concrete operators'
Umegaki relative entropy is the missing original-node obligation. -/
theorem boltzmannReference_relativeCutoff_tendsto
    (p : ℕ → ℝ) (w : ℕ → ℕ → ℝ) (E : ℕ → ℝ) (β Z : ℝ)
    (hZ : 0 < Z)
    (hpartition : ∀ j, Real.exp (-β * E j) ≤ Z)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (hw : ∀ i j, 0 ≤ w i j)
    (hrow : ∀ n i, (∑ j ∈ Finset.range n, w i j) ≤ 1)
    (hentropy : Summable (fun i => -(p i * Real.log (p i))))
    (hcross : ∀ R : ℝ, ∃ n,
      R ≤ spectralCrossCutoff p w (fun j => β * E j + Real.log Z) n) :
    Filter.Tendsto
      (spectralRelativeCutoff p w (fun j => β * E j + Real.log Z))
      Filter.atTop Filter.atTop := by
  have hcost : ∀ j, 0 ≤ β * E j + Real.log Z := by
    intro j
    rw [← boltzmann_log_cost β (E j) Z hZ]
    apply faithfulSpectrum_neg_log_nonneg
      (Real.exp (-β * E j) / Z)
      (boltzmann_population_pos β (E j) Z hZ)
      (boltzmann_population_le_one β (E j) Z hZ (hpartition j))
  exact spectralRelativeCutoff_tendsto_of_finiteEntropy
    p w (fun j => β * E j + Real.log Z)
    hp hp1 hw hcost hrow hentropy hcross

end LLFP.A014
