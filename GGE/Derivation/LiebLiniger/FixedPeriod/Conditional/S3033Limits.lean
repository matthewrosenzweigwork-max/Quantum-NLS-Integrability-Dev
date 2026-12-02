/-
LLFP-S3-033 (support-only, no ledger credit), CONDITIONAL node, FIX round: the sentence "the labelled-measure and charge limits are
immediate" of the zero-mass remark of `sp:thm:rootlimit` (source l.71-100; the limits are source
`sp:eq:labeledmeasures` and `sp:eq:chargepointwise`).

The frozen headline `LLFPS3033_conditional` (module `S3033ZeroMass`) is NOT touched.  This module adds, under new names,
* `labelIndexSet`, `labelledRootMeasure`: the finite measure `eps * sum_{a : p_a = xi_m} delta_{k_a}` on `R` of the label `m` of an
  occupation configuration `n`; `p_a = betheOccupationFrequency L (configLabel n).2.val a` are the sorted frequencies of the Bethe
  label of `n` and `k_a = LLFPB5_G_canonicalRoots` its ordered Bethe roots; `xi_m = 2 pi m / L`;
* `labelledRootMeasureAt`, `quantumEvenCharge`: the same objects for the actual `eps`-dependent configuration
  `admissibleOccupationConfiguration hc L _ eps E` (junk value `0` for `eps <= 0`, where the roots do not exist);
* `LLFPS3033_limits`: for admissible `E` of mass zero (the hypotheses of the headline) and every label `m`,
  - `eps * sum_a k_a^(2j) -> Q_(2j)(u_E)` along `nhdsWithin 0 (Ioi 0)`, with `Q_(2j)(u_E) = periodLocalCharge L U j` and also
    `= int r^(2j) d sigma_E`;
  - the labelled measures are the zero measure for every `eps > 0`, `1_{G_m} sigma_E = 0`, and for every bounded continuous test
    function `F : R ->b R`, `int F d(labelled measure_eps) -> int F d(1_{G_m} sigma_E)` (weak convergence).
-/
import LiebLiniger.FixedPeriod.Conditional.S3033ZeroMass

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set Filter Topology
open NlsGge NlsGge.Weights NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.Birkhoff
open LiebLiniger.FixedPeriod LiebLiniger.FixedPeriod.Spectral LiebLiniger.FixedPeriod.Quantum
  LiebLiniger.FixedPeriod.S5003
open LiebLiniger.FixedPeriod.Conditional.F0007Chain
open scoped ENNReal ContDiff BoundedContinuousFunction

section Objects

variable (L : ℝ) [Fact (0 < L)]

/-- The index set `{a : p_a = xi_m}` of the particles of the Bethe label of the occupation configuration `n` whose free frequency
`p_a = (2 pi / L)(I_a - a + (N+1)/2)` (`betheOccupationFrequency`) is the mode frequency `xi_m = 2 pi m / L`. -/
def labelIndexSet (n : ℤ →₀ ℕ) (m : ℤ) : Finset (Fin (configLabel n).1) := by
  classical
  exact Finset.univ.filter fun a =>
    betheOccupationFrequency L (configLabel n).2.val a = 2 * Real.pi * (m : ℝ) / L

/-- The labelled finite measure `eps * sum_{a : p_a = xi_m} delta_{k_a}` (source `sp:eq:labeledmeasures`, left side) of the
Bethe label of the occupation configuration `n`, with `k_a` the ordered Bethe roots `LLFPB5_G_canonicalRoots` at scale `eps`. -/
def labelledRootMeasure (ε : ℝ) (hε : 0 < ε) (n : ℤ →₀ ℕ) (m : ℤ) : Measure ℝ :=
  ∑ a ∈ labelIndexSet L n m,
    ENNReal.ofReal ε • Measure.dirac (LLFPB5_G_canonicalRoots L ε hε (configLabel n).2 a)

/-- The labelled measure has the expected total mass `eps * #{a : p_a = xi_m}` (so the definition is the genuine one and not
trivially zero). -/
theorem labelledRootMeasure_univ (ε : ℝ) (hε : 0 < ε) (n : ℤ →₀ ℕ) (m : ℤ) :
    labelledRootMeasure L ε hε n m Set.univ = ENNReal.ofReal ε * ((labelIndexSet L n m).card : ℝ≥0∞) := by
  simp [labelledRootMeasure, Finset.sum_apply, mul_comm]

/-- A configuration with no particle has no label index, hence the labelled measure of every label is the zero measure. -/
theorem labelledRootMeasure_of_size_zero (ε : ℝ) (hε : 0 < ε) (n : ℤ →₀ ℕ) (hn : configurationSize n = 0)
    (m : ℤ) : labelledRootMeasure L ε hε n m = 0 := by
  have : IsEmpty (Fin (configLabel n).1) :=
    ⟨fun a => absurd a.2 (by
      show ¬ a.1 < configurationSize n
      rw [hn]
      exact Nat.not_lt_zero _)⟩
  have hempty : labelIndexSet L n m = ∅ := by
    ext a
    exact (IsEmpty.false a).elim
  simp [labelledRootMeasure, hempty]

variable {c : ℕ → ℝ} (hc : CoefficientBounds c) (E : ℤ → ℝ)

/-- The actual `eps`-dependent labelled measure of the label `m` for the occupation configuration `n^eps(E)` of the admissible
sequence `E` (for `eps <= 0` there is no root family and the junk value `0` is used; only `eps > 0` matters below). -/
def labelledRootMeasureAt (m : ℤ) (ε : ℝ) : Measure ℝ :=
  if hε : 0 < ε then
    labelledRootMeasure L ε hε (admissibleOccupationConfiguration hc L (Fact.out : 0 < L) ε E) m
  else 0

/-- The actual `eps`-dependent quantum even charge `eps * sum_a k_a^(2j)` over the ordered Bethe roots of the label of
`n^eps(E)` (junk value `0` for `eps <= 0`). -/
def quantumEvenCharge (j : ℕ) (ε : ℝ) : ℝ :=
  if hε : 0 < ε then
    ε * ∑ a : Fin (configLabel (admissibleOccupationConfiguration hc L (Fact.out : 0 < L) ε E)).1,
      (LLFPB5_G_canonicalRoots L ε hε
        (configLabel (admissibleOccupationConfiguration hc L (Fact.out : 0 < L) ε E)).2 a) ^ (2 * j)
  else 0

theorem labelledRootMeasureAt_of_pos (m : ℤ) (ε : ℝ) (hε : 0 < ε) :
    labelledRootMeasureAt L hc E m ε =
      labelledRootMeasure L ε hε (admissibleOccupationConfiguration hc L (Fact.out : 0 < L) ε E) m :=
  by simp [labelledRootMeasureAt, hε]

theorem quantumEvenCharge_of_pos (j : ℕ) (ε : ℝ) (hε : 0 < ε) :
    quantumEvenCharge L hc E j ε =
      ε * ∑ a : Fin (configLabel (admissibleOccupationConfiguration hc L (Fact.out : 0 < L) ε E)).1,
        (LLFPB5_G_canonicalRoots L ε hε
          (configLabel (admissibleOccupationConfiguration hc L (Fact.out : 0 < L) ε E)).2 a) ^ (2 * j) :=
  by simp [quantumEvenCharge, hε]

theorem labelledRootMeasure_isFinite (ε : ℝ) (hε : 0 < ε) (n : ℤ →₀ ℕ) (m : ℤ) :
    IsFiniteMeasure (labelledRootMeasure L ε hε n m) :=
  ⟨by
    rw [labelledRootMeasure_univ]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.natCast_lt_top _)⟩

theorem labelledRootMeasureAt_isFinite (m : ℤ) (ε : ℝ) :
    IsFiniteMeasure (labelledRootMeasureAt L hc E m ε) := by
  unfold labelledRootMeasureAt
  split_ifs with hε
  · exact labelledRootMeasure_isFinite L ε hε _ m
  · infer_instance

/-- The labelled measures as elements of mathlib's space of finite measures on `R`, whose topology is the topology of weak
convergence (`MeasureTheory.FiniteMeasure.tendsto_iff_forall_integral_tendsto`). -/
def labelledRootFiniteMeasureAt (m : ℤ) (ε : ℝ) : FiniteMeasure ℝ :=
  ⟨labelledRootMeasureAt L hc E m ε, labelledRootMeasureAt_isFinite L hc E m ε⟩

end Objects

section Limits

variable (L : ℝ) [Fact (0 < L)] {c : ℕ → ℝ} (hc : CoefficientBounds c) (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- **LLFP-S3-033, limits clause, CONDITIONAL on `LLFP-EXT-BIRKHOFF`** ("the labelled-measure and charge limits are immediate").
Hypotheses exactly those of `LLFPS3033_conditional`.  Conclusions:
1. for every smooth periodic representative `U` of `u` and every `j`,
   `eps * sum_a k_a^(2j) -> Q_(2j)(u_E)` as `eps -> 0+`, where `Q_(2j)(u_E) = periodLocalCharge L U j` (F0-007) equals
   `int r^(2j) d sigma_E` (F0-013);
2. for every label `m`: the labelled measure `eps * sum_{a : p_a = xi_m} delta_{k_a}` is the zero measure for every `eps > 0`,
   `1_{G_m} sigma_E` (`sigma_E.restrict (reflectedGap L u m)`) is the zero measure, and for every bounded continuous
   `F : R ->b R`, `int F d(labelled measure_eps) -> int F d(1_{G_m} sigma_E)` as `eps -> 0+` (weak convergence of finite
   measures, tested against bounded continuous functions as in the source proof).
The two limit statements are about the genuine `eps`-dependent objects (`quantumEvenCharge`, `labelledRootMeasureAt`); they hold
because for `M = 0` the configuration is the vacuum for each `eps > 0` (empty root list), so the families are identically `0`
and the limits are `Q_(2j)(u_E) = 0` and `1_{G_m} sigma_E = 0` (the zero field `u_E = 0`, `sigma_E = 0`). -/
theorem LLFPS3033_limits (hB : LLFPExtBirkhoffContract Φ) (u : LLFPPeriodPhysicalL2 L)
    (E : ℤ → ℝ) (hE : ∀ m : ℤ, ‖(LLFPBirkhoffPeriodMap L Φ u : ℤ → ℂ) (-m)‖ ^ 2 = E m)
    (hE0 : ∀ m, 0 ≤ E m)
    (hAdm : Summable (fun m : ℤ =>
      weight c (2 * Real.pi * (m : ℝ) / L) * E m / (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ)))
    (hM : (∑' m, E m) = 0) :
    (∀ (U : ℝ → ℂ), ContDiff ℝ ∞ U → Function.Periodic U L →
      ((u : AddCircle L → ℂ) =ᵐ[(volume : Measure (AddCircle L))] AddCircle.liftIoc L 0 U) →
      ∀ j : ℕ,
        Tendsto (quantumEvenCharge L hc E j) (𝓝[>] 0) (𝓝 (periodLocalCharge L U j)) ∧
        Tendsto (quantumEvenCharge L hc E j) (𝓝[>] 0)
          (𝓝 (∫ r : ℝ, r ^ (2 * j) ∂(reflectedGapMeasure L u)))) ∧
    ∀ m : ℤ,
      (∀ ε : ℝ, 0 < ε → labelledRootMeasureAt L hc E m ε = 0) ∧
      (reflectedGapMeasure L u).restrict (reflectedGap L u m) = 0 ∧
      ∀ F : ℝ →ᵇ ℝ,
        Tendsto (fun ε : ℝ => ∫ x : ℝ, F x ∂(labelledRootMeasureAt L hc E m ε)) (𝓝[>] 0)
          (𝓝 (∫ x : ℝ, F x ∂((reflectedGapMeasure L u).restrict (reflectedGap L u m)))) := by
  have hL : 0 < L := Fact.out
  have hs := (Spectral.admissible_mass_energy_summable hc L hL E hE0 hAdm).1
  obtain ⟨-, hu0, hσ⟩ := LLFPS3033_classical L Φ hB u E hE hE0 hs hM
  -- the quantum side for each `eps > 0`
  have hsize : ∀ ε : ℝ, 0 < ε →
      configurationSize (admissibleOccupationConfiguration hc L hL ε E) = 0 :=
    fun ε hε => (LLFPS3033_quantum L hc E hE0 hAdm hM ε hε).2.1
  have hcharge0 : ∀ (j : ℕ) (ε : ℝ), 0 < ε → quantumEvenCharge L hc E j ε = 0 :=
    fun j ε hε => by
      rw [quantumEvenCharge_of_pos L hc E j ε hε]
      exact (LLFPS3033_quantum L hc E hE0 hAdm hM ε hε).2.2 j
  have hmeas0 : ∀ (m : ℤ) (ε : ℝ), 0 < ε → labelledRootMeasureAt L hc E m ε = 0 :=
    fun m ε hε => by
      rw [labelledRootMeasureAt_of_pos L hc E m ε hε]
      exact labelledRootMeasure_of_size_zero L ε hε _ (hsize ε hε) m
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := eventually_mem_nhdsWithin
  refine ⟨?_, fun m => ⟨fun ε hε => hmeas0 m ε hε, ?_, ?_⟩⟩
  · intro U hU hper hu j
    have h := (LLFPF0013_even_moment L U hU hper u hu j).2
    have hQ : periodLocalCharge L U j = 0 := by
      rw [hσ] at h
      simpa using h.symm
    have hlim : Tendsto (quantumEvenCharge L hc E j) (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.congr' (hev.mono fun ε hε => (hcharge0 j ε hε).symm)
    refine ⟨?_, ?_⟩
    · rw [hQ]
      exact hlim
    · rw [h, hQ]
      exact hlim
  · rw [hσ]
    exact Measure.restrict_zero _
  · intro F
    have hr : (reflectedGapMeasure L u).restrict (reflectedGap L u m) = 0 := by
      rw [hσ]
      exact Measure.restrict_zero _
    rw [hr]
    simp only [integral_zero_measure]
    refine tendsto_const_nhds.congr' (hev.mono fun ε hε => ?_)
    show 0 = ∫ x : ℝ, F x ∂(labelledRootMeasureAt L hc E m ε)
    rw [hmeas0 m ε hε]
    simp

/-- The weak-convergence clause of the limits statement in the topology of `FiniteMeasure ℝ` (mathlib's weak topology, which
is characterised by convergence of integrals of bounded continuous functions): the labelled measures
`eps * sum_{a : p_a = xi_m} delta_{k_a}` converge, as `eps -> 0+`, to a finite measure `nu` which is `1_{G_m} sigma_E`
(here the zero measure). -/
theorem LLFPS3033_labelled_weak (hB : LLFPExtBirkhoffContract Φ) (u : LLFPPeriodPhysicalL2 L)
    (E : ℤ → ℝ) (hE : ∀ m : ℤ, ‖(LLFPBirkhoffPeriodMap L Φ u : ℤ → ℂ) (-m)‖ ^ 2 = E m)
    (hE0 : ∀ m, 0 ≤ E m)
    (hAdm : Summable (fun m : ℤ =>
      weight c (2 * Real.pi * (m : ℝ) / L) * E m / (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ)))
    (hM : (∑' m, E m) = 0) (m : ℤ) :
    ∃ ν : FiniteMeasure ℝ,
      (ν : Measure ℝ) = (reflectedGapMeasure L u).restrict (reflectedGap L u m) ∧
      Tendsto (labelledRootFiniteMeasureAt L hc E m) (𝓝[>] 0) (𝓝 ν) := by
  have hL : 0 < L := Fact.out
  have hs := (Spectral.admissible_mass_energy_summable hc L hL E hE0 hAdm).1
  obtain ⟨-, -, hσ⟩ := LLFPS3033_classical L Φ hB u E hE hE0 hs hM
  obtain ⟨hmeas0, -, -⟩ := (LLFPS3033_limits L hc Φ hB u E hE hE0 hAdm hM).2 m
  refine ⟨0, ?_, ?_⟩
  · rw [hσ, Measure.restrict_zero]
    rfl
  · have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := eventually_mem_nhdsWithin
    refine tendsto_const_nhds.congr' (hev.mono fun ε hε => ?_)
    exact (FiniteMeasure.toMeasure_injective (hmeas0 ε hε).symm)

end Limits

end LiebLiniger.FixedPeriod.Conditional
