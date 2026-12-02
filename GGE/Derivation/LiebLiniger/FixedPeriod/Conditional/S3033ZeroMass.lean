/-
LLFP-S3-033 (support-only, no ledger credit), CONDITIONAL node: the zero-mass case of the root-measure theorem
`sp:thm:rootlimit`, handled WITHOUT normalized quantiles (source l.71-100: "The case `M = 0` is the vacuum case.
Arguments involving normalized quantiles below are made for `M > 0`; their zero-mass conclusions are immediate").

Statement.  `E_m >= 0` admissible (`S_W(E) < oo`, the weighted series `hAdm`), `M = sum_m E_m = 0`.  Then
* `E_m = 0` for every `m`; every occupation `n_m^eps = floor (E_m / eps)` and every particle number `N_eps` vanishes
  (so `M_eps = 0` too), for every `eps`;
* quantum side: the occupation configuration `n^eps(E)` is the vacuum, the Bethe label of that configuration has
  `0` particles, and the quantum even charge `eps * sum_a k_a^(2 j)` over its (empty) ordered Bethe roots is `0`;
* classical side: `u_E = 0`, `sigma_E` is the zero measure and every classical even charge `Q_(2j)(u_E)`
  (`periodLocalCharge`, F0-007) is `0`.

The Birkhoff content (`u_E = Phi_L^{-1}(z)`, `|z_{-m}|^2 = E_m`) enters only through F0-012 (`hE`, contract
`LLFPExtBirkhoffContract`).  The quantum/occupation part is Birkhoff-free.
-/
import LiebLiniger.FixedPeriod.Occupations
import LiebLiniger.FixedPeriod.Spectral.RemainderBounds
import LiebLiniger.FixedPeriod.Consultations.Batch005.E234Glue
import LiebLiniger.FixedPeriod.Atomic.S5.LLFP_S5_003Bethe
import LiebLiniger.FixedPeriod.Conditional.F0012Conditional
import LiebLiniger.FixedPeriod.Conditional.F0013Moments

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set
open NlsGge NlsGge.Weights NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.Birkhoff
open LiebLiniger.FixedPeriod LiebLiniger.FixedPeriod.Spectral LiebLiniger.FixedPeriod.Quantum
  LiebLiniger.FixedPeriod.S5003
open LiebLiniger.FixedPeriod.Conditional.F0007Chain
open scoped ENNReal ContDiff

section Quantum

variable (L : ℝ) [Fact (0 < L)] {c : ℕ → ℝ} (hc : CoefficientBounds c)
include hc

/-- Birkhoff-free part: for an admissible nonnegative `E` of mass zero the occupation configuration of every
`eps > 0` is the vacuum, its Bethe label has `0` particles and the quantum even charge of its ordered roots,
`eps * sum_a k_a^(2 j)`, is `0` (the empty sum). -/
theorem LLFPS3033_quantum (E : ℤ → ℝ) (hE0 : ∀ m, 0 ≤ E m)
    (hAdm : Summable (fun m : ℤ =>
      weight c (2 * Real.pi * (m : ℝ) / L) * E m / (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ)))
    (hM : (∑' m, E m) = 0) (ε : ℝ) (hε : 0 < ε) :
    admissibleOccupationConfiguration hc L (Fact.out : 0 < L) ε E = 0 ∧
    configurationSize (admissibleOccupationConfiguration hc L (Fact.out : 0 < L) ε E) = 0 ∧
    ∀ j : ℕ, ε * ∑ a : Fin (configLabel (admissibleOccupationConfiguration hc L (Fact.out : 0 < L) ε E)).1,
      (LLFPB5_G_canonicalRoots L ε hε
        (configLabel (admissibleOccupationConfiguration hc L (Fact.out : 0 < L) ε E)).2 a) ^ (2 * j) = 0 := by
  have hL : 0 < L := Fact.out
  have hs := (Spectral.admissible_mass_energy_summable hc L hL E hE0 hAdm).1
  obtain ⟨-, hocc, -, -⟩ := occupation_vacuum_of_mass_zero E hE0 hs hM
  have hmem : E ∈ Spectral.admissibleActionSet c L :=
    ⟨hE0, lt_top_iff_ne_top.mpr ((Spectral.fullWeightActionSum_ne_top_iff hc L E hE0).2 hAdm)⟩
  have hn0 : admissibleOccupationConfiguration hc L hL ε E = 0 := by
    ext m
    rw [Spectral.admissibleOccupationConfiguration_apply hc L hL ε E hmem m, hocc ε m]
    rfl
  have hsize : configurationSize (admissibleOccupationConfiguration hc L hL ε E) = 0 := by
    rw [hn0, Spectral.configurationSize_eq]
    simp
  refine ⟨hn0, hsize, fun j => ?_⟩
  have : IsEmpty (Fin (configLabel (admissibleOccupationConfiguration hc L hL ε E)).1) :=
    ⟨fun a => absurd a.2 (by
      show ¬ a.1 < configurationSize (admissibleOccupationConfiguration hc L hL ε E)
      rw [hsize]
      exact Nat.not_lt_zero _)⟩
  simp

end Quantum

section Classical

variable (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- Classical side, conditional on the shared Birkhoff contract through F0-012 (fields `action`, `mass`): if the
reflected labels `E_m = |Phi_L(u)_{-m}|^2` are nonnegative with `sum E = 0` (and summable), then `E = 0`,
`u = u_E = 0` and `sigma_E` is the zero measure. -/
theorem LLFPS3033_classical (hB : LLFPExtBirkhoffContract Φ) (u : LLFPPeriodPhysicalL2 L)
    (E : ℤ → ℝ) (hE : ∀ m : ℤ, ‖(LLFPBirkhoffPeriodMap L Φ u : ℤ → ℂ) (-m)‖ ^ 2 = E m)
    (hE0 : ∀ m, 0 ≤ E m) (hs : Summable E) (hM : (∑' m, E m) = 0) :
    (∀ m, E m = 0) ∧ u = 0 ∧ reflectedGapMeasure L u = 0 := by
  obtain ⟨hzero, -, -, -⟩ := occupation_vacuum_of_mass_zero E hE0 hs hM
  obtain ⟨-, hsum, -, hmass⟩ := LLFPF0012_conditional L Φ hB u E hE
  have hu2 : ‖u‖ ^ 2 = 0 := by
    have h0 : HasSum E 0 := by
      have : E = fun _ => 0 := funext hzero
      rw [this]
      exact hasSum_zero
    exact hsum.unique h0
  refine ⟨hzero, ?_, ?_⟩
  · exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hu2)
  · rw [hu2, ENNReal.ofReal_zero] at hmass
    exact Measure.measure_univ_eq_zero.mp hmass

end Classical

section Headline

variable (L : ℝ) [Fact (0 < L)] {c : ℕ → ℝ} (hc : CoefficientBounds c) (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- **LLFP-S3-033, CONDITIONAL on `LLFP-EXT-BIRKHOFF`** (graph parents F0-006, F0-007, F0-012, F0-013).
Let `L > 0`, `E_m >= 0` admissible (`hAdm`: `S_W(E) < oo`) with `M = sum_m E_m = 0`, `u = u_E` with
`|Phi_L(u)_{-m}|^2 = E_m` (`hE`).  Then
1. `E_m = 0` for every `m`; every occupation `n_m^eps` and every particle number `N_eps` is `0`, as is `M_eps`
   (for every `eps`);
2. for every `eps > 0` the occupation configuration is the vacuum, its Bethe label has `0` particles and the
   quantum even charge `eps * sum_a k_a^(2j)` is `0`;
3. `u_E = 0` and `sigma_E` is the zero measure;
4. every classical even charge `Q_(2j)(u_E)` (the physical local charge `periodLocalCharge` of any smooth periodic
   representative) is `0`.
No normalized quantile is used. -/
theorem LLFPS3033_conditional (hB : LLFPExtBirkhoffContract Φ) (u : LLFPPeriodPhysicalL2 L)
    (E : ℤ → ℝ) (hE : ∀ m : ℤ, ‖(LLFPBirkhoffPeriodMap L Φ u : ℤ → ℂ) (-m)‖ ^ 2 = E m)
    (hE0 : ∀ m, 0 ≤ E m)
    (hAdm : Summable (fun m : ℤ =>
      weight c (2 * Real.pi * (m : ℝ) / L) * E m / (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ)))
    (hM : (∑' m, E m) = 0) :
    (∀ m, E m = 0) ∧
    (∀ (ε : ℝ) (m : ℤ), occupation ε E m = 0) ∧
    (∀ ε : ℝ, particleNumber E hE0 (Spectral.admissible_mass_energy_summable hc L (Fact.out : 0 < L) E hE0 hAdm).1 ε = 0) ∧
    (∀ ε : ℝ, occupationMass E hE0 (Spectral.admissible_mass_energy_summable hc L (Fact.out : 0 < L) E hE0 hAdm).1 ε = 0) ∧
    (∀ (ε : ℝ) (hε : 0 < ε),
      admissibleOccupationConfiguration hc L (Fact.out : 0 < L) ε E = 0 ∧
      configurationSize (admissibleOccupationConfiguration hc L (Fact.out : 0 < L) ε E) = 0 ∧
      ∀ j : ℕ, ε * ∑ a : Fin (configLabel (admissibleOccupationConfiguration hc L (Fact.out : 0 < L) ε E)).1,
        (LLFPB5_G_canonicalRoots L ε hε
          (configLabel (admissibleOccupationConfiguration hc L (Fact.out : 0 < L) ε E)).2 a) ^ (2 * j) = 0) ∧
    u = 0 ∧ reflectedGapMeasure L u = 0 ∧
    (∀ (U : ℝ → ℂ), ContDiff ℝ ∞ U → Function.Periodic U L →
      ((u : AddCircle L → ℂ) =ᵐ[(volume : Measure (AddCircle L))] AddCircle.liftIoc L 0 U) →
      ∀ j : ℕ, periodLocalCharge L U j = 0) := by
  have hL : 0 < L := Fact.out
  have hs := (Spectral.admissible_mass_energy_summable hc L hL E hE0 hAdm).1
  obtain ⟨hzero, hocc, hN, hmass⟩ := occupation_vacuum_of_mass_zero E hE0 hs hM
  obtain ⟨-, hu0, hσ⟩ := LLFPS3033_classical L Φ hB u E hE hE0 hs hM
  refine ⟨hzero, hocc, hN, hmass, fun ε hε => LLFPS3033_quantum L hc E hE0 hAdm hM ε hε, hu0, hσ, ?_⟩
  intro U hU hper hu j
  have h := (LLFPF0013_even_moment L U hU hper u hu j).2
  rw [hσ] at h
  simpa using h.symm

end Headline

end LiebLiniger.FixedPeriod.Conditional
