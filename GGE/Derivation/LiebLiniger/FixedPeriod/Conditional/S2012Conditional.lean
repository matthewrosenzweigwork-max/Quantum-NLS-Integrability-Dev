/-
CONDITIONAL `LLFP-S2-012` (support-only, not rooted, no ledger credit; providers EXT-BIRKHOFF / NLS-UNIT stay OPEN):
"Construct the monotone transport from q to a competitor".  Frozen source
`handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex` l.459-464 (`sp:prop:minimizer`) in the
setting of S2-009: for `u_E = Phi_L^{-1}(z)`, `|z_{-m}|^2 = E_m`, `M = sum E_m > 0`, `rho(r) = (L/(pi M)) v_{u_E}(-r/2)`,
`F_rho(r) = int_{-oo}^r rho`, `q` the increasing quantile of `rho dr`: for every `f` nondecreasing on `(0,1)` and in
`L^2(0,1)` there is a measurable real `T`, nondecreasing on the `rho`-full-measure set `{0 < F_rho < 1}`, with
`T(q(t)) = f(t)` a.e. and `int T^2 rho = int f^2`.

Contract fields used (see `S2012.NOTES.md`): exactly ONE, BK6 `action` (the gap masses `sigma_E(G_m) = E_m`, which make
`rho dr` a probability measure).  Nothing else: not BK5, not BK1-BK4, no second moment, no `q in L^2`, no ordering of
the gaps.  The transport itself (`S2012Transport`) is contract-free and holds for every atomless probability measure.
The whole contract is taken by `LLFPS2012_conditional`; `LLFPS2012_of_fields` takes exactly BK6.
Aux names `LLFPCond_aux_S2012_*`, headlines `LLFPS2012_*`.
-/
import LiebLiniger.FixedPeriod.Conditional.S2012Transport
import LiebLiniger.FixedPeriod.Conditional.S2009Conditional

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set ProbabilityTheory
open NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.Birkhoff
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open scoped ENNReal NNReal ContDiff

section Core

variable (L : ℝ) [Fact (0 < L)] (u : Lp ℂ 2 (volume : Measure (AddCircle L)))

/-- The distribution function `F_rho(r) = int_{-oo}^r rho(s) ds` of the source. -/
def LLFPS2012Dist (M : ℝ) (r : ℝ) : ℝ := ∫ s in Set.Iic r, LLFPS2003Density L u M s

/-- The conclusion of the node for `u`, the labels `E` (`M = sum_m E_m`) and the competitor `f`: a measurable real `T`
nondecreasing on the set `{0 < F_rho < 1}` (of full `rho dr`-measure), with `T(q(t)) = f(t)` for a.e. `t in (0,1)`,
`T^2 rho` integrable and `int T^2 rho = int_0^1 f^2`.  (`T` is `Measurable`, hence `AEMeasurable` for `rho dr`.) -/
def LLFPS2012Conclusion (E : ℤ → ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ T : ℝ → ℝ, Measurable T ∧
    LLFPS2009Rho L u (∑' k : ℤ, E k)
      {r : ℝ | 0 < LLFPS2012Dist L u (∑' k : ℤ, E k) r ∧ LLFPS2012Dist L u (∑' k : ℤ, E k) r < 1}ᶜ = 0 ∧
    MonotoneOn T {r : ℝ | 0 < LLFPS2012Dist L u (∑' k : ℤ, E k) r ∧ LLFPS2012Dist L u (∑' k : ℤ, E k) r < 1} ∧
    (∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), T (LLFPS2009Q L u (∑' k : ℤ, E k) t) = f t) ∧
    Integrable (fun r : ℝ => T r ^ 2 * LLFPS2003Density L u (∑' k : ℤ, E k) r) ∧
    ∫ r : ℝ, T r ^ 2 * LLFPS2003Density L u (∑' k : ℤ, E k) r = ∫ t in Ioo (0 : ℝ) 1, f t ^ 2

/-- `F_rho` is the distribution function `cdf` of the probability measure `rho dr`. -/
theorem LLFPCond_aux_S2012_dist_eq_cdf {M : ℝ} (hM : 0 < M) [IsProbabilityMeasure (LLFPS2009Rho L u M)] (r : ℝ) :
    LLFPS2012Dist L u M r = cdf (LLFPS2009Rho L u M) r := by
  rw [cdf_eq_real, LLFPS2012Dist, Measure.real]
  have h := (LLFPCond_aux_S2003_withDensity_integral (LLFPCond_aux_S2003_density_nonneg (L := L) (u := u) hM)
    (LLFPCond_aux_S2003_density_continuous (L := L) (u := u) M) ((Set.Iic r).indicator (1 : ℝ → ℝ))).2
  have h1 : ∫ s, (Set.Iic r).indicator (1 : ℝ → ℝ) s ∂(LLFPS2009Rho L u M) =
      ((LLFPS2009Rho L u M) (Set.Iic r)).toReal := by
    rw [integral_indicator_one measurableSet_Iic]; rfl
  have h2 : ∫ s, LLFPS2003Density L u M s * (Set.Iic r).indicator (1 : ℝ → ℝ) s =
      ∫ s in Set.Iic r, LLFPS2003Density L u M s := by
    rw [← integral_indicator measurableSet_Iic]
    congr 1
    funext s
    by_cases hs : s ∈ Set.Iic r <;> simp [hs]
  rw [← h1]
  exact (h.trans h2).symm

/-- **The core** (contract-free in the spectral objects).  For `u in L^2(T_L)`, nonnegative summable labels with
`M = sum E > 0` and gap masses `sigma_u(G_m) = E_m`: the monotone transport exists. -/
theorem LLFPS2012_core {E : ℤ → ℝ} (hE : ∀ m, 0 ≤ E m) (hs : Summable E) (hM : 0 < ∑' m : ℤ, E m)
    (hgap : ∀ m : ℤ, reflectedGapMeasure L u (reflectedGap L u m) = ENNReal.ofReal (E m))
    {f : ℝ → ℝ} (hf : MonotoneOn f (Ioo (0 : ℝ) 1)) (hf2 : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    LLFPS2012Conclusion L u E f := by
  have hP := LLFPCond_aux_S2009_isProb L u hE hs hM hgap
  set M := ∑' m : ℤ, E m with hMdef
  set μ := LLFPS2009Rho L u M with hμ
  have : IsProbabilityMeasure μ := hP
  have : NullSingletonClass μ :=
    ⟨fun x => withDensity_absolutelyContinuous _ _ (Real.volume_singleton)⟩
  have hρ0 := LLFPCond_aux_S2003_density_nonneg (L := L) (u := u) hM
  have hρc := LLFPCond_aux_S2003_density_continuous (L := L) (u := u) M
  obtain ⟨hTm, hfull, hmono, hae, hmem, hint⟩ := LLFPS2012_transport μ hf hf2
  have hdist : LLFPS2012Dist L u M = cdf μ := funext (LLFPCond_aux_S2012_dist_eq_cdf L u hM)
  have hset : {r : ℝ | 0 < LLFPS2012Dist L u M r ∧ LLFPS2012Dist L u M r < 1} = LLFPS2012Support μ := by
    rw [hdist]; rfl
  have hT2 : Integrable (fun r => LLFPS2012Transport μ f r ^ 2) μ :=
    (memLp_two_iff_integrable_sq hTm.aestronglyMeasurable).1 hmem
  have hwd := LLFPCond_aux_S2003_withDensity_integral hρ0 hρc (fun r => LLFPS2012Transport μ f r ^ 2)
  refine ⟨LLFPS2012Transport μ f, hTm, ?_, ?_, hae, ?_, ?_⟩
  · rw [hset]; exact hfull
  · rw [hset]; exact hmono
  · simpa only [mul_comm] using hwd.1.1 hT2
  · rw [← hint]
    simp only [mul_comm (LLFPS2012Transport μ f _ ^ 2)]
    exact hwd.2.symm

end Core

section Headline

variable (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- **`LLFP-S2-012`, CONDITIONAL on `LLFP-EXT-BIRKHOFF`, finer form** (exactly the field BK6 `action`).  `E >= 0` summable,
`M = sum_m E_m > 0`, arbitrary phases `theta`; `u_E = Phi_L^{-1}(z)`, `|z_{-m}|^2 = E_m`; `f` nondecreasing on `(0,1)` and in
`L^2(0,1)`.  Then there is a measurable `T`, nondecreasing on the full-measure set `{0 < F_rho < 1}`, with `T(q(t)) = f(t)`
a.e. on `(0,1)` and `int T^2 rho = int_0^1 f^2` (`LLFPS2012Conclusion`). -/
theorem LLFPS2012_of_fields
    (hact : ∀ (v : PhysicalL2) (n : ℤ), ‖(Φ v : ℤ → ℂ) n‖ ^ 2 = actualGapActionAllE02_38 v n)
    (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m) (hs : Summable E) (θ : ℤ → ℝ) (hM : 0 < ∑' m : ℤ, E m)
    {f : ℝ → ℝ} (hf : MonotoneOn f (Ioo (0 : ℝ) 1)) (hf2 : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    LLFPS2012Conclusion L (LLFPS2001InverseBirkhoff L Φ E θ) E f :=
  LLFPS2012_core L (LLFPS2001InverseBirkhoff L Φ E θ) hE hs hM
    (LLFPCond_aux_S2009_gap_mass L Φ hact E θ hE hs) hf hf2

/-- **`LLFP-S2-012`, CONDITIONAL on `LLFP-EXT-BIRKHOFF`** (whole contract; the only field really used is BK6 `action`).
Same conclusion as `LLFPS2012_of_fields`, with the S2-009 hypothesis conventions (polynomial action moments). -/
theorem LLFPS2012_conditional (hB : LLFPExtBirkhoffContract Φ)
    (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hMom : ∀ s : ℝ, 0 ≤ s → Summable (fun m : ℤ => (1 + (2 * Real.pi * (m : ℝ) / L) ^ 2) ^ s * E m))
    (θ : ℤ → ℝ) (hM : 0 < ∑' m : ℤ, E m)
    {f : ℝ → ℝ} (hf : MonotoneOn f (Ioo (0 : ℝ) 1)) (hf2 : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    LLFPS2012Conclusion L (LLFPS2001InverseBirkhoff L Φ E θ) E f :=
  LLFPS2012_of_fields L Φ hB.action E hE (LLFPS2001_hMom_zero hMom) θ hM hf hf2

/-- The same, with the node's admissibility hypothesis (`CoefficientBounds c`, weight-summable `E`) in place of the
polynomial moments. -/
theorem LLFPS2012_conditional_of_admissible (hB : LLFPExtBirkhoffContract Φ) {c : ℕ → ℝ}
    (b : NlsGge.CoefficientBounds c) (E : ℤ → ℝ) (hE0 : ∀ m, 0 ≤ E m)
    (hE : Summable (fun m : ℤ => NlsGge.Weights.weight c (2 * Real.pi * (m : ℝ) / L) * E m /
      (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ)))
    (θ : ℤ → ℝ) (hM : 0 < ∑' m : ℤ, E m)
    {f : ℝ → ℝ} (hf : MonotoneOn f (Ioo (0 : ℝ) 1)) (hf2 : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    LLFPS2012Conclusion L (LLFPS2001InverseBirkhoff L Φ E θ) E f :=
  LLFPS2012_conditional L Φ hB E hE0
    (fun s _ => LiebLiniger.FixedPeriod.Spectral.admissible_polynomial_moments b L Fact.out E hE0 hE s) θ hM hf hf2

end Headline

end LiebLiniger.FixedPeriod.Conditional
