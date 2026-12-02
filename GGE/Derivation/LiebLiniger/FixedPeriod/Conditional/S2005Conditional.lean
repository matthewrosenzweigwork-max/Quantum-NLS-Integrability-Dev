/-
CONDITIONAL `LLFP-S2-005` (support-only, not rooted, no ledger credit; providers EXT-BIRKHOFF / NLS-UNIT stay OPEN):
"Integrate the positive logarithmic tail".  Frozen source
`handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex` l.420-450 (`sp:prop:minimizer`, with the
definition of `F_{M,p}` l.~441-445): for every real `f in L^2(0,1)`, `(t,s) |-> log^+ |f(t) - f(s)|` is integrable on `(0,1)^2`;
in particular the positive logarithmic part for `rho ⊗ rho` is integrable, and the classical quantile `q` of
`rho = (L/(pi M)) v_{u_E}(-r/2)` has an absolutely integrable logarithmic interaction `log |q(t) - q(s)|`.

The generic positive-tail lemma is contract-free (`S2005Log`).  The concrete `u_E = Phi_L^{-1}(z)` statements combine the
quantile layer `LLFPS2009_*` (S2-009: `q` measurable, `q_* Leb|_(0,1) = rho dr`, `q in L^2`) and the negative-part bound
`LLFPS2004_*` (S2-004): the contract fields really used are those of S2-009 (BK5 `sobolev` for `q in L^2`; BK6 `action` for the
unit mass of `rho` and the gap masses).  Nothing else is added.
Aux names `LLFPCond_aux_S2005_*`, headlines `LLFPS2005_*`.
-/
import LiebLiniger.FixedPeriod.Conditional.S2005Log
import LiebLiniger.FixedPeriod.Conditional.S2004Conditional
import LiebLiniger.FixedPeriod.Conditional.S2009Conditional

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set
open NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.Birkhoff
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open scoped ENNReal NNReal ContDiff

section Quantile

theorem LLFPCond_aux_S2005_log_split (a : ℝ) : a = max 0 a - max 0 (-a) := by
  rcases le_total 0 a with h | h
  · simp [h]
  · simp [h, neg_nonneg.mpr h]

/-- Transfer along a quantile map: if `q` is measurable with `q_* (Leb|_(0,1)) = mu`, `q in L^2(0,1)` and the negative
logarithmic part is `mu ⊗ mu`-integrable, then the positive part is `mu ⊗ mu`-integrable and the logarithmic interaction
of `q` is absolutely integrable on the unit square.  Generic (no contract). -/
theorem LLFPS2005_of_quantile {q : ℝ → ℝ} {μ : Measure ℝ} (hq : Measurable q)
    (hmap : Measure.map q (volume.restrict (Ioo (0 : ℝ) 1)) = μ)
    (hL2 : MemLp q 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hneg : Integrable (fun z : ℝ × ℝ => max 0 (-Real.log |z.1 - z.2|)) (μ.prod μ)) :
    Integrable (fun z : ℝ × ℝ => max 0 (Real.log |z.1 - z.2|)) (μ.prod μ) ∧
      Integrable (fun ts : ℝ × ℝ => Real.log |q ts.1 - q ts.2|) LLFPS2005UnitSquare := by
  have hprod : μ.prod μ = Measure.map (Prod.map q q) LLFPS2005UnitSquare := by
    rw [← hmap]
    exact Measure.map_prod_map _ _ hq hq
  have hF : AEMeasurable (Prod.map q q) LLFPS2005UnitSquare := (hq.prodMap hq).aemeasurable
  have hpos : Integrable (fun ts : ℝ × ℝ => max 0 (Real.log |q ts.1 - q ts.2|)) LLFPS2005UnitSquare :=
    LLFPS2005_positive_log_pair_integrable hL2
  have gposm : Measurable (fun z : ℝ × ℝ => max 0 (Real.log |z.1 - z.2|)) :=
    measurable_const.max (Real.measurable_log.comp (continuous_abs.measurable.comp (measurable_fst.sub measurable_snd)))
  have gnegm : Measurable (fun z : ℝ × ℝ => max 0 (-Real.log |z.1 - z.2|)) :=
    measurable_const.max (Real.measurable_log.comp (continuous_abs.measurable.comp
      (measurable_fst.sub measurable_snd))).neg
  have h1 : Integrable (fun z : ℝ × ℝ => max 0 (Real.log |z.1 - z.2|)) (μ.prod μ) := by
    rw [hprod, integrable_map_measure (gposm.aestronglyMeasurable) hF]
    exact hpos
  refine ⟨h1, ?_⟩
  have hneg' : Integrable (fun ts : ℝ × ℝ => max 0 (-Real.log |q ts.1 - q ts.2|)) LLFPS2005UnitSquare := by
    rw [hprod, integrable_map_measure (gnegm.aestronglyMeasurable) hF] at hneg
    exact hneg
  refine (hpos.sub hneg').congr (Filter.Eventually.of_forall fun ts => ?_)
  exact (LLFPCond_aux_S2005_log_split _).symm

end Quantile

section Headline

variable (L : ℝ) [Fact (0 < L)]

/-- **The `LLFP-S2-005` conclusion for `u_E`** (`E` the action labels, `M = sum E`, `rho dr = LLFPS2009Rho`,
`q = LLFPS2009Q` its increasing quantile, `LLFPS2005UnitSquare = Leb|_(0,1) ⊗ Leb|_(0,1)`):
(1) for any real `f in L^2(0,1)`, `(t,s) |-> log^+ |f(t) - f(s)|` is integrable on the unit square;
(2) the positive logarithmic part is `(rho dr) ⊗ (rho dr)`-integrable;
(3) the classical `q` has absolutely integrable logarithmic interaction `log |q(t) - q(s)|` on the unit square
(`Integrable` is Bochner integrability, i.e. `int |log |q(t) - q(s)|| < infinity`). -/
def LLFPS2005Conclusion (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (E : ℤ → ℝ) : Prop :=
  (∀ f : ℝ → ℝ, MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)) →
      Integrable (fun ts : ℝ × ℝ => max 0 (Real.log |f ts.1 - f ts.2|)) LLFPS2005UnitSquare) ∧
  Integrable (fun z : ℝ × ℝ => max 0 (Real.log |z.1 - z.2|))
      ((LLFPS2009Rho L u (∑' k : ℤ, E k)).prod (LLFPS2009Rho L u (∑' k : ℤ, E k))) ∧
  Integrable (fun ts : ℝ × ℝ =>
      Real.log |LLFPS2009Q L u (∑' k : ℤ, E k) ts.1 - LLFPS2009Q L u (∑' k : ℤ, E k) ts.2|)
    LLFPS2005UnitSquare

/-- **Core of the node** (no contract): for `u in L^2(T_L)`, nonnegative summable labels `E` with `M = sum E > 0`, gap
masses `sigma_u(G_m) = E_m`, total mass `sigma_u(R) = M` and finite second moment of `rho`. -/
theorem LLFPS2005_core (u : Lp ℂ 2 (volume : Measure (AddCircle L))) {E : ℤ → ℝ} (hE : ∀ m, 0 ≤ E m)
    (hs : Summable E) (hM : 0 < ∑' m : ℤ, E m)
    (hgap : ∀ m : ℤ, reflectedGapMeasure L u (reflectedGap L u m) = ENNReal.ofReal (E m))
    (hmass : reflectedGapMeasure L u univ = ENNReal.ofReal (∑' m : ℤ, E m))
    (hint : Integrable (fun r : ℝ => r ^ 2 * LLFPS2003Density L u (∑' m : ℤ, E m) r)) :
    LLFPS2005Conclusion L u E := by
  obtain ⟨-, hq, -, hmap, hL2, -, -⟩ := LLFPS2009_core L u hE hs hM hgap hint
  obtain ⟨-, -, -, -, hneg⟩ := LLFPS2004_core L u (∑' m : ℤ, E m) hM hmass
  obtain ⟨hp, hlog⟩ := LLFPS2005_of_quantile hq hmap hL2 hneg
  exact ⟨fun f hf => LLFPS2005_positive_log_pair_integrable hf, hp, hlog⟩

variable (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- **`LLFP-S2-005`, CONDITIONAL on `LLFP-EXT-BIRKHOFF`, finer form** (exactly the two fields BK5 `sobolev` and BK6
`action`).  `E >= 0` with all polynomial action moments finite, `M = sum_m E_m > 0`, arbitrary phases `theta`,
`u_E = Phi_L^{-1}(z)`, `|z_{-m}|^2 = E_m`. -/
theorem LLFPS2005_of_fields (hS : LLFPBirkhoffSobolev Φ)
    (hact : ∀ (v : PhysicalL2) (n : ℤ), ‖(Φ v : ℤ → ℂ) n‖ ^ 2 = actualGapActionAllE02_38 v n)
    (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hMom : ∀ s : ℝ, 0 ≤ s → Summable (fun m : ℤ => (1 + (2 * Real.pi * (m : ℝ) / L) ^ 2) ^ s * E m))
    (θ : ℤ → ℝ) (hM : 0 < ∑' m : ℤ, E m) :
    LLFPS2005Conclusion L (LLFPS2001InverseBirkhoff L Φ E θ) E := by
  obtain ⟨-, hq, -, hmap, hL2, -, -⟩ := LLFPS2009_of_fields L Φ hS hact E hE hMom θ hM
  obtain ⟨-, -, -, -, hneg⟩ := LLFPS2004_of_fields L Φ hact E hE hMom θ hM
  obtain ⟨hp, hlog⟩ := LLFPS2005_of_quantile hq hmap hL2 hneg
  exact ⟨fun f hf => LLFPS2005_positive_log_pair_integrable hf, hp, hlog⟩

/-- **`LLFP-S2-005`, CONDITIONAL on `LLFP-EXT-BIRKHOFF`** (whole contract; fields really used: BK5 `sobolev` and BK6
`action`, the same as S2-009).  Same conclusion as `LLFPS2005_of_fields`. -/
theorem LLFPS2005_conditional (hB : LLFPExtBirkhoffContract Φ)
    (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hMom : ∀ s : ℝ, 0 ≤ s → Summable (fun m : ℤ => (1 + (2 * Real.pi * (m : ℝ) / L) ^ 2) ^ s * E m))
    (θ : ℤ → ℝ) (hM : 0 < ∑' m : ℤ, E m) :
    LLFPS2005Conclusion L (LLFPS2001InverseBirkhoff L Φ E θ) E :=
  LLFPS2005_of_fields L Φ hB.sobolev hB.action E hE hMom θ hM

end Headline

end LiebLiniger.FixedPeriod.Conditional
