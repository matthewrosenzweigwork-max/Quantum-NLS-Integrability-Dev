/-
CONDITIONAL `LLFP-S2-025` (support-only, not rooted, no ledger credit; providers EXT-BIRKHOFF / NLS-UNIT stay OPEN):
"Integrate the logarithmic tangent inequality".  Frozen source
`handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex` l.488-495 (`sp:prop:minimizer`) and the atomic record
`LLFP-S2-025`: in the setting of S2-005/S2-009/S2-010/S2-011/S2-023
(`u_E = Phi_L^{-1}(z)`, `|z_{-m}|^2 = E_m`, `M = sum E_m > 0`, `rho = (L/(pi M)) v_{u_E}(-r/2)`, `q` the increasing quantile of
`rho dr`, `p = xi_m` on `J_m`), for every nondecreasing `f ∈ L^2(0,1)` of finite energy (`F_{M,p}(f) < +oo`):

  `∬ log|f(t)-f(s)| dt ds - ∬ log|q(t)-q(s)| dt ds ≤ (L/M) ∫_0^1 (f-q)(q-p) dt`,

all three terms being finite (absolute integrability of both logarithmic interactions, integrability of `(f-q)(q-p)`).

Proof (source l.488-495, record skeleton): S2-005 (`LLFPS2005_conditional`, third conjunct) for `q` and finite energy + S2-005
(positive part) for `f` give absolute integrability of both interactions; off the null sets `{q(t)=q(s)}` (S2-023 / S2-022) and
`{f(t)=f(s)}` (finite energy) the ordered differences have a common sign (both nondecreasing), so `|f(t)-f(s)|/|q(t)-q(s)|` is the
signed quotient of S2-023; the scalar tangent inequality `log b - log a ≤ b/a - 1` (S2-024, `LLFPS2025_log_tangent`) is applied
pointwise, and integrated (`LLFPS2025_integrate`) against the quotient of S2-023 (`LLFPS2023_of_fields`), whose integral is
`(L/M) ∫ (f-q)(q-p)`.

Contract fields used by the concrete instance: BK5 `sobolev`, BK6 `action` (through S2-005/S2-009/S2-010/S2-013/S2-023); no new
field.  The contract-free layer is `S2025Core` and `LLFPS2025_of_parts`.
-/
import LiebLiniger.FixedPeriod.Conditional.S2025Core
import LiebLiniger.FixedPeriod.Conditional.S2005Conditional

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal NNReal
open NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.Birkhoff
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open LLFPTruncatedHilbertCandidate

section Core

variable {L : ℝ} [Fact (0 < L)]

/-- **The statement of the node** for the field `u`, the labels `E` (`M = sum_m E_m`, `q = LLFPS2009Q L u M` the increasing quantile
of `rho dr`, `p = LLFPS2010P L E` the step function `xi_m` on `J_m`) and the competitor `f`: the logarithmic interactions of `f`
and of `q` are absolutely integrable on `(0,1)^2` (Lebesgue probability on each factor), `(f-q)(q-p)` is integrable on `(0,1)`,
and
`∬ log|f(t)-f(s)| - ∬ log|q(t)-q(s)| ≤ (L/M) ∫_0^1 (f-q)(q-p) dt`. -/
def LLFPS2025Statement (L : ℝ) [Fact (0 < L)] (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (E : ℤ → ℝ)
    (f : ℝ → ℝ) : Prop :=
  Integrable (fun ts : ℝ × ℝ => Real.log |f ts.1 - f ts.2|) LLFPS2005UnitSquare ∧
  Integrable (fun ts : ℝ × ℝ =>
      Real.log |LLFPS2009Q L u (∑' k : ℤ, E k) ts.1 - LLFPS2009Q L u (∑' k : ℤ, E k) ts.2|)
    LLFPS2005UnitSquare ∧
  Integrable (fun t : ℝ => (f t - LLFPS2009Q L u (∑' k : ℤ, E k) t) *
      (LLFPS2009Q L u (∑' k : ℤ, E k) t - LLFPS2010P L E t)) (volume.restrict (Ioo (0 : ℝ) 1)) ∧
  (∫ ts : ℝ × ℝ, Real.log |f ts.1 - f ts.2| ∂LLFPS2005UnitSquare) -
      ∫ ts : ℝ × ℝ, Real.log |LLFPS2009Q L u (∑' k : ℤ, E k) ts.1 - LLFPS2009Q L u (∑' k : ℤ, E k) ts.2|
        ∂LLFPS2005UnitSquare ≤
    L / (∑' k : ℤ, E k) * ∫ t in Ioo (0 : ℝ) 1,
      (f t - LLFPS2009Q L u (∑' k : ℤ, E k) t) * (LLFPS2009Q L u (∑' k : ℤ, E k) t - LLFPS2010P L E t)

/-- **Contract-free layer.**  From the ratio identity of S2-023 for `f` (`LLFPS2023Statement`), the monotonicity of `q`, the
nullity of `{q(t) = q(s)}`, the absolute integrability of `log|q(t)-q(s)|` (S2-005), and a nondecreasing `f ∈ L^2(0,1)` of finite
energy, the logarithmic tangent inequality integrates to the node statement.  The hypothesis on `f` is `F_{M,p}(f) != +oo`
(`LLFPS2011Functional`), not an assumption on the conclusion. -/
theorem LLFPS2025_of_parts {u : Lp ℂ 2 (volume : Measure (AddCircle L))} {E : ℤ → ℝ}
    (hM : 0 < ∑' k : ℤ, E k)
    (hqmono : MonotoneOn (LLFPS2009Q L u (∑' k : ℤ, E k)) (Ioo (0 : ℝ) 1))
    (hqnull : LLFPS2005UnitSquare
      {ts : ℝ × ℝ | LLFPS2009Q L u (∑' k : ℤ, E k) ts.1 = LLFPS2009Q L u (∑' k : ℤ, E k) ts.2} = 0)
    (hlogq : Integrable (fun ts : ℝ × ℝ =>
      Real.log |LLFPS2009Q L u (∑' k : ℤ, E k) ts.1 - LLFPS2009Q L u (∑' k : ℤ, E k) ts.2|)
      LLFPS2005UnitSquare)
    {f : ℝ → ℝ} (hf : MonotoneOn f (Ioo (0 : ℝ) 1)) (hf2 : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hfin : LLFPS2011Functional L E f ≠ ⊤)
    (h23 : LLFPS2023Statement L u E f) :
    LLFPS2025Statement L u E f := by
  obtain ⟨hQ1, -, hQval, hint⟩ := h23
  have hN : LLFPS2011NegLog f ≠ ⊤ := LLFPS2025_negLog_ne_top hM hfin
  have hlogf := LLFPS2025_log_integrable hf2 hN
  have hf0 := LLFPS2025_ne_zero_ae hf2 hN
  have hq0 : ∀ᵐ ts ∂LLFPS2005UnitSquare,
      LLFPS2009Q L u (∑' k : ℤ, E k) ts.1 - LLFPS2009Q L u (∑' k : ℤ, E k) ts.2 ≠ 0 := by
    have := measure_eq_zero_iff_ae_notMem.1 hqnull
    filter_upwards [this] with ts hts h0
    exact hts (sub_eq_zero.1 h0)
  have hle := LLFPS2025_integrate hf hqmono hf0 hq0 hlogf hlogq hQ1
  refine ⟨hlogf, hlogq, hint, ?_⟩
  have hQval' : ∫ ts : ℝ × ℝ, ((f ts.1 - f ts.2) /
      (LLFPS2009Q L u (∑' k : ℤ, E k) ts.1 - LLFPS2009Q L u (∑' k : ℤ, E k) ts.2) - 1) ∂LLFPS2005UnitSquare =
      L / (∑' k : ℤ, E k) * ∫ t in Ioo (0 : ℝ) 1,
        (f t - LLFPS2009Q L u (∑' k : ℤ, E k) t) * (LLFPS2009Q L u (∑' k : ℤ, E k) t - LLFPS2010P L E t) :=
    hQval
  rw [hQval'] at hle
  exact hle

end Core

section Headline

variable (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- **`LLFP-S2-025`, CONDITIONAL on `LLFP-EXT-BIRKHOFF`, finer form** (exactly the fields BK5 `sobolev` and BK6 `action`).
`E >= 0` with all polynomial action moments finite, `M = sum_m E_m > 0`, arbitrary phases `theta`;
`u_E = Phi_L^{-1}(z)`, `|z_{-m}|^2 = E_m`; `rho = (L/(pi M)) v_{u_E}(-r/2)`; `q` the increasing quantile of `rho dr`; `p = xi_m` on `J_m`;
`f` nondecreasing on `(0,1)`, in `L^2(0,1)`, of finite energy (`F_{M,p}(f) != +oo`).  Then both logarithmic interactions are
absolutely integrable on `(0,1)^2`, `(f-q)(q-p)` is integrable, and
`∬ log|f(t)-f(s)| - ∬ log|q(t)-q(s)| ≤ (L/M) ∫_0^1 (f-q)(q-p) dt`. -/
theorem LLFPS2025_of_fields (hS : LLFPBirkhoffSobolev Φ)
    (hact : ∀ (v : PhysicalL2) (n : ℤ), ‖(Φ v : ℤ → ℂ) n‖ ^ 2 = actualGapActionAllE02_38 v n)
    (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hMom : ∀ s : ℝ, 0 ≤ s → Summable (fun m : ℤ => (1 + (2 * Real.pi * (m : ℝ) / L) ^ 2) ^ s * E m))
    (θ : ℤ → ℝ) (hM : 0 < ∑' m : ℤ, E m)
    {f : ℝ → ℝ} (hf : MonotoneOn f (Ioo (0 : ℝ) 1)) (hf2 : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hfin : LLFPS2011Functional L E f ≠ ⊤) :
    LLFPS2025Statement L (LLFPS2001InverseBirkhoff L Φ E θ) E f := by
  have hs : Summable E := LLFPS2001_hMom_zero hMom
  obtain ⟨-, -, hqmono, -⟩ := LLFPS2009_of_fields L Φ hS hact E hE hMom θ hM
  obtain ⟨-, -, hlogq⟩ := LLFPS2005_of_fields L Φ hS hact E hE hMom θ hM
  have hnull := LLFPS2023_denominator_null (L := L) (u := LLFPS2001InverseBirkhoff L Φ E θ) hE hs hM
    (LLFPCond_aux_S2009_gap_mass L Φ hact E θ hE hs)
  exact LLFPS2025_of_parts hM hqmono hnull hlogq hf hf2 hfin
    (LLFPS2023_of_fields L Φ hS hact E hE hMom θ hM hf hf2)

/-- **`LLFP-S2-025`, CONDITIONAL on `LLFP-EXT-BIRKHOFF`** (whole contract; fields really used: BK5 `sobolev`, BK6 `action`). -/
theorem LLFPS2025_conditional (hB : LLFPExtBirkhoffContract Φ)
    (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hMom : ∀ s : ℝ, 0 ≤ s → Summable (fun m : ℤ => (1 + (2 * Real.pi * (m : ℝ) / L) ^ 2) ^ s * E m))
    (θ : ℤ → ℝ) (hM : 0 < ∑' m : ℤ, E m)
    {f : ℝ → ℝ} (hf : MonotoneOn f (Ioo (0 : ℝ) 1)) (hf2 : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hfin : LLFPS2011Functional L E f ≠ ⊤) :
    LLFPS2025Statement L (LLFPS2001InverseBirkhoff L Φ E θ) E f :=
  LLFPS2025_of_fields L Φ hB.sobolev hB.action E hE hMom θ hM hf hf2 hfin

/-- The same, with the node's admissibility hypothesis (`CoefficientBounds c`, weight-summable `E`) in place of the
polynomial moments. -/
theorem LLFPS2025_conditional_of_admissible (hB : LLFPExtBirkhoffContract Φ) {c : ℕ → ℝ}
    (b : NlsGge.CoefficientBounds c) (E : ℤ → ℝ) (hE0 : ∀ m, 0 ≤ E m)
    (hE : Summable (fun m : ℤ => NlsGge.Weights.weight c (2 * Real.pi * (m : ℝ) / L) * E m /
      (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ)))
    (θ : ℤ → ℝ) (hM : 0 < ∑' m : ℤ, E m)
    {f : ℝ → ℝ} (hf : MonotoneOn f (Ioo (0 : ℝ) 1)) (hf2 : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hfin : LLFPS2011Functional L E f ≠ ⊤) :
    LLFPS2025Statement L (LLFPS2001InverseBirkhoff L Φ E θ) E f :=
  LLFPS2025_conditional L Φ hB E hE0
    (fun s _ => LiebLiniger.FixedPeriod.Spectral.admissible_polynomial_moments b L Fact.out E hE0 hE s) θ hM hf hf2 hfin

end Headline

end LiebLiniger.FixedPeriod.Conditional
