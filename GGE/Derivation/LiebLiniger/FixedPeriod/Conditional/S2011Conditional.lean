/-
CONDITIONAL `LLFP-S2-011` (support-only, not rooted, no ledger credit; providers EXT-BIRKHOFF / NLS-UNIT stay OPEN):
"Define the extended-real functional without infinite subtraction".  Frozen source
`handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex` l.444-450 (`sp:eq:limitfunctional`):
for every nondecreasing real `f in L^2(0,1)`, `F_{M,p}(f) = (L/2) int (f-p)^2 - M int int log|f(t)-f(s)|` is a well-defined
extended real in `R ∪ {+oo}` (`+oo` iff the negative logarithmic part is not integrable); its positive logarithmic part and
quadratic part are finite; and `F_{M,p}(q)` is finite for the classical quantile `q` of `rho dr`,
`rho = (L/(pi M)) v_{u_E}(-r/2)`, `u_E = Phi_L^{-1}(z)`, `|z_{-m}|^2 = E_m`, `M = sum E > 0`, `p = xi_m` on `J_m`.

The functional is `LLFPS2011Functional` (`S2011Functional`: three nonnegative `[0,oo]` parts, no `oo - oo`, extended logarithm
`+oo` on level sets).  The statement about arbitrary `f in L^2(0,1)` and the facts `p in L^2` (from the polynomial action moments)
are contract-free.  The contract fields really used are those of S2-005 / S2-009 / S2-004 for the concrete quantile `q`:
BK5 `sobolev` (`q in L^2`: second moment of `rho`) and BK6 `action` (unit mass of `rho`, gap masses).  Nothing else.
Aux names `LLFPCond_aux_S2011_*`, headlines `LLFPS2011_*`.
-/
import LiebLiniger.FixedPeriod.Conditional.S2005Conditional
import LiebLiniger.FixedPeriod.Conditional.S2011Functional

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set
open NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.Birkhoff
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open scoped ENNReal NNReal ContDiff

section Generic

variable {L : ℝ} {E : ℤ → ℝ}

/-- **Well-definedness for every `f in L^2(0,1)`** (contract-free; monotonicity is not needed): `F f != -oo`
(so `F f in R ∪ {+oo}`), and the quadratic and positive logarithmic parts are finite (`p in L^2`). -/
theorem LLFPS2011_wellDefined (hp : MemLp (LLFPS2011P L E) 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    {f : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    LLFPS2011Functional L E f ≠ ⊥ ∧ LLFPS2011Quad L E f ≠ ⊤ ∧ LLFPS2011PosLog f ≠ ⊤ :=
  ⟨LLFPS2011_functional_ne_bot L E f, (LLFPS2011_quad_lt_top hf hp).ne, (LLFPS2011_pos_lt_top hf).ne⟩

/-- **Quantile transfer** (generic, no contract): if `q` is measurable with `q_* Leb|_(0,1) = mu`, the diagonal is
`mu ⊗ mu`-null and the negative logarithmic part is `mu ⊗ mu`-integrable, then the extended negative logarithmic part of `q`
on the unit square is finite. -/
theorem LLFPS2011_negLog_quantile_lt_top {q : ℝ → ℝ} {μ : Measure ℝ} (hq : Measurable q)
    (hmap : Measure.map q (volume.restrict (Ioo (0 : ℝ) 1)) = μ)
    (hdiag : (μ.prod μ) {z : ℝ × ℝ | z.1 = z.2} = 0)
    (hneg : Integrable (fun z : ℝ × ℝ => max 0 (-Real.log |z.1 - z.2|)) (μ.prod μ)) :
    LLFPS2011NegLog q < ⊤ := by
  have hprod : μ.prod μ = Measure.map (Prod.map q q) LLFPS2005UnitSquare := by
    rw [← hmap]
    exact Measure.map_prod_map _ _ hq hq
  have hF : Measurable (Prod.map q q) := hq.prodMap hq
  have gnegm : Measurable (fun z : ℝ × ℝ => max 0 (-Real.log |z.1 - z.2|)) :=
    measurable_const.max (Real.measurable_log.comp (continuous_abs.measurable.comp
      (measurable_fst.sub measurable_snd))).neg
  have hneg' : Integrable (fun ts : ℝ × ℝ => max 0 (-Real.log |q ts.1 - q ts.2|)) LLFPS2005UnitSquare := by
    have h := hneg
    rw [hprod, integrable_map_measure gnegm.aestronglyMeasurable hF.aemeasurable] at h
    exact h
  have hdiagm : MeasurableSet {z : ℝ × ℝ | z.1 = z.2} := measurableSet_eq_fun measurable_fst measurable_snd
  have hnull : LLFPS2005UnitSquare {ts : ℝ × ℝ | q ts.1 = q ts.2} = 0 := by
    have h1 : LLFPS2005UnitSquare (Prod.map q q ⁻¹' {z : ℝ × ℝ | z.1 = z.2}) = 0 := by
      rw [← Measure.map_apply hF hdiagm, ← hprod]
      exact hdiag
    exact h1
  have hae : ∀ᵐ ts ∂LLFPS2005UnitSquare, q ts.1 - q ts.2 ≠ 0 := by
    rw [ae_iff]
    have : {ts : ℝ × ℝ | ¬ (q ts.1 - q ts.2 ≠ 0)} = {ts : ℝ × ℝ | q ts.1 = q ts.2} := by
      ext ts; simp [sub_eq_zero]
    rw [this]; exact hnull
  have hNeg : LLFPS2011NegLog q = ∫⁻ ts, ENNReal.ofReal (max 0 (-Real.log |q ts.1 - q ts.2|))
      ∂LLFPS2005UnitSquare := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with ts hts
    exact LLFPS2011_negLogE_of_ne hts
  rw [hNeg]
  exact hneg'.lintegral_lt_top

end Generic

section Headline

variable (L : ℝ) [Fact (0 < L)]

/-- **The `LLFP-S2-011` conclusion for `u_E`** (`E` the action labels, `M = sum E`, `p = LLFPS2011P L E` the step function
`xi_m` on `J_m`, `q = LLFPS2009Q` the increasing quantile of `rho dr = LLFPS2009Rho`, `F = LLFPS2011Functional`):
(1) `p in L^2(0,1)`;
(2) for every nondecreasing real `f in L^2(0,1)`: `F f` is well defined in `R ∪ {+oo}` (`F f != -oo`), and its quadratic and
    positive logarithmic parts are finite;
(3) `F q` is finite (`!= +oo`, `!= -oo`), and equals the naive real integral
    `(L/2) int_0^1 (q-p)^2 - M int_0^1 int_0^1 log|q(t)-q(s)|` (the interaction is absolutely integrable). -/
def LLFPS2011Conclusion (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (E : ℤ → ℝ) : Prop :=
  MemLp (LLFPS2011P L E) 2 (volume.restrict (Ioo (0 : ℝ) 1)) ∧
  (∀ f : ℝ → ℝ, MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)) → MonotoneOn f (Ioo (0 : ℝ) 1) →
    LLFPS2011Functional L E f ≠ ⊥ ∧ LLFPS2011Quad L E f ≠ ⊤ ∧ LLFPS2011PosLog f ≠ ⊤) ∧
  (LLFPS2011Functional L E (LLFPS2009Q L u (∑' k : ℤ, E k)) ≠ ⊤ ∧
    LLFPS2011Functional L E (LLFPS2009Q L u (∑' k : ℤ, E k)) ≠ ⊥ ∧
    LLFPS2011Functional L E (LLFPS2009Q L u (∑' k : ℤ, E k)) =
      (((L / 2) * (∫ t in Ioo (0 : ℝ) 1, (LLFPS2009Q L u (∑' k : ℤ, E k) t - LLFPS2011P L E t) ^ 2)
        - (∑' k : ℤ, E k) * ∫ ts, Real.log |LLFPS2009Q L u (∑' k : ℤ, E k) ts.1 -
            LLFPS2009Q L u (∑' k : ℤ, E k) ts.2| ∂LLFPS2005UnitSquare : ℝ) : EReal))

/-- Assembly from the S2-009 / S2-004 conclusions about the quantile of `rho dr` (no contract here). -/
theorem LLFPS2011_of_pieces (u : Lp ℂ 2 (volume : Measure (AddCircle L))) {E : ℤ → ℝ} (hE : ∀ m, 0 ≤ E m)
    (hs : Summable E) (hM : 0 < ∑' m : ℤ, E m)
    (hξ : Summable (fun m : ℤ => (2 * Real.pi * (m : ℝ) / L) ^ 2 * E m))
    (hq : Measurable (LLFPS2009Q L u (∑' k : ℤ, E k)))
    (hmap : Measure.map (LLFPS2009Q L u (∑' k : ℤ, E k)) (volume.restrict (Ioo (0 : ℝ) 1)) =
      LLFPS2009Rho L u (∑' k : ℤ, E k))
    (hL2 : MemLp (LLFPS2009Q L u (∑' k : ℤ, E k)) 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hdiag : ((LLFPS2009Rho L u (∑' k : ℤ, E k)).prod (LLFPS2009Rho L u (∑' k : ℤ, E k)))
      {z : ℝ × ℝ | z.1 = z.2} = 0)
    (hneg : Integrable (fun z : ℝ × ℝ => max 0 (-Real.log |z.1 - z.2|))
      ((LLFPS2009Rho L u (∑' k : ℤ, E k)).prod (LLFPS2009Rho L u (∑' k : ℤ, E k)))) :
    LLFPS2011Conclusion L u E := by
  have hp := LLFPS2011_P_memLp L hE hs hM hξ
  have hLpos : 0 ≤ L := (Fact.out : 0 < L).le
  have hN := LLFPS2011_negLog_quantile_lt_top hq hmap hdiag hneg
  refine ⟨hp, fun f hf _ => LLFPS2011_wellDefined hp hf, ?_, LLFPS2011_functional_ne_bot _ _ _, ?_⟩
  · exact fun h => by
      have := (LLFPS2011_functional_eq_top_iff (L := L) (E := E) hM).1 h
      exact hN.ne this
  · exact LLFPS2011_functional_eq_real hLpos hM hL2 hp hN.ne

/-- **Core of the node** (no contract): for `u in L^2(T_L)`, nonnegative summable labels `E` with `M = sum E > 0`, finite
`sum xi_m^2 E_m`, gap masses `sigma_u(G_m) = E_m`, total mass `sigma_u(R) = M` and finite second moment of `rho`. -/
theorem LLFPS2011_core (u : Lp ℂ 2 (volume : Measure (AddCircle L))) {E : ℤ → ℝ} (hE : ∀ m, 0 ≤ E m)
    (hs : Summable E) (hM : 0 < ∑' m : ℤ, E m)
    (hξ : Summable (fun m : ℤ => (2 * Real.pi * (m : ℝ) / L) ^ 2 * E m))
    (hgap : ∀ m : ℤ, reflectedGapMeasure L u (reflectedGap L u m) = ENNReal.ofReal (E m))
    (hmass : reflectedGapMeasure L u univ = ENNReal.ofReal (∑' m : ℤ, E m))
    (hint : Integrable (fun r : ℝ => r ^ 2 * LLFPS2003Density L u (∑' m : ℤ, E m) r)) :
    LLFPS2011Conclusion L u E := by
  obtain ⟨-, hq, -, hmap, hL2, -, -⟩ := LLFPS2009_core L u hE hs hM hgap hint
  obtain ⟨-, -, hdiag, -, hneg⟩ := LLFPS2004_core L u (∑' m : ℤ, E m) hM hmass
  exact LLFPS2011_of_pieces L u hE hs hM hξ hq hmap hL2 hdiag hneg

variable (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- **`LLFP-S2-011`, CONDITIONAL on `LLFP-EXT-BIRKHOFF`, finer form** (exactly the two fields BK5 `sobolev` and BK6
`action`).  `E >= 0` with all polynomial action moments finite, `M = sum_m E_m > 0`, arbitrary phases `theta`,
`u_E = Phi_L^{-1}(z)`, `|z_{-m}|^2 = E_m`. -/
theorem LLFPS2011_of_fields (hS : LLFPBirkhoffSobolev Φ)
    (hact : ∀ (v : PhysicalL2) (n : ℤ), ‖(Φ v : ℤ → ℂ) n‖ ^ 2 = actualGapActionAllE02_38 v n)
    (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hMom : ∀ s : ℝ, 0 ≤ s → Summable (fun m : ℤ => (1 + (2 * Real.pi * (m : ℝ) / L) ^ 2) ^ s * E m))
    (θ : ℤ → ℝ) (hM : 0 < ∑' m : ℤ, E m) :
    LLFPS2011Conclusion L (LLFPS2001InverseBirkhoff L Φ E θ) E := by
  obtain ⟨-, hq, -, hmap, hL2, -, -⟩ := LLFPS2009_of_fields L Φ hS hact E hE hMom θ hM
  obtain ⟨-, -, hdiag, -, hneg⟩ := LLFPS2004_of_fields L Φ hact E hE hMom θ hM
  exact LLFPS2011_of_pieces L _ hE (LLFPS2001_hMom_zero hMom) hM (LLFPS2011_xi_sq_summable hE hMom)
    hq hmap hL2 hdiag hneg

/-- **`LLFP-S2-011`, CONDITIONAL on `LLFP-EXT-BIRKHOFF`** (whole contract; fields really used: BK5 `sobolev` and BK6
`action`, the same as S2-005 / S2-009).  Same conclusion as `LLFPS2011_of_fields`. -/
theorem LLFPS2011_conditional (hB : LLFPExtBirkhoffContract Φ)
    (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hMom : ∀ s : ℝ, 0 ≤ s → Summable (fun m : ℤ => (1 + (2 * Real.pi * (m : ℝ) / L) ^ 2) ^ s * E m))
    (θ : ℤ → ℝ) (hM : 0 < ∑' m : ℤ, E m) :
    LLFPS2011Conclusion L (LLFPS2001InverseBirkhoff L Φ E θ) E :=
  LLFPS2011_of_fields L Φ hB.sobolev hB.action E hE hMom θ hM

end Headline

end LiebLiniger.FixedPeriod.Conditional
