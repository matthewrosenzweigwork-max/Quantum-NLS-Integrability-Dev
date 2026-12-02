/-
CONDITIONAL `LLFP-S2-026` (support-only, not rooted, no ledger credit; providers EXT-BIRKHOFF / NLS-UNIT stay OPEN), contract-free layer:
"Cancel the first variation and prove strong minimality".  Frozen source
`handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex` l.452-487 (`sp:prop:minimizer`, `sp:eq:strongminimality`)
and l.495-496 of the proof ("Expanding the quadratic part in (sp:eq:limitfunctional) cancels this linear term and proves
(sp:eq:strongminimality)"):  for every nondecreasing `f ∈ L²(0,1)`,
  `F_{M,p}(f) ≥ F_{M,p}(q) + (L/2) ‖f - q‖²_{L²(0,1)}`  in `EReal` (`F_{M,p}(f) = +∞` allowed).

Proof: if `F f = +∞` there is nothing to prove.  Otherwise the negative logarithmic part of `f` is finite, `F f` and `F q` are the real
numbers of `sp:eq:limitfunctional`, and the expansion `(f-p)² = (q-p)² + 2(f-q)(q-p) + (f-q)²` together with S2-025
(`∬log|f(t)-f(s)| - ∬log|q(t)-q(s)| ≤ (L/M) ∫(f-q)(q-p)`, multiplied by `-M`) gives the claim.
This module is contract-free; aux names `LLFPCond_aux_S2026_*`, headlines `LLFPS2026_*`.
-/
import LiebLiniger.FixedPeriod.Conditional.S2025Conditional

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set Filter
open scoped ENNReal

section Real

/-- **The real core of strong minimality** (S2-026 skeleton, steps 2-4): with `μ = Leb|_(0,1)`, `f, q, p ∈ L²(μ)`,
`(f-q)(q-p)` integrable and the S2-025 inequality `If - Iq ≤ (L/M) ∫(f-q)(q-p)` (`If`, `Iq` the two logarithmic interactions),
`(L/2)∫(q-p)² - M Iq + (L/2)∫(f-q)² ≤ (L/2)∫(f-p)² - M If`. -/
theorem LLFPCond_aux_S2026_real {μ : Measure ℝ} {L M If Iq : ℝ} (hM : 0 < M) {f q p : ℝ → ℝ}
    (hf : MemLp f 2 μ) (hq : MemLp q 2 μ) (hp : MemLp p 2 μ)
    (hcross : Integrable (fun t => (f t - q t) * (q t - p t)) μ)
    (hlog : If - Iq ≤ L / M * ∫ t, (f t - q t) * (q t - p t) ∂μ) :
    L / 2 * (∫ t, (q t - p t) ^ 2 ∂μ) - M * Iq + L / 2 * (∫ t, (f t - q t) ^ 2 ∂μ) ≤
      L / 2 * (∫ t, (f t - p t) ^ 2 ∂μ) - M * If := by
  have sq : ∀ {a b : ℝ → ℝ}, MemLp a 2 μ → MemLp b 2 μ → Integrable (fun t => (a t - b t) ^ 2) μ :=
    fun ha hb => (memLp_two_iff_integrable_sq (ha.sub hb).aestronglyMeasurable).1 (ha.sub hb)
  have h1 : Integrable (fun t => (q t - p t) ^ 2) μ := sq hq hp
  have h2 : Integrable (fun t => (f t - q t) ^ 2) μ := sq hf hq
  have hexp : (∫ t, (f t - p t) ^ 2 ∂μ) = (∫ t, (q t - p t) ^ 2 ∂μ) +
      2 * (∫ t, (f t - q t) * (q t - p t) ∂μ) + ∫ t, (f t - q t) ^ 2 ∂μ := by
    have : (fun t => (f t - p t) ^ 2) =
        fun t => ((q t - p t) ^ 2 + 2 * ((f t - q t) * (q t - p t))) + (f t - q t) ^ 2 := by
      funext t; ring
    have h3 : Integrable (fun t => 2 * ((f t - q t) * (q t - p t))) μ := hcross.const_mul 2
    rw [this]
    have h13 : Integrable (fun t => (q t - p t) ^ 2 + 2 * ((f t - q t) * (q t - p t))) μ := h1.add h3
    rw [integral_add h13 h2, integral_add h1 h3, integral_const_mul]
  have hmul : M * (If - Iq) ≤ L * ∫ t, (f t - q t) * (q t - p t) ∂μ := by
    have := mul_le_mul_of_nonneg_left hlog hM.le
    calc M * (If - Iq) ≤ M * (L / M * ∫ t, (f t - q t) * (q t - p t) ∂μ) := this
      _ = L * ∫ t, (f t - q t) * (q t - p t) ∂μ := by field_simp
  rw [hexp]
  nlinarith [hmul]

end Real

section Extended

variable {L : ℝ} [Fact (0 < L)]

/-- **The statement of the node** for the field `u`, the labels `E` (`M = ∑ E_m`, `q = LLFPS2009Q L u M` the increasing quantile of
`rho dr`, `F = LLFPS2011Functional L E` the extended-real functional `F_{M,p}` of S2-011 with `p = ξ_m` on `J_m`) and the competitor
`f`:  `F_{M,p}(q) + (L/2) ‖f-q‖²_{L²(0,1)} ≤ F_{M,p}(f)` in `EReal` (the right side may be `+∞`). -/
def LLFPS2026Statement (L : ℝ) [Fact (0 < L)] (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (E : ℤ → ℝ)
    (f : ℝ → ℝ) : Prop :=
  LLFPS2011Functional L E (LLFPS2009Q L u (∑' k : ℤ, E k)) +
      ((L / 2 * ∫ t in Ioo (0 : ℝ) 1, (f t - LLFPS2009Q L u (∑' k : ℤ, E k) t) ^ 2 : ℝ) : EReal) ≤
    LLFPS2011Functional L E f

/-- **Contract-free layer.**  From the S2-011 data (`p ∈ L²`, `q ∈ L²`, `F q` is the naive real value) and the S2-025 conclusion for
finite-energy `f` (the implication `hfin → LLFPS2025Statement`), strong minimality holds in `EReal`.  No hypothesis on `f` beyond
`L²`; the case `F f = +∞` is the trivial one. -/
theorem LLFPS2026_of_parts {u : Lp ℂ 2 (volume : Measure (AddCircle L))} {E : ℤ → ℝ}
    (hM : 0 < ∑' k : ℤ, E k) (hs : Summable E) (hE : ∀ m, 0 ≤ E m)
    (hp : MemLp (LLFPS2011P L E) 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hq : MemLp (LLFPS2009Q L u (∑' k : ℤ, E k)) 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hFq : LLFPS2011Functional L E (LLFPS2009Q L u (∑' k : ℤ, E k)) =
      (((L / 2) * (∫ t in Ioo (0 : ℝ) 1, (LLFPS2009Q L u (∑' k : ℤ, E k) t - LLFPS2011P L E t) ^ 2)
        - (∑' k : ℤ, E k) * ∫ ts, Real.log |LLFPS2009Q L u (∑' k : ℤ, E k) ts.1 -
            LLFPS2009Q L u (∑' k : ℤ, E k) ts.2| ∂LLFPS2005UnitSquare : ℝ) : EReal))
    {f : ℝ → ℝ} (hf2 : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (h25 : LLFPS2011Functional L E f ≠ ⊤ → LLFPS2025Statement L u E f) :
    LLFPS2026Statement L u E f := by
  unfold LLFPS2026Statement
  by_cases hfin : LLFPS2011Functional L E f = ⊤
  · rw [hfin]; exact le_top
  · have hN : LLFPS2011NegLog f ≠ ⊤ := fun h => hfin ((LLFPS2011_functional_eq_top_iff hM).2 h)
    have hFf := LLFPS2011_functional_eq_real (L := L) (Fact.out : 0 < L).le hM hf2 hp hN
    obtain ⟨-, -, hcross, hlog⟩ := h25 hfin
    rw [LLFPS2025_P_eq L hE hs hM] at hcross hlog
    rw [hFq, hFf, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have := LLFPCond_aux_S2026_real (μ := volume.restrict (Ioo (0 : ℝ) 1)) (L := L) hM hf2 hq hp hcross hlog
    linarith

/-- **Uniqueness modulo a.e. equality** (last sentence of the proof, "Equality of minimizers implies `f = q` almost everywhere"; here in the
sharper form): if `F q` is a real number and `F f ≤ F q`, then strong minimality forces `f = q` a.e. on `(0,1)`. -/
theorem LLFPS2026_ae_eq_of_le {u : Lp ℂ 2 (volume : Measure (AddCircle L))} {E : ℤ → ℝ} {f : ℝ → ℝ}
    (hf2 : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hq : MemLp (LLFPS2009Q L u (∑' k : ℤ, E k)) 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hqtop : LLFPS2011Functional L E (LLFPS2009Q L u (∑' k : ℤ, E k)) ≠ ⊤)
    (hst : LLFPS2026Statement L u E f)
    (hle : LLFPS2011Functional L E f ≤ LLFPS2011Functional L E (LLFPS2009Q L u (∑' k : ℤ, E k))) :
    f =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] LLFPS2009Q L u (∑' k : ℤ, E k) := by
  set q := LLFPS2009Q L u (∑' k : ℤ, E k) with hqdef
  have hbot := LLFPS2011_functional_ne_bot L E q
  obtain ⟨r, hr⟩ : ∃ r : ℝ, LLFPS2011Functional L E q = r := ⟨_, (EReal.coe_toReal hqtop hbot).symm⟩
  have hcmp : (r : EReal) + ((L / 2 * ∫ t in Ioo (0 : ℝ) 1, (f t - q t) ^ 2 : ℝ) : EReal) ≤ r := by
    have := hst
    unfold LLFPS2026Statement at this
    rw [hr] at this hle
    exact this.trans hle
  rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hcmp
  have hint : Integrable (fun t => (f t - q t) ^ 2) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (memLp_two_iff_integrable_sq (hf2.sub hq).aestronglyMeasurable).1 (hf2.sub hq)
  have hnn : 0 ≤ ∫ t in Ioo (0 : ℝ) 1, (f t - q t) ^ 2 := integral_nonneg fun t => sq_nonneg _
  have hLp : 0 < L := Fact.out
  have h0 : (∫ t in Ioo (0 : ℝ) 1, (f t - q t) ^ 2) = 0 := by nlinarith
  have := (integral_eq_zero_iff_of_nonneg (fun t => sq_nonneg (f t - q t)) hint).1 h0
  filter_upwards [this] with t ht
  have : (f t - q t) ^ 2 = 0 := ht
  exact sub_eq_zero.1 (pow_eq_zero_iff (two_ne_zero)|>.1 this)

end Extended

end LiebLiniger.FixedPeriod.Conditional
