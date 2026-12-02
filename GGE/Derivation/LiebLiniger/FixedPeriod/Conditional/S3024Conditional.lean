/-
CONDITIONAL `LLFP-S3-024` (support-only, not rooted, no ledger credit; providers EXT-BIRKHOFF / NLS-UNIT stay OPEN):
"Identify every strong-L2 cluster point by minimality".  Frozen source
`handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex` l.589-620 (`sp:thm:rootlimit`, proof l.598-604):

  every compactness cluster point `f` of `q_ε` (`q_ε → f` strongly in `L²(0,1)` along `ε ↓ 0`) equals `q` almost everywhere.

Proof (record skeleton, source l.600-604):
  `F_{M,p}(f) <= liminf F_ε(q_ε)`               (S3-016, liminf inequality)
              `<= limsup F_ε(q_ε)`
              `<= limsup F_ε(q̄_ε)`               (minimality of `q_ε` among the nondecreasing equal-cell step functions, `rootQuantile_minimizes`;
                                                   `q̄_ε = A_{N_ε} q` is in the domain for small `ε`, S3-019)
              `<= F_{M,p}(q)`                    (S3-023, recovery inequality),
  so `F_{M,p}(f) <= F_{M,p}(q)`; strong minimality (S2-026) gives `(L/2)‖f-q‖² <= 0`, hence `f = q` a.e.

Layers: `LLFPS3024_core` (contract-free chain, hypotheses = the recovery inequality and the domain statement, none is the conclusion);
`LLFPS3024_of_fields` / `LLFPS3024_conditional` (BK5 `sobolev` + BK6 `action` of `LLFPExtBirkhoffContract`, only through S2-009/S2-011/S2-025/S2-026,
S3-019, S3-020, S3-023; no new field).  Names `LLFPS3024_*`.
-/
import LiebLiniger.FixedPeriod.Conditional.S3023Conditional
import LiebLiniger.FixedPeriod.Conditional.S3016Liminf
import LiebLiniger.FixedPeriod.Conditional.S2026Conditional

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set Filter
open NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.Birkhoff
open LiebLiniger.FixedPeriod LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open LiebLiniger.FixedPeriod.CellAveragingCandidate LiebLiniger.FixedPeriod.VariationalLimitCandidate
  LiebLiniger.FixedPeriod.DiscreteVariational LiebLiniger.FixedPeriod.PhysicalQuantiles
open scoped Topology ENNReal

section Core

/-- **Contract-free chain** `F_{M,p}(f) <= liminf F_ε(q_ε) <= limsup F_ε(q_ε) <= limsup F_ε(q̄_ε) <= F_{M,p}(q)`.
`Q` is the candidate limit, `Fq` an upper bound of the recovery `limsup`; `hdom` says `A_{N_ε} Q` lies in the domain of `F_ε` for small `ε`
(S3-019), `hrec` is the recovery inequality (S3-023). -/
theorem LLFPS3024_core (D : Actions) (hM : 0 < D.mass) {ι : Type*} {l : Filter ι} [l.NeBot]
    (ε : ι → D.GoodEpsilon) (hε : Tendsto (fun i => (ε i).1) l (𝓝[>] (0 : ℝ)))
    {f : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hq : Tendsto (fun i => lpNorm (D.rootQuantile hM (ε i) - f) 2 (volume.restrict (Ioo (0 : ℝ) 1))) l (𝓝 0))
    (Q : ℝ → ℝ) (Fq : EReal)
    (hdom : ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ), 0 < D.count e ∧ CellMonotone (D.count e) (openCellAverage (D.count e) Q))
    (hrec : limsup (fun e : ℝ => ((D.discreteFunctional e (openCellAverage (D.count e) Q) : ℝ) : EReal))
      (𝓝[>] (0 : ℝ)) ≤ Fq) :
    LLFPS2011Functional D.L D.E f ≤ Fq := by
  have h1 := LLFPS3016_liminf D hM ε hε hf hq
  have h2 : liminf (fun i => ((D.discreteFunctional (ε i).1 (D.rootQuantile hM (ε i)) : ℝ) : EReal)) l ≤
      limsup (fun i => ((D.discreteFunctional (ε i).1 (D.rootQuantile hM (ε i)) : ℝ) : EReal)) l :=
    liminf_le_limsup
  have hev : ∀ᶠ i in l, ((D.discreteFunctional (ε i).1 (D.rootQuantile hM (ε i)) : ℝ) : EReal) ≤
      ((D.discreteFunctional (ε i).1 (openCellAverage (D.count (ε i).1) Q) : ℝ) : EReal) := by
    filter_upwards [hε.eventually hdom] with i hi
    exact EReal.coe_le_coe_iff.2 (((D.rootQuantile_minimizes hM (ε i)).2 _ hi.2).1)
  have h3 := limsup_le_limsup hev
  have h4 : limsup (fun i => ((D.discreteFunctional (ε i).1 (openCellAverage (D.count (ε i).1) Q) : ℝ) : EReal)) l ≤
      limsup (fun e : ℝ => ((D.discreteFunctional e (openCellAverage (D.count e) Q) : ℝ) : EReal))
        (𝓝[>] (0 : ℝ)) :=
    hε.limsup_comp_le_limsup (u := fun e : ℝ =>
      ((D.discreteFunctional e (openCellAverage (D.count e) Q) : ℝ) : EReal))
  exact h1.trans (h2.trans (h3.trans (h4.trans hrec)))

end Core

section Headline

variable (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- **`LLFP-S3-024`, CONDITIONAL on `LLFP-EXT-BIRKHOFF`, finer form** (exactly the fields BK5 `sobolev` and BK6 `action`).
`D : Actions` the concrete datum (`M = D.mass > 0`), `u_E = Φ_L⁻¹(z)` with `|z_{-m}|² = E_m` and arbitrary phases `θ`, `q = LLFPS2009Q` the S2
quantile.  If `q_ε = D.rootQuantile` (the Bethe-root step function) tends strongly in `L²(0,1)` to a nondecreasing `f ∈ L²(0,1)` along a net
`ε_i ↓ 0` (a compactness cluster point, e.g. the S3-011 subsequence limit), then `f = q` a.e. on `(0,1)`. -/
theorem LLFPS3024_of_fields (D : Actions) (hS : LLFPBirkhoffSobolev Φ)
    (hact : ∀ (v : PhysicalL2) (n : ℤ), ‖(Φ v : ℤ → ℂ) n‖ ^ 2 = actualGapActionAllE02_38 v n)
    (θ : ℤ → ℝ) (hM : 0 < D.mass) {ι : Type*} {l : Filter ι} [l.NeBot]
    (ε : ι → D.GoodEpsilon) (hε : Tendsto (fun i => (ε i).1) l (𝓝[>] (0 : ℝ)))
    {f : ℝ → ℝ} (hmono : MonotoneOn f (Ioo (0 : ℝ) 1)) (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hq : Tendsto (fun i => lpNorm (D.rootQuantile hM (ε i) - f) 2 (volume.restrict (Ioo (0 : ℝ) 1))) l (𝓝 0)) :
    f =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      LLFPS2009Q D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ) (∑' k : ℤ, D.E k) := by
  have hMom : ∀ s : ℝ, 0 ≤ s →
      Summable (fun m : ℤ => (1 + (2 * Real.pi * (m : ℝ) / D.L) ^ 2) ^ s * D.E m) :=
    fun s _ => D.polynomial_summable s
  have hdom := (LLFPS3019_of_fields D.L Φ hS hact D.E D.nonnegative hMom θ hM).2.2.2
  have hrec := LLFPS3023_of_fields Φ D hS hact θ hM
  have hle := LLFPS3024_core D hM ε hε hf hq _ _
    (by
      filter_upwards [hdom, self_mem_nhdsWithin] with e he he0
      rw [LLFPS3023_count_eq D he0]
      exact he) hrec
  obtain ⟨-, -, -, -, hL2, -, -⟩ := LLFPS2009_of_fields D.L Φ hS hact D.E D.nonnegative hMom θ hM
  obtain ⟨-, -, hne, -, -⟩ := LLFPS2011_of_fields D.L Φ hS hact D.E D.nonnegative hMom θ hM
  exact LLFPS2026_ae_eq_of_le hf hL2 hne
    (LLFPS2026_of_fields D.L Φ hS hact D.E D.nonnegative hMom θ hM hmono hf) hle

/-- **`LLFP-S3-024` (headline), CONDITIONAL on `LLFP-EXT-BIRKHOFF`.**  Whole contract; fields really used: BK5 `sobolev`, BK6 `action`
(BK1-BK4 not used).  Every strong-`L²(0,1)` compactness cluster point `f` (nondecreasing, as produced by S3-011) of the Bethe-root quantile
functions `q_ε = D.rootQuantile` equals the S2 quantile `q` almost everywhere on `(0,1)`. -/
theorem LLFPS3024_conditional (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (θ : ℤ → ℝ) (hM : 0 < D.mass)
    {ι : Type*} {l : Filter ι} [l.NeBot]
    (ε : ι → D.GoodEpsilon) (hε : Tendsto (fun i => (ε i).1) l (𝓝[>] (0 : ℝ)))
    {f : ℝ → ℝ} (hmono : MonotoneOn f (Ioo (0 : ℝ) 1)) (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hq : Tendsto (fun i => lpNorm (D.rootQuantile hM (ε i) - f) 2 (volume.restrict (Ioo (0 : ℝ) 1))) l (𝓝 0)) :
    f =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      LLFPS2009Q D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ) (∑' k : ℤ, D.E k) :=
  LLFPS3024_of_fields Φ D hB.sobolev hB.action θ hM ε hε hmono hf hq

/-- **Compactness form** (source l.598-603: "take any sequence tending to zero and a compactness subsequence with `q_ε → f` in `L²`"): every sequence
`ε_n ↓ 0` has a subsequence (S3-011) along which `q_ε` converges strongly in `L²(0,1)` to a nondecreasing `f ∈ L²(0,1)`, and this `f` equals `q`
almost everywhere. -/
theorem LLFPS3024_conditional_of_compactness (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (θ : ℤ → ℝ)
    (hM : 0 < D.mass) (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝[>] (0 : ℝ))) :
    ∃ (φ : ℕ → ℕ) (f : ℝ → ℝ) (hgood : ∀ n, 0 < ε (φ n) ∧ D.mass / 2 ≤ D.quantumMass (ε (φ n))),
      StrictMono φ ∧ MonotoneOn f (Ioo (0 : ℝ) 1) ∧ MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)) ∧
      Tendsto (fun n => lpNorm (D.rootQuantile hM ⟨ε (φ n), hgood n⟩ - f) 2
        (volume.restrict (Ioo (0 : ℝ) 1))) atTop (𝓝 (0 : ℝ)) ∧
      f =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        LLFPS2009Q D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ) (∑' k : ℤ, D.E k) := by
  obtain ⟨φ, f, hgood, hφ, hmono, hmem, -, hstrong⟩ := D.rootQuantile_subsequence hM ε hε
  exact ⟨φ, f, hgood, hφ, hmono, hmem, hstrong,
    LLFPS3024_conditional Φ D hB θ hM (fun n => (⟨ε (φ n), hgood n⟩ : D.GoodEpsilon))
      (hε.comp hφ.tendsto_atTop) hmono hmem hstrong⟩

/-- The same conclusion on the source's measure `unitMeasure` (Lebesgue measure on `(0,1]`, equal a.e. to `(0,1)`). -/
theorem LLFPS3024_conditional_unitMeasure (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (θ : ℤ → ℝ)
    (hM : 0 < D.mass) {ι : Type*} {l : Filter ι} [l.NeBot]
    (ε : ι → D.GoodEpsilon) (hε : Tendsto (fun i => (ε i).1) l (𝓝[>] (0 : ℝ)))
    {f : ℝ → ℝ} (hmono : MonotoneOn f (Ioo (0 : ℝ) 1)) (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hq : Tendsto (fun i => lpNorm (D.rootQuantile hM (ε i) - f) 2 (volume.restrict (Ioo (0 : ℝ) 1))) l (𝓝 0)) :
    f =ᵐ[unitMeasure]
      LLFPS2009Q D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ) (∑' k : ℤ, D.E k) := by
  rw [← source_unitMeasure_eq]
  exact LLFPS3024_conditional Φ D hB θ hM ε hε hmono hf hq

end Headline

end LiebLiniger.FixedPeriod.Conditional
