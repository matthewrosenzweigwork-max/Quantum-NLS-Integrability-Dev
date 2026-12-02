/-
CONDITIONAL `LLFP-S3-020` (support-only, not rooted, no ledger credit; providers EXT-BIRKHOFF / NLS-UNIT stay OPEN):
"Apply Jensen separately on ordered off-diagonal cell pairs".  Frozen source
`handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex` l.556-564 (`sp:lem:recovery`) and the atomic record `LLFP-S3-020`:
in the S2 setting (`u_E = Phi_L^{-1}(z)`, `|z_{-m}|^2 = E_m`, `M = sum E_m > 0`, `q = LLFPS2009Q` the increasing quantile of `rho dr`),
for `eps > 0`, `N`, and two different cells `C_a = ((a-1)/N, a/N)`, `C_b` (`openCell N (a-1)`, `openCell N (b-1)`),
with `bar q_a = N int_{C_a} q`:
`ell_eps(|bar q_a - bar q_b|) >= N^2 int_{C_a} int_{C_b} ell_eps(|q(t) - q(s)|) >= N^2 int_{C_a} int_{C_b} log|q(t) - q(s)|`.

Generic parts: `S3020Core` (Jensen; needs only `q` measurable, monotone on `(0,1)`, integrable) and `S3020Log` (the logarithm; atomless law,
integrable log).  The spectral instance takes exactly the S2-009 conclusion (BK6 `action`: `rho dr` is a probability measure; BK5
`sobolev`: `q in L^2(0,1)`) plus the bounded probability density of S2-003 (`rho <= L B/(pi M)`, also BK5 + BK6) which
makes `log|q(t) - q(s)|` integrable on `(0,1)^2` (S2-004 negative part via the pushforward `q_* Leb = rho dr`; S2-005 positive part).
No new contract field.  Aux/headline names `LLFPS3020_*`.
-/
import LiebLiniger.FixedPeriod.Conditional.S3020Log
import LiebLiniger.FixedPeriod.Conditional.S2022Conditional
import LiebLiniger.FixedPeriod.Conditional.S2003Conditional

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set Filter
open NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.Birkhoff
open LiebLiniger.FixedPeriod
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open LiebLiniger.FixedPeriod.CellAveragingCandidate
open scoped ENNReal NNReal

section Headline

/-- The conclusion of `LLFP-S3-020` for the S2 setting `(L, u, E)` (`q = LLFPS2009Q L u (sum E)`): for every `eps > 0`, every `N`
and every pair of different cells `a ≠ b` of `Fin N` (`C_a = openCell N a`, `bar q_a = N int_{C_a} q`):
(i) `ell_eps(|bar q_a - bar q_b|) >= N^2 int_{C_a} int_{C_b} ell_eps(|q t - q s|)`;
(ii) `N^2 int_{C_a} int_{C_b} ell_eps(|q t - q s|) >= N^2 int_{C_a} int_{C_b} log|q t - q s|`;
(iii) (i) in the form used by `F_eps`: for `t ∈ C_a`, `s ∈ C_b`,
`ell_eps(|(A_N q)(t) - (A_N q)(s)|) >= N^2 int_{C_a} int_{C_b} ell_eps(|q t - q s|)`, `A_N q = openCellAverage N q`. -/
def LLFPS3020Conclusion (L : ℝ) [Fact (0 < L)] (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (E : ℤ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ (N : ℕ) (a b : Fin N), a ≠ b →
    (ell ε |(N : ℝ) * (∫ t in openCell N a, LLFPS2009Q L u (∑' k : ℤ, E k) t) -
        (N : ℝ) * ∫ s in openCell N b, LLFPS2009Q L u (∑' k : ℤ, E k) s| ≥
      (N : ℝ) ^ 2 * ∫ t in openCell N a, ∫ s in openCell N b,
        ell ε |LLFPS2009Q L u (∑' k : ℤ, E k) t - LLFPS2009Q L u (∑' k : ℤ, E k) s|) ∧
    ((N : ℝ) ^ 2 * ∫ t in openCell N a, ∫ s in openCell N b,
        ell ε |LLFPS2009Q L u (∑' k : ℤ, E k) t - LLFPS2009Q L u (∑' k : ℤ, E k) s| ≥
      (N : ℝ) ^ 2 * ∫ t in openCell N a, ∫ s in openCell N b,
        Real.log |LLFPS2009Q L u (∑' k : ℤ, E k) t - LLFPS2009Q L u (∑' k : ℤ, E k) s|) ∧
    (∀ t ∈ openCell N a, ∀ s ∈ openCell N b,
      ell ε |openCellAverage N (LLFPS2009Q L u (∑' k : ℤ, E k)) t -
          openCellAverage N (LLFPS2009Q L u (∑' k : ℤ, E k)) s| ≥
        (N : ℝ) ^ 2 * ∫ t in openCell N a, ∫ s in openCell N b,
          ell ε |LLFPS2009Q L u (∑' k : ℤ, E k) t - LLFPS2009Q L u (∑' k : ℤ, E k) s|)

/-- **Core of the node**: the S2-009 conclusion and the bounded probability density of S2-003 suffice (no contract). -/
theorem LLFPS3020_core (L : ℝ) [Fact (0 < L)] (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (E : ℤ → ℝ)
    (hM : 0 < ∑' m : ℤ, E m) (h9 : LLFPS2009Conclusion L u E)
    (hρi : Integrable (LLFPS2003Density L u (∑' m : ℤ, E m)))
    (hρmass : ∫ r : ℝ, LLFPS2003Density L u (∑' m : ℤ, E m) r = 1) (B : ℝ≥0)
    (hρB : ∀ r : ℝ, LLFPS2003Density L u (∑' m : ℤ, E m) r ≤ B) : LLFPS3020Conclusion L u E := by
  have hP : IsProbabilityMeasure (LLFPS2009Rho L u (∑' k : ℤ, E k)) := h9.1
  have hq : Measurable (LLFPS2009Q L u (∑' k : ℤ, E k)) := h9.2.1
  have hmono : MonotoneOn (LLFPS2009Q L u (∑' k : ℤ, E k)) (Ioo (0 : ℝ) 1) := h9.2.2.1
  have hq2 := h9.2.2.2.2.1
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  have hqi : Integrable (LLFPS2009Quantile (LLFPS2009Rho L u (∑' k : ℤ, E k)))
      (volume.restrict (Ioo (0 : ℝ) 1)) := hq2.integrable one_le_two
  have hρm : Measurable (LLFPS2003Density L u (∑' m : ℤ, E m)) :=
    (LLFPCond_aux_S2003_density_continuous (L := L) (u := u) (∑' m : ℤ, E m)).measurable
  have hlog := LLFPS3020_log_integrable (LLFPS2003Density L u (∑' m : ℤ, E m)) hρm hρi B
    (LLFPCond_aux_S2003_density_nonneg hM) hρB hρmass (LLFPS2009Rho L u (∑' k : ℤ, E k)) rfl hq2
  intro ε hε N a b hab
  have h1 := LLFPS3020_cells_jensen hq hmono hqi hε hab
  have h2 : (N : ℝ) ^ 2 * ∫ t in openCell N a, ∫ s in openCell N b,
        Real.log |LLFPS2009Q L u (∑' k : ℤ, E k) t - LLFPS2009Q L u (∑' k : ℤ, E k) s| ≤
      (N : ℝ) ^ 2 * ∫ t in openCell N a, ∫ s in openCell N b,
        ell ε |LLFPS2009Q L u (∑' k : ℤ, E k) t - LLFPS2009Q L u (∑' k : ℤ, E k) s| :=
    mul_le_mul_of_nonneg_left (LLFPS3020_log_le_ell_cells _ hqi hlog hε a b) (sq_nonneg _)
  refine ⟨h1, h2, fun t ht s hs => ?_⟩
  have hN : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; exact a.elim0)
  rw [LLFPS3019_openCellAverage_on_openCell hN _ a ht, LLFPS3019_openCellAverage_on_openCell hN _ b hs]
  exact h1

variable (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- **`LLFP-S3-020`, CONDITIONAL on `LLFP-EXT-BIRKHOFF`, finer form** (exactly the two fields BK5 `sobolev`, BK6 `action`,
through S2-003 / S2-009). -/
theorem LLFPS3020_of_fields (hS : LLFPBirkhoffSobolev Φ)
    (hact : ∀ (v : PhysicalL2) (n : ℤ), ‖(Φ v : ℤ → ℂ) n‖ ^ 2 = actualGapActionAllE02_38 v n)
    (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hMom : ∀ s : ℝ, 0 ≤ s → Summable (fun m : ℤ => (1 + (2 * Real.pi * (m : ℝ) / L) ^ 2) ^ s * E m))
    (θ : ℤ → ℝ) (hM : 0 < ∑' m : ℤ, E m) :
    LLFPS3020Conclusion L (LLFPS2001InverseBirkhoff L Φ E θ) E := by
  have h9 := LLFPS2009_of_fields L Φ hS hact E hE hMom θ hM
  obtain ⟨-, hint, hmass, -, -, -, ⟨U, hU, hper, hu⟩, hsup, -⟩ := LLFPS2003_of_fields L Φ hS hact E hE hMom θ hM
  obtain ⟨⟨B₀, hB₀⟩, hbound, -, -⟩ := hsup U hU hper hu
  exact LLFPS3020_core L _ E hM h9 hint hmass (L * B₀ / (Real.pi * ∑' m : ℤ, E m)).toNNReal
    (fun r => (hbound B₀ hB₀ r).trans (Real.le_coe_toNNReal _))

/-- **`LLFP-S3-020`, CONDITIONAL on `LLFP-EXT-BIRKHOFF`** (whole contract; fields really used: BK5, BK6, through S2-003/S2-009). -/
theorem LLFPS3020_conditional (hB : LLFPExtBirkhoffContract Φ)
    (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hMom : ∀ s : ℝ, 0 ≤ s → Summable (fun m : ℤ => (1 + (2 * Real.pi * (m : ℝ) / L) ^ 2) ^ s * E m))
    (θ : ℤ → ℝ) (hM : 0 < ∑' m : ℤ, E m) :
    LLFPS3020Conclusion L (LLFPS2001InverseBirkhoff L Φ E θ) E :=
  LLFPS3020_of_fields L Φ hB.sobolev hB.action E hE hMom θ hM

/-- The same, with the node's admissibility hypothesis in place of the polynomial moments. -/
theorem LLFPS3020_conditional_of_admissible (hB : LLFPExtBirkhoffContract Φ) {c : ℕ → ℝ}
    (b : NlsGge.CoefficientBounds c) (E : ℤ → ℝ) (hE0 : ∀ m, 0 ≤ E m)
    (hE : Summable (fun m : ℤ => NlsGge.Weights.weight c (2 * Real.pi * (m : ℝ) / L) * E m /
      (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ)))
    (θ : ℤ → ℝ) (hM : 0 < ∑' m : ℤ, E m) :
    LLFPS3020Conclusion L (LLFPS2001InverseBirkhoff L Φ E θ) E :=
  LLFPS3020_conditional L Φ hB E hE0
    (fun s _ => LiebLiniger.FixedPeriod.Spectral.admissible_polynomial_moments b L Fact.out E hE0 hE s) θ hM

end Headline

end LiebLiniger.FixedPeriod.Conditional
