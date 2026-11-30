import NlsGge.InfiniteVolume.Fields.Weighted
import NlsGge.Signed.SymbolDefinitions
import NlsGge.Hierarchy.Positive.Definitions
import NlsGge.Signed.ScalarRemainderTailsSummed
import NlsGge.Signed.ScalarRemainderTailsEntire

/-!
`NlsGge.Signed.Periodic.scalar_remainder_tails`.  CP7 hard-chain round 39.
Statement (with its literal definitions `scalarRemainder`, `remainderOn`, `summedRemainder` and the checked lemmas

(sha256 fa10062c…, approved r35); only the probe's `sorry` is replaced and its `#check`/`#print` diagnostics are dropped.
Proof: ScalarRemainderTails{Carrier,Uniform,G1,Bridge,G2,XS,Total,Rescale,Series,Summed,Homog,WordDegree,HomogBound,
Polarization,EntireAbstract,Entire}.lean (hard-chain). -/


/-!

`NlsGge.Signed.Periodic.scalar_remainder_tails`, module `NlsGge/Signed/ScalarRemainderTails.lean`.

Objects (no fallback branches):
* symbol `S : ℝ → ℝ` with `c F_{p,b} ≤ S ≤ C F_{p,b}` (`factorialSymbol`, DEF-SYMBOL), `c > 0`;
* physical weighted space `X_{S,s,L} = WeightedCircle (sobolevWeight S hS s) L` (DEF-WEIGHTED: weights `S(ξ_n)(1+ξ_n²)^{-s}`, ξ_n = 2πn/L,
  all modes incl. zero, orthonormal coefficients); its field is the Fourier series `fourierSeriesTsum L c`
  (`Σ_n c_n L^{-1/2} e^{iξ_n x}`; convergence with all derivatives on X is a proof obligation, not a branch);
* `R_{j,L}(u) = Q_{2j,L}(u) - ∫₀ᴸ |u^{(j)}|²` (DEF-SPECTRAL-REMAINDER; `Q_{2j,L} = periodCharge j L`, DEF-GRADED-CHARGES);
* coefficients `0 ≤ a_j ≤ B ω_j` (`factorialWeight`), and `|κ_j| ≤ a_j` for the summed functional.
NEW literal definitions: `scalarRemainder`, `remainderOn`, `summedRemainder`; checked lemma `factorialSymbol_pos`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory NlsGge.InfiniteVolume NlsGge.Signed
open scoped ENNReal

namespace NlsGge.Signed.Periodic.CP7FP10Probe

/-- `F_{p,b} ≥ 1 > 0` (the `j = 0` term is `1`, all terms nonnegative). -/
theorem factorialSymbol_pos {p : ℝ} (hp : 0 < p) (b r : ℝ) : 0 < factorialSymbol p b r := by
  have hs := factorialSymbol_summable hp b r
  have h0 : factorialWeight p b 0 * r ^ (2 * 0) ≤ factorialSymbol p b r := by
    unfold factorialSymbol evenSeries
    exact hs.le_tsum 0 (fun j _ => mul_nonneg (factorialWeight_nonneg p b j) (by rw [pow_mul]; exact pow_nonneg (sq_nonneg r) _))
  rw [factorialWeight_zero] at h0
  simp at h0
  linarith

/-- Positivity of `S` from the lower comparison `c F ≤ S`, `c > 0`. -/
theorem symbol_pos {p b : ℝ} (hp : 2 < p) {S : ℝ → ℝ} {cS : ℝ} (hcS : 0 < cS)
    (hlow : ∀ r, cS * factorialSymbol p b r ≤ S r) (r : ℝ) : 0 < S r :=
  lt_of_lt_of_le (mul_pos hcS (factorialSymbol_pos (by linarith) b r)) (hlow r)

/-- `R_{j,L}(u) = Q_{2j,L}(u) - ∫₀ᴸ |u^{(j)}|²` (DEF-SPECTRAL-REMAINDER). -/
def scalarRemainder (j : ℕ) (L : ℝ) (u : ℝ → ℂ) : ℝ :=
  NlsGge.Hierarchy.Positive.periodCharge j L u - ∫ x in (0 : ℝ)..L, ‖iteratedDeriv j u x‖ ^ 2

/-- `R_{j,L}` on the weighted coefficient space: evaluated on the field `Σ c_n L^{-1/2} e^{iξ_n x}` of `c`. -/
def remainderOn (w : PositiveWeight) (L : ℝ) (j : ℕ) (c : WeightedCircle w L) : ℝ :=
  scalarRemainder j L (fourierSeriesTsum L (c : ℤ → ℂ))

/-- The summed scalar remainder `Σ_j κ_j R_{j,L}` (used only with the summability asserted below). -/
def summedRemainder (w : PositiveWeight) (L : ℝ) (κ : ℕ → ℝ) (c : WeightedCircle w L) : ℝ :=
  ∑' j : ℕ, κ j * remainderOn w L j c

end NlsGge.Signed.Periodic.CP7FP10Probe

namespace NlsGge.Signed.Periodic
open CP7FP10Probe

/-- Formal statement. -/
theorem scalar_remainder_tails :
    ∀ (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (S : ℝ → ℝ) (cS CS : ℝ) (hcS : 0 < cS)
      (hlow : ∀ r, cS * factorialSymbol p b r ≤ S r) (hup : ∀ r, S r ≤ CS * factorialSymbol p b r)
      (B : ℝ) (a : ℕ → ℝ), (∀ j, 0 ≤ a j) → (∀ j, a j ≤ B * factorialWeight p b j) →
      ∀ s : ℝ, 1 / 2 < s → s < 1 - 1 / p →
      -- (1) absolute scalar tails, uniformly in L ≥ 1 and on norm balls, with all Fourier projections
      (∀ M : ℝ, ∀ ε : ℝ, 0 < ε → ∃ J₀ : ℕ, ∀ J : ℕ, J₀ ≤ J → ∀ L : ℝ, 1 ≤ L →
        ∀ c : WeightedCircle (sobolevWeight S (symbol_pos hp hcS hlow) s) L, ‖c‖ ≤ M →
          (∑' j : ℕ, (if J < j then ENNReal.ofReal
              (a j * |remainderOn (sobolevWeight S (symbol_pos hp hcS hlow) s) L j c|) else 0)
            ≤ ENNReal.ofReal ε) ∧
          ∀ N : ℕ, ∑' j : ℕ, (if J < j then ENNReal.ofReal
              (a j * |remainderOn (sobolevWeight S (symbol_pos hp hcS hlow) s) L j
                (NlsGge.Pilot.weightedProjection _ (NlsGge.Pilot.symmetricModes N) c)|) else 0)
            ≤ ENNReal.ofReal ε) ∧
      -- (2) every R_{j,L} is real Fréchet differentiable on X
      (∀ L : ℝ, 0 < L → ∀ (j : ℕ) (c : WeightedCircle (sobolevWeight S (symbol_pos hp hcS hlow) s) L),
        DifferentiableAt ℝ (remainderOn (sobolevWeight S (symbol_pos hp hcS hlow) s) L j) c) ∧
      -- (2') absolute common-direction derivative tails (same h in every summand), with all Fourier projections
      (∀ M : ℝ, ∀ ε : ℝ, 0 < ε → ∃ J₀ : ℕ, ∀ J : ℕ, J₀ ≤ J → ∀ L : ℝ, 1 ≤ L →
        ∀ c h : WeightedCircle (sobolevWeight S (symbol_pos hp hcS hlow) s) L, ‖c‖ ≤ M → ‖h‖ ≤ 1 →
          (∑' j : ℕ, (if J < j then ENNReal.ofReal
              (a j * |fderiv ℝ (remainderOn (sobolevWeight S (symbol_pos hp hcS hlow) s) L j) c h|) else 0)
            ≤ ENNReal.ofReal ε) ∧
          ∀ N : ℕ, ∑' j : ℕ, (if J < j then ENNReal.ofReal
              (a j * |fderiv ℝ (remainderOn (sobolevWeight S (symbol_pos hp hcS hlow) s) L j)
                (NlsGge.Pilot.weightedProjection _ (NlsGge.Pilot.symmetricModes N) c)
                (NlsGge.Pilot.weightedProjection _ (NlsGge.Pilot.symmetricModes N) h)|) else 0)
            ≤ ENNReal.ofReal ε) ∧
      -- (3) summed remainder: finite (summable), real entire, value and first derivative bounded on balls uniformly in L ≥ 1
      (∀ κ : ℕ → ℝ, (∀ j, |κ j| ≤ a j) →
        (∀ L : ℝ, 0 < L → ∀ c : WeightedCircle (sobolevWeight S (symbol_pos hp hcS hlow) s) L,
          Summable (fun j : ℕ => κ j * remainderOn (sobolevWeight S (symbol_pos hp hcS hlow) s) L j c)) ∧
        (∀ L : ℝ, 0 < L → ∃ P : FormalMultilinearSeries ℝ
            (WeightedCircle (sobolevWeight S (symbol_pos hp hcS hlow) s) L) ℝ,
          HasFPowerSeriesOnBall (summedRemainder (sobolevWeight S (symbol_pos hp hcS hlow) s) L κ) P 0 ⊤) ∧
        (∀ M : ℝ, ∃ K : ℝ, ∀ L : ℝ, 1 ≤ L →
          ∀ c : WeightedCircle (sobolevWeight S (symbol_pos hp hcS hlow) s) L, ‖c‖ ≤ M →
            |summedRemainder (sobolevWeight S (symbol_pos hp hcS hlow) s) L κ c| ≤ K ∧
            ‖fderiv ℝ (summedRemainder (sobolevWeight S (symbol_pos hp hcS hlow) s) L κ) c‖ ≤ K)) ∧
      -- (4) each fixed period L > 0 (in particular L < 1): the two tails at that period (period-dependent J₀)
      (∀ L : ℝ, 0 < L → ∀ M : ℝ, ∀ ε : ℝ, 0 < ε → ∃ J₀ : ℕ, ∀ J : ℕ, J₀ ≤ J →
        ∀ c h : WeightedCircle (sobolevWeight S (symbol_pos hp hcS hlow) s) L, ‖c‖ ≤ M → ‖h‖ ≤ 1 →
          (∑' j : ℕ, (if J < j then ENNReal.ofReal
              (a j * |remainderOn (sobolevWeight S (symbol_pos hp hcS hlow) s) L j c|) else 0)
            ≤ ENNReal.ofReal ε) ∧
          ∑' j : ℕ, (if J < j then ENNReal.ofReal
              (a j * |fderiv ℝ (remainderOn (sobolevWeight S (symbol_pos hp hcS hlow) s) L j) c h|) else 0)
            ≤ ENNReal.ofReal ε) := by
  intro p b hp hb S cS CS hcS hlow hup B a ha0 haB s hs1 hs2
  have hp0 : 0 < p := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro M ε hε
    exact NlsGge.Signed.Periodic.ScalarTails.scalarTails_XS hp hb hcS hlow (symbol_pos hp hcS hlow)
      ha0 haB hs1 hs2 M ε hε
  · intro L hL j c
    exact (NlsGge.Signed.Periodic.ScalarTails.remainderXS_contDiff hp0 hb hcS hlow (symbol_pos hp hcS hlow)
      s hL j).differentiable one_ne_zero c
  · intro M ε hε
    exact NlsGge.Signed.Periodic.ScalarTails.derivTails_XS hp hb hcS hlow (symbol_pos hp hcS hlow)
      ha0 haB hs1 hs2 M ε hε
  · intro κ hκ
    refine ⟨fun L hL c => NlsGge.Signed.Periodic.ScalarTails.summedSummable_XS hp hb hcS hlow
      (symbol_pos hp hcS hlow) ha0 haB hs1 hs2 κ hκ hL c, fun L hL => ?_, fun M => ?_⟩
    · exact NlsGge.Signed.Periodic.ScalarTails.entire_XS hp hb hcS hlow (symbol_pos hp hcS hlow)
        ha0 haB hs1 hs2 κ hκ hL
    · obtain ⟨K1, -, hK1⟩ := NlsGge.Signed.Periodic.ScalarTails.summedValueBound_XS hp hb hcS hlow
        (symbol_pos hp hcS hlow) ha0 haB hs1 hs2 κ hκ M
      obtain ⟨K2, -, hK2⟩ := NlsGge.Signed.Periodic.ScalarTails.summedDeriv_XS hp hb hcS hlow
        (symbol_pos hp hcS hlow) ha0 haB hs1 hs2 κ hκ M
      exact ⟨max K1 K2, fun L hL c hc =>
        ⟨(hK1 L hL c hc).trans (le_max_left _ _), (hK2 L hL c hc).2.trans (le_max_right _ _)⟩⟩
  · intro L hL M ε hε
    exact NlsGge.Signed.Periodic.ScalarTails.fixedPeriodTails_XS hp hb hcS hlow (symbol_pos hp hcS hlow)
      ha0 haB hs1 hs2 hL M ε hε

end NlsGge.Signed.Periodic
