import NlsGge.Signed.ScalarRemainderTailsTotal
import NlsGge.Signed.ScalarRemainderTailsRescale
import NlsGge.Signed.ScalarRemainderTailsSeries

/-!
# FP-10 clauses (4) and (3, without the entire power series) on `X_{S,s,L}` (hard-chain, round 38)

* `fixedPeriodTails_XS`: clause (4) for every fixed `L > 0` (`L ≥ 1`: the uniform clauses; `L ≤ 1`: exact
  rescaling, `fixedPeriodTails_small`).
* `summedSummable_XS`: `Σ_j κ_j R_{j,L}(c)` is summable for every `L > 0`, `|κ_j| ≤ a_j` (from clause (4)).
* `summedValueBound_XS`, `summedDeriv_XS`: value and first derivative of the summed remainder are bounded on norm
  balls uniformly in `L ≥ 1`; the derivative is the genuine Fréchet derivative (`hasFDerivAt_series`), so the bound
  is not a totalized-`fderiv` artefact.
-/

set_option autoImplicit false
open scoped ENNReal ContDiff Topology
open Filter Finset

namespace NlsGge.Signed.Periodic.ScalarTails

open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.PositiveEnergy NlsGge.InfiniteVolume.PositiveEnergy.MO15Analytic
open NlsGge.Hierarchy.Positive.WordSymbol NlsGge.Signed

noncomputable section

/-- The remainder `R_{j,L}` on `X_{S,s,L}` (same lambda as in the XS files). -/
abbrev remXS (S : ℝ → ℝ) (hSpos : ∀ r, 0 < S r) (s L : ℝ) (j : ℕ) :
    WeightedCircle (sobolevWeight S hSpos s) L → ℝ := fun c =>
  NlsGge.Hierarchy.Positive.periodCharge j L (fourierSeriesTsum L (c : ℤ → ℂ)) -
    ∫ x in (0 : ℝ)..L, ‖iteratedDeriv j (fourierSeriesTsum L (c : ℤ → ℂ)) x‖ ^ 2

theorem sum_le_of_total_le {x : ℕ → ℝ} (hx : ∀ j, 0 ≤ x j) {T : ℝ}
    (h : ∑' j : ℕ, ENNReal.ofReal (x j) ≤ ENNReal.ofReal T) (u : Finset ℕ) :
    ∑ j ∈ u, x j ≤ max T 0 := by
  rw [← ENNReal.ofReal_le_ofReal_iff (le_max_right _ _), ENNReal.ofReal_sum_of_nonneg (fun j _ => hx j)]
  exact (ENNReal.sum_le_tsum _).trans (h.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))

theorem summable_tsum_le_of_total_le {x : ℕ → ℝ} (hx : ∀ j, 0 ≤ x j) {T : ℝ}
    (h : ∑' j : ℕ, ENNReal.ofReal (x j) ≤ ENNReal.ofReal T) :
    Summable x ∧ ∑' j, x j ≤ max T 0 := by
  have hs : Summable x := summable_of_sum_range_le hx fun n => sum_le_of_total_le hx h _
  refine ⟨hs, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (le_max_right _ _), ENNReal.ofReal_tsum_of_nonneg hx hs]
  exact h.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))

/-- **FP-10 clause (4)**: both tails at every fixed period `L > 0` (period-dependent `J₀`). -/
theorem fixedPeriodTails_XS {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {S : ℝ → ℝ} {cS : ℝ} (hcS : 0 < cS)
    (hlow : ∀ r, cS * factorialSymbol p b r ≤ S r) (hSpos : ∀ r, 0 < S r)
    {B : ℝ} {a : ℕ → ℝ} (ha0 : ∀ j, 0 ≤ a j) (haB : ∀ j, a j ≤ B * factorialWeight p b j)
    {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p) {L : ℝ} (hL : 0 < L) :
    ∀ M : ℝ, ∀ ε : ℝ, 0 < ε → ∃ J₀ : ℕ, ∀ J : ℕ, J₀ ≤ J →
      ∀ c h : WeightedCircle (sobolevWeight S hSpos s) L, ‖c‖ ≤ M → ‖h‖ ≤ 1 →
        (∑' j : ℕ, (if J < j then ENNReal.ofReal (a j * |remXS S hSpos s L j c|) else 0)
          ≤ ENNReal.ofReal ε) ∧
        ∑' j : ℕ, (if J < j then ENNReal.ofReal (a j * |fderiv ℝ (remXS S hSpos s L j) c h|) else 0)
          ≤ ENNReal.ofReal ε := by
  intro M ε hε
  by_cases hL1 : L ≤ 1
  · exact fixedPeriodTails_small hp hb hcS hlow hSpos ha0 haB hs1 hs2 hL hL1 M ε hε
  · have hL1' : 1 ≤ L := by linarith
    obtain ⟨J1, hJ1⟩ := scalarTails_XS_main hp hb hcS hlow hSpos ha0 haB hs1 hs2 M ε hε
    obtain ⟨J2, hJ2⟩ := derivTails_XS_main hp hb hcS hlow hSpos ha0 haB hs1 hs2 M ε hε
    exact ⟨max J1 J2, fun J hJ c h hc hh =>
      ⟨hJ1 J ((le_max_left _ _).trans hJ) L hL1' c hc,
        hJ2 J ((le_max_right _ _).trans hJ) L hL1' c h hc hh⟩⟩

/-- **FP-10 clause (3), summability** at every period `L > 0`. -/
theorem summedSummable_XS {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {S : ℝ → ℝ} {cS : ℝ} (hcS : 0 < cS)
    (hlow : ∀ r, cS * factorialSymbol p b r ≤ S r) (hSpos : ∀ r, 0 < S r)
    {B : ℝ} {a : ℕ → ℝ} (ha0 : ∀ j, 0 ≤ a j) (haB : ∀ j, a j ≤ B * factorialWeight p b j)
    {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p) (κ : ℕ → ℝ) (hκ : ∀ j, |κ j| ≤ a j)
    {L : ℝ} (hL : 0 < L) (c : WeightedCircle (sobolevWeight S hSpos s) L) :
    Summable (fun j : ℕ => κ j * remXS S hSpos s L j c) := by
  obtain ⟨J₀, hJ₀⟩ := fixedPeriodTails_XS hp hb hcS hlow hSpos ha0 haB hs1 hs2 hL ‖c‖ 1 one_pos
  have ht := (hJ₀ J₀ le_rfl c 0 le_rfl (by simp)).1
  have hs : Summable (fun j => a j * |remXS S hSpos s L j c|) :=
    summable_of_tail_le (fun j => mul_nonneg (ha0 j) (abs_nonneg _)) zero_le_one ht
  refine Summable.of_norm_bounded hs fun j => ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hκ j) (abs_nonneg _)

/-- **FP-10 clause (3), value bound** on balls, uniformly in `L ≥ 1`. -/
theorem summedValueBound_XS {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {S : ℝ → ℝ} {cS : ℝ} (hcS : 0 < cS)
    (hlow : ∀ r, cS * factorialSymbol p b r ≤ S r) (hSpos : ∀ r, 0 < S r)
    {B : ℝ} {a : ℕ → ℝ} (ha0 : ∀ j, 0 ≤ a j) (haB : ∀ j, a j ≤ B * factorialWeight p b j)
    {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p) (κ : ℕ → ℝ) (hκ : ∀ j, |κ j| ≤ a j) (M : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ L : ℝ, 1 ≤ L → ∀ c : WeightedCircle (sobolevWeight S hSpos s) L, ‖c‖ ≤ M →
      |∑' j : ℕ, κ j * remXS S hSpos s L j c| ≤ K := by
  obtain ⟨T, hT⟩ := scalarTotal_XS hp hb hcS hlow hSpos ha0 haB hs1 hs2 M
  refine ⟨max T 0, le_max_right _ _, fun L hL c hc => ?_⟩
  obtain ⟨hs, hle⟩ := summable_tsum_le_of_total_le (fun j => mul_nonneg (ha0 j) (abs_nonneg _))
    (hT L hL c hc)
  have hb' : ∀ j, ‖κ j * remXS S hSpos s L j c‖ ≤ a j * |remXS S hSpos s L j c| := fun j => by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hκ j) (abs_nonneg _)
  have hsn : Summable (fun j => ‖κ j * remXS S hSpos s L j c‖) := Summable.of_nonneg_of_le
    (fun j => norm_nonneg _) hb' hs
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hsn).trans ((hsn.tsum_le_tsum hb' hs).trans hle)

/-- **FP-10 clause (3), first derivative**: the summed remainder is Fréchet differentiable on `X_{S,s,L}`
(`L ≥ 1`) and its derivative is bounded on balls uniformly in `L ≥ 1`. -/
theorem summedDeriv_XS {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {S : ℝ → ℝ} {cS : ℝ} (hcS : 0 < cS)
    (hlow : ∀ r, cS * factorialSymbol p b r ≤ S r) (hSpos : ∀ r, 0 < S r)
    {B : ℝ} {a : ℕ → ℝ} (ha0 : ∀ j, 0 ≤ a j) (haB : ∀ j, a j ≤ B * factorialWeight p b j)
    {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p) (κ : ℕ → ℝ) (hκ : ∀ j, |κ j| ≤ a j) (M : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ L : ℝ, 1 ≤ L → ∀ c : WeightedCircle (sobolevWeight S hSpos s) L, ‖c‖ ≤ M →
      DifferentiableAt ℝ (fun c => ∑' j : ℕ, κ j * remXS S hSpos s L j c) c ∧
      ‖fderiv ℝ (fun c => ∑' j : ℕ, κ j * remXS S hSpos s L j c) c‖ ≤ K := by
  have hp0 : 0 < p := by linarith
  obtain ⟨T, hT⟩ := derivTotal_XS hp hb hcS hlow hSpos ha0 haB hs1 hs2 M
  refine ⟨max T 0, le_max_right _ _, fun L hL c hc => ?_⟩
  have hL0 : 0 < L := by linarith
  set U : Set (WeightedCircle (sobolevWeight S hSpos s) L) := Metric.ball 0 (M + 1) with hU
  have hcU : c ∈ U := by rw [hU, mem_ball_zero_iff]; linarith
  have hdiff : ∀ j, Differentiable ℝ (remXS S hSpos s L j) := fun j =>
    (remainderXS_contDiff hp0 hb hcS hlow hSpos s hL0 j).differentiable one_ne_zero
  obtain ⟨G, hGd, hGlim⟩ := hasFDerivAt_series (remXS S hSpos s L) (fun j y => fderiv ℝ (remXS S hSpos s L j) y)
    κ a hκ U Metric.isOpen_ball (fun j y _ => (hdiff j y).hasFDerivAt)
    (fun y _ => summedSummable_XS hp hb hcS hlow hSpos ha0 haB hs1 hs2 κ hκ hL0 y)
    (fun ε hε => by
      obtain ⟨J₀, hJ₀⟩ := derivTails_XS_main hp hb hcS hlow hSpos ha0 haB hs1 hs2 (M + 1) ε hε
      exact ⟨J₀, fun J hJ y hy h hh => hJ₀ J hJ L hL y h
        (by rw [hU, mem_ball_zero_iff] at hy; exact hy.le) hh⟩)
  refine ⟨(hGd c hcU).differentiableAt, ?_⟩
  rw [(hGd c hcU).fderiv]
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (le_max_right _ _) fun h hh => ?_
  rw [Real.norm_eq_abs]
  have hlim := (continuous_abs.tendsto _).comp (hGlim c hcU h)
  refine le_of_tendsto' hlim fun n => ?_
  simp only [Function.comp_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hle : ∀ j ∈ range n, |κ j * fderiv ℝ (remXS S hSpos s L j) c h| ≤
      a j * |fderiv ℝ (remXS S hSpos s L j) c h| := fun j _ => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hκ j) (abs_nonneg _)
  exact (Finset.sum_le_sum hle).trans (sum_le_of_total_le (fun j => mul_nonneg (ha0 j) (abs_nonneg _))
    (hT L hL c h hc hh.le) _)

end

end NlsGge.Signed.Periodic.ScalarTails
