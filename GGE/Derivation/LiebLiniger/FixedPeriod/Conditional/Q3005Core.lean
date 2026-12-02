/-
LLFP-Q3-005 support (contract-free core), CONDITIONAL node record `Q3005.NOTES.md`.

Frozen source `handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex` l.1088
(proof of `fld:prop:support`): "Apply this identity to a fixed countable set of nonreal `ζ` with an accumulation point off the
real axis, for example `i + 1/n`. On the resulting common full-measure set, the two entire functions agree at all those points;
the identity theorem gives `Δ_u = Δ_{u_E}` everywhere by `fld:eq:tauDelta`."

Contract-free pieces:
* `entire_transferSymbolSeries` : Q1-025 (accepted `transferMonodromy_and_realDirection_entire`) for `ζ ↦ τ_ζ(u)`;
* `eq_of_entire_of_seq` : identity theorem for entire functions agreeing along a sequence with a limit point;
* `ae_transfer_eq_of_integral_zero` : `∫ ‖τ_ζ(u) - c‖² dν = 0` for `ν` carried by a mass ball gives `τ_ζ(u) = c` `ν`-a.e.
  (integrability of the integrand on the support ball is PROVED, via the Q1-008 majorant);
* `ae_forall_transfer_eq_of_seq` : countable intersection over `ζ_n = i + 1/(n+1)`;
* `discriminant_eq_of_transfer_eq` : `τ_ζ(u) = τ_ζ(v)` for all `ζ` gives `Δ_u(λ) = Δ_v(λ)` for all `λ` (Q1-009 `τ_ζ = Δ(-ζ/2)`).
-/
import LiebLiniger.FixedPeriod.Conditional.Q3004Classical
import LiebLiniger.FixedPeriod.Quantum.TransferMonodromyEntire
import LiebLiniger.FixedPeriod.Quantum.TransferMonodromyTheorem
import LiebLiniger.FixedPeriod.Quantum.TransferSymbolRawDiscriminant

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Quantum.LLFPQ3005

open MeasureTheory Filter Topology
open LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling

variable (L : ℝ) [Fact (0 < L)]

/-- Q1-025 for the transfer symbol: for fixed `u`, `ζ ↦ τ_ζ(u)` is entire. -/
theorem entire_transferSymbolSeries (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    Differentiable ℂ (fun ζ : ℂ => transferSymbolSeries L ζ u) := by
  have hfun : (fun ζ : ℂ => transferSymbolSeries L ζ u) =
      fun ζ : ℂ => Matrix.trace (transferDysonCentered L ζ u (L / 2)) :=
    funext fun ζ => ((transferMonodromy_wellPosed_and_series L ζ u).2.2.2.2).symm
  rw [hfun]
  exact (transferMonodromy_and_realDirection_entire L u 0).1

/-- Identity theorem for entire functions agreeing along a sequence of points `≠ z₀` converging to `z₀ ∈ ℂ`. -/
theorem eq_of_entire_of_seq {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    {z : ℕ → ℂ} {z₀ : ℂ} (hz : Tendsto z atTop (𝓝 z₀)) (hne : ∀ n, z n ≠ z₀)
    (heq : ∀ n, f (z n) = g (z n)) : f = g := by
  have hz' : Tendsto z atTop (𝓝[≠] z₀) :=
    tendsto_nhdsWithin_iff.2 ⟨hz, Eventually.of_forall hne⟩
  have hfreq : ∃ᶠ w in 𝓝[≠] z₀, f w = g w :=
    hz'.frequently (Frequently.of_forall heq)
  have hEq := AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
    (fun w _ => hf.analyticAt w) (fun w _ => hg.analyticAt w)
    isPreconnected_univ (Set.mem_univ z₀) hfreq
  exact funext fun w => hEq (Set.mem_univ w)

/-- A.e. vanishing from a zero integral: on the mass ball the integrand `‖τ_ζ(u) - c‖²` is continuous and bounded, hence
integrable, so `∫ ‖τ_ζ - c‖² dν = 0` forces `τ_ζ(u) = c` `ν`-a.e. -/
theorem ae_transfer_eq_of_integral_zero (ζ : ℂ) (c : ℂ)
    (ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))) [IsProbabilityMeasure ν] (M : ℝ)
    (hM : ν {u | ‖u‖ ^ 2 ≤ M} = 1)
    (h0 : ∫ u, ‖transferSymbolSeries L ζ u - c‖ ^ 2 ∂ν = 0) :
    ∀ᵐ u ∂ν, transferSymbolSeries L ζ u = c := by
  set ρ : ℝ := Real.sqrt M with hρ
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg M
  set m : ℕ → ℝ := transferSymbolDerivativeMajorant L 0 ρ |ζ.im| with hm
  have hms : Summable m := summable_transferSymbolDerivativeMajorant L 0 ρ |ζ.im|
  have hball : ∀ᵐ u ∂ν, ‖u‖ ≤ ρ := by
    have hmeas : MeasurableSet {u : Lp ℂ 2 (volume : Measure (AddCircle L)) | ‖u‖ ^ 2 ≤ M} :=
      measurableSet_le (by fun_prop) measurable_const
    have h0 : ν {u : Lp ℂ 2 (volume : Measure (AddCircle L)) | ‖u‖ ^ 2 ≤ M}ᶜ = 0 :=
      (prob_compl_eq_zero_iff hmeas).2 hM
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with u hu
    have : ‖u‖ ^ 2 ≤ M := by simpa using hu
    exact (le_abs_self _).trans ((Real.abs_le_sqrt this))
  set S : ℝ := ∑' r, m r with hS
  have hbd : ∀ u : Lp ℂ 2 (volume : Measure (AddCircle L)), ‖u‖ ≤ ρ →
      ‖transferSymbolSeries L ζ u‖ ≤ S := fun u hu => by
    have hcoef : ∀ r, ‖transferSymbolCoefficient L ζ r u‖ ≤ m r := fun r => by
      simpa only [norm_iteratedFDeriv_zero] using
        norm_iteratedFDeriv_transferSymbolCoefficient_le L 0 r ζ (u := u) hρ0 le_rfl hu
    exact tsum_of_norm_bounded hms.hasSum hcoef
  have hcont : Continuous fun u => ‖transferSymbolSeries L ζ u - c‖ ^ 2 :=
    ((LLFPQ3003.continuous_transferSymbolSeries L ζ).sub continuous_const).norm.pow 2
  have hint : Integrable (fun u => ‖transferSymbolSeries L ζ u - c‖ ^ 2) ν := by
    refine Integrable.mono' (g := fun _ => (S + ‖c‖) ^ 2) (integrable_const _)
      hcont.aestronglyMeasurable ?_
    filter_upwards [hball] with u hu
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : ‖transferSymbolSeries L ζ u - c‖ ≤ S + ‖c‖ :=
      (norm_sub_le _ _).trans (add_le_add (hbd u hu) le_rfl)
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hae := (integral_eq_zero_iff_of_nonneg (fun u => sq_nonneg _) hint).1 h0
  filter_upwards [hae] with u hu
  have hu' : ‖transferSymbolSeries L ζ u - c‖ ^ 2 = 0 := hu
  exact sub_eq_zero.1 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hu'))

/-- The countable family of spectral parameters `ζ_n = i + 1/(n+1)`: nonreal, pairwise distinct from the limit `i`. -/
def zetaSeq (n : ℕ) : ℂ := Complex.I + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)

theorem zetaSeq_im (n : ℕ) : (zetaSeq n).im ≠ 0 := by
  simp [zetaSeq]

theorem zetaSeq_ne (n : ℕ) : zetaSeq n ≠ Complex.I := by
  intro h
  have h1 : ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) = 0 := by
    simpa [zetaSeq] using h
  have h2 : (1 / ((n : ℝ) + 1)) = 0 := by exact_mod_cast h1
  have h3 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  exact h3.ne' h2

theorem zetaSeq_tendsto : Tendsto zetaSeq atTop (𝓝 Complex.I) := by
  have h0 : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [Complex.ofReal_zero] at this
  have h1 := (tendsto_const_nhds (x := Complex.I)).add h0
  rw [add_zero] at h1
  exact h1

/-- Countable intersection of the full-measure sets for `ζ_n` and the identity theorem: if the variance vanishes for each
`ζ_n`, then `ν`-a.e. `u` has `τ_ζ(u) = τ_ζ(v)` for EVERY `ζ ∈ ℂ` (only countably many measure-one sets are intersected;
the uncountable conclusion is supplied by the identity theorem). -/
theorem ae_forall_transfer_eq (v : Lp ℂ 2 (volume : Measure (AddCircle L)))
    (ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))) [IsProbabilityMeasure ν] (M : ℝ)
    (hM : ν {u | ‖u‖ ^ 2 ≤ M} = 1)
    (h0 : ∀ n : ℕ, ∫ u, ‖transferSymbolSeries L (zetaSeq n) u - transferSymbolSeries L (zetaSeq n) v‖ ^ 2 ∂ν = 0) :
    ∀ᵐ u ∂ν, ∀ ζ : ℂ, transferSymbolSeries L ζ u = transferSymbolSeries L ζ v := by
  have hn : ∀ n : ℕ, ∀ᵐ u ∂ν, transferSymbolSeries L (zetaSeq n) u = transferSymbolSeries L (zetaSeq n) v :=
    fun n => ae_transfer_eq_of_integral_zero L (zetaSeq n) _ ν M hM (h0 n)
  filter_upwards [ae_all_iff.2 hn] with u hu ζ
  exact congrFun (eq_of_entire_of_seq (entire_transferSymbolSeries L u) (entire_transferSymbolSeries L v)
    zetaSeq_tendsto zetaSeq_ne hu) ζ

/-- Q1-009 `τ_ζ = Δ(-ζ/2)`: equality of all transfer symbols is equality of the discriminants at every `λ`
(`Δ_u(λ) = τ_{-2λ}(u)`). -/
theorem discriminant_eq_of_transfer_eq (u v : Lp ℂ 2 (volume : Measure (AddCircle L)))
    (h : ∀ ζ : ℂ, transferSymbolSeries L ζ u = transferSymbolSeries L ζ v) (lam : ℂ) :
    periodRawDiscriminant L u lam = periodRawDiscriminant L v lam := by
  have hl : -(-2 * lam) / 2 = lam := by ring
  have h1 := transferSymbolSeries_eq_rawDiscriminant L (-2 * lam) u
  have h2 := transferSymbolSeries_eq_rawDiscriminant L (-2 * lam) v
  rw [hl] at h1 h2
  rw [← h1, ← h2]
  exact h _

end LiebLiniger.FixedPeriod.Quantum.LLFPQ3005
