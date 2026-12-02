/-
CONDITIONAL `LLFP-Q1-022` (support-only, not rooted, no ledger credit; providers EXT-BIRKHOFF / NLS-UNIT stay OPEN):
"Exponentiate the logarithmic products".  Frozen source
`handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex` l.967-978 (label `fld:eq:taueigen`, parent
`fld:lem:transferlimit`): uniformly on every compact subset of `C \ R`, `t_{eps,E}(zeta) -> 2 cos(L zeta/2 - C_E(zeta))`.

Carrier identification.  `t_{eps,E}(zeta)` is `LLFPTransferEigenvalue D.L eps (D.roots eps h) zeta` (the accepted source scalar of
`fld:eq:taueigen`, the eigenvalue on the Bethe vector of the occupation configuration of `D`; the same `D.roots eps h = k_a^eps` and the same
`quantumRootMeasure D eps = eps * sum_a delta_{k_a^eps}` as in Q1-020 / Q1-021 / S3-035); junk value `0` for `eps <= 0`.  The two logarithmic sums
are Q1-019 `transferLogSum eps (D.roots eps h) zeta negative` over `Fin (D.count eps)`, with `eps * N_eps = D.quantumMass eps <= D.mass = M`.
`C_E = cauchyTransform (reflectedGapMeasure D.L u_E)` exactly as in Q1-021.  The contract-free analytic core is `Q1022Core`; here it is
applied to the Cauchy sums `cauchyTransform (quantumRootMeasure D eps) zeta = sum_a eps/(zeta - k_a^eps)`, whose uniform convergence is Q1-021.
`LLFPQ1022_of_weak` is the contract-free "if the root measures converge weakly" form.
-/
import LiebLiniger.FixedPeriod.Conditional.Q1021Conditional
import LiebLiniger.FixedPeriod.Conditional.Q1022Core

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set Filter
open NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.Birkhoff
open LiebLiniger.FixedPeriod LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open LiebLiniger.FixedPeriod.CellAveragingCandidate LiebLiniger.FixedPeriod.PhysicalQuantiles
open scoped Topology ENNReal BoundedContinuousFunction

section Objects

/-- `t_{eps,E}(zeta)`: the source Bethe transfer eigenvalue (`fld:eq:taueigen`) for the ordered roots `k_a^eps = D.roots eps _` of the
occupation configuration of `D`; junk value `0` for `eps <= 0`, where no roots exist. -/
def quantumTransferEigenvalue (D : Actions) (ε : ℝ) (ζ : ℂ) : ℂ :=
  if h : 0 < ε then LLFPTransferEigenvalue D.L ε (D.roots ε h) ζ else 0

theorem quantumTransferEigenvalue_of_pos (D : Actions) {ε : ℝ} (hε : 0 < ε) (ζ : ℂ) :
    quantumTransferEigenvalue D ε ζ = LLFPTransferEigenvalue D.L ε (D.roots ε hε) ζ := by
  simp only [quantumTransferEigenvalue, hε, dite_true]

/-- The Cauchy transform of the quantum root measure is the empirical Cauchy sum of ALL roots: `C_eps(zeta) = sum_a eps/(zeta - k_a^eps)`. -/
theorem cauchyTransform_quantumRootMeasure_eq (D : Actions) {ε : ℝ} (hε : 0 < ε) {ζ : ℂ} (hz : ζ.im ≠ 0) :
    cauchyTransform (quantumRootMeasure D ε) ζ = transferCauchySum ε (D.roots ε hε) ζ := by
  have h := integral_quantumRootMeasure D hε (cauchyKernel ζ hz)
  simp only [cauchyKernel_apply] at h
  unfold cauchyTransform
  rw [h, Complex.real_smul, transferCauchySum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [div_eq_mul_inv]

/-- `eps * N_eps <= M = D.mass` for every `eps > 0`. -/
theorem count_mul_le_mass (D : Actions) {ε : ℝ} (hε : 0 < ε) : ε * (D.count ε : ℝ) ≤ D.mass := by
  rw [← D.quantumMass_eq]; exact D.quantumMass_le hε

/-- A compact subset of `{Im != 0}` has a uniform lower bound `eta > 0` for `|Im|`. -/
theorem exists_eta_of_compact {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ {z : ℂ | z.im ≠ 0}) :
    ∃ η : ℝ, 0 < η ∧ ∀ z ∈ K, η ≤ |z.im| := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  · obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hne
      (f := fun z : ℂ => |z.im|) (continuous_abs.comp Complex.continuous_im).continuousOn
    exact ⟨|z₀.im|, abs_pos.2 (hKU hz₀), fun z hz => hmin hz⟩

end Objects

section Headline

variable (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- **`LLFP-Q1-022`, uniform form on a compact `K` with `|Im| >= eta` (no contract).**  If `mu_eps -> nu` weakly as `eps -> 0+`, then
`t_{eps,E}(zeta) -> 2 cos(L zeta/2 - C_nu(zeta))` uniformly on every compact `K` with `|Im zeta| >= eta > 0` on `K`. -/
theorem LLFPQ1022_uniformOn_of_weak (D : Actions) {ν : FiniteMeasure ℝ}
    (hweak : Tendsto (quantumRootFiniteMeasure D) (𝓝[>] (0 : ℝ)) (𝓝 ν)) {η : ℝ} (hη : 0 < η)
    {K : Set ℂ} (hK : IsCompact K) (hKη : ∀ z ∈ K, η ≤ |z.im|) :
    TendstoUniformlyOn (fun (e : ℝ) (z : ℂ) => quantumTransferEigenvalue D e z)
      (fun z => 2 * Complex.cos ((D.L : ℂ) * z / 2 - cauchyTransform (ν : Measure ℝ) z))
      (𝓝[>] (0 : ℝ)) K := by
  have hC := (LLFPQ1021_of_weak D hweak).1 η hη K hK hKη
  let k : ∀ e : ℝ, Fin (D.count e) → ℝ := fun e => if h : 0 < e then D.roots e h else fun _ => 0
  have hk : ∀ {e : ℝ} (he : 0 < e), k e = D.roots e he := fun {e} he => by simp only [k, he, dite_true]
  have hmass : ∀ᶠ e in 𝓝[>] (0 : ℝ), e * (D.count e : ℝ) ≤ D.mass := by
    filter_upwards [self_mem_nhdsWithin] with e he
    exact count_mul_le_mass D he
  have hC' : TendstoUniformlyOn (fun e z => transferCauchySum e (k e) z) (cauchyTransform (ν : Measure ℝ))
      (𝓝[>] (0 : ℝ)) K := by
    refine hC.congr ?_
    filter_upwards [self_mem_nhdsWithin] with e he z hz
    have he' : 0 < e := he
    have hz' : z.im ≠ 0 := by
      have := hKη z hz
      intro h0
      rw [h0, abs_zero] at this
      exact absurd this (not_le.2 hη)
    beta_reduce
    rw [cauchyTransform_quantumRootMeasure_eq D he' hz', hk he']
  have hcore := transferEigenvalue_tendstoUniformlyOn_core D.L D.mass η hη k hK hKη hmass hC'
  refine hcore.congr ?_
  filter_upwards [self_mem_nhdsWithin] with e he z hz
  have he' : 0 < e := he
  beta_reduce
  rw [quantumTransferEigenvalue_of_pos D he', hk he']

/-- **`LLFP-Q1-022`, record "if" form (no contract).**  If `mu_eps -> nu` weakly as `eps -> 0+`, then `t_{eps,E} -> 2 cos(L zeta/2 - C_nu)`
uniformly on every compact subset of `C \ R` (locally uniformly on `{Im != 0}`). -/
theorem LLFPQ1022_of_weak (D : Actions) {ν : FiniteMeasure ℝ}
    (hweak : Tendsto (quantumRootFiniteMeasure D) (𝓝[>] (0 : ℝ)) (𝓝 ν)) :
    (∀ K : Set ℂ, IsCompact K → K ⊆ {z : ℂ | z.im ≠ 0} →
      TendstoUniformlyOn (fun (e : ℝ) (z : ℂ) => quantumTransferEigenvalue D e z)
        (fun z => 2 * Complex.cos ((D.L : ℂ) * z / 2 - cauchyTransform (ν : Measure ℝ) z))
        (𝓝[>] (0 : ℝ)) K) ∧
    TendstoLocallyUniformlyOn (fun (e : ℝ) (z : ℂ) => quantumTransferEigenvalue D e z)
      (fun z => 2 * Complex.cos ((D.L : ℂ) * z / 2 - cauchyTransform (ν : Measure ℝ) z))
      (𝓝[>] (0 : ℝ)) {z : ℂ | z.im ≠ 0} := by
  have h1 : ∀ K : Set ℂ, IsCompact K → K ⊆ {z : ℂ | z.im ≠ 0} →
      TendstoUniformlyOn (fun (e : ℝ) (z : ℂ) => quantumTransferEigenvalue D e z)
        (fun z => 2 * Complex.cos ((D.L : ℂ) * z / 2 - cauchyTransform (ν : Measure ℝ) z))
        (𝓝[>] (0 : ℝ)) K := by
    intro K hK hKU
    obtain ⟨η, hη, hKη⟩ := exists_eta_of_compact hK hKU
    exact LLFPQ1022_uniformOn_of_weak D hweak hη hK hKη
  refine ⟨h1, ?_⟩
  exact (tendstoLocallyUniformlyOn_iff_forall_isCompact
    (isOpen_ne_fun Complex.continuous_im continuous_const)).2 fun K hKU hK => h1 K hK hKU

/-- **`LLFP-Q1-022` (headline), CONDITIONAL on `LLFP-EXT-BIRKHOFF`** (only through `hB`, exactly as S3-035 / Q1-020 / Q1-021; fields really
used: BK5 `sobolev`, BK6 `action`; no new field).  For every admissible `E` (`D : Actions`, `M = D.mass`, `M = 0` included) and every phase choice
`theta`, with `sigma_E = reflectedGapMeasure D.L u_E` (`u_E = Phi_L^{-1}(z)`, `|z_{-m}|^2 = E_m`) and `C_E(zeta) = int (zeta - r)^(-1) d sigma_E`:
the transfer eigenvalue `t_{eps,E}(zeta) = e^{-i zeta L/2} prod_a (1 + i eps/(zeta - k_a)) + e^{i zeta L/2} prod_a (1 - i eps/(zeta - k_a))`
tends to `2 cos(L zeta/2 - C_E(zeta))` as `eps -> 0+`, uniformly on every compact subset of `C \ R` (locally uniformly on `{Im != 0}`). -/
theorem LLFPQ1022_conditional (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (θ : ℤ → ℝ) :
    TendstoLocallyUniformlyOn (fun (e : ℝ) (z : ℂ) => quantumTransferEigenvalue D e z)
      (fun z => 2 * Complex.cos ((D.L : ℂ) * z / 2 -
        cauchyTransform (reflectedGapMeasure D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ)) z))
      (𝓝[>] (0 : ℝ)) {z : ℂ | z.im ≠ 0} := by
  obtain ⟨ν, hν, hT⟩ := LLFPS3035_conditional Φ D hB θ
  have h := (LLFPQ1022_of_weak D hT).2
  rw [hν] at h
  exact h

/-- The same, in the explicit "uniformly on every compact subset of `C \ R`" form. -/
theorem LLFPQ1022_conditional_compact (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (θ : ℤ → ℝ)
    {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ {z : ℂ | z.im ≠ 0}) :
    TendstoUniformlyOn (fun (e : ℝ) (z : ℂ) => quantumTransferEigenvalue D e z)
      (fun z => 2 * Complex.cos ((D.L : ℂ) * z / 2 -
        cauchyTransform (reflectedGapMeasure D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ)) z))
      (𝓝[>] (0 : ℝ)) K :=
  ((tendstoLocallyUniformlyOn_iff_forall_isCompact
    (isOpen_ne_fun Complex.continuous_im continuous_const)).1 (LLFPQ1022_conditional Φ D hB θ)) K hKU hK

end Headline

end LiebLiniger.FixedPeriod.Conditional
