import NlsGge.InfiniteVolume.Moments.MO13Base
import NlsGge.Signed.ExtensivePartitionLowerBound
import NlsGge.Signed.FixedChargeRoot
import NlsGge.InfiniteVolume.Moments.ReferenceReservesFP04Partial

/-! MO-13 (sonnet-b author, PROPOSED production module, unreviewed): the two internal Props derived from FP04Statement, FP06Statement and the production FP-12; no FP-14. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open NlsGge.Hierarchy.Positive NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Signed.Periodic.FiniteGap
open NlsGge.Signed.Periodic.FixedChargeRoot
open scoped ENNReal

namespace NlsGge.InfiniteVolume.Moments.MO13Reserves
/-- Uniqueness of the finite-gap limit (any exhaustion). -/
theorem FGLimit_unique {τ : ℕ → ℝ} {L : ℝ} {hL : 0 < L} {Z Z' : ℝ}
    (hE : ∀ Λ, FiniteGapEnergySummable τ L hL Λ) (h : FGLimit τ L hL Z) (h' : FGLimit τ L hL Z') :
    Z = Z' := by
  let Λs : ℕ → Finset ℤ := fun N => Finset.Icc (-(N : ℤ)) N
  have hmono : Monotone Λs := by
    intro n m hnm
    apply Finset.Icc_subset_Icc <;> omega
  have hexh : ∀ n : ℤ, ∃ k, n ∈ Λs k := by
    intro n
    exact ⟨n.natAbs, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  exact tendsto_nhds_unique (h Λs hmono hexh (fun k => hE (Λs k)))
    (h' Λs hmono hexh (fun k => hE (Λs k)))

/-- The common cutoff-removed normalizer: finite-gap and Fourier relative partitions have ONE limit
`Z = ∫ e^{-R} dΓ` (FP-04 and FP-06 witnesses identified through the injective coefficient map). -/
theorem common_Z (hFP04 : FP04Statement) (hFP06 : FP06Statement) (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (σ : ℕ → ℝ) (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L) :
    ∃ Z : ℝ, 0 < Z ∧ Z ≤ 1 ∧ (∀ Λ, FiniteGapEnergySummable σ L hL Λ) ∧ FGLimit σ L hL Z ∧
      ∀ (hE : ∀ N, CP7FP11Probe.FourierEnergySummable σ L hL N)
        (hpos : ∀ N, 0 < CP7FP11Probe.fourierPartition σ L hL N (hE N))
        (hfin : ∀ N, CP7FP11Probe.fourierPartition σ L hL N (hE N) < ⊤),
        Tendsto (fun N => (CP7FP11Probe.fourierPartition σ L hL N (hE N)).toReal /
          ∏ n ∈ CP7FP11Probe.modes N, Real.pi / evenSeries σ (physicalFrequency L n))
          atTop (𝓝 Z) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨s, hs1, hs2⟩ := exists_between (show (1 / 2 : ℝ) < 1 - 1 / p by
    have : 1 / p < 1 / 2 := (div_lt_div_iff₀ hp0 (by norm_num : (0 : ℝ) < 2)).mpr (by linarith)
    linarith)
  have hFact : Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ) := ⟨IsConvexReference.evenSeries_pos hp0 hσ⟩
  obtain ⟨Γ, ℓ, Ψ, hΓp, hΓm, hℓ, hΨm, hΨc, hR4, hi4, hZ4, he4, hN4, hg4, hlim4, c4, hc4, hfl4⟩ :=
    hFP04 p b hp hb σ hσ L hL s hs1 hs2
  obtain ⟨Γ', ℓ', Ψ', hΓp', hΓm', hℓ', hΨm', hΨc', hR6, hi6, hZ6, hsum6, hg6, he6, hlim6,
      f, hfm, hfpos, hfint, hfNint, hfL1, hμf, hac1, hac2⟩ := hFP06 p b hp hb σ hσ L hL s hs1 hs2
  have hemb := NlsGge.Probability.measurableEmbedding_cmPhysicalCoefficients (evenSeries σ) L s
  have hΓeq : Γ' = Γ := hemb.map_injective (hΓm'.trans hΓm.symm)
  subst hΓeq
  have hℓeq : ℓ' = ℓ := ContinuousLinearMap.ext fun x =>
    lp.ext (funext fun n => (hℓ' x n).trans (hℓ x n).symm)
  subst hℓeq
  have hEG : ∀ Λ, FiniteGapEnergySummable σ L hL Λ := fun Λ => (hg4 Λ).choose
  refine ⟨_, hZ4.2.1, hZ4.2.2, hEG, ?_, ?_⟩
  · intro Λs hmono hexh hE
    choose eg heg using fun k => (he4 (Λs k)).1
    have hpos : ∀ k, 0 < finiteGapPartition σ L hL (Λs k) (hE k) := fun k => (hg4 (Λs k)).choose_spec.1
    have hfin : ∀ k, finiteGapPartition σ L hL (Λs k) (hE k) < ⊤ := fun k => (hg4 (Λs k)).choose_spec.2
    exact (hlim4 Λs hmono hexh hE hpos hfin eg heg).1
  · intro hE hpos hfin
    choose e he using he6
    obtain ⟨hrel, -, -⟩ := hlim6 hE hpos hfin e he
    exact hrel

/-- `MO13FourierSameZ` from the two named inputs `FP04Statement`, `FP06Statement`. -/
theorem fourierSameZ_of_FP04_FP06 (hFP04 : FP04Statement) (hFP06 : FP06Statement) :
    MO13FourierSameZ := by
  intro p b hp hb τ hτ L hL Z hZ hE hpos hfin
  obtain ⟨Zc, -, -, hEG, hFGc, hFc⟩ := common_Z hFP04 hFP06 p b hp hb τ hτ L hL
  have hZeq : Z = Zc := FGLimit_unique hEG hZ hFGc
  rw [hZeq]
  exact hFc hE hpos hfin

/-- `MO13ExtensiveLower` from `FP04Statement` and the approved FP-12 statement (named, for every margin). -/
theorem extLower_of_FP04_FP12 (hFP04 : FP04Statement)
    (hFP12 : ∀ (p b B η : ℝ) (hp : 2 < p) (hb : 0 < b) (hB : 0 < B) (hη : 0 < η),
      CP7FP12Probe.ExtensiveReferencePartitionLowerStmt p b B η hp hb hB hη) :
    MO13ExtensiveLower := by
  intro p b hp hb τ hτ
  obtain ⟨B, η, hW⟩ := hτ
  have hτ : IsConvexReference p b τ := ⟨B, η, hW⟩
  obtain ⟨C, hC, -, h2⟩ := hFP12 p b B η hp hb hW.1 hW.2.1
  refine ⟨C, hC, fun L hL Z hZ => ?_⟩
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hp0 : 0 < p := by linarith
  obtain ⟨s, hs1, hs2⟩ := exists_between (show (1 / 2 : ℝ) < 1 - 1 / p by
    have : 1 / p < 1 / 2 := (div_lt_div_iff₀ hp0 (by norm_num : (0 : ℝ) < 2)).mpr (by linarith)
    linarith)
  have hFact : Fact (∀ ξ : ℝ, 0 < evenSeries τ ξ) := ⟨IsConvexReference.evenSeries_pos hp0 hτ⟩
  obtain ⟨Γ, ℓ, Ψ, hΓp, hΓm, hℓ, hΨm, hΨc, hR4, hi4, hZ4, he4, hN4, hg4, hlim4, c4, hc4, hfl4⟩ :=
    hFP04 p b hp hb τ hτ L hL0 s hs1 hs2
  obtain ⟨Γ', ℓ', Ψ', hΓp', hΓm', hℓ', hΨm', hΨc', hR', hi', hlo, hhi⟩ :=
    h2 τ hW L hL s hs1 hs2
  have hemb := NlsGge.Probability.measurableEmbedding_cmPhysicalCoefficients (evenSeries τ) L s
  have hΓeq : Γ' = Γ := hemb.map_injective (hΓm'.trans hΓm.symm)
  subst hΓeq
  have hℓeq : ℓ' = ℓ := ContinuousLinearMap.ext fun x =>
    lp.ext (funext fun n => (hℓ' x n).trans (hℓ x n).symm)
  subst hℓeq
  have hEG : ∀ Λ, FiniteGapEnergySummable τ L hL0 Λ := fun Λ => (hg4 Λ).choose
  have key : ∃ Z4 : ℝ, FGLimit τ L hL0 Z4 ∧ Real.exp (-(C * L)) ≤ Z4 := by
    refine ⟨_, ?_, hlo⟩
    intro Λs hmono hexh hE
    choose eg heg using fun k => (he4 (Λs k)).1
    have hpos : ∀ k, 0 < finiteGapPartition τ L hL0 (Λs k) (hE k) := fun k => (hg4 (Λs k)).choose_spec.1
    have hfin : ∀ k, finiteGapPartition τ L hL0 (Λs k) (hE k) < ⊤ := fun k => (hg4 (Λs k)).choose_spec.2
    exact (hlim4 Λs hmono hexh hE hpos hfin eg heg).1
  obtain ⟨Z4, hFG4, hlo4⟩ := key
  rw [FGLimit_unique hEG hZ hFG4]
  exact hlo4

/-- The FP-12 named claim `FP06ReferenceLimitClaim` (FP-04 prefix + FP-06 embeddings and relative-normalizer limit)
from `FP04Statement` and `FP06Statement`: the witnesses `Γ, ℓ` of the two statements coincide. -/
theorem claim_of_FP04_FP06 (hFP04 : FP04Statement) (hFP06 : FP06Statement) (p b : ℝ) (hp : 2 < p)
    (hb : 0 < b) (σ : ℕ → ℝ) (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L) (s : ℝ)
    (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p) :
    CP7FP12Probe.FP06ReferenceLimitClaim p b hp hb σ hσ L hL s hs1 hs2 := by
  have hp0 : 0 < p := by linarith
  have hFact : Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ) := ⟨IsConvexReference.evenSeries_pos hp0 hσ⟩
  obtain ⟨Γ, ℓ, Ψ, hΓp, hΓm, hℓ, hΨm, hΨc, hR4, hi4, hZ4, he4, hN4, hg4, hlim4, c4, hc4, hfl4⟩ :=
    hFP04 p b hp hb σ hσ L hL s hs1 hs2
  obtain ⟨Γ', ℓ', Ψ', hΓp', hΓm', hℓ', hΨm', hΨc', hR6, hi6, hZ6, hsum6, hg6, he6, hlim6,
      f, hfm, hfpos, hfint, hfNint, hfL1, hμf, hac1, hac2⟩ := hFP06 p b hp hb σ hσ L hL s hs1 hs2
  have hemb := NlsGge.Probability.measurableEmbedding_cmPhysicalCoefficients (evenSeries σ) L s
  have hΓeq : Γ' = Γ := hemb.map_injective (hΓm'.trans hΓm.symm)
  subst hΓeq
  have hℓeq : ℓ' = ℓ := ContinuousLinearMap.ext fun x =>
    lp.ext (funext fun n => (hℓ' x n).trans (hℓ x n).symm)
  subst hℓeq
  exact ⟨_, _, _, hΓp, hΓm, hℓ, hΨm, hΨc, hR4, hi4, hZ4, he6,
    fun hE hpos hfin e he => (hlim6 hE hpos hfin e he).1⟩

/-- The approved FP-12 statement for every margin, from `FP04Statement` + `FP06Statement`, via the production
`extensive_reference_partition_lower_of_claim`. -/
theorem fp12_of_FP04_FP06 (hFP04 : FP04Statement) (hFP06 : FP06Statement) :
    ∀ (p b B η : ℝ) (hp : 2 < p) (hb : 0 < b) (hB : 0 < B) (hη : 0 < η),
      CP7FP12Probe.ExtensiveReferencePartitionLowerStmt p b B η hp hb hB hη :=
  fun p b B η hp hb hB hη =>
    CP7FP12Probe.extensive_reference_partition_lower_of_claim p b B η hp hb hB hη
      (fun σ hσ L hL s hs1 hs2 =>
        claim_of_FP04_FP06 hFP04 hFP06 p b hp hb σ ⟨B, η, hσ⟩ L (lt_of_lt_of_le zero_lt_one hL) s hs1 hs2)


end NlsGge.InfiniteVolume.Moments.MO13Reserves

