import NlsGge.Signed.PeriodicGaussian
import NlsGge.Hierarchy.Positive.Definitions
import NlsGge.ThirdConsultation.G6.SobolevBirkhoff
import NlsGge.ThirdConsultation.Sobolev.Round5
import NlsGge.ThirdConsultation.G6.BirkhoffBasic
import NlsGge.InfiniteVolume.Hierarchy.PeriodicNormalFormIdentification
import NlsGge.Signed.PhysicalPeriodIdentities

/-!
`NlsGge.InfiniteVolume.Hierarchy.periodic_charges_depend_on_actions`.  CP7 hard-chain round 33.
Statement (with its three literal transport definitions) VERBATIM from the approved probe

Terra r33 STATEMENT_APPROVED + ROUTE_REVIEW_PASS); the probe's own `periodUnitize` copy is referenced fully qualified (`CP7NormalFormProbe.periodUnitize`) because nls's
`NlsGge.Signed.Periodic.periodUnitize` (identical body) is now in scope; the elaborated statement is unchanged. Proof imports the built
`NlsGge.InfiniteVolume.Hierarchy.PeriodicNormalFormIdentification` (hard-chain) and `NlsGge.Signed.PhysicalPeriodIdentities` (nls). -/

/-!

`NlsGge.InfiniteVolume.Hierarchy.periodic_charges_depend_on_actions`, module `NlsGge/InfiniteVolume/Hierarchy/PeriodicNormalForm.lean`.

r27 revision: NO off-domain fallback definitions.  The former `unitChargeH`/`chargeTransform` (zero fallbacks off `H^m`,
`physicalSobolevRecover` else-branch, scaling identity used as a definition) are REMOVED.  The transform `z ↦ Q_{2j,L}(Φ_L⁻¹ z)`
on `h^m` is now an existentially provided functional `F m`, CHARACTERIZED as the source does: it equals the actual charge
`periodCharge j L u` (DEF-GRADED-CHARGES, genuine smooth `L`-periodic fields) at the coordinates `z = Φ_L(u)` of every smooth
field, and it is the UNIQUE continuous functional on `h^m` with that property (Φ_L(smooth) is dense), so no value of `F m` is
invented.  Only literal transport definitions remain (byte copies of the IN-PHYSICAL-PERIOD probe, used only under `0 < L`):
`periodUnitize`, `unitL2`, `physicalPhi`.
-/
set_option autoImplicit false
open NlsGge.Pilot NlsGge.GKDefinitionDesign NlsGge.Sobolev38 NlsGge.Birkhoff
open NlsGge.Signed.Periodic
open scoped ContDiff
noncomputable section

namespace NlsGge.InfiniteVolume.Hierarchy.CP7NormalFormProbe

/-- Literal copy of IN-PHYSICAL-PERIOD `periodUnitize`: `v(y) = L u(L y)`, period one. -/
def periodUnitize (L : ℝ) (u : SmoothPeriodic L) : SmoothPeriodic 1 :=
  ⟨NlsGge.InfiniteVolume.SmoothField.ofContDiff
    (fun y => (L : ℂ) * u.val.toFun (L * y))
    (contDiff_const.mul ((smoothPeriodic_contDiff L u).comp
      (contDiff_const.mul contDiff_id))), by
    intro y
    change (L : ℂ) * u.val.toFun (L * (y + 1)) = (L : ℂ) * u.val.toFun (L * y)
    rw [mul_add, mul_one, u.property (L * y)]⟩

/-- Literal copy of IN-PHYSICAL-PERIOD `unitL2`: the actual L² class of `L u(L ·)` (normalized Haar). -/
def unitL2 (L : ℝ) (u : SmoothPeriodic L) : PhysicalL2 :=
  ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (smoothCircle 1 (CP7NormalFormProbe.periodUnitize L u))

/-- Literal copy of IN-PHYSICAL-PERIOD `physicalPhi`: the transported SAME Birkhoff map `Φ_L`. -/
def physicalPhi (L : ℝ) (u : SmoothPeriodic L) (n : ℤ) : ℂ :=
  (Real.sqrt L : ℂ)⁻¹ * physicalBirkhoff (unitL2 L u) n

end NlsGge.InfiniteVolume.Hierarchy.CP7NormalFormProbe

namespace NlsGge.InfiniteVolume.Hierarchy
open CP7NormalFormProbe

/--
threshold `m₀` and functionals `F m : h^m → ℝ` (the transforms `z ↦ Q_{2j,L}(Φ_L⁻¹ z)`) such that for every `m ≥ m₀`:
(i) the SAME transported chart `Φ_L` sends every smooth `L`-periodic field into `h^m`;
(ii) `F m (Φ_L u) = Q_{2j,L}(u)` for every smooth `L`-periodic `u` (one chart for every `j`);
(iii) `F m` is the unique continuous functional on `h^m` with (ii) (source characterization, no invented values);
(iv) `F m` is real-analytic on `h^m`;
(v) `F m` depends only on the actions `|z_n|²` (equivalently: invariant under coordinatewise phase rotations);
(vi) the maps at different Sobolev orders agree on common elements. -/
theorem periodic_charges_depend_on_actions :
    ∀ (L : ℝ), 0 < L → ∀ j : ℕ, ∃ m₀ : ℕ, ∃ F : (m : ℕ) → SobolevCarrier38 (m : ℝ) → ℝ,
      ∀ m : ℕ, m₀ ≤ m →
        (∀ u : SmoothPeriodic L, ∃ z : SobolevCarrier38 (m : ℝ),
          (sequenceSobolevEmbed m z : ℤ → ℂ) = physicalPhi L u) ∧
        (∀ (u : SmoothPeriodic L) (z : SobolevCarrier38 (m : ℝ)),
          (sequenceSobolevEmbed m z : ℤ → ℂ) = physicalPhi L u →
            F m z = NlsGge.Hierarchy.Positive.periodCharge j L u.val.toFun) ∧
        (∀ G : SobolevCarrier38 (m : ℝ) → ℝ, Continuous G →
          (∀ (u : SmoothPeriodic L) (z : SobolevCarrier38 (m : ℝ)),
            (sequenceSobolevEmbed m z : ℤ → ℂ) = physicalPhi L u →
              G z = NlsGge.Hierarchy.Positive.periodCharge j L u.val.toFun) →
          G = F m) ∧
        AnalyticOnNhd ℝ (F m) Set.univ ∧
        (∀ z w : SobolevCarrier38 (m : ℝ),
          (∀ n : ℤ, ‖sequenceSobolevEmbed m z n‖ = ‖sequenceSobolevEmbed m w n‖) →
            F m z = F m w) ∧
        (∀ m' : ℕ, m ≤ m' → ∀ (z : SobolevCarrier38 (m : ℝ)) (z' : SobolevCarrier38 (m' : ℝ)),
          sequenceSobolevEmbed m' z' = sequenceSobolevEmbed m z → F m' z' = F m z) := by
  intro L hL j
  refine ⟨j + 1, fun m => NlsGge.InfiniteVolume.Hierarchy.NormalFormIdentification.chargeTransform L j m,
    fun m hm => ?_⟩
  have hm1 : 1 ≤ m := by omega
  have hjm : j ≤ m := by omega
  -- (ii) on smooth fields, via unit-level identification and the checked charge scaling
  have hii : ∀ (u : SmoothPeriodic L) (z : SobolevCarrier38 (m : ℝ)),
      (sequenceSobolevEmbed m z : ℤ → ℂ) = physicalPhi L u →
        NlsGge.InfiniteVolume.Hierarchy.NormalFormIdentification.chargeTransform L j m z =
          NlsGge.Hierarchy.Positive.periodCharge j L u.val.toFun := by
    intro u z hz
    rw [NlsGge.InfiniteVolume.Hierarchy.NormalFormIdentification.chargeTransform_smooth_unit L hL j m hm1 hjm
      (CP7NormalFormProbe.periodUnitize L u) z hz]
    have hsc := (NlsGge.Signed.Periodic.periodCharge_unit_scaling L hL u.val.toFun
      (smoothPeriodic_contDiff L u) j).2.2
    change (L ^ (2 * j + 1))⁻¹ * NlsGge.Hierarchy.Positive.periodCharge j 1
      (fun y => (L : ℂ) * u.val.toFun (L * y)) = _
    rw [hsc, inv_mul_cancel_left₀ (pow_ne_zero _ hL.ne')]
  refine ⟨?_, hii, ?_, NlsGge.InfiniteVolume.Hierarchy.NormalFormIdentification.chargeTransform_analytic L j m hjm,
    NlsGge.InfiniteVolume.Hierarchy.NormalFormIdentification.chargeTransform_action L j m hm1 hjm,
    fun m' hmm z z' h => NlsGge.InfiniteVolume.Hierarchy.NormalFormIdentification.chargeTransform_cross
      L j m m' hm1 hmm hjm z z' h⟩
  · -- (i) Φ_L(smooth) ⊆ h^m
    intro u
    set w := unitL2 L u
    have hw : w = NlsGge.HierarchyRiccati.Core.smoothL2_38 (CP7NormalFormProbe.periodUnitize L u).val.toFun
        (smoothPeriodic_contDiff 1 (CP7NormalFormProbe.periodUnitize L u)) (CP7NormalFormProbe.periodUnitize L u).property :=
      NlsGge.InfiniteVolume.Hierarchy.NormalFormBridge.toLp_smoothCircle_one_eq_smoothL2 _
    obtain ⟨x, hx⟩ := NlsGge.HierarchyRiccati.Core.riccatiSmoothPeriodic_hasSobolevCarrierWithExactFourierCoefficientsRecovery30
      m (CP7NormalFormProbe.periodUnitize L u).val.toFun (smoothPeriodic_contDiff 1 (CP7NormalFormProbe.periodUnitize L u)) (CP7NormalFormProbe.periodUnitize L u).property
    have hSS : SobolevSquareSummable (m : ℝ) (physicalFourier w) := by
      have hmem := (show WeightedHilbert (sobolevModeWeight (m : ℝ)) from x).2
      have h2 : (fun n => physicalFourier w n) ∈ NlsGge.Birkhoff.seqSobolev38 (m : ℝ) := by
        have : (show WeightedHilbert (sobolevModeWeight (m : ℝ)) from x).val = fun n => physicalFourier w n := by
          funext n; rw [hx n, hw]; rfl
        rw [← this]; exact hmem
      exact (NlsGge.Birkhoff.mem_seqSobolev38_iff _ _).1 h2
    obtain ⟨v, hv⟩ := NlsGge.ThirdConsultation.KST.KST065S.exists_recover m w
      ((NlsGge.Birkhoff.fourierSeq38_mem_iff (m : ℝ) w).2 hSS)
    have hΦ := ((birkhoffSobolev_inverse_compatible_all m).2.2.1 v).1
    rw [hv] at hΦ
    have hsm : (fun n => (Real.sqrt L : ℂ)⁻¹ * physicalBirkhoff w n) ∈ NlsGge.Birkhoff.seqSobolev38 (m : ℝ) := by
      have := (NlsGge.Birkhoff.seqSobolev38 (m : ℝ))
      exact (weightedSubmodule (sobolevModeWeight (m : ℝ))).smul_mem ((Real.sqrt L : ℂ)⁻¹) hΦ
    refine ⟨NlsGge.Birkhoff.carrierMk38 (m : ℝ) _ hsm, ?_⟩
    rw [sequenceSobolevEmbed_coe, NlsGge.Birkhoff.carrierCoe38_mk]
    rfl
  · -- (iii) uniqueness among continuous functionals with (ii)
    intro G hG hGii
    refine NlsGge.InfiniteVolume.Hierarchy.NormalFormIdentification.eq_of_agree_finite_support m G _ hG
      (NlsGge.InfiniteVolume.Hierarchy.NormalFormIdentification.chargeTransform_continuous L j m hjm) ?_
    intro z hfin
    obtain ⟨u, hu⟩ := NlsGge.InfiniteVolume.Hierarchy.NormalFormIdentification.exists_chart_of_finite_support
      L hL m z hfin
    have hz : (sequenceSobolevEmbed m z : ℤ → ℂ) = physicalPhi L u := hu (CP7NormalFormProbe.periodUnitize L u) (fun y => rfl)
    rw [hGii u z hz]
    exact (hii u z hz).symm

end NlsGge.InfiniteVolume.Hierarchy
