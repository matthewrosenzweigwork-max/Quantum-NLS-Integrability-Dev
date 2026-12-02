import LiebLiniger.FixedPeriod.Conditional.Nls004G30Wrapper
import LiebLiniger.FixedPeriod.Conditional.Nls004G26Enn
import LiebLiniger.FixedPeriod.Conditional.Nls004G26Law
import LiebLiniger.FixedPeriod.Conditional.Nls004G29

/-!
Packet A energy bridges for the strengthened G30 contract (support only).
The period L is positive; c is a raw sequence until hc supplies its positive
bounded class. D is fixed independently of c, and hD binds only its charge and
energy definitions, globally in c. N includes zero and every charge order is
retained. No law-limit, inverse, or Gibbs conclusion is assumed or proved here.
-/

set_option autoImplicit false
noncomputable section

namespace LiebLiniger.FixedPeriod.Conditional.Nls004

open MeasureTheory NlsGge NlsGge.Pilot NlsGge.HierarchyRiccati.Core
open LiebLiniger.FixedPeriod.Conditional.F0007Chain
open LiebLiniger.FixedPeriod.Spectral
open scoped ENNReal BigOperators Topology

/-- Repackage the existing bounds without changing the coefficient sequence. -/
def g30Bounded {c : ℕ → ℝ} (hc : CoefficientBounds c) :
    BoundedCoefficients hc.lower hc.upper :=
  ⟨c, hc.lower_pos, hc.lower_le_upper, fun j => ⟨hc.lower_le j, hc.le_upper j⟩⟩

theorem g30_fourierField_eq (L : ℝ) [Fact (0 < L)] (N : ℕ) (z : FourierPlane N) :
    nls004FourierField L N z = periodFourierFieldL2 L N z := rfl

/-- The global spectral identity precedes all finiteness assumptions. -/
theorem g30_physicalChargeENN_eq (L : ℝ) [Fact (0 < L)] (j : ℕ)
    (u : LLFPPeriodPhysicalL2 L) :
    LLFPB4_physicalChargeENN L j u = QENN L j u := by
  unfold LLFPB4_physicalChargeENN QENN
  simp only [mul_assoc]

theorem g30_physicalCharge_eq (L : ℝ) [Fact (0 < L)] (j : ℕ)
    (u : LLFPPeriodPhysicalL2 L) :
    LLFPB4_physicalCharge L j u = (QENN L j u).toReal := by
  rw [LLFPB4_physicalCharge, g30_physicalChargeENN_eq]

/-- A smooth Fourier representative earns finiteness before its real charge is used. -/
theorem g30_physicalCharge_plane (L : ℝ) [Fact (0 < L)] (N : ℕ)
    (z : FourierPlane N) (j : ℕ) :
    LLFPB4_physicalChargeENN L j (nls004FourierField L N z) ≠ ⊤ ∧
      LLFPB4_physicalCharge L j (nls004FourierField L N z) =
        periodLocalCharge L (planeRealL L N z) j := by
  rw [g30_physicalCharge_eq, g30_physicalChargeENN_eq, g30_fourierField_eq,
    periodFourierFieldL2_eq_smooth]
  exact G25_QENN_finite_toReal L (planeRealL L N z) (contDiff_planeRealL L N z)
    (periodic_planeRealL L Fact.out N z) _
    (smoothPeriodL2_coeFn L _ _ _) j

/-- Equality of the extended energies holds for every raw coefficient sequence. -/
theorem g30_fourierEnergyENN_eq (L : ℝ) [Fact (0 < L)] (c : ℕ → ℝ)
    (N : ℕ) (z : FourierPlane N) :
    LLFPB4_fourierEnergyENN L c N z = EENN L c N z := by
  unfold LLFPB4_fourierEnergyENN EENN
  simp only [g30_physicalChargeENN_eq, g30_fourierField_eq]

theorem g30_fourierEnergy_eq_toReal (L : ℝ) [Fact (0 < L)] (c : ℕ → ℝ)
    (N : ℕ) (z : FourierPlane N) :
    LLFPB4_fourierEnergy L c N z = (EENN L c N z).toReal := by
  rw [LLFPB4_fourierEnergy, g30_fourierEnergyENN_eq]

theorem g30_energy_finite (L : ℝ) [Fact (0 < L)] {c : ℕ → ℝ}
    (hc : CoefficientBounds c) (N : ℕ) (z : FourierPlane N) :
    LLFPB4_fourierEnergyENN L c N z ≠ ⊤ := by
  rw [g30_fourierEnergyENN_eq]
  exact EENN_ne_top hc.lower hc.upper L hc.lower_pos hc.lower_le_upper (g30Bounded hc) N z

/-- This real-energy identity is restricted to the bounded positive class. -/
theorem g30_fourierEnergy_eq_energyL (L : ℝ) [Fact (0 < L)] {c : ℕ → ℝ}
    (hc : CoefficientBounds c) (N : ℕ) (z : FourierPlane N) :
    LLFPB4_fourierEnergy L c N z = energyL L c N z := by
  have _hfinite := g30_energy_finite L hc N z
  rw [g30_fourierEnergy_eq_toReal]
  exact EENN_toReal_eq_energyL hc.lower hc.upper L hc.lower_pos hc.lower_le_upper
    (g30Bounded hc) N z

theorem g30_perturbed_energy_finite (L : ℝ) [Fact (0 < L)] {c : ℕ → ℝ}
    (hc : CoefficientBounds c) :
    ∀ J h t, |t| < nls004PerturbationRadius hc J h →
      ∀ N z, LLFPB4_fourierEnergyENN L
        (chemicalPerturbedCoefficients c J h t) N z ≠ ⊤ := by
  intro J h t ht N z
  obtain ⟨bt, _⟩ := finite_chemical_perturbation_radius c hc J h t ht
  exact g30_energy_finite L bt N z

variable {L : ℝ} [Fact (0 < L)]
variable {D : LLFPNls004UnrealizedObjects L actualPhiEquiv}
variable (hD : LLFPB4_Nls004SourceBindings L actualPhiEquiv D)
variable {c : ℕ → ℝ} (hc : CoefficientBounds c)

include hD hc

theorem g30_data_energy_eq (N : ℕ) (z : FourierPlane N) :
    D.fourierEnergy c N z = energyL L c N z :=
  (hD.2 c N z).trans (g30_fourierEnergy_eq_energyL L hc N z)

theorem g30_energy_hasSum :
    ∀ N z, HasSum (fun j => coefficient c j * D.charge j (nls004FourierField L N z))
      (D.fourierEnergy c N z) := by
  intro N z
  have h := EENN_hasSum hc.lower hc.upper L hc.lower_pos hc.lower_le_upper
    (g30Bounded hc) N z
  rw [EENN_toReal_eq_energyL hc.lower hc.upper L hc.lower_pos hc.lower_le_upper
    (g30Bounded hc) N z] at h
  have hcharge (j : ℕ) : D.charge j (nls004FourierField L N z) =
      periodLocalCharge L (planeRealL L N z) j :=
    (hD.1 j _).trans (g30_physicalCharge_plane L N z j).2
  simpa only [hcharge, g30_data_energy_eq hD hc, g30Bounded] using h

theorem g30_energy_locally_uniform :
    ∀ N, TendstoLocallyUniformly
      (fun K z => ∑ j ∈ Finset.range K,
        coefficient c j * D.charge j (nls004FourierField L N z))
      (D.fourierEnergy c N) Filter.atTop := by
  intro N
  have hL : 0 < L := Fact.out
  let d := scaledBounded L hc.lower hc.upper hL (g30Bounded hc)
  let S : FourierPlane N → FourierPlane N := fun z i => (Real.sqrt L : ℂ) * z i
  have hS : Continuous S := by fun_prop
  have h := (tendstoLocallyUniformly_geomEnergy (hc.lower / L) (hc.upper / L)
    (1 / L) (one_div_pos.mpr hL) d.property.1 d.property.2.1 d N).comp S hS
  have hterm (z : FourierPlane N) (j : ℕ) :
      alpha (1 / L) d.val j * localCharge38 (planeReal N (S z)) j =
        coefficient c j * D.charge j (nls004FourierField L N z) := by
    rw [hD.1, (g30_physicalCharge_plane L N z j).2]
    exact geomEnergyTerm_scale L hL c N z j
  have henergy (z : FourierPlane N) :
      D.fourierEnergy c N z = geomEnergy (1 / L) d.val N (S z) :=
    (g30_data_energy_eq hD hc N z).trans (geomEnergy_scale L hL c N z).symm
  convert h using 1
  · funext K z
    exact Finset.sum_congr rfl (fun j _ => (hterm z j).symm)
  · funext z
    exact henergy z

theorem g30_energy_continuous (N : ℕ) : Continuous (D.fourierEnergy c N) := by
  have hL : 0 < L := Fact.out
  let d := scaledBounded L hc.lower hc.upper hL (g30Bounded hc)
  have h := (continuous_geomEnergy (hc.lower / L) (hc.upper / L) (1 / L)
    (one_div_pos.mpr hL) d.property.1 d.property.2.1 d N).comp
      (show Continuous (fun z : FourierPlane N => fun i => (Real.sqrt L : ℂ) * z i) by fun_prop)
  have heq : D.fourierEnergy c N =
      fun z => geomEnergy (1 / L) d.val N (fun i => (Real.sqrt L : ℂ) * z i) := by
    funext z
    exact (g30_data_energy_eq hD hc N z).trans (geomEnergy_scale L hL c N z).symm
  rw [heq]
  exact h

theorem g30_energy_measurable : ∀ N, Measurable (D.fourierEnergy c N) :=
  fun N => (g30_energy_continuous hD hc N).measurable

theorem g30_density_integrable :
    ∀ N, Integrable (fun z => Real.exp (-D.fourierEnergy c N z)) (planeVolume N) := by
  intro N
  simp_rw [g30_data_energy_eq hD hc]
  exact integrable_exp_neg_energyL L Fact.out (g30Bounded hc) N

theorem g30_rawPartition_eq (N : ℕ) :
    nls004RawPartition D c N = rawZL L c N := by
  unfold nls004RawPartition rawZL
  simp_rw [g30_data_energy_eq hD hc]

theorem g30_relativePartition_eq (N : ℕ) :
    nls004RelativePartition D c N = relativeZL L c N := by
  unfold nls004RelativePartition relativeZL freeZL
  rw [g30_rawPartition_eq hD hc]

theorem g30_fourierPlaneLaw_eq (N : ℕ) :
    nls004FourierPlaneLaw D c N = nuL L c N := by
  unfold nls004FourierPlaneLaw nuL
  simp_rw [g30_data_energy_eq hD hc, g30_rawPartition_eq hD hc]

theorem g30_raw_positive : ∀ N, 0 < nls004RawPartition D c N := by
  intro N
  rw [g30_rawPartition_eq hD hc]
  exact rawZL_pos L Fact.out (g30Bounded hc) N

theorem g30_plane_probability :
    ∀ N, IsProbabilityMeasure (nls004FourierPlaneLaw D c N) := by
  intro N
  rw [g30_fourierPlaneLaw_eq hD hc]
  have hL : 0 < L := Fact.out
  let d := scaledBounded L hc.lower hc.upper hL (g30Bounded hc)
  let S : FourierPlane N → FourierPlane N := fun z i => (Real.sqrt L : ℂ) * z i
  have hS : Measurable S := by fun_prop
  have hprob : IsProbabilityMeasure ((nuL L c N).map S) := by
    change IsProbabilityMeasure ((nuL L (g30Bounded hc).val N).map
      (fun z i => (Real.sqrt L : ℂ) * z i))
    rw [nuL_map_scale L hL (g30Bounded hc) N]
    exact isProbabilityMeasure_nuN (hc.lower / L) (hc.upper / L) (1 / L)
      (one_div_pos.mpr hL) d.property.1 d.property.2.1 d N
  exact (Measure.isProbabilityMeasure_map_iff hS.aemeasurable).mp hprob

end LiebLiniger.FixedPeriod.Conditional.Nls004
