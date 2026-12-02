import LiebLiniger.FixedPeriod.Conditional.Nls004G13a
import LiebLiniger.FixedPeriod.Conditional.Nls004G28Carriers
import NlsGge.Birkhoff.F11Claim38d

/-! G20 A: the actual physical coefficient embedding, for every real order.
The domain has G13's transported topology, not the L² subspace topology.
Reflection converts F u n = -û(-n) back to the physical Fourier coefficients;
the G28 equivalence retains the physical 2π frequency multiplier.
Support only. No G19 convergence is claimed here.
Reuse: pinned imported NLS closure 5f82a1b1c9ff8f6569756bbc4e8d9dca0a573775,
G13a and G28Carriers on task base ee9532d8; Mathlib d13f23b (Apache-2.0).
-/
set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional.Nls004
open NlsGge.Pilot NlsGge.Birkhoff NlsGge.Sobolev38
open LiebLiniger.FixedPeriod.Quantum MeasureTheory
variable {lo up : ℝ}
local instance g20EmbeddingUnitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance g20EmbeddingTopology (b : ℝ) (d : BoundedCoefficients lo up) (s : ℝ) :
    TopologicalSpace (PhysicalGeomE b d s) := physicalGeomTopology b d s

/-- The actual physical Fourier coefficients in the frozen real Sobolev carrier. -/
def embedEToHr (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up) (s r : ℝ)
    (u : PhysicalGeomE b d s) : PhysicalHr 1 r :=
  (physicalHrOneToSobolevHilbert r).symm
    (ofCarrier38 r (reflCF11_38 r (geomIota b hb d s r (physicalGeomToE b d s u))))

theorem continuous_embedEToHr (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s r : ℝ) :
    Continuous (embedEToHr b hb d s r) :=
  (physicalHrOneToSobolevHilbert r).symm.continuous.comp
    ((continuous_ofCarrier38 r).comp ((continuous_reflCF11_38 r).comp
      ((continuous_geomIota b hb d s r).comp continuous_induced_dom)))

private theorem cast_lp_coe {A : Type*} [MeasurableSpace A]
    {μ ν : Measure A} (h : μ = ν) (u : Lp ℂ 2 μ) :
    ⇑(h ▸ u : Lp ℂ 2 ν) = ⇑u := by
  subst ν
  rfl

theorem embedEToHr_coefficient (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s r : ℝ) (u : PhysicalGeomE b d s) (n : ℤ) :
    (embedEToHr b hb d s r u : ℤ → ℂ) n = physicalFourier u.val n := by
  rw [embedEToHr, physicalHrOneToSobolevHilbert_symm_apply]
  change carrierCoe38 r (reflCF11_38 r
    (geomIota b hb d s r (physicalGeomToE b d s u))) n = _
  rw [carrierCoe38_reflCF11_38, geomIota_coordinates]
  exact (physicalFourier_eq_neg_fourierSeq38 u.val n).symm

theorem embedEToHr_periodCoefficient (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s r : ℝ) (u : PhysicalGeomE b d s) (n : ℤ) :
    (embedEToHr b hb d s r u : ℤ → ℂ) n = periodFourierCoefficient 1
      (periodOne_volume_eq_haar.symm ▸ u.val :
        Lp ℂ 2 (volume : Measure (AddCircle (1 : ℝ)))) n := by
  calc
    _ = physicalFourier u.val n := embedEToHr_coefficient b hb d s r u n
    _ = physicalFourier
        (periodOne_volume_eq_haar.symm ▸ u.val :
          Lp ℂ 2 (volume : Measure (AddCircle (1 : ℝ)))) n :=
      congrArg (fun f => physicalFourier f n)
        (cast_lp_coe (μ := spatialMeasure) (ν := volume) periodOne_volume_eq_haar.symm u.val).symm
    _ = _ := (periodFourierCoefficient_one _ n).symm

/-- The frozen volume-based synthesis, explicitly cast to NLS's period-one Haar L². -/
def geomHrPhysicalSynthesis (r : ℝ) (hr : 0 ≤ r) (x : PhysicalHr 1 r) : PhysicalL2 :=
  ((show (volume : Measure (AddCircle (1 : ℝ))) = spatialMeasure from periodOne_volume_eq_haar) ▸
    physicalHrSynthesis 1 r hr x : Lp ℂ 2 spatialMeasure)

theorem physicalHrSynthesis_embedEToHr (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s r : ℝ) (hr : 0 ≤ r) (u : PhysicalGeomE b d s) :
    geomHrPhysicalSynthesis r hr (embedEToHr b hb d s r u) = u.val := by
  apply fourierSeq38_injective
  funext n
  have h := physicalHrSynthesis_coefficient 1 r hr (embedEToHr b hb d s r u) (-n)
  rw [embedEToHr_coefficient, periodFourierCoefficient_one] at h
  rw [fourierSeq38_apply, fourierSeq38_apply]
  apply congrArg Neg.neg
  have hc : ⇑(geomHrPhysicalSynthesis r hr (embedEToHr b hb d s r u)) =
      ⇑(physicalHrSynthesis 1 r hr (embedEToHr b hb d s r u)) :=
    cast_lp_coe (μ := volume) (ν := spatialMeasure)
      (show (volume : Measure (AddCircle (1 : ℝ))) = spatialMeasure from periodOne_volume_eq_haar) _
  exact (congrArg (fun f => physicalFourier f (-n)) hc).trans h

end LiebLiniger.FixedPeriod.Conditional.Nls004
