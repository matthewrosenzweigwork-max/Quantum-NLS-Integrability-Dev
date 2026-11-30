import NlsGge.Signed.EnsembleTransportMain
import NlsGge.Signed.PeriodicGaussian

/-! R43 (FP-06 piece 3): the full charge series `∑_j σ_j Q_{2j}(P_N c)` converges for EVERY coefficient
sequence `c : ℤ → ℂ` and every `N`, derived from the proved FP-02 `full_energy_partitions`
(clause (a), `P = 0`) via the exact reindexing `fourierPartial L N c = CP7PhysicalPeriodProbe.planeField L N (c ∘ CP7PhysicalPeriodProbe.mode N)`. -/
set_option autoImplicit false
open MeasureTheory
noncomputable section
namespace NlsGge.Signed.Periodic
open NlsGge.Hierarchy.Positive NlsGge.Signed

theorem fourierPartial_eq_planeField (L : ℝ) (N : ℕ) (c : ℤ → ℂ) :
    fourierPartial L N c = CP7PhysicalPeriodProbe.planeField L N (fun i => c (CP7PhysicalPeriodProbe.mode N i)) := by
  funext x
  unfold fourierPartial CP7PhysicalPeriodProbe.planeField
  congr 1
  refine (Finset.sum_bij (fun i _ => CP7PhysicalPeriodProbe.mode N i) (fun i _ => ?_) (fun i _ j _ h => ?_)
    (fun n hn => ?_) (fun i _ => rfl)).symm
  · simp only [NlsGge.Pilot.symmetricModes, Finset.mem_Icc, CP7PhysicalPeriodProbe.mode]
    omega
  · simp only [CP7PhysicalPeriodProbe.mode] at h
    exact Fin.ext (by omega)
  · simp only [NlsGge.Pilot.symmetricModes, Finset.mem_Icc] at hn
    exact ⟨⟨(n + N).toNat, by omega⟩, Finset.mem_univ _, by simp only [CP7PhysicalPeriodProbe.mode]; omega⟩

theorem charge_series_summable (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ)
    (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L) (N : ℕ) (c : ℤ → ℂ) :
    Summable (fun j : ℕ => σ j * periodCharge j L (fourierPartial L N c)) := by
  have h := (full_energy_partitions p b hp hb σ hσ 0 L hL).2.1 N (fun i => c (CP7PhysicalPeriodProbe.mode N i))
  rw [← fourierPartial_eq_planeField] at h
  simpa using h

end NlsGge.Signed.Periodic
