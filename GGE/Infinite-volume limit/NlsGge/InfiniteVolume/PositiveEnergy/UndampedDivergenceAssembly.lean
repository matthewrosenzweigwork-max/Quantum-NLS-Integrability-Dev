import NlsGge.InfiniteVolume.PositiveEnergy.UndampedDivergenceTransfer
import NlsGge.InfiniteVolume.PositiveEnergy.UndampedDivergenceMeasurable

/-!
# MO-06 conditional assembly (signed worker; NOT the certified MO-06)


which is precisely the last conjunct of the approved MO-17 command

`L` and every fixed `x`, the finite completed jet sums `Y J` of the actual physical Gaussian tend
to infinity almost surely.  Once MO-17 is certified, MO-06 is this theorem with `hTrace` discharged.
Depends on DEF-GAUSSIAN-CLASS admission (`LocallyGaussianAC`).
-/

set_option autoImplicit false

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

noncomputable section

namespace NlsGge.InfiniteVolume.PositiveEnergy

open NlsGge.Specification NlsGge.Signed NlsGge.Signed.Periodic

theorem completed_pointwise_energy_divergence_of_trace
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : IsConvexReference p b sc)
    (β : ℕ → ℝ) (_hβ : IsAdmissible p b β)
    (P : Measure SmoothLocal) [IsProbabilityMeasure P]
    (hP : LocallyGaussianAC p b hp hb sc hsc P)
    -- the last conjunct of MO-17 `physicalGaussian_completed_jet_trace`
    (hTrace : ∀ (L : ℝ) (hL : 0 < L) (x : ℝ),
      ∀ᵐ u ∂(physicalGaussianLaw p b hp hb sc hsc L hL),
        Tendsto (fun J : ℕ => ∑ j ∈ Finset.range (J + 1),
          factorialWeight p b j * ‖iteratedDeriv j u.val.toFun x‖ ^ 2) atTop atTop) :
    (∀ x : ℝ, ∀ᵐ u ∂P, energy p 0 b u x = ⊤) ∧
    (∃ E : Set SmoothLocal, MeasurableSet E ∧ P E = 1 ∧
      ∀ u ∈ E, ∀ᵐ x ∂(volume : Measure ℝ), energy p 0 b u x = ⊤) ∧
    ((∃ c : ℝ, 0 < c ∧ ∃ J₁ : ℕ, ∀ j : ℕ, J₁ ≤ j → c * factorialWeight p b j ≤ |β j|) →
      (∀ (J₀ : ℕ) (x : ℝ), ∀ᵐ u ∂P, absoluteEnergy β 0 J₀ u x = ⊤) ∧
      (∃ E : Set SmoothLocal, MeasurableSet E ∧ P E = 1 ∧
        ∀ u ∈ E, ∀ J₀ : ℕ, ∀ᵐ x ∂(volume : Measure ℝ), absoluteEnergy β 0 J₀ u x = ⊤)) := by
  have h1 : ∀ x : ℝ, ∀ᵐ u ∂P, energy p 0 b u x = ⊤ := by
    intro x
    have hG : ∀ (T : ℝ) (hT : 0 < T),
        ∀ᵐ u ∂(physicalGaussianLaw p b hp hb sc hsc T hT), derivSum p 0 b u.val.toFun x = ⊤ := by
      intro T hT
      filter_upwards [hTrace T hT x] with u hu
      exact tsum_eq_top_of_tendsto_partial hb (fun j => ‖iteratedDeriv j u.val.toFun x‖ ^ 2)
        hu (fun j => by positivity)
    filter_upwards [ae_derivSum_top_of_locallyGaussianAC p b hp hb sc hsc P hP x hG] with v hv
    exact energy_eq_top_of_derivSum_eq_top hp le_rfl hb v x hv
  refine ⟨h1, ?_, ?_⟩
  · obtain ⟨E, hE, hPE, hEx⟩ := exists_full_event_ae_slice (ι := Unit) P
      (q := fun _ v x => energy p 0 b v x = ⊤)
      (fun _ => measurableSet_energy_eq_top p 0 b) (fun _ x => h1 x)
    exact ⟨E, hE, hPE, fun u hu => hEx u hu ()⟩
  · rintro ⟨c, hc, J₁, hcJ⟩
    have h3 : ∀ (J₀ : ℕ) (x : ℝ), ∀ᵐ u ∂P, absoluteEnergy β 0 J₀ u x = ⊤ := by
      intro J₀ x
      filter_upwards [h1 x] with v hv
      exact absoluteEnergy_eq_top_of_energy_eq_top β hc hcJ J₀ v x hv
    refine ⟨h3, ?_⟩
    exact exists_full_event_ae_slice (ι := ℕ) P
      (q := fun J₀ v x => absoluteEnergy β 0 J₀ v x = ⊤)
      (fun J₀ => measurableSet_absoluteEnergy_eq_top β 0 J₀) h3

end NlsGge.InfiniteVolume.PositiveEnergy
