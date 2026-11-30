import NlsGge.Signed.IdentificationDefinitions
import NlsGge.Signed.EnsembleTransportMain
import NlsGge.Signed.Convexification

/-!
# FP-01 clauses 1 and 1b: positive finite Fourier and finite-gap normalizers (hard-chain, round 40)

Dependency-independent parts of `thm:FP-01`:
* `modeEquiv`, `fourierSynthesis_piCongr`, `fourierPartition_eq_rawCanonical`: FP-01's Fourier coordinates
  `{n // n ∈ [-N,N]} → ℂ` and FP-02's `Plane N = Fin (2N+1) → ℂ` (mode `i ↦ i − N`) are related by the
  measure-preserving coordinate relabelling; the syntheses agree, so the convergence domains and the partition
  integrals agree (`lintegral` against product planar Lebesgue measure).
* `admissible_eq_convex_add_poly`: IN-CONVEXIFICATION (`exists_convex_reference`, certified) writes an admissible `β`
  as `σ + P`, `σ = physicalCorrection β a₀ a₂` a convex reference, `P = −a₀ − a₂ r²` finitely supported.
* `fourier_normalizers` (clause 1), `finiteGap_normalizers` (clause 1b): FP-02 (`full_energy_partitions`, built)
  parts (c), (c′) applied to that decomposition.
-/

set_option autoImplicit false
open MeasureTheory
open NlsGge.Hierarchy.Positive NlsGge.Signed NlsGge.InfiniteVolume
open scoped ENNReal

namespace NlsGge.Signed.Periodic.CP7FP01Probe

open NlsGge.Signed.Periodic.CP7PhysicalPeriodProbe

noncomputable section

/-- `Fin (2N+1) ≃ [-N, N]`, `i ↦ i − N` -/
def modeEquiv (N : ℕ) : Fin (2 * N + 1) ≃ {n : ℤ // n ∈ fourierModes N} where
  toFun i := ⟨mode N i, by
    have := i.2; unfold mode fourierModes; simp only [Finset.mem_Icc]; omega⟩
  invFun n := ⟨(n.1 + N).toNat, by
    have := n.2; unfold fourierModes at this; simp only [Finset.mem_Icc] at this; omega⟩
  left_inv i := by apply Fin.ext; simp only [mode]; omega
  right_inv n := by
    apply Subtype.ext
    have := n.2; unfold fourierModes at this; simp only [Finset.mem_Icc] at this
    simp only [mode]; omega

/-- the coordinate relabelling `Plane N → FourierCoordinates N` -/
def planeToCoords (N : ℕ) : (Fin (2 * N + 1) → ℂ) ≃ᵐ FourierCoordinates N :=
  MeasurableEquiv.piCongrLeft (fun _ => ℂ) (modeEquiv N)

theorem planeToCoords_apply (N : ℕ) (z : Fin (2 * N + 1) → ℂ) (i : Fin (2 * N + 1)) :
    planeToCoords N z (modeEquiv N i) = z i := by
  unfold planeToCoords
  exact Equiv.piCongrLeft_apply_apply (fun _ => ℂ) (modeEquiv N) z i

theorem measurePreserving_planeToCoords (N : ℕ) :
    MeasurePreserving (planeToCoords N) volume volume :=
  measurePreserving_piCongrLeft (fun _ => (volume : Measure ℂ)) (modeEquiv N)

theorem fourierSynthesis_planeToCoords (L : ℝ) (N : ℕ) (z : Fin (2 * N + 1) → ℂ) :
    fourierSynthesis L N (planeToCoords N z) = planeField L N z := by
  funext x
  unfold fourierSynthesis planeField
  rw [← Equiv.sum_comp (modeEquiv N), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [planeToCoords_apply]
  unfold fourierTerm
  have harg : Complex.I * ((NlsGge.InfiniteVolume.freq L ((modeEquiv N i : {n : ℤ // n ∈ fourierModes N}) : ℤ) : ℝ) : ℂ)
      * (x : ℂ) = ((physicalFrequency L (mode N i) * x : ℝ) : ℂ) * Complex.I := by
    have : NlsGge.InfiniteVolume.freq L ((modeEquiv N i : {n : ℤ // n ∈ fourierModes N}) : ℤ) =
        physicalFrequency L (mode N i) := rfl
    rw [this]; push_cast; ring
  rw [harg]
  ring

theorem fourierEnergySummable_of_energySummable (β : ℕ → ℝ) (L : ℝ) (N : ℕ)
    (hE : EnergySummable β L N) : FourierEnergySummable β L N := by
  intro w
  have hw : w = planeToCoords N ((planeToCoords N).symm w) := ((planeToCoords N).apply_symm_apply w).symm
  unfold HasChargeEnergy
  rw [hw, fourierSynthesis_planeToCoords]
  exact hE _

theorem fourierPartition_eq_rawCanonical (β : ℕ → ℝ) (L : ℝ) (N : ℕ)
    (hE : EnergySummable β L N) (hE' : FourierEnergySummable β L N) :
    fourierPartition β L N hE' = rawCanonical β L N hE := by
  unfold fourierPartition rawCanonical
  rw [← (measurePreserving_planeToCoords N).lintegral_comp_emb (planeToCoords N).measurableEmbedding]
  refine lintegral_congr fun z => ?_
  unfold fourierDensity fullEnergy chargeEnergy
  rw [fourierSynthesis_planeToCoords]

/-- IN-CONVEXIFICATION: `β = σ + P`, `σ` a convex reference, `P` finitely supported. -/
theorem admissible_eq_convex_add_poly {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {β : ℕ → ℝ}
    (hβ : IsAdmissible p b β) :
    ∃ (σ : ℕ → ℝ) (_ : IsConvexReference p b σ) (P : ℕ →₀ ℝ), (fun j => σ j + P j) = β := by
  obtain ⟨B, κ, R, hadm⟩ := hβ
  obtain ⟨a₀, a₂, η, -, -, -, hW, -⟩ := exists_convex_reference hp hb hadm
  refine ⟨physicalCorrection β a₀ a₂, ⟨_, _, hW⟩, Finsupp.single 0 (-a₀) + Finsupp.single 1 (-a₂), ?_⟩
  funext j
  simp only [physicalCorrection, Finsupp.add_apply, Finsupp.single_apply]
  rcases j with _ | _ | j <;> simp

/-- **FP-01 clause 1**: every finite Fourier normalizer is a genuine positive finite number. -/
theorem fourier_normalizers (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (hβ : IsAdmissible p b β)
    (L : ℝ) (hL : 0 < L) :
    ∃ (hE : ∀ N : ℕ, FourierEnergySummable β L N),
      ∀ N : ℕ, 0 < fourierPartition β L N (hE N) ∧ fourierPartition β L N (hE N) < ⊤ := by
  obtain ⟨σ, hσ, P, hβeq⟩ := admissible_eq_convex_add_poly hp hb hβ
  have h := full_energy_partitions p b hp hb σ hσ P L hL
  dsimp only at h
  rw [hβeq] at h
  obtain ⟨-, -, -, -, hc, -, -⟩ := h
  choose hE0 hE0p using hc
  refine ⟨fun N => fourierEnergySummable_of_energySummable β L N (hE0 N), fun N => ?_⟩
  rw [fourierPartition_eq_rawCanonical β L N (hE0 N)]
  exact hE0p N

/-- **FP-01 clause 1b**: every finite-gap normalizer is a genuine positive finite number. -/
theorem finiteGap_normalizers (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (hβ : IsAdmissible p b β)
    (L : ℝ) (hL : 0 < L) :
    ∀ Λ : Finset ℤ, ∃ hE : FiniteGap.FiniteGapEnergySummable β L hL Λ,
      0 < FiniteGap.finiteGapPartition β L hL Λ hE ∧ FiniteGap.finiteGapPartition β L hL Λ hE < ⊤ := by
  obtain ⟨σ, hσ, P, hβeq⟩ := admissible_eq_convex_add_poly hp hb hβ
  have h := full_energy_partitions p b hp hb σ hσ P L hL
  dsimp only at h
  rw [hβeq] at h
  exact h.2.2.2.2.2.2

end

end NlsGge.Signed.Periodic.CP7FP01Probe
