import NlsGge.Signed.FourierPartitionBoundSchurPlane
import NlsGge.Signed.Retained.GapBirkhoffBridge

/-! CP7 FP-13 item (3): `UnitEnergyLower` from the plane-field spectral convexity inequality.

The Schur tail energy `∑_{n∈S} a_n e^{-C₁R⁴/n²} |q_n|²` is bounded by `∑_{n∈S} a_n · action(-n)` through the last clause
of `physical_schur_estimates`; the action is `‖physicalBirkhoff u n‖²` (production IN-BIRKHOFF, via
`selected_physicalBirkhoff_action_eq_actualGapAction`); the remaining input is the plane-field spectral convexity
inequality `PlaneSpectralLower` (spectral-convexity bridge for plane fields, see the status notes). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory NlsGge.Schur NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.GKDefinitionDesign
namespace NlsGge.Signed.Periodic
open CP7PhysicalPeriodProbe NlsGge.Hierarchy.Positive

theorem tailQ_psiE_eq (N : ℕ) (S : Finset ℤ) (hS : S ⊆ Finset.Icc (-(N : ℤ)) (N : ℤ)) (c : ℤ → ℝ)
    (y : ModeIdx N → ℝ) :
    tailQ N S c (psiE N S y) =
      ∑ n ∈ S, c n * ‖actualSchurQnCanonical38 n (embE N y, actualH1Conj38 (embE N y))‖ ^ 2 := by
  classical
  unfold tailQ
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  have hterm : ∀ i : ↥(Finset.Icc (-(N : ℤ)) (N : ℤ)),
      ((if i.1 ∈ S then c i.1 * psiE N S y (i, true) ^ 2 else 0) +
        (if i.1 ∈ S then c i.1 * psiE N S y (i, false) ^ 2 else 0)) =
      if i.1 ∈ S then c i.1 * ‖actualSchurQnCanonical38 i.1 (embE N y, actualH1Conj38 (embE N y))‖ ^ 2 else 0 := by
    intro i
    by_cases hi : i.1 ∈ S
    · simp only [if_pos hi]
      have hw : ∀ b, psiE N S y (i, b) = schurComp b (actualSchurQnCanonical38 i.1 (embE N y, actualH1Conj38 (embE N y))) := by
        intro b
        unfold psiE
        rw [coordsE_apply, schurMap_apply, if_pos hi]
      rw [hw, hw, Complex.sq_norm, Complex.normSq_apply]
      simp only [schurComp]
      simp
      ring
    · simp [hi]
  rw [Finset.sum_congr rfl (fun i _ => hterm i)]
  rw [Finset.sum_coe_sort (Finset.Icc (-(N : ℤ)) (N : ℤ))
    (fun n => if n ∈ S then c n * ‖actualSchurQnCanonical38 n (embE N y, actualH1Conj38 (embE N y))‖ ^ 2 else 0)]
  rw [← Finset.sum_filter]
  congr 1
  ext n
  simp only [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨hS h, h⟩⟩

/-- **Plane-field spectral convexity input** for a unit-period reference `s` with symbol `S = evenSeries s`:
for every Fourier-plane field `embE N y` (finite Fourier support, hence in every Sobolev space), the Birkhoff action sum
`∑_n S(2 n π) ‖Φ(u)_n‖²` is summable and bounded by the unit plane energy `∑_j s_j Q_j(u)`.
This is the exact consequence of `convex_symbol_spectral_inequality_*_from_actual_birkhoff` combined with the charge
series identity `E_s(u) = (2/π) ∫ S(2l) v_u(l) dl`; it is NOT supplied by the bridge for generic plane fields. -/
def PlaneSpectralLower (s : ℕ → ℝ) : Prop :=
  ∀ (N : ℕ) (y : ModeIdx N → ℝ),
    Summable (fun n : ℤ => evenSeries s (2 * ((n : ℝ) * Real.pi)) *
      ‖physicalBirkhoff (physicalH1ComplexCarrierToL2Actual22 (embE N y)) n‖ ^ 2) ∧
    (∑' n : ℤ, evenSeries s (2 * ((n : ℝ) * Real.pi)) *
      ‖physicalBirkhoff (physicalH1ComplexCarrierToL2Actual22 (embE N y)) n‖ ^ 2) ≤
      unitPlaneEnergy s N (realToPlane N y)

theorem unitEnergyLower_of_planeSpectralLower (p : ℝ) (s : ℕ → ℝ) (hpos : ∀ r, 0 ≤ evenSeries s r)
    (h : PlaneSpectralLower s) : UnitEnergyLower p s := by
  classical
  obtain ⟨C, hC, hB⟩ := physical_schur_estimates
  refine ⟨C, C, 0, hC.le, hC.le, le_rfl, fun R hR M N hM y hy => ?_⟩
  rw [tailQ_psiE_eq N (tailSet M N) (tailSet_subset M N)]
  simp only [zero_mul, neg_zero, Real.exp_zero, one_mul]
  set v : SchurH1 := embE N y with hv
  obtain ⟨hsum, hle⟩ := h N y
  set u := physicalH1ComplexCarrierToL2Actual22 v with hu
  set g : ℤ → ℝ := fun m => evenSeries s (2 * ((m : ℝ) * Real.pi)) * ‖physicalBirkhoff u m‖ ^ 2 with hg
  have hg0 : ∀ m, 0 ≤ g m := fun m => mul_nonneg (hpos _) (sq_nonneg _)
  have hR3 : R ^ 3 ≤ R ^ 6 := pow_le_pow_right₀ hR (by norm_num)
  have hterm : ∀ n ∈ tailSet M N,
      Real.exp (-(C * R ^ 4 / (n : ℝ) ^ 2)) * evenSeries s (2 * Real.pi * n) *
        ‖actualSchurQnCanonical38 n (v, actualH1Conj38 v)‖ ^ 2 ≤ g (-n) := by
    intro n hn
    have habs : (M : ℝ) < |(n : ℝ)| := tailSet_abs_gt M N n hn
    have hCn : C * R ^ 3 ≤ |(n : ℝ)| := by
      have : C * R ^ 3 ≤ C * R ^ 6 := mul_le_mul_of_nonneg_left hR3 hC.le
      linarith
    have hest := (hB R hR n hCn).2 v hy.le
    have hact := (hest.2.2.2.2.2)
    have hid := selected_physicalBirkhoff_action_eq_actualGapAction u (-n)
    rw [← sq_abs (n : ℝ)]
    have hnn : (2 * ((((-n : ℤ)) : ℝ) * Real.pi)) = -(2 * Real.pi * n) := by push_cast; ring
    have hga : g (-n) = evenSeries s (2 * Real.pi * n) * actualGapActionAllE02_38 u (-n) := by
      simp only [hg, hnn, evenSeries_even, hid]
    rw [hga, mul_right_comm, mul_comm (Real.exp _ * _)]
    exact mul_le_mul_of_nonneg_left hact (hpos _)
  calc ∑ n ∈ tailSet M N, (fun n : ℤ => Real.exp (-(C * R ^ 4 / (n : ℝ) ^ 2)) * evenSeries s (2 * Real.pi * n)) n *
          ‖actualSchurQnCanonical38 n (v, actualH1Conj38 v)‖ ^ 2
      ≤ ∑ n ∈ tailSet M N, g (-n) := by
        refine Finset.sum_le_sum fun n hn => ?_
        exact hterm n hn
    _ = ∑ m ∈ (tailSet M N).image (fun n : ℤ => -n), g m := by
        rw [Finset.sum_image (fun a _ b _ hab => neg_injective hab)]
    _ ≤ ∑' m, g m := hsum.sum_le_tsum _ (fun m _ => hg0 m)
    _ ≤ _ := hle

/-- **FP-13, conditional only on the plane-field spectral convexity input `PlaneSpectralLower`** (the approved FP-13
conclusion, unchanged). `PlaneSpectralLower` is the sole remaining hypothesis; it is the IN-BIRKHOFF-based bridge
(`convex_symbol_spectral_inequality_*_from_actual_birkhoff`) specialised to plane fields, plus the charge-series/height
identity and finite-gap approximation premises. -/
theorem fourier_partition_upper_bound_of_planeSpectralLower (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ)
    (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L)
    (hP : ∀ b' : ℝ, 0 < b' → ∀ s : ℕ → ℝ, IsConvexReference p b' s → PlaneSpectralLower s) :
    (∃ C : ℝ, ∀ N : ℕ, ∃ hE : EnergySummable σ L N, rawCanonical σ L N hE < ⊤ ∧
        relativeFourierPartition σ σ L N hE ≤ C) ∧
    (∀ (k : ℕ) (B η : ℝ), IsConvexReferenceWith p b σ B η → ∀ ε : ℝ, 0 < ε → ε ≤ η / 2 →
      (∃ C : ℝ, ∀ N : ℕ, ∃ hE : EnergySummable (decreaseCoeff p b σ k ε) L N,
        rawCanonical (decreaseCoeff p b σ k ε) L N hE < ⊤ ∧
        relativeFourierPartition (decreaseCoeff p b σ k ε) (decreaseCoeff p b σ k ε) L N hE ≤ C) ∧
      (∃ C : ℝ, ∀ N : ℕ, ∃ hE : EnergySummable (decreaseCoeff p b σ k ε) L N,
        rawCanonical (decreaseCoeff p b σ k ε) L N hE < ⊤ ∧
        relativeFourierPartition (decreaseCoeff p b σ k ε) σ L N hE ≤ C)) :=
  fourier_partition_upper_bound_of_energy p b hp hb σ hσ L hL fun b' hb' s hs =>
    unitEnergyLower_of_planeSpectralLower p s (fun r => (IsConvexReference.evenSeries_pos (by linarith) hs r).le)
      (hP b' hb' s hs)

#print axioms fourier_partition_upper_bound_of_planeSpectralLower

end NlsGge.Signed.Periodic
