import NlsGge.Signed.FiniteTiltsCanonical

/-!
# Physical Fourier and finite-gap tilt identification

The canonical law of β+P is the exact normalized physical tilt of the law
of β on EACH finite plane. The full hierarchy is summed before splitting
by the finite correction. No cutoff on charges or inverse-chart assumption.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open NlsGge.Hierarchy.Positive NlsGge.Signed
open scoped ENNReal

namespace NlsGge.Signed.Periodic.FiniteTilts
open CP7FP11Probe

/-- Physical Fourier canonical laws are exact finite polynomial tilts. All
partition/domain hypotheses are the genuine guards of the two actual laws. -/
theorem fourier_canonical_tilt (β : ℕ → ℝ) (P : ℕ →₀ ℝ)
    (L : ℝ) (hL : 0 < L) (N : ℕ)
    (hE : FourierEnergySummable β L hL N)
    (hEP : FourierEnergySummable (fun j => β j + P j) L hL N)
    (hpos : 0 < fourierPartition β L hL N hE)
    (hfin : fourierPartition β L hL N hE < ⊤)
    (hposP : 0 < fourierPartition (fun j => β j + P j) L hL N hEP)
    (hfinP : fourierPartition (fun j => β j + P j) L hL N hEP < ⊤) :
    let μ := fourierLaw β L hL N hE hpos hfin
    let ν := fourierLaw (fun j => β j + P j) L hL N hEP hposP hfinP
    let F := fun u : SmoothPeriodic L =>
      -(∑ j ∈ P.support, P j * periodCharge j L u.val.toFun)
    IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
    Integrable (fun u => Real.exp (F u)) μ ∧
    0 < ∫ u, Real.exp (F u) ∂μ ∧
    (∫ u, Real.exp (F u) ∂μ) =
      (fourierPartition (fun j => β j + P j) L hL N hEP).toReal /
        (fourierPartition β L hL N hE).toReal ∧
    ν = μ.tilted F := by
  apply canonical_tilt volume (fourierChart L hL N)
    (FourierChart.measurable_fourierChart L hL N)
    (fourierEnergy β L hL N hE) (fourierEnergy (fun j => β j + P j) L hL N hEP)
    (FourierChart.measurable_fourierEnergy β L hL N)
    (fun u => -(∑ j ∈ P.support, P j * periodCharge j L u.val.toFun))
    (Finset.measurable_sum P.support (fun j _ =>
      ((FiniteGap.measurable_periodCharge_smoothLocal L j).comp
        measurable_subtype_coe).const_mul (P j))).neg
    _ hpos hfin hposP hfinP
  intro z
  have h := (chargeEnergy_add_finsupp β
    (fun j => periodCharge j L (fourierChart L hL N z).val.toFun) P (hE z)).2
  simpa only [fourierEnergy, chargeEnergy, sub_neg_eq_add] using h

/-- The identical full physical tilt relation on every finite active set,
including the empty set and sets omitting zero. The SAME Phi is used. -/
theorem finiteGap_canonical_tilt (β : ℕ → ℝ) (P : ℕ →₀ ℝ)
    (L : ℝ) (hL : 0 < L) (Λ : Finset ℤ)
    (hE : FiniteGap.FiniteGapEnergySummable β L hL Λ)
    (hEP : FiniteGap.FiniteGapEnergySummable (fun j => β j + P j) L hL Λ)
    (hpos : 0 < FiniteGap.finiteGapPartition β L hL Λ hE)
    (hfin : FiniteGap.finiteGapPartition β L hL Λ hE < ⊤)
    (hposP : 0 < FiniteGap.finiteGapPartition (fun j => β j + P j) L hL Λ hEP)
    (hfinP : FiniteGap.finiteGapPartition (fun j => β j + P j) L hL Λ hEP < ⊤) :
    let μ := FiniteGap.finiteGapLaw β L hL Λ hE hpos hfin
    let ν := FiniteGap.finiteGapLaw (fun j => β j + P j) L hL Λ hEP hposP hfinP
    let F := fun u : SmoothPeriodic L =>
      -(∑ j ∈ P.support, P j * periodCharge j L u.val.toFun)
    IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
    Integrable (fun u => Real.exp (F u)) μ ∧
    0 < ∫ u, Real.exp (F u) ∂μ ∧
    (∫ u, Real.exp (F u) ∂μ) =
      (FiniteGap.finiteGapPartition (fun j => β j + P j) L hL Λ hEP).toReal /
        (FiniteGap.finiteGapPartition β L hL Λ hE).toReal ∧
    ν = μ.tilted F := by
  apply canonical_tilt volume (FiniteGap.finiteGapChart L hL Λ)
    (FiniteGap.measurable_finiteGapChart L hL Λ)
    (FiniteGap.finiteGapEnergy β L hL Λ hE)
    (FiniteGap.finiteGapEnergy (fun j => β j + P j) L hL Λ hEP)
    (FiniteGap.measurable_finiteGapEnergy β L hL Λ hE)
    (fun u => -(∑ j ∈ P.support, P j * periodCharge j L u.val.toFun))
    (Finset.measurable_sum P.support (fun j _ =>
      ((FiniteGap.measurable_periodCharge_smoothLocal L j).comp
        measurable_subtype_coe).const_mul (P j))).neg
    _ hpos hfin hposP hfinP
  intro z
  have h := (chargeEnergy_add_finsupp β
    (fun j => periodCharge j L (FiniteGap.finiteGapChart L hL Λ z).val.toFun) P (hE z)).2
  simpa only [FiniteGap.finiteGapEnergy, sub_neg_eq_add] using h

/-- FP-02 supplies all Fourier guards: every finite real physical polynomial
really defines the canonical law appearing in the exact tilt identity. -/
theorem fourier_tilt_of_reference {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    (σ : ℕ → ℝ) (hσ : IsConvexReference p b σ) (P : ℕ →₀ ℝ)
    (L : ℝ) (hL : 0 < L) (N : ℕ) :
    ∃ (hE : FourierEnergySummable σ L hL N)
      (hEP : FourierEnergySummable (fun j => σ j + P j) L hL N)
      (hpos : 0 < fourierPartition σ L hL N hE)
      (hfin : fourierPartition σ L hL N hE < ⊤)
      (hposP : 0 < fourierPartition (fun j => σ j + P j) L hL N hEP)
      (hfinP : fourierPartition (fun j => σ j + P j) L hL N hEP < ⊤),
    let μ := fourierLaw σ L hL N hE hpos hfin
    let ν := fourierLaw (fun j => σ j + P j) L hL N hEP hposP hfinP
    let F := fun u : SmoothPeriodic L =>
      -(∑ j ∈ P.support, P j * periodCharge j L u.val.toFun)
    IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
    Integrable (fun u => Real.exp (F u)) μ ∧
    0 < ∫ u, Real.exp (F u) ∂μ ∧
    ν = (ENNReal.ofReal (∫ u, Real.exp (F u) ∂μ))⁻¹ •
      μ.withDensity (fun u => ENNReal.ofReal (Real.exp (F u))) := by
  have hbase := NlsGge.InfiniteVolume.Moments.ReferenceReserves.fourier_partition_guards
    hp hb σ hσ 0 L hL N
  simp only [Finsupp.zero_apply, add_zero] at hbase
  obtain ⟨hE, hpos, hfin⟩ := hbase
  obtain ⟨hEP, hposP, hfinP⟩ :=
    NlsGge.InfiniteVolume.Moments.ReferenceReserves.fourier_partition_guards
      hp hb σ hσ P L hL N
  refine ⟨hE, hEP, hpos, hfin, hposP, hfinP, ?_⟩
  have h := fourier_canonical_tilt σ P L hL N hE hEP hpos hfin hposP hfinP
  dsimp only at h ⊢
  let := h.1
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
    h.2.2.2.2.2.trans (tilted_eq_normalized _ _ h.2.2.1)⟩

/-- Every finite-gap corrected law exists with its actual positive finite
normalizer and is the normalized physical tilt of the same reference law. -/
theorem finiteGap_tilt_of_reference {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    (σ : ℕ → ℝ) (hσ : IsConvexReference p b σ) (P : ℕ →₀ ℝ)
    (L : ℝ) (hL : 0 < L) (Λ : Finset ℤ) :
    ∃ (hE : FiniteGap.FiniteGapEnergySummable σ L hL Λ)
      (hEP : FiniteGap.FiniteGapEnergySummable (fun j => σ j + P j) L hL Λ)
      (hpos : 0 < FiniteGap.finiteGapPartition σ L hL Λ hE)
      (hfin : FiniteGap.finiteGapPartition σ L hL Λ hE < ⊤)
      (hposP : 0 < FiniteGap.finiteGapPartition (fun j => σ j + P j) L hL Λ hEP)
      (hfinP : FiniteGap.finiteGapPartition (fun j => σ j + P j) L hL Λ hEP < ⊤),
    let μ := FiniteGap.finiteGapLaw σ L hL Λ hE hpos hfin
    let ν := FiniteGap.finiteGapLaw (fun j => σ j + P j) L hL Λ hEP hposP hfinP
    let F := fun u : SmoothPeriodic L =>
      -(∑ j ∈ P.support, P j * periodCharge j L u.val.toFun)
    IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
    Integrable (fun u => Real.exp (F u)) μ ∧
    0 < ∫ u, Real.exp (F u) ∂μ ∧
    ν = (ENNReal.ofReal (∫ u, Real.exp (F u) ∂μ))⁻¹ •
      μ.withDensity (fun u => ENNReal.ofReal (Real.exp (F u))) := by
  have hbase := NlsGge.InfiniteVolume.Moments.ReferenceReserves.finiteGap_partition_guards
    hp hb σ hσ 0 L hL Λ
  simp only [Finsupp.zero_apply, add_zero] at hbase
  obtain ⟨hE, hpos, hfin⟩ := hbase
  obtain ⟨hEP, hposP, hfinP⟩ :=
    NlsGge.InfiniteVolume.Moments.ReferenceReserves.finiteGap_partition_guards
      hp hb σ hσ P L hL Λ
  refine ⟨hE, hEP, hpos, hfin, hposP, hfinP, ?_⟩
  have h := finiteGap_canonical_tilt σ P L hL Λ hE hEP hpos hfin hposP hfinP
  dsimp only at h ⊢
  let := h.1
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
    h.2.2.2.2.2.trans (tilted_eq_normalized _ _ h.2.2.1)⟩

end NlsGge.Signed.Periodic.FiniteTilts
