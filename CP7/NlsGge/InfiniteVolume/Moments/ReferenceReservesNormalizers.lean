import NlsGge.Signed.FiniteTiltsPhysical

/-!
# Same-reference relative normalizers of physical finite tilts

Both full partitions are divided by the SAME proper-complex Gaussian product.
The exact finite identity and its scalar limiting consequence do not establish
any unproved reference normalizer limit or extensive partition bound.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open NlsGge.Hierarchy.Positive NlsGge.Signed NlsGge.Signed.Periodic
open scoped ENNReal

namespace NlsGge.InfiniteVolume.Moments.ReferenceReserves
open CP7FP11Probe

/-- Dividing the two genuine finite Fourier partitions by one common free
partition preserves the exact tilt normalizer identity. -/
theorem fourier_same_reference_partition_identity
    (β τ : ℕ → ℝ) (P : ℕ →₀ ℝ) (hτ : ∀ r : ℝ, 0 < evenSeries τ r)
    (L : ℝ) (hL : 0 < L) (N : ℕ)
    (hE : FourierEnergySummable β L hL N)
    (hEP : FourierEnergySummable (fun j => β j + P j) L hL N)
    (hpos : 0 < fourierPartition β L hL N hE)
    (hfin : fourierPartition β L hL N hE < ⊤)
    (hposP : 0 < fourierPartition (fun j => β j + P j) L hL N hEP)
    (hfinP : fourierPartition (fun j => β j + P j) L hL N hEP < ⊤) :
    let G := ∏ n ∈ modes N, Real.pi / evenSeries τ (physicalFrequency L n)
    let μ := fourierLaw β L hL N hE hpos hfin
    let F := fun u : SmoothPeriodic L =>
      -(∑ j ∈ P.support, P j * periodCharge j L u.val.toFun)
    Integrable (fun u => Real.exp (F u)) μ ∧
      0 < (fourierPartition β L hL N hE).toReal / G ∧
      (fourierPartition (fun j => β j + P j) L hL N hEP).toReal / G =
        ((fourierPartition β L hL N hE).toReal / G) *
          ∫ u, Real.exp (F u) ∂μ := by
  intro G μ F
  have h := FiniteTilts.fourier_canonical_tilt β P L hL N hE hEP hpos hfin hposP hfinP
  have hZ : 0 < (fourierPartition β L hL N hE).toReal :=
    ENNReal.toReal_pos hpos.ne' hfin.ne
  have hG : 0 < G := Finset.prod_pos (fun n _ => div_pos Real.pi_pos (hτ _))
  refine ⟨h.2.2.1, div_pos hZ hG, ?_⟩
  rw [h.2.2.2.2.1]
  field_simp [hZ.ne', hG.ne']

/-- The same formula for every finite active set, retaining empty sets and
zero modes. The Gaussian product belongs to τ on BOTH sides. -/
theorem finiteGap_same_reference_partition_identity
    (β τ : ℕ → ℝ) (P : ℕ →₀ ℝ) (hτ : ∀ r : ℝ, 0 < evenSeries τ r)
    (L : ℝ) (hL : 0 < L) (Λ : Finset ℤ)
    (hE : FiniteGap.FiniteGapEnergySummable β L hL Λ)
    (hEP : FiniteGap.FiniteGapEnergySummable (fun j => β j + P j) L hL Λ)
    (hpos : 0 < FiniteGap.finiteGapPartition β L hL Λ hE)
    (hfin : FiniteGap.finiteGapPartition β L hL Λ hE < ⊤)
    (hposP : 0 < FiniteGap.finiteGapPartition (fun j => β j + P j) L hL Λ hEP)
    (hfinP : FiniteGap.finiteGapPartition (fun j => β j + P j) L hL Λ hEP < ⊤) :
    let G := ∏ n ∈ Λ, Real.pi / evenSeries τ (physicalFrequency L n)
    let μ := FiniteGap.finiteGapLaw β L hL Λ hE hpos hfin
    let F := fun u : SmoothPeriodic L =>
      -(∑ j ∈ P.support, P j * periodCharge j L u.val.toFun)
    Integrable (fun u => Real.exp (F u)) μ ∧
      0 < (FiniteGap.finiteGapPartition β L hL Λ hE).toReal / G ∧
      (FiniteGap.finiteGapPartition (fun j => β j + P j) L hL Λ hEP).toReal / G =
        ((FiniteGap.finiteGapPartition β L hL Λ hE).toReal / G) *
          ∫ u, Real.exp (F u) ∂μ := by
  intro G μ F
  have h := FiniteTilts.finiteGap_canonical_tilt β P L hL Λ hE hEP hpos hfin hposP hfinP
  have hZ : 0 < (FiniteGap.finiteGapPartition β L hL Λ hE).toReal :=
    ENNReal.toReal_pos hpos.ne' hfin.ne
  have hG : 0 < G := Finset.prod_pos (fun n _ => div_pos Real.pi_pos (hτ _))
  refine ⟨h.2.2.1, div_pos hZ hG, ?_⟩
  rw [h.2.2.2.2.1]
  field_simp [hZ.ne', hG.ne']

/-- Given the actual base Fourier relative-normalizer limit and the actual
reference tilt-expectation limit, the corrected SAME-reference normalizer
converges to their product. No corrected limit is assumed. -/
theorem fourier_same_reference_normalizer_tendsto
    (β τ : ℕ → ℝ) (P : ℕ →₀ ℝ) (hτ : ∀ r : ℝ, 0 < evenSeries τ r)
    (L : ℝ) (hL : 0 < L)
    (hE : ∀ N, FourierEnergySummable β L hL N)
    (hEP : ∀ N, FourierEnergySummable (fun j => β j + P j) L hL N)
    (hpos : ∀ N, 0 < fourierPartition β L hL N (hE N))
    (hfin : ∀ N, fourierPartition β L hL N (hE N) < ⊤)
    (hposP : ∀ N, 0 < fourierPartition (fun j => β j + P j) L hL N (hEP N))
    (hfinP : ∀ N, fourierPartition (fun j => β j + P j) L hL N (hEP N) < ⊤)
    (Z M : ℝ)
    (hZ : Tendsto (fun N => (fourierPartition β L hL N (hE N)).toReal /
      ∏ n ∈ modes N, Real.pi / evenSeries τ (physicalFrequency L n)) atTop (𝓝 Z))
    (hM : Tendsto (fun N => ∫ u : SmoothPeriodic L,
      Real.exp (-(∑ j ∈ P.support, P j * periodCharge j L u.val.toFun))
        ∂fourierLaw β L hL N (hE N) (hpos N) (hfin N)) atTop (𝓝 M)) :
    Tendsto (fun N => (fourierPartition (fun j => β j + P j) L hL N (hEP N)).toReal /
      ∏ n ∈ modes N, Real.pi / evenSeries τ (physicalFrequency L n)) atTop (𝓝 (Z * M)) := by
  exact (hZ.mul hM).congr (fun N =>
    (fourier_same_reference_partition_identity β τ P hτ L hL N
      (hE N) (hEP N) (hpos N) (hfin N) (hposP N) (hfinP N)).2.2.symm)

/-- The identical same-reference limiting normalization on any specified
finite-gap sequence. Exhaustiveness is needed to obtain the two limit
premises in applications, not for this scalar multiplication step. -/
theorem finiteGap_same_reference_normalizer_tendsto
    (β τ : ℕ → ℝ) (P : ℕ →₀ ℝ) (hτ : ∀ r : ℝ, 0 < evenSeries τ r)
    (L : ℝ) (hL : 0 < L) (Λs : ℕ → Finset ℤ)
    (hE : ∀ k, FiniteGap.FiniteGapEnergySummable β L hL (Λs k))
    (hEP : ∀ k, FiniteGap.FiniteGapEnergySummable (fun j => β j + P j) L hL (Λs k))
    (hpos : ∀ k, 0 < FiniteGap.finiteGapPartition β L hL (Λs k) (hE k))
    (hfin : ∀ k, FiniteGap.finiteGapPartition β L hL (Λs k) (hE k) < ⊤)
    (hposP : ∀ k, 0 < FiniteGap.finiteGapPartition (fun j => β j + P j) L hL (Λs k) (hEP k))
    (hfinP : ∀ k, FiniteGap.finiteGapPartition (fun j => β j + P j) L hL (Λs k) (hEP k) < ⊤)
    (Z M : ℝ)
    (hZ : Tendsto (fun k => (FiniteGap.finiteGapPartition β L hL (Λs k) (hE k)).toReal /
      ∏ n ∈ Λs k, Real.pi / evenSeries τ (physicalFrequency L n)) atTop (𝓝 Z))
    (hM : Tendsto (fun k => ∫ u : SmoothPeriodic L,
      Real.exp (-(∑ j ∈ P.support, P j * periodCharge j L u.val.toFun))
        ∂FiniteGap.finiteGapLaw β L hL (Λs k) (hE k) (hpos k) (hfin k)) atTop (𝓝 M)) :
    Tendsto (fun k => (FiniteGap.finiteGapPartition (fun j => β j + P j) L hL (Λs k) (hEP k)).toReal /
      ∏ n ∈ Λs k, Real.pi / evenSeries τ (physicalFrequency L n)) atTop (𝓝 (Z * M)) := by
  exact (hZ.mul hM).congr (fun k =>
    (finiteGap_same_reference_partition_identity β τ P hτ L hL (Λs k)
      (hE k) (hEP k) (hpos k) (hfin k) (hposP k) (hfinP k)).2.2.symm)

end NlsGge.InfiniteVolume.Moments.ReferenceReserves
