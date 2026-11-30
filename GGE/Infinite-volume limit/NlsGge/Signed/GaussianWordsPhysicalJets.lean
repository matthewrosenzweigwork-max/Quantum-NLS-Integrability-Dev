import NlsGge.Signed.GaussianWordsPhysicalWick

/-!
# Physical Fourier jets and stationary Wick contractions

The same-position phase cancels in each individual proper-complex contraction.
The orthonormal basis contributes exactly `1/L`, including at frequency zero.
The formulas concern actual derivatives of `fourierPartial`, not formal jets.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ComplexConjugate ContDiff

namespace NlsGge.Signed.Periodic

/-- Smoothness of the actual finite Fourier field, before differentiating it. -/
theorem contDiff_fourierPartial (L : ℝ) (N : ℕ) (z : ℤ → ℂ) :
    ContDiff ℝ ∞ (fourierPartial L N z) := by
  rw [fourierPartial_eq_sum_fourierTerm]
  exact ContDiff.sum (fun n _ => NlsGge.InfiniteVolume.fourierTerm_contDiff L (z n) n)

/-- The finite Fourier field is periodic with the physical period. -/
theorem periodic_fourierPartial (L : ℝ) (hL : 0 < L) (N : ℕ) (z : ℤ → ℂ) :
    Function.Periodic (fourierPartial L N z) L := by
  rw [fourierPartial_eq_sum_fourierTerm]
  intro x
  exact Finset.sum_congr rfl (fun n _ => NlsGge.InfiniteVolume.fourierTerm_periodic hL (z n) n x)

/-- Exact differentiated finite Fourier series, with the zero mode retained. -/
theorem iteratedDeriv_fourierPartial_eq_sum (L : ℝ) (N : ℕ) (z : ℤ → ℂ) (m : ℕ) (x : ℝ) :
    iteratedDeriv m (fourierPartial L N z) x =
      ∑ n ∈ NlsGge.Pilot.symmetricModes N,
        ((Real.sqrt L : ℂ)⁻¹ * (Complex.I * (physicalFrequency L n : ℂ)) ^ m *
          Complex.exp (Complex.I * (physicalFrequency L n : ℂ) * (x : ℂ))) * z n := by
  rw [fourierPartial_eq_sum_fourierTerm, iteratedDeriv_fun_sum]
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [derivative_fourierTerm_formula]
    dsimp only [physicalFrequency, NlsGge.InfiniteVolume.freq]
    ring
  · intro n _
    exact ((NlsGge.InfiniteVolume.fourierTerm_contDiff L (z n) n).of_le
      (by exact_mod_cast le_top)).contDiffAt

/-- Enumeration changes labels without deleting any cutoff mode. -/
theorem iteratedDeriv_fourierPartial_eq_block (L : ℝ) (N : ℕ) (z : ℤ → ℂ) (m : ℕ) (x : ℝ)
    (e : Fin (NlsGge.Pilot.symmetricModes N).card ≃ NlsGge.Pilot.symmetricModes N) :
    iteratedDeriv m (fourierPartial L N z) x =
      ∑ j, ((Real.sqrt L : ℂ)⁻¹ * (Complex.I * (physicalFrequency L (e j) : ℂ)) ^ m *
        Complex.exp (Complex.I * (physicalFrequency L (e j) : ℂ) * (x : ℂ))) * z (e j) := by
  rw [iteratedDeriv_fourierPartial_eq_sum]
  calc
    _ = ∑ j : NlsGge.Pilot.symmetricModes N,
        ((Real.sqrt L : ℂ)⁻¹ * (Complex.I * (physicalFrequency L j : ℂ)) ^ m *
          Complex.exp (Complex.I * (physicalFrequency L j : ℂ) * (x : ℂ))) * z j := (Finset.sum_coe_sort _ _).symm
    _ = _ := (Equiv.sum_comp e _).symm

/-- Cancellation at the same spatial point also holds at frequency zero. -/
theorem physical_wave_mul_conj (q x : ℝ) :
    Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) *
      conj (Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) = 1 := by
  rw [← Complex.exp_conj, ← Complex.exp_add]
  have hz : Complex.I * (q : ℂ) * (x : ℂ) + conj (Complex.I * (q : ℂ) * (x : ℂ)) = 0 := by
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [hz, Complex.exp_zero]

/-- Every same-position jet contraction has the literal physical covariance
weight. There is no change to the real-component variance convention. -/
theorem physical_jet_contraction (L : ℝ) (hL : 0 < L) (q S x : ℝ) (m r : ℕ) :
    ((Real.sqrt L : ℂ)⁻¹ * (Complex.I * (q : ℂ)) ^ m *
        Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) *
      conj ((Real.sqrt L : ℂ)⁻¹ * (Complex.I * (q : ℂ)) ^ r *
        Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) / (S : ℂ) =
      ((Complex.I * (q : ℂ)) ^ m * conj ((Complex.I * (q : ℂ)) ^ r)) /
        ((L : ℂ) * (S : ℂ)) := by
  have hsqrt : (Real.sqrt L : ℂ) ^ 2 = (L : ℂ) := by
    exact_mod_cast Real.sq_sqrt hL.le
  have hinv : (Real.sqrt L : ℂ)⁻¹ * conj ((Real.sqrt L : ℂ)⁻¹) = (L : ℂ)⁻¹ := by
    simp only [map_inv₀, Complex.conj_ofReal]
    rw [← mul_inv, ← sq, hsqrt]
  calc
    _ = ((Complex.I * (q : ℂ)) ^ m * conj ((Complex.I * (q : ℂ)) ^ r)) *
        ((Real.sqrt L : ℂ)⁻¹ * conj ((Real.sqrt L : ℂ)⁻¹)) *
        (Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) *
          conj (Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)))) / (S : ℂ) := by
      simp only [map_mul]
      ring
    _ = _ := by
      rw [hinv, physical_wave_mul_conj, mul_one]
      simp only [div_eq_mul_inv, mul_inv]
      ring

/-- Integrability of the actual finite Fourier-jet monomial under the full
physical countable Gaussian law. -/
theorem integrable_physical_jet_product {ι κ : Type*} [Fintype ι] [Fintype κ]
    (S : ℝ → ℝ) (L : ℝ) (N : ℕ) (m : ι → ℕ) (r : κ → ℕ) (x : ℝ) :
    Integrable (fun z : ℤ → ℂ =>
      (∏ i, iteratedDeriv (m i) (fourierPartial L N z) x) *
        ∏ j, conj (iteratedDeriv (r j) (fourierPartial L N z) x)) (fourierCoordinateLaw S L) := by
  let e := (NlsGge.Pilot.symmetricModes N).equivFin.symm
  simp_rw [iteratedDeriv_fourierPartial_eq_block L N _ _ x e]
  exact integrable_physical_labelled_product S L _ e _ _

/-- The finite physical jet Wick identity is independent of the spatial point.
Each paired label carries exactly its cutoff covariance, with factor `1/L`. -/
theorem physical_jet_wick {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (pair : ι ≃ κ)
    (S : ℝ → ℝ) (L : ℝ) (hL : 0 < L) (N : ℕ)
    (hS : ∀ n ∈ NlsGge.Pilot.symmetricModes N, 0 < S (physicalFrequency L n))
    (m : ι → ℕ) (r : κ → ℕ) (x : ℝ) :
    (∫ z : ℤ → ℂ,
      (∏ i, iteratedDeriv (m i) (fourierPartial L N z) x) *
        ∏ j, conj (iteratedDeriv (r j) (fourierPartial L N z) x) ∂fourierCoordinateLaw S L) =
      ∑ f : ι ≃ κ, ∏ i, ∑ n ∈ NlsGge.Pilot.symmetricModes N,
        ((Complex.I * (physicalFrequency L n : ℂ)) ^ m i *
          conj ((Complex.I * (physicalFrequency L n : ℂ)) ^ r (f i))) /
            ((L : ℂ) * (S (physicalFrequency L n) : ℂ)) := by
  classical
  let e := (NlsGge.Pilot.symmetricModes N).equivFin.symm
  simp_rw [iteratedDeriv_fourierPartial_eq_block L N _ _ x e]
  refine (physical_labelled_wick pair S L _ e hS
    (fun i j => (Real.sqrt L : ℂ)⁻¹ * (Complex.I * (physicalFrequency L (e j) : ℂ)) ^ m i *
      Complex.exp (Complex.I * (physicalFrequency L (e j) : ℂ) * (x : ℂ)))
    (fun i j => (Real.sqrt L : ℂ)⁻¹ * (Complex.I * (physicalFrequency L (e j) : ℂ)) ^ r i *
      Complex.exp (Complex.I * (physicalFrequency L (e j) : ℂ) * (x : ℂ)))).trans ?_
  refine Finset.sum_congr rfl fun f _ => Finset.prod_congr rfl fun i _ => ?_
  simp_rw [show ∀ z : ℂ, star z = conj z from fun _ => rfl, physical_jet_contraction L hL]
  calc
    _ = ∑ n : NlsGge.Pilot.symmetricModes N,
        ((Complex.I * (physicalFrequency L n : ℂ)) ^ m i *
          conj ((Complex.I * (physicalFrequency L n : ℂ)) ^ r (f i))) /
            ((L : ℂ) * (S (physicalFrequency L n) : ℂ)) := Equiv.sum_comp e _
    _ = _ := Finset.sum_coe_sort (NlsGge.Pilot.symmetricModes N) (fun n =>
      ((Complex.I * (physicalFrequency L n : ℂ)) ^ m i *
        conj ((Complex.I * (physicalFrequency L n : ℂ)) ^ r (f i))) /
          ((L : ℂ) * (S (physicalFrequency L n) : ℂ)))

end NlsGge.Signed.Periodic
