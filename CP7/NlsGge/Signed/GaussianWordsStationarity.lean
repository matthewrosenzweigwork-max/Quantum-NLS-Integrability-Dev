import NlsGge.Signed.GaussianWordsPhysicalJets
import NlsGge.Signed.GaussianWordsFubini

/-!
# Stationarity of integrated physical Fourier-jet moments

Joint integrability is established before using Fubini. The point expectation
is constant by the explicit same-position Wick formula. Period normalization
therefore cancels exactly, with the same finite Fourier cutoff and law.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ComplexConjugate

namespace NlsGge.Signed.Periodic

/-- Actual physical jet monomials are jointly integrable on the finite period. -/
theorem integrable_joint_physical_jet_product {ι κ : Type*} [Fintype ι] [Fintype κ]
    (S : ℝ → ℝ) (L : ℝ) (N : ℕ) (m : ι → ℕ) (r : κ → ℕ) :
    Integrable (fun pr : ℝ × (ℤ → ℂ) =>
      (∏ i, iteratedDeriv (m i) (fourierPartial L N pr.2) pr.1) *
        ∏ j, conj (iteratedDeriv (r j) (fourierPartial L N pr.2) pr.1))
      ((volume.restrict (Set.Ioc (0 : ℝ) L)).prod (fourierCoordinateLaw S L)) := by
  let e := (NlsGge.Pilot.symmetricModes N).equivFin.symm
  simp_rw [iteratedDeriv_fourierPartial_eq_block L N _ _ _ e]
  exact integrable_joint_physical_labelled_product S L _ e
    (fun i n x => (Real.sqrt L : ℂ)⁻¹ * (Complex.I * (physicalFrequency L (e n) : ℂ)) ^ m i *
      Complex.exp (Complex.I * (physicalFrequency L (e n) : ℂ) * (x : ℂ)))
    (fun j n x => (Real.sqrt L : ℂ)⁻¹ * (Complex.I * (physicalFrequency L (e n) : ℂ)) ^ r j *
      Complex.exp (Complex.I * (physicalFrequency L (e n) : ℂ) * (x : ℂ)))
    (fun _ _ => continuous_const.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
    (fun _ _ => continuous_const.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))

/-- Integration over space gives an integrable Gaussian random variable. -/
theorem integrable_integrated_physical_jet_product {ι κ : Type*} [Fintype ι] [Fintype κ]
    (S : ℝ → ℝ) (L : ℝ) (hL : 0 < L) (N : ℕ) (m : ι → ℕ) (r : κ → ℕ) :
    Integrable (fun z : ℤ → ℂ => ∫ x in (0 : ℝ)..L,
      (∏ i, iteratedDeriv (m i) (fourierPartial L N z) x) *
        ∏ j, conj (iteratedDeriv (r j) (fourierPartial L N z) x)) (fourierCoordinateLaw S L) := by
  let : IsProbabilityMeasure (fourierCoordinateLaw S L) := by
    unfold fourierCoordinateLaw
    infer_instance
  simp only [intervalIntegral.integral_of_le hL.le]
  exact (integrable_joint_physical_jet_product S L N m r).integral_prod_right

/-- Expectation of the integrated density divided by the physical period equals
its point expectation. The Gaussian and spatial integrals are justified first. -/
theorem expected_integrated_physical_jet_product {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (pair : ι ≃ κ)
    (S : ℝ → ℝ) (L : ℝ) (hL : 0 < L) (N : ℕ)
    (hS : ∀ n ∈ NlsGge.Pilot.symmetricModes N, 0 < S (physicalFrequency L n))
    (m : ι → ℕ) (r : κ → ℕ) :
    (L : ℂ)⁻¹ * (∫ z : ℤ → ℂ, (∫ x in (0 : ℝ)..L,
      (∏ i, iteratedDeriv (m i) (fourierPartial L N z) x) *
        ∏ j, conj (iteratedDeriv (r j) (fourierPartial L N z) x)) ∂fourierCoordinateLaw S L) =
      ∫ z : ℤ → ℂ,
        (∏ i, iteratedDeriv (m i) (fourierPartial L N z) 0) *
          ∏ j, conj (iteratedDeriv (r j) (fourierPartial L N z) 0) ∂fourierCoordinateLaw S L := by
  let : IsProbabilityMeasure (fourierCoordinateLaw S L) := by
    unfold fourierCoordinateLaw
    infer_instance
  have hconstant (x : ℝ) :
      (∫ z : ℤ → ℂ,
        (∏ i, iteratedDeriv (m i) (fourierPartial L N z) x) *
          ∏ j, conj (iteratedDeriv (r j) (fourierPartial L N z) x) ∂fourierCoordinateLaw S L) =
      ∫ z : ℤ → ℂ,
        (∏ i, iteratedDeriv (m i) (fourierPartial L N z) 0) *
          ∏ j, conj (iteratedDeriv (r j) (fourierPartial L N z) 0) ∂fourierCoordinateLaw S L := by
    rw [physical_jet_wick pair S L hL N hS m r x, physical_jet_wick pair S L hL N hS m r 0]
  have hfub := integral_integral_swap
    (μ := volume.restrict (Set.Ioc (0 : ℝ) L)) (ν := fourierCoordinateLaw S L)
    (f := fun x z => (∏ i, iteratedDeriv (m i) (fourierPartial L N z) x) *
      ∏ j, conj (iteratedDeriv (r j) (fourierPartial L N z) x))
    (integrable_joint_physical_jet_product S L N m r)
  simp only [intervalIntegral.integral_of_le hL.le]
  rw [← hfub]
  simp_rw [hconstant]
  rw [← intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_const]
  simp only [sub_zero, Complex.real_smul]
  exact inv_mul_cancel_left₀ (by exact_mod_cast hL.ne') _

end NlsGge.Signed.Periodic
