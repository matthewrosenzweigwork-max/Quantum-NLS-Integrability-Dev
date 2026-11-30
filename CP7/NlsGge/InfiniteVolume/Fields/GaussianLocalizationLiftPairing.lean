import NlsGge.Signed.GaussianSupport

/-!
# ST-07 bridges (a1)/(c1), generic part (signed worker): weighted pairings

For a positive weight `w`, a sequence `a` with `∑ ‖a n‖² / w n < ∞` defines the continuous
real-linear functional `z ↦ ∑' n, a n * z n` on the weighted real Hilbert space.  The proof
realizes it as an `ℓ²` inner product, so summability is a theorem, not an assumption.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

noncomputable section

namespace NlsGge.Probability.Lift

open NlsGge.Pilot

section Pairing

variable (w : ℤ → ℝ) [hw : Fact (∀ n : ℤ, 0 < w n)]

/-- The `ℓ²` vector `conj (a n) / √(w n)`. -/
def pairingVec (a : ℤ → ℂ) (ha : Summable (fun n : ℤ => ‖a n‖ ^ 2 / w n)) :
    lp (fun _ : ℤ => ℂ) 2 :=
  ⟨fun n => starRingEnd ℂ (a n) / (Real.sqrt (w n) : ℂ), by
    show Memℓp _ 2
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    refine (ha.congr fun n => ?_)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_div, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), RCLike.norm_conj, div_pow,
      Real.sq_sqrt (hw.out n).le]⟩

/-- Complex-linear weighted pairing, as an `ℓ²` inner product. -/
def weightedPairingC (a : ℤ → ℂ) (ha : Summable (fun n : ℤ => ‖a n‖ ^ 2 / w n)) :
    WeightedHilbert w →L[ℂ] ℂ :=
  (innerSL ℂ (pairingVec w a ha)).comp
    (weightedIsometry w).toContinuousLinearEquiv.toContinuousLinearMap

theorem weightedPairingC_hasSum (a : ℤ → ℂ) (ha : Summable (fun n : ℤ => ‖a n‖ ^ 2 / w n))
    (z : WeightedHilbert w) :
    HasSum (fun n : ℤ => a n * (z : ℤ → ℂ) n) (weightedPairingC w a ha z) := by
  have h := lp.hasSum_inner (𝕜 := ℂ) (G := fun _ : ℤ => ℂ) (pairingVec w a ha) (weightedIsometry w z)
  have h2 : (fun n : ℤ => inner ℂ ((pairingVec w a ha) n) ((weightedIsometry w z) n)) =
      fun n : ℤ => a n * (z : ℤ → ℂ) n := by
    funext n
    rw [weightedIsometry_apply]
    simp only [pairingVec, weightedCoordinates, RCLike.inner_apply, map_div₀, Complex.conj_ofReal,
      Complex.conj_conj]
    have h0 := weightSqrt_ne_zero w n
    field_simp
  rw [h2] at h
  exact h

/-- Real-linear weighted pairing on the real Hilbert carrier. -/
def weightedPairing (a : ℤ → ℂ) (ha : Summable (fun n : ℤ => ‖a n‖ ^ 2 / w n)) :
    WeightedRealHilbert w →L[ℝ] ℂ :=
  (weightedPairingC w a ha).restrictScalars ℝ

theorem weightedPairing_hasSum (a : ℤ → ℂ) (ha : Summable (fun n : ℤ => ‖a n‖ ^ 2 / w n))
    (z : WeightedRealHilbert w) :
    HasSum (fun n : ℤ => a n * (show WeightedHilbert w from z : ℤ → ℂ) n)
      (weightedPairing w a ha z) :=
  weightedPairingC_hasSum w a ha (show WeightedHilbert w from z)

theorem weightedPairing_apply (a : ℤ → ℂ) (ha : Summable (fun n : ℤ => ‖a n‖ ^ 2 / w n))
    (z : WeightedRealHilbert w) :
    weightedPairing w a ha z =
      ∑' n : ℤ, a n * (show WeightedHilbert w from z : ℤ → ℂ) n :=
  (weightedPairing_hasSum w a ha z).tsum_eq.symm

/-- Real part of a weighted pairing. -/
def weightedPairingRe (a : ℤ → ℂ) (ha : Summable (fun n : ℤ => ‖a n‖ ^ 2 / w n)) :
    WeightedRealHilbert w →L[ℝ] ℝ :=
  Complex.reCLM.comp (weightedPairing w a ha)

/-- Imaginary part of a weighted pairing. -/
def weightedPairingIm (a : ℤ → ℂ) (ha : Summable (fun n : ℤ => ‖a n‖ ^ 2 / w n)) :
    WeightedRealHilbert w →L[ℝ] ℝ :=
  Complex.imCLM.comp (weightedPairing w a ha)

end Pairing

section Evaluation

open NlsGge.Signed.Periodic

/-- Orthonormal Fourier synthesis coefficient at the point `x`: `L^{-1/2} e^{i ξ_n x}`. -/
def evalCoeff (L x : ℝ) (n : ℤ) : ℂ :=
  (Real.sqrt L : ℂ)⁻¹ * Complex.exp (((physicalFrequency L n * x : ℝ) : ℂ) * Complex.I)

theorem norm_evalCoeff_sq (L : ℝ) (hL : 0 < L) (x : ℝ) (n : ℤ) :
    ‖evalCoeff L x n‖ ^ 2 = L⁻¹ := by
  simp only [evalCoeff, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Complex.norm_exp_ofReal_mul_I, mul_one, inv_pow,
    Real.sq_sqrt hL.le]

theorem evalCoeff_summable (L : ℝ) (hL : 0 < L) (x : ℝ) (w : ℤ → ℝ)
    (hw : Summable (fun n : ℤ => (w n)⁻¹)) :
    Summable (fun n : ℤ => ‖evalCoeff L x n‖ ^ 2 / w n) := by
  refine (hw.mul_left L⁻¹).congr fun n => ?_
  rw [norm_evalCoeff_sq L hL, div_eq_mul_inv]

/-- The natural-exponent weights dominate the real-exponent weight. -/
theorem summable_inv_ambientWeight (S : ℝ → ℝ) [Fact (∀ ξ, 0 < S ξ)] (L s : ℝ)
    (hsum : ∀ m : ℕ, Summable (fun n : ℤ =>
      physicalSobolevWeight L m n / S (physicalFrequency L n))) :
    Summable (fun n : ℤ => (NlsGge.Probability.cmPhysicalAmbientWeight S L s n)⁻¹) := by
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) (hsum ⌈s⌉₊)
  · exact inv_nonneg.mpr (((NlsGge.Probability.cmPhysicalAmbientWeight_pos S L s).out n).le)
  · have hS := (Fact.out : ∀ ξ, 0 < S ξ) (physicalFrequency L n)
    have hb : (1 : ℝ) ≤ 1 + physicalFrequency L n ^ 2 := by
      have := sq_nonneg (physicalFrequency L n); linarith
    have h1 : (1 + physicalFrequency L n ^ 2) ^ s ≤ (1 + physicalFrequency L n ^ 2) ^ ⌈s⌉₊ := by
      have h := Real.rpow_le_rpow_of_exponent_le hb (Nat.le_ceil s)
      rwa [Real.rpow_natCast] at h
    have : (NlsGge.Probability.cmPhysicalAmbientWeight S L s n)⁻¹ =
        (1 + physicalFrequency L n ^ 2) ^ s / S (physicalFrequency L n) := by
      have hpos : 0 < 1 + physicalFrequency L n ^ 2 := by positivity
      show (S (physicalFrequency L n) * (1 + physicalFrequency L n ^ 2) ^ (-s))⁻¹ = _
      rw [Real.rpow_neg hpos.le, mul_inv, inv_inv]
      ring
    rw [this]
    unfold physicalSobolevWeight
    exact div_le_div_of_nonneg_right h1 hS.le

end Evaluation

end NlsGge.Probability.Lift
