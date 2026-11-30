import NlsGge.Signed.GaussianWordsJacobiWickPairing
import NlsGge.Signed.GaussianWordsPolynomial
import NlsGge.Signed.GaussianWordsAtomicIntegrals

/-!
# FP-17 (ii): exact Jacobi-word / Wick-pairing characterization of `T_{n,k}`

`wordSectorCoefficient_eq_sum_contribution`: for `L > 0` and `S > 0` on the cutoff modes,

  `wordSectorCoefficient S L N n k = ∑_{p ∈ paths k} ∑_{v ∈ words n k} ∑_{e : Unbarred p ≃ Barred p}
      contribution S L N n k p e v`

with `contribution` the literal integral of `multiplier (grade p) (signedFrequency p e ξ) v`
against `Measure.pi (fun _ => covarianceMeasure S L N)` (bodies verbatim from the FP-17
packet, see `GaussianWordsJacobiWickPaths`). Every such integrand is integrable
(`integrable_contribution_integrand`). Route (source proof:FP-17): the actual charge is
expanded into ordered Jacobi words before expectation (J1, hierarchy's
`periodCharge_scaled_eq_word_sum`), words with `2k` off-diagonal letters are exactly
`toWord p v` (J2), non-return paths vanish, each returning word is Fourier expanded (J3),
contracted by Wick (J4) with the exact `1/L` per pair (J5), and real parts are taken (J6).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ComplexConjugate ContDiff ENNReal

namespace NlsGge.Signed.Periodic
namespace JacobiWick

open NlsGge.Hierarchy.Positive
open DerivativePlacement
open GaussianWordExpansion

/-- The integrated physical Jacobi word `∫₀ᴸ conj u · (word u) seed₀` for `u = U_{L,N}(z)`. -/
def physWordIntegral (L : ℝ) (N : ℕ) {m : ℕ} (w : Fin m → Fin 3) (z : ℤ → ℂ) : ℂ :=
  ∫ x in (0 : ℝ)..L, conj (fourierPartial L N z x) *
    action (fourierPartial L N z) m w (zeroBasedSeed (fourierPartial L N z)) 0 x

theorem integrable_physWordIntegral (S : ℝ → ℝ) (L : ℝ) (N : ℕ) {m : ℕ}
    (w : Fin m → Fin 3) :
    Integrable (physWordIntegral L N w) (fourierCoordinateLaw S L) := by
  obtain ⟨p, v, hv, hw⟩ := exists_toWord w
  rw [← hw]
  exact integrable_wordIntegral_toWord S L N p v hv

/-- J1 (pointwise): the actual scaled charge as a real polynomial in the amplitude. -/
theorem periodCharge_scaled_physical {L : ℝ} (hL : 0 < L) (N n : ℕ) (z : ℤ → ℂ) (ε : ℝ) :
    periodCharge n L (fun x => (ε : ℂ) * gaussianWordField L N z x) =
      ∑ w : Fin (2 * n) → Fin 3,
        ε ^ (offDiagonalCount (2 * n) w + 2) * (physWordIntegral L N w z).re := by
  have h := periodCharge_scaled_eq_word_sum hL (contDiff_fourierPartial L N z)
    (periodic_fourierPartial L hL N z) n ε
  have h2 := congrArg Complex.re h
  rw [Complex.ofReal_re, Complex.re_sum] at h2
  rw [show gaussianWordField L N z = fourierPartial L N z from rfl, h2]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
  rfl

/-- The expectation polynomial: one monomial per ordered Jacobi word. -/
def expectedChargePolynomial (S : ℝ → ℝ) (L : ℝ) (N n : ℕ) : Polynomial ℝ :=
  ∑ w : Fin (2 * n) → Fin 3, Polynomial.monomial (offDiagonalCount (2 * n) w + 2)
    (L⁻¹ * ∫ z, (physWordIntegral L N w z).re ∂fourierCoordinateLaw S L)

/-- J1: `ε ↦ L⁻¹ 𝔼 Q_{2n,L}(ε U_{L,N})` is this polynomial; every word expectation is
integrable before the finite sum is exchanged with the expectation. -/
theorem expectedScaledCharge_eq_polynomial (S : ℝ → ℝ) {L : ℝ} (hL : 0 < L) (N n : ℕ) :
    expectedScaledCharge S L N n = fun ε => (expectedChargePolynomial S L N n).eval ε := by
  funext ε
  unfold expectedScaledCharge expectedChargePolynomial
  simp_rw [periodCharge_scaled_physical hL N n _ ε]
  have hint (w : Fin (2 * n) → Fin 3) : Integrable (fun z : ℤ → ℂ =>
      ε ^ (offDiagonalCount (2 * n) w + 2) * (physWordIntegral L N w z).re)
      (fourierCoordinateLaw S L) := by
    have h := (integrable_physWordIntegral S L N w).re
    simp only [RCLike.re_to_complex] at h
    exact h.const_mul _
  rw [integral_finsetSum _ fun w _ => hint w]
  simp only [integral_const_mul, Polynomial.eval_finsetSum, Polynomial.eval_monomial,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  ring

/-- J1: the Taylor coefficient `T_{n,k}` is the sum over words with exactly `2k`
off-diagonal letters of their normalized expectations. -/
theorem wordSectorCoefficient_eq_word_sum (S : ℝ → ℝ) {L : ℝ} (hL : 0 < L) (N n k : ℕ) :
    wordSectorCoefficient S L N n k =
      ∑ w ∈ Finset.univ.filter (fun w : Fin (2 * n) → Fin 3 =>
          offDiagonalCount (2 * n) w = 2 * k),
        L⁻¹ * ∫ z, (physWordIntegral L N w z).re ∂fourierCoordinateLaw S L := by
  unfold wordSectorCoefficient
  rw [expectedScaledCharge_eq_polynomial S hL N n, taylorCoefficient_polynomial,
    expectedChargePolynomial, Finset.sum_filter]
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Nat.add_right_cancel_iff]

/-- Non-return direction vectors give identically vanishing integrated words. -/
theorem physWordIntegral_toWord_not_mem_paths (L : ℝ) (N : ℕ) {n k : ℕ}
    {p : Fin (2 * k) → Bool} (hp : p ∉ paths k) {v : Fin (2 * n) → Option (Fin (2 * k))}
    (hv : v ∈ wordsJ (2 * n) (2 * k)) (z : ℤ → ℂ) :
    physWordIntegral L N (toWord p v) z = 0 := by
  unfold physWordIntegral
  rw [action_toWord, bAction_eq_zero_of_not_mem_paths p hp _ v hv]
  simp

open Classical in
/-- **FP-17 (ii), exact Jacobi-word / Wick-pairing correspondence.** For `L > 0` and
`S(ξ_n) > 0` on every cutoff mode, the coefficient of `ε^{2k+2}` in
`L⁻¹ 𝔼 Q_{2n,L}(ε U_{L,N})` is the sum, over return paths, raw derivative placements
and labelled proper-complex matchings, of the literal contribution integrals. -/
theorem wordSectorCoefficient_eq_sum_contribution (S : ℝ → ℝ) (L : ℝ) (hL : 0 < L)
    (N : ℕ) (hS : ∀ n ∈ NlsGge.Pilot.symmetricModes N, 0 < S (physicalFrequency L n))
    (n k : ℕ) :
    wordSectorCoefficient S L N n k =
      ∑ p ∈ paths k, ∑ v ∈ DerivativePlacement.words n k,
        ∑ e : Unbarred p ≃ Barred p, contribution S L N n k p e v := by
  rw [wordSectorCoefficient_eq_word_sum S hL N n k, sum_offDiagonal_eq]
  rw [← Finset.sum_subset (Finset.subset_univ (paths k))]
  · refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun v hv => ?_
    have hI := integrable_physWordIntegral S L N (toWord p v)
    have hre := integral_re hI
    simp only [RCLike.re_to_complex] at hre
    have hE := expect_wordIntegral_toWord S L hL N hS hp hv
    have h2 := congrArg Complex.re hE
    rw [Complex.ofReal_re, ← Complex.ofReal_inv, Complex.re_ofReal_mul] at h2
    change L⁻¹ * ∫ z, (physWordIntegral L N (toWord p v) z).re ∂fourierCoordinateLaw S L = _
    rw [hre]
    exact h2
  · intro p _ hp
    refine Finset.sum_eq_zero fun v hv => ?_
    simp [physWordIntegral_toWord_not_mem_paths L N hp hv]

open Classical in
/-- Every contribution integrand is integrable (finite atomic product, continuous
multiplier), before any Bochner integral is used. -/
theorem integrable_contribution_integrand (S : ℝ → ℝ) (L : ℝ) (N n k : ℕ)
    (p : Fin (2 * k) → Bool) (e : Unbarred p ≃ Barred p)
    (v : Fin (2 * n) → Option (Fin (2 * k))) :
    Integrable (fun ξ : Unbarred p → ℝ =>
        multiplier (grade p) (signedFrequency p e ξ) v)
      (Measure.pi (fun _ : Unbarred p => covarianceMeasure S L N)) := by
  have hxi : ∀ t, Continuous (fun ξ : Unbarred p → ℝ => signedFrequency p e ξ t) := by
    intro t
    unfold signedFrequency
    split_ifs
    · exact (continuous_apply _).neg
    · exact continuous_apply _
    · exact continuous_const
  exact integrable_word_multiplier_finite_atomic (NlsGge.Pilot.symmetricModes N)
    (physicalFrequency L) (fun _ n => ENNReal.ofReal (1 / (L * S (physicalFrequency L n))))
    (fun _ _ => ENNReal.ofReal_ne_top) (grade p) (fun ξ t => signedFrequency p e ξ t) hxi v

open Classical in
/-- Triangle inequality: absolute values before all three finite sums. -/
theorem abs_wordSectorCoefficient_le (S : ℝ → ℝ) (L : ℝ) (hL : 0 < L)
    (N : ℕ) (hS : ∀ n ∈ NlsGge.Pilot.symmetricModes N, 0 < S (physicalFrequency L n))
    (n k : ℕ) :
    |wordSectorCoefficient S L N n k| ≤
      ∑ p ∈ paths k, ∑ v ∈ DerivativePlacement.words n k,
        ∑ e : Unbarred p ≃ Barred p, |contribution S L N n k p e v| := by
  rw [wordSectorCoefficient_eq_sum_contribution S L hL N hS n k]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
  exact Finset.abs_sum_le_sum_abs _ _

end JacobiWick
end NlsGge.Signed.Periodic
