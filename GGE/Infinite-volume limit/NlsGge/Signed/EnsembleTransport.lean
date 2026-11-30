import NlsGge.Signed.EnsembleTransportPlane
import NlsGge.Signed.EnsembleTransportSeries
import NlsGge.Signed.EnsembleTransportGaussian
import NlsGge.Hierarchy.FullEnergySpectralIdentification38
import NlsGge.InfiniteVolume.Fields.Weighted

/-!
# FP-02, generic unit-period lemmas on a Fourier plane (supporting; the full FP-02 statement,
`full_energy_partitions`, is NOT proved here)

* `plane_spectral_energy`: for signed `β` with `|β_j| ≤ B ω_j` (`p > 2`), absolute convergence of the
  full charge series on every plane, and the spectral identification
  `∑' β_j Q_{2j} = (2/π) ∫ W(2t) v(t) dt` with `W = evenSeries β` (integrable).
* `plane_energy_ge_eta_mass`: for a convex reference `σ` with constant `η`: `η Q_0 ≤ ∑' σ_j Q_{2j}`.
* `exists_coeff_bound_convex_add_poly`: `σ + P` satisfies `|β_j| ≤ B' ω_j`.
-/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Signed.EnsembleAux

open MeasureTheory NlsGge.HierarchyRiccati.Core NlsGge.SpectralFoundations NlsGge.Pilot NlsGge.Signed

theorem exists_coeff_bound_convex_add_poly {p b : ℝ} (hb : 0 < b) {σ : ℕ → ℝ}
    (hσ : IsConvexReference p b σ) (P : ℕ →₀ ℝ) :
    ∃ B : ℝ, ∀ j : ℕ, |σ j + P j| ≤ B * factorialWeight p b j := by
  obtain ⟨B₀, η, hB₀, hη, hbd, -, -⟩ := (show ∃ B η, IsConvexReferenceWith p b σ B η from hσ)
  have hω : ∀ j, 0 < factorialWeight p b j := fun j => NlsGge.Signed.factorialWeight_pos hb j
  refine ⟨B₀ + ∑ j ∈ P.support, |P j| / factorialWeight p b j, fun j => ?_⟩
  have h1 : |P j| ≤ (∑ k ∈ P.support, |P k| / factorialWeight p b k) * factorialWeight p b j := by
    by_cases hj : j ∈ P.support
    · have : |P j| / factorialWeight p b j ≤ ∑ k ∈ P.support, |P k| / factorialWeight p b k :=
        Finset.single_le_sum (f := fun k => |P k| / factorialWeight p b k)
          (fun k _ => div_nonneg (abs_nonneg _) (hω k).le) hj
      rw [div_le_iff₀ (hω j)] at this
      exact this
    · have : P j = 0 := Finsupp.notMem_support_iff.mp hj
      rw [this, abs_zero]
      exact mul_nonneg (Finset.sum_nonneg fun k _ => div_nonneg (abs_nonneg _) (hω k).le) (hω j).le
  calc |σ j + P j| ≤ |σ j| + |P j| := abs_add_le _ _
    _ ≤ B₀ * factorialWeight p b j + (∑ k ∈ P.support, |P k| / factorialWeight p b k) *
          factorialWeight p b j := add_le_add (hbd j) h1
    _ = _ := by ring

theorem plane_spectral_energy {p b : ℝ} (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (B : ℝ)
    (hβ : ∀ j : ℕ, |β j| ≤ B * factorialWeight p b j) (N : ℕ) (z : FourierPlane N) :
    Summable (fun j : ℕ => |β j * localCharge38 (planeReal N z) j|) ∧
    Integrable (fun t : ℝ => evenSeries β (2 * t) * actualGapHeightE02_38 (planeL2 N z) t) ∧
    ∑' j : ℕ, β j * localCharge38 (planeReal N z) j =
      (2 / Real.pi) * ∫ t : ℝ, evenSeries β (2 * t) * actualGapHeightE02_38 (planeL2 N z) t := by
  set v : ℝ → ℝ := fun t => actualGapHeightE02_38 (planeL2 N z) t with hv
  have hpi := Real.pi_pos
  have htr := fun j => plane_trace38 N z j
  have hnn : ∀ j t, 0 ≤ (2 * t) ^ (2 * j) * v t := fun j t => plane_integrand_nonneg38 N z j t
  set F : ℕ → ℝ → ℝ := fun j t => β j * ((2 * t) ^ (2 * j) * v t) with hF
  have hint : ∀ j, Integrable (F j) := fun j => (htr j).1.const_mul (β j)
  have hQ : ∀ j, ∫ t, (2 * t) ^ (2 * j) * v t = (Real.pi / 2) * localCharge38 (planeReal N z) j := by
    intro j
    show ∫ t, (2 * t) ^ (2 * j) * actualGapHeightE02_38 (planeL2 N z) t = _
    rw [(htr j).2]; field_simp
  have hQnn : ∀ j, 0 ≤ localCharge38 (planeReal N z) j := fun j => localCharge38_plane_nonneg N z j
  have hnorm : ∀ j, ∫ t, ‖F j t‖ = |β j| * ((Real.pi / 2) * localCharge38 (planeReal N z) j) := by
    intro j
    have : ∀ t, ‖F j t‖ = |β j| * ((2 * t) ^ (2 * j) * v t) := fun t => by
      show ‖β j * ((2 * t) ^ (2 * j) * v t)‖ = _
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hnn j t)]
    simp_rw [this]
    rw [integral_const_mul, hQ]
  obtain ⟨M, hMs, hM⟩ := plane_energy_bound hp hb β B hβ N (∑ i, ‖z i‖)
  have habs : Summable (fun j : ℕ => |β j * localCharge38 (planeReal N z) j|) :=
    Summable.of_nonneg_of_le (fun j => abs_nonneg _) (fun j => hM z le_rfl j) hMs
  have hsum : Summable fun j => ∫ t, ‖F j t‖ := by
    refine ((habs.mul_left (Real.pi / 2))).congr (fun j => ?_)
    rw [hnorm j, abs_mul, abs_of_nonneg (hQnn j)]; ring
  have hpt : ∀ t, Summable fun j => ‖F j t‖ := by
    intro t
    have hB : 0 ≤ B := by
      have := hβ 0
      rw [factorialWeight_zero] at this
      linarith [abs_nonneg (β 0)]
    have hs := (summable_pow_div_factorial_rpow ((2 * b * t) ^ 2) p (by linarith)).mul_left (B * v t)
    refine Summable.of_nonneg_of_le (fun j => norm_nonneg _) (fun j => ?_) hs
    have hfac : (0 : ℝ) < ((j.factorial : ℝ)) ^ p :=
      Real.rpow_pos_of_pos (by exact_mod_cast j.factorial_pos) p
    have hvt : 0 ≤ v t := actualGapHeightE02_38_nonneg _ _
    have e1 : ‖F j t‖ = |β j| * ((2 * t) ^ (2 * j) * v t) := by
      show ‖β j * ((2 * t) ^ (2 * j) * v t)‖ = _
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hnn j t)]
    rw [e1]
    have e2 : (B * factorialWeight p b j) * ((2 * t) ^ (2 * j) * v t) =
        B * v t * (((2 * b * t) ^ 2) ^ j / ((j.factorial : ℝ)) ^ p) := by
      unfold factorialWeight
      have : ((2 * b * t) ^ 2) ^ j = b ^ (2 * j) * (2 * t) ^ (2 * j) := by
        rw [← pow_mul, show 2 * b * t = b * (2 * t) by ring, mul_pow]
      rw [this]; field_simp
    calc |β j| * ((2 * t) ^ (2 * j) * v t) ≤ (B * factorialWeight p b j) * ((2 * t) ^ (2 * j) * v t) :=
          mul_le_mul_of_nonneg_right (hβ j) (hnn j t)
      _ = _ := e2
  have hfun : (fun t => ∑' j, F j t) = fun t => evenSeries β (2 * t) * v t := by
    funext t
    simp only [hF, evenSeries]
    rw [← tsum_mul_right]
    congr 1; funext j; ring
  have hI := integrable_tsum_of_summable_integral_norm hint hsum hpt
  rw [hfun] at hI
  refine ⟨habs, hI, ?_⟩
  have heq := integral_tsum_of_summable_integral_norm hint hsum
  rw [hfun] at heq
  have hF1 : ∀ j, ∫ t, F j t = β j * ((Real.pi / 2) * localCharge38 (planeReal N z) j) := by
    intro j
    simp only [hF]
    rw [integral_const_mul, hQ]
  rw [← heq]
  simp_rw [hF1]
  rw [← tsum_mul_left]
  congr 1; funext j; field_simp

theorem plane_energy_ge_eta_mass {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {σ : ℕ → ℝ} {B η : ℝ}
    (hW : IsConvexReferenceWith p b σ B η) (N : ℕ) (z : FourierPlane N) :
    η * localCharge38 (planeReal N z) 0 ≤ ∑' j : ℕ, σ j * localCharge38 (planeReal N z) j := by
  have hp0 : 0 < p := by linarith
  obtain ⟨hB, hη, hbd, -, -⟩ := id hW
  obtain ⟨hS1, hInt, hEq⟩ := plane_spectral_energy hp hb σ B hbd N z
  have hSη : ∀ r : ℝ, η ≤ evenSeries σ r := fun r => by
    have h1 := factorialSymbol_one_le (b := b) hp0 r
    have h2 := IsConvexReferenceWith.le_evenSeries hp0 hW r
    nlinarith
  have hv0 : ∀ t, 0 ≤ actualGapHeightE02_38 (planeL2 N z) t := fun t => actualGapHeightE02_38_nonneg _ _
  have hI0 := (plane_trace38 N z 0)
  have hQ0 : localCharge38 (planeReal N z) 0 = (2 / Real.pi) * ∫ t : ℝ, actualGapHeightE02_38 (planeL2 N z) t := by
    rw [hI0.2]; simp
  have hvint : Integrable (fun t : ℝ => actualGapHeightE02_38 (planeL2 N z) t) := by
    simpa using hI0.1
  rw [hEq, hQ0]
  have hmono : ∫ t : ℝ, η * actualGapHeightE02_38 (planeL2 N z) t ≤
      ∫ t : ℝ, evenSeries σ (2 * t) * actualGapHeightE02_38 (planeL2 N z) t :=
    integral_mono (hvint.const_mul η) hInt (fun t => mul_le_mul_of_nonneg_right (hSη _) (hv0 t))
  rw [integral_const_mul] at hmono
  have hpi := Real.pi_pos
  have : (0 : ℝ) < 2 / Real.pi := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hmono this.le]

/-- Unit-period plane part of FP-02 (a): `W = S + P`, `S` a convex reference, `P` a finitely supported
even polynomial: local uniform absolute convergence (M-test on `ℓ¹`-balls) and summability. -/
theorem plane_locally_uniform_convex_add_poly {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {σ : ℕ → ℝ}
    (hσ : IsConvexReference p b σ) (P : ℕ →₀ ℝ) (N : ℕ) (R : ℝ) :
    ∃ M : ℕ → ℝ, Summable M ∧ ∀ z : FourierPlane N, ∑ i, ‖z i‖ ≤ R → ∀ j : ℕ,
      |(σ j + P j) * localCharge38 (planeReal N z) j| ≤ M j := by
  obtain ⟨B, hB⟩ := exists_coeff_bound_convex_add_poly hb hσ P
  exact plane_energy_bound hp hb (fun j => σ j + P j) B hB N R

end NlsGge.Signed.EnsembleAux
