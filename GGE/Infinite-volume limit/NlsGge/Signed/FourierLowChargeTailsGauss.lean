import NlsGge.Measure.CountableGaussian
import NlsGge.Measure.FourierGaussian

/-!
# FP-15 generic lemma: exact finite-dimensional Gaussian integration against the countable complex Gaussian

For the countable proper-complex Gaussian `γ = countableComplexGaussian q` (rates `q n > 0`, all `n ∈ ℤ`, zero mode
included) and a function of the modes `|n| ≤ N` (index `modeIndex N i = i - N`), the integral against `γ` equals the integral
against planar Lebesgue measure on `ℂ^{2N+1}` with the product density `∏ᵢ (qᵢ/π) e^{-qᵢ|zᵢ|²}`.  Consequently, for an
abstract measurable energy `E = Ẽ + W` on the plane,
`∫ exp(-E + ∑ qᵢ|zᵢ|²) e^{W} dγ = ∏(qᵢ/π) · ∫ exp(-Ẽ) dz`,
and, for any positive comparison rates `ãᵢ`, this equals `∏(qᵢ/ãᵢ) · (∫ exp(-Ẽ) dz) / ∏(π/ãᵢ)`.
-/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Signed.FourierTailGauss

open MeasureTheory NlsGge.Pilot NlsGge.Measure
open scoped ENNReal

theorem lintegral_modes (N : ℕ) (q : ℤ → ℝ) (hq : ∀ n, 0 < q n) (g : FourierPlane N → ℝ≥0∞)
    (hg : Measurable g) :
    ∫⁻ c : ℤ → ℂ, g (fun i : Fin (2 * N + 1) => c (modeIndex N i)) ∂(countableComplexGaussian q) =
      ∫⁻ z : FourierPlane N, ENNReal.ofReal (∏ i, (q (modeIndex N i) / Real.pi) *
          Real.exp (-q (modeIndex N i) * ‖z i‖ ^ 2)) * g z ∂(planeVolume N) := by
  have hm : Measurable (fun c : ℤ → ℂ => fun i : Fin (2 * N + 1) => c (modeIndex N i)) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  rw [← lintegral_map hg hm, countableComplexGaussian_map_modes, fourierPlaneGaussian_density N q hq,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hg]
  rfl

/-- Exact integration identity for an abstract measurable energy `E = Ẽ + W` on the plane. -/
theorem lintegral_energy_identity (N : ℕ) (q : ℤ → ℝ) (hq : ∀ n, 0 < q n)
    (E Et W : FourierPlane N → ℝ) (hE : Measurable E) (hEt : Measurable Et) (hW : Measurable W)
    (hsplit : ∀ z, E z = Et z + W z) :
    ∫⁻ c : ℤ → ℂ, ENNReal.ofReal (Real.exp (-E (fun i => c (modeIndex N i)) +
        ∑ i : Fin (2 * N + 1), q (modeIndex N i) * ‖c (modeIndex N i)‖ ^ 2) *
        Real.exp (W (fun i => c (modeIndex N i)))) ∂(countableComplexGaussian q) =
      ENNReal.ofReal (∏ i : Fin (2 * N + 1), q (modeIndex N i) / Real.pi) *
        ∫⁻ z : FourierPlane N, ENNReal.ofReal (Real.exp (-Et z)) ∂(planeVolume N) := by
  have hg : Measurable (fun z : FourierPlane N => ENNReal.ofReal (Real.exp (-E z +
      ∑ i : Fin (2 * N + 1), q (modeIndex N i) * ‖z i‖ ^ 2) * Real.exp (W z))) := by
    refine ENNReal.measurable_ofReal.comp ?_
    have : Measurable fun z : FourierPlane N => ∑ i : Fin (2 * N + 1), q (modeIndex N i) * ‖z i‖ ^ 2 := by
      fun_prop
    exact (Real.measurable_exp.comp (hE.neg.add this)).mul (Real.measurable_exp.comp hW)
  rw [lintegral_modes N q hq _ hg]
  have hpt : ∀ z : FourierPlane N,
      ENNReal.ofReal (∏ i, (q (modeIndex N i) / Real.pi) * Real.exp (-q (modeIndex N i) * ‖z i‖ ^ 2)) *
        ENNReal.ofReal (Real.exp (-E z + ∑ i : Fin (2 * N + 1), q (modeIndex N i) * ‖z i‖ ^ 2) *
          Real.exp (W z)) =
      ENNReal.ofReal (∏ i : Fin (2 * N + 1), q (modeIndex N i) / Real.pi) *
        ENNReal.ofReal (Real.exp (-Et z)) := by
    intro z
    have hden : 0 ≤ ∏ i, (q (modeIndex N i) / Real.pi) * Real.exp (-q (modeIndex N i) * ‖z i‖ ^ 2) :=
      Finset.prod_nonneg fun i _ => by
        have := hq (modeIndex N i); positivity
    rw [← ENNReal.ofReal_mul hden, ← ENNReal.ofReal_mul
      (Finset.prod_nonneg fun i _ => by have := hq (modeIndex N i); positivity)]
    congr 1
    rw [Finset.prod_mul_distrib, ← Real.exp_sum]
    have e1 : ∑ i : Fin (2 * N + 1), -q (modeIndex N i) * ‖z i‖ ^ 2 =
        -∑ i : Fin (2 * N + 1), q (modeIndex N i) * ‖z i‖ ^ 2 := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [e1, hsplit z]
    have hex : Real.exp (-∑ i : Fin (2 * N + 1), q (modeIndex N i) * ‖z i‖ ^ 2) *
        (Real.exp (-(Et z + W z) + ∑ i : Fin (2 * N + 1), q (modeIndex N i) * ‖z i‖ ^ 2) *
          Real.exp (W z)) = Real.exp (-Et z) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [mul_assoc, hex]
  simp_rw [hpt]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- Relative form: for any positive comparison rates `ãᵢ`, the integral equals
`∏(qᵢ/ãᵢ) · (∫ exp(-Ẽ) dz) / ∏(π/ãᵢ)` (the spec's `D_N⁻¹ Z^F_{S̃;S̃}` when `ã = S̃(2πn/L)`, `q = S(2πn/L)`). -/
theorem lintegral_energy_identity_relative (N : ℕ) (q : ℤ → ℝ) (hq : ∀ n, 0 < q n)
    (qt : Fin (2 * N + 1) → ℝ) (hqt : ∀ i, 0 < qt i)
    (E Et W : FourierPlane N → ℝ) (hE : Measurable E) (hEt : Measurable Et) (hW : Measurable W)
    (hsplit : ∀ z, E z = Et z + W z) :
    ∫⁻ c : ℤ → ℂ, ENNReal.ofReal (Real.exp (-E (fun i => c (modeIndex N i)) +
        ∑ i : Fin (2 * N + 1), q (modeIndex N i) * ‖c (modeIndex N i)‖ ^ 2) *
        Real.exp (W (fun i => c (modeIndex N i)))) ∂(countableComplexGaussian q) =
      ENNReal.ofReal (∏ i : Fin (2 * N + 1), q (modeIndex N i) / qt i) *
        ((∫⁻ z : FourierPlane N, ENNReal.ofReal (Real.exp (-Et z)) ∂(planeVolume N)) /
          ENNReal.ofReal (∏ i : Fin (2 * N + 1), Real.pi / qt i)) := by
  rw [lintegral_energy_identity N q hq E Et W hE hEt hW hsplit]
  have hP : 0 < ∏ i : Fin (2 * N + 1), Real.pi / qt i :=
    Finset.prod_pos fun i _ => div_pos Real.pi_pos (hqt i)
  have hQ : ∏ i : Fin (2 * N + 1), q (modeIndex N i) / Real.pi =
      (∏ i : Fin (2 * N + 1), q (modeIndex N i) / qt i) / ∏ i : Fin (2 * N + 1), Real.pi / qt i := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have := hqt i; have := Real.pi_pos
    field_simp
  have hnum : 0 ≤ ∏ i : Fin (2 * N + 1), q (modeIndex N i) / qt i :=
    Finset.prod_nonneg fun i _ => (div_pos (hq _) (hqt i)).le
  rw [hQ, ENNReal.ofReal_div_of_pos hP]
  simp only [div_eq_mul_inv]
  ring

end NlsGge.Signed.FourierTailGauss
