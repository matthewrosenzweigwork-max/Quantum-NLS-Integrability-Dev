import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_009Growth
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! LLFP-Q2-009 (tail part): uniform integrability of polynomials along a family of probability
laws on `ℂ^d` with a uniform bound on one radial power `s^(D+1)`, where
`s(z) = ∑ j, ‖z j‖²` and `D` is the total degree of the polynomial.

Definition of uniform integrability used here (standard for a family of laws `η l`):
`f` is uniformly integrable for `(η l)` when every `f` is `η l`-integrable and
`∀ c > 0, ∃ T, ∀ l, ∫_{‖f‖ ≥ T} ‖f‖ dη_l ≤ c`. Only the tail threshold `T` is uniform in `l`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
namespace LiebLiniger.FixedPeriod.Quantum

/-- Uniform integrability of a family of laws `η l` for a function `f`: integrability for each
`l`, and uniformly small tails `∫_{‖f‖ ≥ T} ‖f‖ dη_l`. -/
def LLFPQ2009UniformIntegrable {E F : Type*} [MeasurableSpace E] [NormedAddCommGroup F]
    (η : ℕ → Measure E) (f : E → F) : Prop :=
  (∀ l, Integrable f (η l)) ∧
    ∀ c : ℝ, 0 < c → ∃ T : ℝ, ∀ l, ∫ z in {z | T ≤ ‖f z‖}, ‖f z‖ ∂(η l) ≤ c

/-- A polynomial is integrable against a finite measure once the radial power `s^(D+1)` is. -/
theorem llfpQ2009_integrable_eval {d : ℕ} {μ : Measure (Fin d → ℂ)} [IsFiniteMeasure μ]
    (P : MvPolynomial (Fin d ⊕ Fin d) ℂ)
    (hint : Integrable (fun z : Fin d → ℂ => (∑ j, ‖z j‖ ^ 2) ^ (P.totalDegree + 1)) μ) :
    Integrable (llfpQ2009Eval P) μ := by
  refine Integrable.mono' (g := fun z : Fin d → ℂ =>
      llfpQ2009Coeff P * 2 ^ P.totalDegree * (1 + (∑ j, ‖z j‖ ^ 2) ^ (P.totalDegree + 1)))
    (((integrable_const (1 : ℝ)).add hint).const_mul _)
    (llfpQ2009_continuous_eval P).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
  exact llfpQ2009_norm_eval_le_radial P z

/-- The tail integral of `|P|` on the radial set `{t ≤ s}`, `t ≥ 1`, is at most
`(∑|coeff| 2^D / t) ∫ s^(D+1)`. -/
theorem llfpQ2009_setIntegral_tail_le {d : ℕ} {μ : Measure (Fin d → ℂ)} [IsFiniteMeasure μ]
    (P : MvPolynomial (Fin d ⊕ Fin d) ℂ) (t : ℝ) (ht : 1 ≤ t)
    (hint : Integrable (fun z : Fin d → ℂ => (∑ j, ‖z j‖ ^ 2) ^ (P.totalDegree + 1)) μ) :
    ∫ z in {z : Fin d → ℂ | t ≤ ∑ j, ‖z j‖ ^ 2}, ‖llfpQ2009Eval P z‖ ∂μ ≤
      llfpQ2009Coeff P * 2 ^ P.totalDegree / t *
        ∫ z, (∑ j, ‖z j‖ ^ 2) ^ (P.totalDegree + 1) ∂μ := by
  have hmeas : MeasurableSet {z : Fin d → ℂ | t ≤ ∑ j, ‖z j‖ ^ 2} :=
    measurableSet_le measurable_const (by fun_prop)
  have htpos : 0 < t := by linarith
  have hK : 0 ≤ llfpQ2009Coeff P * 2 ^ P.totalDegree / t :=
    div_nonneg (mul_nonneg (llfpQ2009Coeff_nonneg P) (by positivity)) htpos.le
  have hnorm : Integrable (fun z => ‖llfpQ2009Eval P z‖) μ :=
    (llfpQ2009_integrable_eval P hint).norm
  calc ∫ z in {z : Fin d → ℂ | t ≤ ∑ j, ‖z j‖ ^ 2}, ‖llfpQ2009Eval P z‖ ∂μ
      ≤ ∫ z in {z : Fin d → ℂ | t ≤ ∑ j, ‖z j‖ ^ 2},
          llfpQ2009Coeff P * 2 ^ P.totalDegree / t * (∑ j, ‖z j‖ ^ 2) ^ (P.totalDegree + 1) ∂μ :=
        setIntegral_mono_on hnorm.integrableOn
          (hint.const_mul _).integrableOn hmeas
          fun z hz => llfpQ2009_norm_eval_le_on_tail P t ht z hz
    _ ≤ ∫ z, llfpQ2009Coeff P * 2 ^ P.totalDegree / t *
          (∑ j, ‖z j‖ ^ 2) ^ (P.totalDegree + 1) ∂μ :=
        setIntegral_le_integral (hint.const_mul _)
          (Filter.Eventually.of_forall fun z => mul_nonneg hK (pow_nonneg
            (Finset.sum_nonneg fun j _ => sq_nonneg _) _))
    _ = llfpQ2009Coeff P * 2 ^ P.totalDegree / t *
          ∫ z, (∑ j, ‖z j‖ ^ 2) ^ (P.totalDegree + 1) ∂μ := integral_const_mul _ _

/-- The polynomial family is uniformly integrable when the radial power `s^(D+1)` has a uniform
bound along the family. -/
theorem llfpQ2009_uniformIntegrable_eval {d : ℕ} (η : ℕ → Measure (Fin d → ℂ))
    [∀ l, IsFiniteMeasure (η l)] (P : MvPolynomial (Fin d ⊕ Fin d) ℂ) (B : ℝ)
    (hint : ∀ l, Integrable (fun z : Fin d → ℂ => (∑ j, ‖z j‖ ^ 2) ^ (P.totalDegree + 1)) (η l))
    (hB : ∀ l, ∫ z, (∑ j, ‖z j‖ ^ 2) ^ (P.totalDegree + 1) ∂(η l) ≤ B) :
    LLFPQ2009UniformIntegrable η (llfpQ2009Eval P) := by
  refine ⟨fun l => llfpQ2009_integrable_eval P (hint l), fun c hc => ?_⟩
  set C := llfpQ2009Coeff P with hCdef
  set B' : ℝ := max B 0 with hB'
  have hB'0 : 0 ≤ B' := le_max_right _ _
  set t : ℝ := max 1 (C * 2 ^ P.totalDegree * B' / c) with htdef
  have ht1 : 1 ≤ t := le_max_left _ _
  have htpos : 0 < t := by linarith
  have ht2 : C * 2 ^ P.totalDegree * B' / c ≤ t := le_max_right _ _
  have hkey : C * 2 ^ P.totalDegree * B' ≤ c * t := by
    have := (div_le_iff₀ hc).1 ht2
    linarith
  refine ⟨C * (1 + t) ^ P.totalDegree + 1, fun l => ?_⟩
  have hC0 : 0 ≤ C := llfpQ2009Coeff_nonneg P
  -- the threshold set is inside the radial tail `{t ≤ s}`
  have hsub : {z : Fin d → ℂ | C * (1 + t) ^ P.totalDegree + 1 ≤ ‖llfpQ2009Eval P z‖} ⊆
      {z : Fin d → ℂ | t ≤ ∑ j, ‖z j‖ ^ 2} := by
    intro z hz
    show t ≤ ∑ j, ‖z j‖ ^ 2
    by_contra h
    push_neg at h
    have hS0 : (0 : ℝ) ≤ ∑ j, ‖z j‖ ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    have h1 : (1 + ∑ j, ‖z j‖ ^ 2) ≤ 1 + t := by linarith
    have h2 : (1 + ∑ j, ‖z j‖ ^ 2) ^ P.totalDegree ≤ (1 + t) ^ P.totalDegree :=
      pow_le_pow_left₀ (by linarith) h1 _
    have h3 := llfpQ2009_norm_eval_le P z
    have h4 : C * (1 + ∑ j, ‖z j‖ ^ 2) ^ P.totalDegree ≤ C * (1 + t) ^ P.totalDegree :=
      mul_le_mul_of_nonneg_left h2 hC0
    simp only [Set.mem_setOf_eq] at hz
    linarith
  have hnorm : Integrable (fun z => ‖llfpQ2009Eval P z‖) (η l) :=
    (llfpQ2009_integrable_eval P (hint l)).norm
  calc ∫ z in {z : Fin d → ℂ | C * (1 + t) ^ P.totalDegree + 1 ≤ ‖llfpQ2009Eval P z‖},
        ‖llfpQ2009Eval P z‖ ∂(η l)
      ≤ ∫ z in {z : Fin d → ℂ | t ≤ ∑ j, ‖z j‖ ^ 2}, ‖llfpQ2009Eval P z‖ ∂(η l) :=
        setIntegral_mono_set hnorm.integrableOn
          (Filter.Eventually.of_forall fun z => norm_nonneg _)
          (Filter.Eventually.of_forall fun z hz => hsub hz)
    _ ≤ C * 2 ^ P.totalDegree / t * ∫ z, (∑ j, ‖z j‖ ^ 2) ^ (P.totalDegree + 1) ∂(η l) :=
        llfpQ2009_setIntegral_tail_le P t ht1 (hint l)
    _ ≤ C * 2 ^ P.totalDegree / t * B' :=
        mul_le_mul_of_nonneg_left ((hB l).trans (le_max_left _ _))
          (div_nonneg (mul_nonneg hC0 (by positivity)) htpos.le)
    _ ≤ c := by
        rw [div_mul_eq_mul_div, div_le_iff₀ htpos]
        linarith

/-- Uniform integrability passes to any function dominated in norm by a uniformly integrable one.
This gives the real and imaginary parts of a polynomial. -/
theorem llfpQ2009_uniformIntegrable_of_norm_le {E F G : Type*} [MeasurableSpace E]
    [NormedAddCommGroup F] [NormedAddCommGroup G] (η : ℕ → Measure E) {f : E → F} {g : E → G}
    (hg : LLFPQ2009UniformIntegrable η g) (hfg : ∀ z, ‖f z‖ ≤ ‖g z‖)
    (hf : ∀ l, Integrable f (η l)) : LLFPQ2009UniformIntegrable η f := by
  refine ⟨hf, fun c hc => ?_⟩
  obtain ⟨T, hT⟩ := hg.2 c hc
  refine ⟨T, fun l => ?_⟩
  have hgi : Integrable (fun z => ‖g z‖) (η l) := (hg.1 l).norm
  have hfi : Integrable (fun z => ‖f z‖) (η l) := (hf l).norm
  calc ∫ z in {z | T ≤ ‖f z‖}, ‖f z‖ ∂(η l)
      ≤ ∫ z in {z | T ≤ ‖f z‖}, ‖g z‖ ∂(η l) :=
        setIntegral_mono hfi.integrableOn hgi.integrableOn fun z => hfg z
    _ ≤ ∫ z in {z | T ≤ ‖g z‖}, ‖g z‖ ∂(η l) :=
        setIntegral_mono_set hgi.integrableOn
          (Filter.Eventually.of_forall fun z => norm_nonneg _)
          (Filter.Eventually.of_forall fun z hz => le_trans hz (hfg z))
    _ ≤ c := hT l

end LiebLiniger.FixedPeriod.Quantum
end
