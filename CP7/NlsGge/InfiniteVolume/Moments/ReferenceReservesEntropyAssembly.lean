import NlsGge.InfiniteVolume.Moments.ReferenceReservesExtensive

/-!
# Compact physical entropy and same-reference normalization

The final analytic assembly in proof:MO-13, for arbitrary smooth-field
probability measures with a given extensive higher-charge reserve. The tilted
law and normalizer are explicit. Their identification with the canonical laws
and Gaussian-relative normalizers is a separate fixed-period obligation.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open NlsGge.Hierarchy.Positive NlsGge.Signed NlsGge.Signed.Periodic
open scoped ENNReal

namespace NlsGge.InfiniteVolume.Moments.ReferenceReserves

/-- All entropy, log-likelihood and normalizer conclusions use the SAME
actual normalized tilt. D and CP precede the period, measure and parameters.
The reserve and base-normalizer bounds are explicit analytic premises about an
arbitrary measure, not assumed unnamed FP inputs or a physical root theorem. -/
theorem compact_physical_entropy_normalizer_of_reserve
    (m : ℕ) (K : Set (Fin (m + 1) → ℝ)) (hK : IsCompact K)
    (k : ℕ) (hmk : m < k) (ε : ℝ) (hε : 0 < ε)
    (E C₀ : ℝ) (hE : 0 ≤ E) (hC₀ : 0 ≤ C₀) :
    ∃ D CP : ℝ, 0 ≤ D ∧ 0 ≤ CP ∧
      ∀ (L : ℝ) (_hL : 0 < L), 1 ≤ L →
      ∀ (μ : Measure (SmoothPeriodic L)) [IsProbabilityMeasure μ],
      Integrable (fun u : SmoothPeriodic L =>
        Real.exp (ε * periodCharge k L u.val.toFun)) μ →
      Real.log (∫ u : SmoothPeriodic L,
        Real.exp (ε * periodCharge k L u.val.toFun) ∂μ) ≤ E * L →
      ∀ Z : ℝ, Real.exp (-(C₀ * L)) ≤ Z → Z ≤ 1 → ∀ a ∈ K,
        let F := fun u : SmoothPeriodic L =>
          -(∑ i : Fin (m + 1), a i * periodCharge i.val L u.val.toFun)
        let M := ∫ u, Real.exp (F u) ∂μ
        let ν := μ.tilted F
        Integrable (fun u => Real.exp (2 * |F u|)) μ ∧
        0 < ∫ u, Real.exp (2 * |F u|) ∂μ ∧
        Real.log (∫ u, Real.exp (2 * |F u|) ∂μ) ≤ D * L ∧
        Real.exp (-(D * L / 2)) ≤ M ∧ M ≤ Real.exp (D * L / 2) ∧
        IsProbabilityMeasure ν ∧
        Integrable (fun u => Real.exp (|F u|)) ν ∧
        (∫ u, Real.exp (|F u|) ∂ν) ≤ Real.exp (3 * D * L / 2) ∧
        Integrable F ν ∧ Integrable (fun u => |F u|) ν ∧ ν ≪ μ ∧
        Integrable (llr ν μ) ν ∧
        (∀ᵐ u ∂ν, llr ν μ u = F u - Real.log M) ∧
        InformationTheory.klDiv ν μ < ⊤ ∧
        (InformationTheory.klDiv ν μ).toReal = (∫ u, F u ∂ν) - Real.log M ∧
        0 ≤ (∫ u, F u ∂ν) - Real.log M ∧
        (∫ u, F u ∂ν) - Real.log M ≤ 2 * D * L ∧
        Real.exp (-(CP * L)) ≤ Z * M ∧ Z * M ≤ Real.exp (CP * L) := by
  obtain ⟨C, hC, hbound⟩ := compact_physical_entropy_of_reserve m K hK k hmk ε hε
  let D := C + E
  refine ⟨D, C₀ + D / 2, add_nonneg hC hE, by positivity,
    fun L hL _ μ _ hres hlog Z hZlo hZhi a ha => ?_⟩
  intro F M ν
  obtain ⟨h₂, hlog₂, -, hMlo, hMhi, _⟩ :=
    hbound L hL μ hres E hlog a ha
  have hFm : Measurable F := (Finset.measurable_sum Finset.univ (fun i _ =>
    ((FiniteGap.measurable_periodCharge_smoothLocal L i.val).comp
      measurable_subtype_coe).const_mul (a i))).neg
  have hlog₂' : Real.log (∫ u, Real.exp (2 * |F u|) ∂μ) ≤ D * L := hlog₂
  have hnorm : Real.exp (-((C₀ + D / 2) * L)) ≤ Z * M ∧
      Z * M ≤ Real.exp ((C₀ + D / 2) * L) :=
    normalizer_mul_bounds hC₀ hL.le hZlo hZhi (by simpa only [neg_div] using hMlo) hMhi
  have hent := tilt_entropy_bound μ F hFm h₂ (D * L) hlog₂'
  have hent' : IsProbabilityMeasure ν ∧
      Integrable (fun u => Real.exp (|F u|)) ν ∧
      (∫ u, Real.exp (|F u|) ∂ν) ≤ Real.exp (3 * D * L / 2) ∧
      Integrable F ν ∧ Integrable (fun u => |F u|) ν ∧ ν ≪ μ ∧
      Integrable (llr ν μ) ν ∧
      (∀ᵐ u ∂ν, llr ν μ u = F u - Real.log M) ∧
      InformationTheory.klDiv ν μ < ⊤ ∧
      (InformationTheory.klDiv ν μ).toReal = (∫ u, F u ∂ν) - Real.log M ∧
      0 ≤ (∫ u, F u ∂ν) - Real.log M ∧
      (∫ u, F u ∂ν) - Real.log M ≤ 2 * D * L := by
    simpa only [mul_assoc] using hent
  exact ⟨h₂, integral_exp_pos h₂, hlog₂',
    by simpa only [neg_div] using hMlo, hMhi,
    hent'.1, hent'.2.1, hent'.2.2.1, hent'.2.2.2.1,
    hent'.2.2.2.2.1, hent'.2.2.2.2.2.1, hent'.2.2.2.2.2.2.1,
    hent'.2.2.2.2.2.2.2.1, hent'.2.2.2.2.2.2.2.2.1,
    hent'.2.2.2.2.2.2.2.2.2.1, hent'.2.2.2.2.2.2.2.2.2.2.1,
    hent'.2.2.2.2.2.2.2.2.2.2.2, hnorm⟩

end NlsGge.InfiniteVolume.Moments.ReferenceReserves
