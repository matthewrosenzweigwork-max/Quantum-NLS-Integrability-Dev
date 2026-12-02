import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_004Char

/-! LLFP-Q2-004, step 8a: the trace pairing in a clean abstract Hilbert context.

If a weak coherent resolution (`hweak`) holds for the unimodular weight `g`, then for a
positive `ρ` with square-summable columns of `ρ^{1/2}`:

  ∫ g(z) <c_z, ρ c_z> dν = κ Σ_a <b_a, ρ B b_a>.

The nonnegative Born density is dominated column by column by the resolution. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate BigOperators ENNReal
namespace LiebLiniger.FixedPeriod.Quantum

section Generic
variable {H ι Z : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Countable ι] [MeasurableSpace Z] (ν : Measure Z)
  (b : HilbertBasis ι ℂ H)

theorem q2004_generic_trace_symm (ρ : H →L[ℂ] H) (hρ : ρ.IsPositive)
    (hR : Summable (fun a => ‖CFC.sqrt ρ (b a)‖ ^ 2)) (A : H →L[ℂ] H) :
    Summable (fun a => ⟪b a, ρ (A (b a))⟫_ℂ) ∧
    ∑' a, ⟪b a, ρ (A (b a))⟫_ℂ = ∑' a, ⟪CFC.sqrt ρ (b a), A (CFC.sqrt ρ (b a))⟫_ℂ := by
  set R : H →L[ℂ] H := CFC.sqrt ρ with hRdef
  have hpos : R.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg ρ)
  have hSA : IsSelfAdjoint R := hpos.isSelfAdjoint
  have hρ0 : 0 ≤ ρ := ContinuousLinearMap.nonneg_iff_isPositive.mpr hρ
  have hRR : ∀ x, R (R x) = ρ x := fun x =>
    congrArg (fun T : H →L[ℂ] H => T x) (CFC.sqrt_mul_sqrt_self ρ hρ0)
  have hQ : Summable (fun a => ‖(R.comp A) (b a)‖ ^ 2) := q2004_summable_comp b R A hSA hR
  obtain ⟨h1, h2, h3⟩ := q2004_trace_comm b R (R.comp A) hR hQ
  have e1 : ∀ a, ⟪b a, R ((R.comp A) (b a))⟫_ℂ = ⟪b a, ρ (A (b a))⟫_ℂ := by
    intro a
    rw [ContinuousLinearMap.comp_apply, hRR]
  have e2 : ∀ c, ⟪b c, (R.comp A) (R (b c))⟫_ℂ = ⟪R (b c), A (R (b c))⟫_ℂ := by
    intro c
    rw [ContinuousLinearMap.comp_apply, ← hpos.inner_left_eq_inner_right]
  refine ⟨?_, ?_⟩
  · simpa only [e1] using h1
  · have h4 := h3
    simp only [e1] at h4
    rw [h4]
    exact tsum_congr e2

/-- Column sum of the nonnegative Born density, as a complex-valued series. -/
theorem q2004_generic_born_hasSum (ρ : H →L[ℂ] H) (hρ : ρ.IsPositive) (x : H) :
    HasSum (fun a => ((‖⟪x, CFC.sqrt ρ (b a)⟫_ℂ‖ ^ 2 : ℝ) : ℂ))
      (((⟪x, ρ x⟫_ℂ).re : ℝ) : ℂ) := by
  set R : H →L[ℂ] H := CFC.sqrt ρ with hRdef
  have hpos : R.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg ρ)
  have hre := positiveOperator_sqrt_norm_sq ρ hρ x
  have hps := NlsGge.Pilot.hasSum_complex_norm_sq_inner_of_hilbertBasis b (R x)
  have hterm : ∀ a, ‖⟪b a, R x⟫_ℂ‖ ^ 2 = ‖⟪x, R (b a)⟫_ℂ‖ ^ 2 := by
    intro a
    rw [← hpos.inner_left_eq_inner_right, norm_inner_symm]
  have hps' : HasSum (fun a => ‖⟪x, R (b a)⟫_ℂ‖ ^ 2) (‖R x‖ ^ 2) := by
    simpa only [hterm] using hps
  rw [hre]
  exact Complex.hasSum_ofReal.mpr hps'

theorem q2004_generic_characteristic {c : Z → H} {g : Z → ℂ} {Bk : H →L[ℂ] H} {κ : ℂ}
    (hres : ∀ v : H, Integrable (fun z => ‖⟪c z, v⟫_ℂ‖ ^ 2) ν ∧
      (∫ z, ‖⟪c z, v⟫_ℂ‖ ^ 2 ∂ν) = ‖v‖ ^ 2)
    (hg : AEStronglyMeasurable g ν) (hgn : ∀ z, ‖g z‖ = 1)
    (hweak : ∀ φ ψ : H, (∫ z, g z * (⟪φ, c z⟫_ℂ * ⟪c z, ψ⟫_ℂ) ∂ν) = κ * ⟪φ, Bk ψ⟫_ℂ)
    (ρ : H →L[ℂ] H) (hρ : ρ.IsPositive)
    (hR : Summable (fun a => ‖CFC.sqrt ρ (b a)‖ ^ 2)) :
    (∫ z, g z * (((⟪c z, ρ (c z)⟫_ℂ).re : ℝ) : ℂ) ∂ν) = κ * ∑' a, ⟪b a, ρ (Bk (b a))⟫_ℂ := by
  set R : H →L[ℂ] H := CFC.sqrt ρ with hRdef
  let F : ι → Z → ℂ := fun a z => g z * ((‖⟪c z, R (b a)⟫_ℂ‖ ^ 2 : ℝ) : ℂ)
  have hpt : ∀ z, g z * (((⟪c z, ρ (c z)⟫_ℂ).re : ℝ) : ℂ) = ∑' a, F a z := by
    intro z
    exact ((q2004_generic_born_hasSum b ρ hρ (c z)).mul_left (g z)).tsum_eq.symm
  have hmeas : ∀ a, AEStronglyMeasurable (F a) ν := by
    intro a
    exact hg.mul (Complex.continuous_ofReal.comp_aestronglyMeasurable
      (hres (R (b a))).1.aestronglyMeasurable)
  have hnorm : ∀ a z, ‖F a z‖ₑ = ENNReal.ofReal (‖⟪c z, R (b a)⟫_ℂ‖ ^ 2) := by
    intro a z
    rw [← ofReal_norm_eq_enorm, norm_mul, hgn, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg _)]
  have hlint : ∀ a, ∫⁻ z, ‖F a z‖ₑ ∂ν = ENNReal.ofReal (‖R (b a)‖ ^ 2) := by
    intro a
    simp_rw [hnorm]
    rw [← ofReal_integral_eq_lintegral_ofReal (hres (R (b a))).1
      (Filter.Eventually.of_forall fun z => sq_nonneg _), (hres (R (b a))).2]
  have hfin : (∑' a, ∫⁻ z, ‖F a z‖ₑ ∂ν) ≠ ⊤ := by
    simp_rw [hlint]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hR]
    exact ENNReal.ofReal_ne_top
  have hF : ∀ a, ∫ z, F a z ∂ν = κ * ⟪R (b a), Bk (R (b a))⟫_ℂ := by
    intro a
    rw [← hweak]
    congr 1
    funext z
    simp only [F]
    congr 1
    rw [← inner_conj_symm (R (b a)) (c z)]
    rw [Complex.conj_mul']
    push_cast
    rfl
  simp_rw [hpt]
  rw [integral_tsum hmeas hfin]
  simp_rw [hF]
  rw [tsum_mul_left]
  congr 1
  exact (q2004_generic_trace_symm b ρ hρ hR Bk).2.symm

theorem q2004_generic_sqrt_summable (ρ : H →L[ℂ] H) (hρ : ρ.IsPositive)
    (htr : (∑' a, ENNReal.ofReal (⟪b a, ρ (b a)⟫_ℂ).re) ≠ ⊤) :
    Summable (fun a => ‖CFC.sqrt ρ (b a)‖ ^ 2) := by
  apply q2004_summable_of_energy_ne_top b (CFC.sqrt ρ)
  have h : (∑' a, ENNReal.ofReal (‖CFC.sqrt ρ (b a)‖ ^ 2)) =
      ∑' a, ENNReal.ofReal (⟪b a, ρ (b a)⟫_ℂ).re := by
    apply tsum_congr
    intro a
    rw [positiveOperator_sqrt_norm_sq ρ hρ]
  rw [h]
  exact htr

theorem q2004_withDensity_char {Z' : Type} [MeasurableSpace Z'] (ν' : Measure Z') (D : Z' → ℝ)
    (hD : ∀ z, 0 ≤ D z) (hm : AEStronglyMeasurable D ν') (g : Z' → ℂ) :
    ∫ z, g z ∂(ν'.withDensity fun z => ENNReal.ofReal (D z)) = ∫ z, g z * (D z : ℂ) ∂ν' := by
  rw [integral_withDensity_eq_integral_toReal_smul₀ hm.aemeasurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun z => ?_
  simp only [ENNReal.toReal_ofReal (hD z), Complex.real_smul]
  exact mul_comm _ _

end Generic

end LiebLiniger.FixedPeriod.Quantum
end
