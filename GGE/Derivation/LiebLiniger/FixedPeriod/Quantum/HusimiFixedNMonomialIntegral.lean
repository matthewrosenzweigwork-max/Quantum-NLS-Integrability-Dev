import LiebLiniger.FixedPeriod.Quantum.HusimiMixedMonomialMoments
import LiebLiniger.FixedPeriod.Quantum.FixedNStateHusimi

/-! Mixed polynomial moments of the SAME actual fixed-N Husimi law.
Positivity is earned from the original physical state before replacing the
withDensity representative by its complex occupation density. SOURCE ONLY. -/
noncomputable section
open MeasureTheory
open scoped ComplexConjugate ComplexOrder
namespace LiebLiniger.FixedPeriod.Quantum

lemma finiteOccupationMatrixRealDensity_coe {ι : Type*} [Fintype ι] {d : ℕ}
    (ε : ℝ) (hε : 0 < ε) (α : ι → Fin d → ℕ) (ρ : Matrix ι ι ℂ)
    (hρ : ρ.PosSemidef) (z : Fin d → ℂ) :
    (finiteOccupationMatrixRealDensity ε α ρ z : ℂ) =
      finiteOccupationMatrixDensity ε α ρ z := by
  have him := (Complex.nonneg_iff.mp
    (finiteOccupationMatrixDensity_nonneg ε hε α ρ hρ z)).2
  apply Complex.ext
  · rfl
  · simpa only [Complex.ofReal_im] using him

/-- Genuine L1 for every complex monomial under the actual positive Husimi measure. -/
theorem integrable_finiteOccupationHusimiMeasure_monomial {ι : Type*} [Fintype ι] {d : ℕ}
    (ε : ℝ) (hε : 0 < ε) (α : ι → Fin d → ℕ) (ρ : Matrix ι ι ℂ)
    (hρ : ρ.PosSemidef) (p q : Fin d → ℕ) :
    Integrable (husimiCoordinateMonomial p q) (finiteOccupationHusimiMeasure ε α ρ) := by
  unfold finiteOccupationHusimiMeasure
  apply (integrable_withDensity_iff_integrable_smul'
    ((continuous_finiteOccupationMatrixRealDensity ε α ρ).measurable.ennreal_ofReal)
    (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top)).mpr
  simp only [ENNReal.toReal_ofReal
    (finiteOccupationMatrixRealDensity_nonneg ε hε α ρ hρ _),
    RCLike.real_smul_eq_coe_mul]
  have h := integrable_finiteOccupationMatrixDensity_monomial ε hε α ρ p q
  exact h.congr (Filter.Eventually.of_forall fun z => by
    change husimiCoordinateMonomial p q z * finiteOccupationMatrixDensity ε α ρ z =
      (finiteOccupationMatrixRealDensity ε α ρ z : ℂ) * husimiCoordinateMonomial p q z
    rw [finiteOccupationMatrixRealDensity_coe ε hε α ρ hρ]
    exact mul_comm _ _)

/-- The actual positive withDensity measure has the full off-diagonal moment.
Trace-one is unnecessary for an integral identity, and no diagonal state is assumed. -/
theorem finiteOccupationHusimiMeasure_monomial_moment {ι : Type*} [Fintype ι] {d : ℕ}
    (ε : ℝ) (hε : 0 < ε) (α : ι → Fin d → ℕ) (ρ : Matrix ι ι ℂ)
    (hρ : ρ.PosSemidef) (p q : Fin d → ℕ) :
    (∫ z : Fin d → ℂ, husimiCoordinateMonomial p q z
      ∂finiteOccupationHusimiMeasure ε α ρ) =
      ∑ i, ∑ j, ρ i j *
        ∏ k, coherentMixedMomentValue ε (α j k) (α i k) (p k) (q k) := by
  have _hi := integrable_finiteOccupationHusimiMeasure_monomial ε hε α ρ hρ p q
  unfold finiteOccupationHusimiMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    ((continuous_finiteOccupationMatrixRealDensity ε α ρ).measurable.ennreal_ofReal)
    (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal
    (finiteOccupationMatrixRealDensity_nonneg ε hε α ρ hρ _),
    RCLike.real_smul_eq_coe_mul]
  calc
    _ = ∫ z : Fin d → ℂ,
        husimiCoordinateMonomial p q z * finiteOccupationMatrixDensity ε α ρ z := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun z => by
        change (finiteOccupationMatrixRealDensity ε α ρ z : ℂ) * husimiCoordinateMonomial p q z =
          husimiCoordinateMonomial p q z * finiteOccupationMatrixDensity ε α ρ z
        rw [finiteOccupationMatrixRealDensity_coe ε hε α ρ hρ]
        exact mul_comm _ _
    _ = _ := integral_finiteOccupationMatrixDensity_monomial ε hε α ρ p q

variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]

/-- The SAME original physical state supplies positivity, all coherences, and
all occupation blocks. No assumed reduced-state moment or normalization premise. -/
theorem fixedNStateHusimiMeasure_monomial_moment {d : ℕ}
    (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e) (ε : ℝ) (hε : 0 < ε)
    (N : ℕ) (ψ : SymmetricSector μ N) (p q : Fin d → ℕ) :
    Integrable (husimiCoordinateMonomial p q) (fixedNStateHusimiMeasure μ e he ε N ψ) ∧
    (∫ z : Fin d → ℂ, husimiCoordinateMonomial p q z
      ∂fixedNStateHusimiMeasure μ e he ε N ψ) =
      ∑ i : FixedNModeOccupationIndex N d, ∑ j : FixedNModeOccupationIndex N d,
        fixedNReducedMatrix μ e he N ψ i j *
          ∏ k, coherentMixedMomentValue ε (fixedNModeOccupation j k)
            (fixedNModeOccupation i k) (p k) (q k) := by
  exact ⟨integrable_finiteOccupationHusimiMeasure_monomial ε hε _ _
      (fixedNReducedMatrix_posSemidef μ e he N ψ) p q,
    finiteOccupationHusimiMeasure_monomial_moment ε hε _ _
      (fixedNReducedMatrix_posSemidef μ e he N ψ) p q⟩

end LiebLiniger.FixedPeriod.Quantum
