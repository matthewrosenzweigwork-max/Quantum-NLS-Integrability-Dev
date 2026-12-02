import LiebLiniger.FixedPeriod.Quantum.Q2027CompactContraction
import LiebLiniger.FixedPeriod.Quantum.Q2027SectorBlockContinuity

/-! Whole Q2-027: pass the ACTUAL finite Fourier Wick product to compact
kernels in operator norm on each fixed complete input/output sector. Every
bounded block is the literal component of the same physical finite-particle
map; no topology on the algebraic direct sum is postulated. All compactness
and contraction convergence inputs are earned in the direct preceding modules.
SOURCE ONLY / UNCOMPILED. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped Topology BigOperators
namespace LiebLiniger.FixedPeriod.Quantum
variable (L : ℝ) [Fact (0 < L)]

/-- Actual finite full-Fourier product identity as equality of bounded physical
n-to-ell sector blocks, derived by literal direct-sum component evaluation. -/
theorem physicalFourierCompressed_wick_product_sectorBlock (D : ℕ) (epsilon : ℝ)
    (hepsilon : 0 < epsilon) (p q r s n ell : ℕ)
    (A : SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) q)
    (B : SymmetricSector (volume : Measure (AddCircle L)) r →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) s) :
    let Ad := ((symmetricFourierProjection L D q).comp A).comp
      (symmetricFourierProjection L D p)
    let Bd := ((symmetricFourierProjection L D s).comp B).comp
      (symmetricFourierProjection L D r)
    sourceWickProductSectorBlock (volume : Measure (AddCircle L)) epsilon Ad Bd n ell =
      sourceWickDerivativeProductSectorBlock (volume : Measure (AddCircle L)) epsilon Ad Bd n ell := by
  have hg := q2027PhysicalFourier_wick_product L D epsilon hepsilon p q r s A B
  dsimp only at hg ⊢
  apply ContinuousLinearMap.ext
  intro v
  rw [sourceWickProductSectorBlock_apply_component,
    sourceWickDerivativeProductSectorBlock_apply_component]
  exact congrArg (fun T : Module.End ℂ
    (SourceFiniteParticleSpace (volume : Measure (AddCircle L))) =>
      DirectSum.component ℂ ℕ (fun n : ℕ => ↥(SymmetricSector (volume : Measure (AddCircle L)) n)) ell
        (T (DirectSum.lof ℂ ℕ (fun n : ℕ => ↥(SymmetricSector (volume : Measure (AddCircle L)) n)) n v))) hg

/-- A norm difference converging to zero gives convergence in the same normed space. -/
private theorem q2027_tendsto_of_norm_difference {E : Type*} [NormedAddCommGroup E]
    (f : ℕ → E) (x : E) (h : Tendsto (fun n => ‖f n - x‖) atTop (𝓝 (0 : ℝ))) :
    Tendsto f atTop (𝓝 x) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr h

/-- Equal continuous functions have equal limits along the same converging pair. -/
private theorem q2027_equal_of_continuous_pair_limits {α β γ : Type*}
    [TopologicalSpace α] [TopologicalSpace β] [TopologicalSpace γ] [T2Space γ]
    (F G : α × β → γ) (hF : Continuous F) (hG : Continuous G)
    (Ad : ℕ → α) (Bd : ℕ → β) (A : α) (B : β)
    (hA : Tendsto Ad atTop (𝓝 A)) (hB : Tendsto Bd atTop (𝓝 B))
    (heq : ∀ D, F (Ad D, Bd D) = G (Ad D, Bd D)) : F (A, B) = G (A, B) := by
  have hleft := (hF.tendsto (A, B)).comp (hA.prodMk_nhds hB)
  have hright := (hG.tendsto (A, B)).comp (hA.prodMk_nhds hB)
  exact tendsto_nhds_unique hleft
    (hright.congr' (Filter.Eventually.of_forall (fun D => (heq D).symm)))

/-- Actual compact-kernel Wick identity as equality of bounded maps on each
fixed complete input/output sector. The finite Fourier product passes to the
operator-norm limit using earned Q1-010 Wick block continuity and actual source
contraction continuity. No weak/strong topology substitute is used. -/
theorem physicalCompactKernel_wick_product_sectorBlock (epsilon : ℝ) (hepsilon : 0 < epsilon)
    (p q r s n ell : ℕ)
    (A : SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) q)
    (B : SymmetricSector (volume : Measure (AddCircle L)) r →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) s)
    (hA : IsCompactOperator A) (hB : IsCompactOperator B) :
    sourceWickProductSectorBlock (volume : Measure (AddCircle L)) epsilon A B n ell =
      sourceWickDerivativeProductSectorBlock (volume : Measure (AddCircle L)) epsilon A B n ell := by
  let Ad : ℕ → SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) q :=
    fun D => ((symmetricFourierProjection L D q).comp A).comp (symmetricFourierProjection L D p)
  let Bd : ℕ → SymmetricSector (volume : Measure (AddCircle L)) r →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) s :=
    fun D => ((symmetricFourierProjection L D s).comp B).comp (symmetricFourierProjection L D r)
  have hA0 : Tendsto Ad atTop (𝓝 A) :=
    q2027_tendsto_of_norm_difference
      (E := SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
        SymmetricSector (volume : Measure (AddCircle L)) q)
      Ad A (compactKernel_compress_norm_tendsto L p q A hA)
  have hB0 : Tendsto Bd atTop (𝓝 B) :=
    q2027_tendsto_of_norm_difference
      (E := SymmetricSector (volume : Measure (AddCircle L)) r →L[ℂ]
        SymmetricSector (volume : Measure (AddCircle L)) s)
      Bd B (compactKernel_compress_norm_tendsto L r s B hB)
  exact q2027_equal_of_continuous_pair_limits
    (α := SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) q)
    (β := SymmetricSector (volume : Measure (AddCircle L)) r →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) s)
    (γ := SymmetricSector (volume : Measure (AddCircle L)) n →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) ell)
    (fun z => sourceWickProductSectorBlock (volume : Measure (AddCircle L)) epsilon z.1 z.2 n ell)
    (fun z => sourceWickDerivativeProductSectorBlock (volume : Measure (AddCircle L)) epsilon z.1 z.2 n ell)
    (continuous_sourceWickProductSectorBlock (volume : Measure (AddCircle L))
      epsilon hepsilon.le p q r s n ell)
    (continuous_sourceWickDerivativeProductSectorBlock (volume : Measure (AddCircle L))
      epsilon hepsilon.le p q r s n ell)
    Ad Bd A B hA0 hB0
    (fun D => physicalFourierCompressed_wick_product_sectorBlock L D epsilon hepsilon p q r s n ell A B)

/-- The SAME physical compact-kernel product on all finite-particle vectors,
reassembled from actual bounded sector equalities. Only literal inclusions and
component totality of the algebraic direct sum are used; no direct-sum norm. -/
theorem physicalCompactKernel_wick_product (epsilon : ℝ) (hepsilon : 0 < epsilon)
    (p q r s : ℕ)
    (A : SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) q)
    (B : SymmetricSector (volume : Measure (AddCircle L)) r →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) s)
    (hA : IsCompactOperator A) (hB : IsCompactOperator B) :
    sourceFiniteParticleWick (volume : Measure (AddCircle L)) epsilon A *
        sourceFiniteParticleWick (volume : Measure (AddCircle L)) epsilon B =
      ∑ j ∈ Finset.range (min p s + 1), ((epsilon : ℂ) ^ j / (j.factorial : ℂ)) •
        sourceFiniteParticleWick (volume : Measure (AddCircle L)) epsilon
          (sourceDerivativeContractionKernel (volume : Measure (AddCircle L)) A B j) := by
  apply DirectSum.linearMap_ext
  intro n
  apply LinearMap.ext
  intro v
  apply DirectSum.ext_component ℂ
  intro ell
  change DirectSum.component ℂ ℕ (fun n : ℕ => ↥(SymmetricSector (volume : Measure (AddCircle L)) n)) ell
    (sourceFiniteParticleWick (volume : Measure (AddCircle L)) epsilon A
      (sourceFiniteParticleWick (volume : Measure (AddCircle L)) epsilon B
        (DirectSum.lof ℂ ℕ (fun n : ℕ => ↥(SymmetricSector (volume : Measure (AddCircle L)) n)) n v))) =
    DirectSum.component ℂ ℕ (fun n : ℕ => ↥(SymmetricSector (volume : Measure (AddCircle L)) n)) ell
      (sourceWickDerivativeProduct (volume : Measure (AddCircle L)) epsilon A B
        (DirectSum.lof ℂ ℕ (fun n : ℕ => ↥(SymmetricSector (volume : Measure (AddCircle L)) n)) n v))
  rw [← sourceWickProductSectorBlock_apply_component,
    ← sourceWickDerivativeProductSectorBlock_apply_component]
  exact congrArg (fun T => T v)
    (physicalCompactKernel_wick_product_sectorBlock L epsilon hepsilon p q r s n ell A B hA hB)

/-- WHOLE source Q2-027: actual compact-kernel Wick product, every actual
source contraction compact, and SAME physical finite-Fourier contraction
approximants converging in operator norm. All degrees, empty sectors,
unavailable orders and the physical vacuum are included without new premises. -/
theorem physicalCompactKernel_wick_product_and_contractions (epsilon : ℝ)
    (hepsilon : 0 < epsilon) (p q r s : ℕ)
    (A : SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) q)
    (B : SymmetricSector (volume : Measure (AddCircle L)) r →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) s)
    (hA : IsCompactOperator A) (hB : IsCompactOperator B) :
    (sourceFiniteParticleWick (volume : Measure (AddCircle L)) epsilon A *
        sourceFiniteParticleWick (volume : Measure (AddCircle L)) epsilon B =
      ∑ j ∈ Finset.range (min p s + 1), ((epsilon : ℂ) ^ j / (j.factorial : ℂ)) •
        sourceFiniteParticleWick (volume : Measure (AddCircle L)) epsilon
          (sourceDerivativeContractionKernel (volume : Measure (AddCircle L)) A B j)) ∧
    (∀ j : ℕ, IsCompactOperator
      (sourceDerivativeContractionKernel (volume : Measure (AddCircle L)) A B j)) ∧
    (∀ j : ℕ, Tendsto (fun D => ‖sourceDerivativeContractionKernel (volume : Measure (AddCircle L))
        (((symmetricFourierProjection L D q).comp A).comp (symmetricFourierProjection L D p))
        (((symmetricFourierProjection L D s).comp B).comp (symmetricFourierProjection L D r)) j -
      sourceDerivativeContractionKernel (volume : Measure (AddCircle L)) A B j‖)
      atTop (𝓝 (0 : ℝ))) :=
  ⟨physicalCompactKernel_wick_product L epsilon hepsilon p q r s A B hA hB,
    (fun j => compactKernel_sourceDerivativeContraction_isCompact L p q r s j A B hA hB),
    (fun j => compactKernel_contraction_compress_norm_tendsto L p q r s j A B hA hB)⟩
end LiebLiniger.FixedPeriod.Quantum

end
