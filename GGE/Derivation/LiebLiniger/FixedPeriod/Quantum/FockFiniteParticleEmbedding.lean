import LiebLiniger.FixedPeriod.Quantum.OneModeWickNormalOrder
import LiebLiniger.FixedPeriod.Quantum.FockSpace

/-! Q0-005, SOURCE ONLY, NOT COMPILED OR REVIEWED. The full algebraic direct
sum is placed into the already defined complete Hilbert direct sum. Density
uses all complete sectors, without any finite-mode approximation. This is an
operator-domain prerequisite, not an unbounded-operator or closure theorem. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped DirectSum Topology BigOperators
namespace LiebLiniger.FixedPeriod.Quantum
variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]

/-- The canonical linear inclusion of every complete finite-particle sector. -/
def sourceFiniteParticleFockEmbedding : SourceFiniteParticleSpace μ →ₗ[ℂ] FockSpace μ :=
  DirectSum.toModule ℂ ℕ (FockSpace μ) (fun n =>
    (lp.singleContinuousLinearMap ℂ (fun n => SymmetricSector μ n) 2 n).toLinearMap)

@[simp] theorem sourceFiniteParticleFockEmbedding_lof (n : ℕ)
    (v : SymmetricSector μ n) :
    sourceFiniteParticleFockEmbedding μ
      (DirectSum.lof ℂ ℕ (fun n => SymmetricSector μ n) n v) =
      lp.single 2 n v := by
  rw [sourceFiniteParticleFockEmbedding, DirectSum.toModule_lof]
  rfl

/-- Inclusion preserves each literal complete-sector coordinate. -/
theorem sourceFiniteParticleFockEmbedding_apply (v : SourceFiniteParticleSpace μ)
    (n : ℕ) : sourceFiniteParticleFockEmbedding μ v n = v n := by
  classical
  induction v using DirectSum.induction_on with
  | zero => simp only [map_zero, lp.coeFn_zero, Pi.zero_apply, DirectSum.zero_apply]
  | of i x =>
    have hm : sourceFiniteParticleFockEmbedding μ
        (DirectSum.of (fun n => SymmetricSector μ n) i x) =
        lp.single (E := fun j : ℕ => SymmetricSector μ j) 2 i x := by
      simpa only [DirectSum.lof_eq_of] using
        sourceFiniteParticleFockEmbedding_lof μ i x
    calc
      sourceFiniteParticleFockEmbedding μ
          (DirectSum.of (fun n => SymmetricSector μ n) i x) n =
          lp.single (E := fun j : ℕ => SymmetricSector μ j) 2 i x n :=
        congrArg (fun v : FockSpace μ => v n) hm
      _ = DirectSum.of (fun n => SymmetricSector μ n) i x n := by
        by_cases h : i = n
        · subst n
          simp only [lp.single_apply_self, DirectSum.of_eq_same]
        · rw [lp.single_apply_ne (E := fun j : ℕ => SymmetricSector μ j)
            2 i x (Ne.symm h)]
          simp only [DirectSum.of_apply, h, ↓reduceDIte]
  | add v w hv hw =>
    simpa only [map_add, lp.coeFn_add, Pi.add_apply, DirectSum.add_apply, hv, hw]

/-- No two finite-particle vectors are identified in the completed Fock carrier. -/
theorem sourceFiniteParticleFockEmbedding_injective :
    Function.Injective (sourceFiniteParticleFockEmbedding μ) := by
  intro v w h
  ext n
  rw [← sourceFiniteParticleFockEmbedding_apply, ← sourceFiniteParticleFockEmbedding_apply, h]

/-- The actual finite-particle truncation, retaining all sector vectors below N. -/
def sourceFockTruncation (v : FockSpace μ) (N : ℕ) : SourceFiniteParticleSpace μ :=
  ∑ n ∈ Finset.range N,
    DirectSum.lof ℂ ℕ (fun n => SymmetricSector μ n) n (v n)

/-- Its inclusion is the canonical Hilbert-direct-sum partial sum. -/
theorem sourceFiniteParticleFockEmbedding_truncation (v : FockSpace μ) (N : ℕ) :
    sourceFiniteParticleFockEmbedding μ (sourceFockTruncation μ v N) =
      ∑ n ∈ Finset.range N, lp.single 2 n (v n) := by
  simp only [sourceFockTruncation, map_sum, sourceFiniteParticleFockEmbedding_lof]

/-- Truncations converge in the genuine Fock norm for every vector. -/
theorem tendsto_sourceFockTruncation (v : FockSpace μ) :
    Tendsto (fun N : ℕ => sourceFiniteParticleFockEmbedding μ
      (sourceFockTruncation μ v N)) atTop (𝓝 v) := by
  simpa only [sourceFiniteParticleFockEmbedding_truncation] using
    (lp.hasSum_single (E := fun n : ℕ => SymmetricSector μ n)
      (p := 2) (by norm_num) v).tendsto_sum_nat

/-- The finite-particle domain is dense in the complete physical Fock space. -/
theorem denseRange_sourceFiniteParticleFockEmbedding :
    DenseRange (sourceFiniteParticleFockEmbedding μ) := by
  rw [denseRange_iff_closure_range]
  apply Set.eq_univ_iff_forall.mpr
  intro v
  exact mem_closure_of_tendsto (tendsto_sourceFockTruncation μ v)
    (Filter.Eventually.of_forall fun N => ⟨sourceFockTruncation μ v N, rfl⟩)

end LiebLiniger.FixedPeriod.Quantum
