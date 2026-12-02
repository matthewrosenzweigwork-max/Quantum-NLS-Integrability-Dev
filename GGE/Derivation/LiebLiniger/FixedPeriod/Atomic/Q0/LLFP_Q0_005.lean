import LiebLiniger.FixedPeriod.Atomic.Q0.LLFP_Q0_005Group

/-! # LLFP-Q0-005: Fock field self-adjointness and the Weyl exponential

Source: `fld:eq:Weyl` (frozen manuscript lines 1025-1030).  For `f` in the one-particle space
`Lp ℂ 2 μ` (`μ` finite, σ-finite; the physical case is `volume` on `AddCircle L`), with
`A_f = a†(f) + a(f)` the source field on the algebraic finite-particle domain
(`llfpQ0005FieldOperator`) and `Φ(f) = llfpQ0005Field μ f` its closure:

1. `Φ(f)` is self-adjoint (`llfpQ0005_field_isSelfAdjoint`), i.e. `A_f` is essentially
   self-adjoint;
2. every fixed particle sector lies in `Dom Φ(f)` and `Φ(f) ψ = A_f ψ` there
   (`llfpQ0005_sector_mem_domain`, `llfpQ0005_sector_apply`);
3. for every `ε ≥ 0`, the bounded Weyl operator `V_{ε,f} = exponentialWeyl μ ε f` of Q0-003 equals
   the accepted-Stone spectral exponential `exp(i √ε Φ(f)) = spectralExp hΦ (√ε)`
   (`llfpQ0005_exponentialWeyl_eq_spectralExp`), with sign convention
   `d/dt U_f(t) v |_{t=0} = i Φ(f) v` (`llfpQ0005_hasDerivAt_field`).

The exponential is the accepted strong-Yosida `spectralExp` of the self-adjoint operator; it is
not defined as the Weyl operator. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open LiebLiniger.FixedPeriod.EXT.Stone
namespace LiebLiniger.FixedPeriod.Quantum

variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]
local notation "H" => Lp ℂ 2 μ

/-- **(1)** The closure `Φ(f)` of `A_f = a†(f) + a(f)` is self-adjoint. -/
theorem llfpQ0005_field_isSelfAdjoint (f : H) :
    IsSelfAdjoint (llfpQ0005Field μ f) := by
  rw [llfpQ0005Field_eq_generator]
  exact (llfpQ0005WeylGroup μ f).isSelfAdjoint_generator

/-- **(2a)** Every fixed particle sector lies in the domain of `Φ(f)`. -/
theorem llfpQ0005_sector_mem_domain (f : H) (n : ℕ) (v : SymmetricSector μ n) :
    lp.single 2 n v ∈ (llfpQ0005Field μ f).domain := by
  have hmem : sourceFiniteParticleFockEmbedding μ
      (DirectSum.lof ℂ ℕ (fun j => SymmetricSector μ j) n v) ∈
      (llfpQ0005FieldOperator μ f).domain := LinearMap.mem_range_self _ _
  rw [sourceFiniteParticleFockEmbedding_lof] at hmem
  exact (llfpQ0005FieldOperator_le_field μ f).1 hmem

/-- **(2b)** On a fixed sector `Φ(f)` acts as the source field `A_f`:
the explicit creation-plus-annihilation sector formula. -/
theorem llfpQ0005_sector_apply (f : H) (n : ℕ) (v : SymmetricSector μ n) :
    llfpQ0005Field μ f ⟨lp.single 2 n v, llfpQ0005_sector_mem_domain μ f n v⟩ =
      sourceFiniteParticleFockEmbedding μ (sourceFiniteParticleField μ f
        (DirectSum.lof ℂ ℕ (fun j => SymmetricSector μ j) n v)) := by
  have hmem : sourceFiniteParticleFockEmbedding μ
      (DirectSum.lof ℂ ℕ (fun j => SymmetricSector μ j) n v) ∈
      (llfpQ0005FieldOperator μ f).domain := LinearMap.mem_range_self _ _
  rw [← llfpQ0005FieldOperator_apply]
  symm
  exact (llfpQ0005FieldOperator_le_field μ f).2 (by simp)

/-- **(2c)** The fixed-sector action: `Φ(f)` sends the `n`-particle vector `v` to
`a†(f) v + a(f) v` in sectors `n+1` and `n-1`. -/
theorem llfpQ0005_sector_apply_explicit (f : H) (n : ℕ) (v : SymmetricSector μ n) :
    llfpQ0005Field μ f ⟨lp.single 2 n v, llfpQ0005_sector_mem_domain μ f n v⟩ =
      lp.single 2 (n + 1) (sourceWickCreation μ 1 f n v) +
        sourceFiniteParticleFockEmbedding μ (sourceFiniteParticleAnnihilation μ 1 f
          (DirectSum.lof ℂ ℕ (fun j => SymmetricSector μ j) n v)) := by
  rw [llfpQ0005_sector_apply, sourceFiniteParticleField_lof, map_add,
    sourceFiniteParticleFockEmbedding_lof]

/-- Sign convention: for `v ∈ Dom Φ(f)`, `d/dt U_f(t) v |_{t=0} = + i Φ(f) v`. -/
theorem llfpQ0005_hasDerivAt_field (f : H) (v : (llfpQ0005Field μ f).domain) :
    HasDerivAt (fun t : ℝ => weylOperator μ t f (v : FockSpace μ))
      (Complex.I • llfpQ0005Field μ f v) 0 := by
  have hmem : ((v : FockSpace μ), llfpQ0005Field μ f v) ∈
      (llfpQ0005Field μ f).graph := (llfpQ0005Field μ f).mem_graph v
  rw [llfpQ0005Field_graph] at hmem
  exact (llfpQ0005_hasDerivAt_iff_mem_closedGraph μ f _ _).mpr hmem

/-- Domain of `Φ(f)` = the strong-differentiability domain of the Weyl orbit at `0`
(together with the value of the derivative). -/
theorem llfpQ0005_domain_iff_hasDerivAt (f : H) (v : FockSpace μ) :
    v ∈ (llfpQ0005Field μ f).domain ↔
      ∃ w : FockSpace μ, HasDerivAt (fun t : ℝ => weylOperator μ t f v) w 0 := by
  rw [llfpQ0005Field_eq_generator]
  exact (llfpQ0005WeylGroup μ f).generator_domain_iff v

/-- **(3)** For every `ε ≥ 0` the Q0-003 bounded Weyl operator `V_{ε,f}` is the spectral
exponential `exp(i √ε Φ(f))` of the self-adjoint closure of the source field. -/
theorem llfpQ0005_exponentialWeyl_eq_spectralExp (f : H)
    (hΦ : IsSelfAdjoint (llfpQ0005Field μ f)) (ε : ℝ) (_hε : 0 ≤ ε) :
    exponentialWeyl μ ε f = spectralExp hΦ (Real.sqrt ε) := by
  obtain ⟨hG, hU⟩ := (llfpQ0005WeylGroup μ f).stone_existence
  have hcongr := spectralExp_congr (llfpQ0005Field_eq_generator μ f).symm hG hΦ
  have := hU (Real.sqrt ε)
  rw [hcongr] at this
  exact this

/-- The one-parameter group `U_f(t) = V_{1,tf}` is `exp(i t Φ(f))` for every real `t`. -/
theorem llfpQ0005_weylGroup_eq_spectralExp (f : H)
    (hΦ : IsSelfAdjoint (llfpQ0005Field μ f)) (t : ℝ) :
    exponentialWeyl μ 1 ((t : ℂ) • f) = spectralExp hΦ t := by
  obtain ⟨hG, hU⟩ := (llfpQ0005WeylGroup μ f).stone_existence
  have hcongr := spectralExp_congr (llfpQ0005Field_eq_generator μ f).symm hG hΦ
  have := hU t
  rw [hcongr, llfpQ0005WeylGroup_U_eq_exponentialWeyl] at this
  exact this

/-- `ε = 0`: both sides are the identity. -/
theorem llfpQ0005_exponentialWeyl_zero (f : H)
    (hΦ : IsSelfAdjoint (llfpQ0005Field μ f)) :
    exponentialWeyl μ 0 f = 1 ∧ spectralExp hΦ (Real.sqrt 0) = 1 := by
  refine ⟨?_, ?_⟩
  · rw [exponentialWeyl, Real.sqrt_zero]
    exact weylOperator_realParameter_zero μ f
  · rw [← llfpQ0005_exponentialWeyl_eq_spectralExp μ f hΦ 0 le_rfl, exponentialWeyl,
      Real.sqrt_zero]
    exact weylOperator_realParameter_zero μ f

/-- Conclusion of the node, packaged: self-adjointness, sector domain and action, derivative
sign, and the exponential identity for all `ε ≥ 0`. -/
theorem llfpQ0005_main (f : H) :
    ∃ hΦ : IsSelfAdjoint (llfpQ0005Field μ f),
      (∀ (n : ℕ) (v : SymmetricSector μ n),
        ∃ h : lp.single 2 n v ∈ (llfpQ0005Field μ f).domain,
          llfpQ0005Field μ f ⟨lp.single 2 n v, h⟩ =
            sourceFiniteParticleFockEmbedding μ (sourceFiniteParticleField μ f
              (DirectSum.lof ℂ ℕ (fun j => SymmetricSector μ j) n v))) ∧
      (∀ ε : ℝ, 0 ≤ ε → exponentialWeyl μ ε f = spectralExp hΦ (Real.sqrt ε)) :=
  ⟨llfpQ0005_field_isSelfAdjoint μ f,
    fun n v => ⟨llfpQ0005_sector_mem_domain μ f n v, llfpQ0005_sector_apply μ f n v⟩,
    fun ε hε => llfpQ0005_exponentialWeyl_eq_spectralExp μ f _ ε hε⟩

/-- The same node on the physical circle of arbitrary positive period `L`, with the source's
unnormalised length measure. -/
theorem llfpQ0005_physicalCircle_main (L : ℝ) [Fact (0 < L)]
    (f : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    ∃ hΦ : IsSelfAdjoint (llfpQ0005Field (volume : Measure (AddCircle L)) f),
      (∀ (n : ℕ) (v : SymmetricSector (volume : Measure (AddCircle L)) n),
        ∃ h : lp.single 2 n v ∈
            (llfpQ0005Field (volume : Measure (AddCircle L)) f).domain,
          llfpQ0005Field (volume : Measure (AddCircle L)) f ⟨lp.single 2 n v, h⟩ =
            sourceFiniteParticleFockEmbedding (volume : Measure (AddCircle L))
              (sourceFiniteParticleField (volume : Measure (AddCircle L)) f
                (DirectSum.lof ℂ ℕ
                  (fun j => SymmetricSector (volume : Measure (AddCircle L)) j) n v))) ∧
      (∀ ε : ℝ, 0 ≤ ε → exponentialWeyl (volume : Measure (AddCircle L)) ε f =
        spectralExp hΦ (Real.sqrt ε)) :=
  llfpQ0005_main (volume : Measure (AddCircle L)) f

end LiebLiniger.FixedPeriod.Quantum
