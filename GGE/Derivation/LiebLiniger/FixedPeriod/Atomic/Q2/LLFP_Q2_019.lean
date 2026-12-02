import LiebLiniger.FixedPeriod.Atomic.Q0.LLFP_Q0_005
import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_019Sector

/-! # LLFP-Q2-019: the Weyl increment bound for the fixed-particle source field

Source: `fld:eq:Weyl` with the fixed-scaled-number increment estimate in the proof of
`fld:lem:Wigner` (frozen manuscript lines 1025-1030). For `h` in the one-particle space
`Lp ℂ 2 μ`, `B_ε(h) = exp(i√ε [a†(h)+a(h)])` is the Q0-003 Weyl operator `exponentialWeyl μ ε h`,
and `a†(h)+a(h)` acts on the `N`-particle symmetric sector through the accepted source field
`sourceFiniteParticleField`. For a unit `ψ ∈ Sym^N H` (`ψ : SymmetricSector μ N`, `‖ψ‖ = 1`),
`ε > 0`:

  `‖(B_ε(h) - Id)ψ‖² ≤ ε ‖(a†(h)+a(h))ψ‖² ≤ ε (2N+1) ‖h‖²`.

Route. `B_ε(h) = spectralExp Φ(h) √ε` by the accepted Q0-005 identity, where `Φ(h)` is the
self-adjoint closure of the field. The accepted EXT-STONE inequality
`‖(exp(itΦ)-1)ψ‖ ≤ |t|‖Φψ‖` on `Dom Φ` with `t = √ε` gives the first estimate, the sector
domain inclusion `llfpQ0005_sector_mem_domain` providing `ψ ∈ Dom Φ(h)` and
`llfpQ0005_sector_apply` identifying `Φ(h)ψ` with `(a†(h)+a(h))ψ`. The second estimate is the
sector bound `llfpQ2019_field_sq_le` of `LLFP_Q2_019Sector`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open LiebLiniger.FixedPeriod.EXT.Stone
namespace LiebLiniger.FixedPeriod.Quantum

variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]
local notation "H" => Lp ℂ 2 μ

/-- **LLFP-Q2-019 (original claim).** For a unit `ψ` of the `N`-particle symmetric sector, `ε > 0`
and `h ∈ H`:
`‖(B_ε(h) - Id)ψ‖² ≤ ε ‖(a†(h)+a(h))ψ‖²` and `ε ‖(a†(h)+a(h))ψ‖² ≤ ε (2N+1) ‖h‖²`, where
`B_ε(h) = exponentialWeyl μ ε h` is the Weyl operator and `a†(h)+a(h)` is the source field
`sourceFiniteParticleField μ h` applied to the sector-`N` vector `ψ`, viewed in the Fock space. -/
theorem llfpQ2019_weyl_increment_bound (N : ℕ) (ψ : SymmetricSector μ N) (hψ : ‖ψ‖ = 1)
    (ε : ℝ) (hε : 0 < ε) (h : H) :
    ‖exponentialWeyl μ ε h (lp.single 2 N ψ) - lp.single 2 N ψ‖ ^ 2 ≤
        ε * ‖sourceFiniteParticleFockEmbedding μ
          (sourceFiniteParticleField μ h
            (DirectSum.lof ℂ ℕ (fun j => SymmetricSector μ j) N ψ))‖ ^ 2 ∧
      ε * ‖sourceFiniteParticleFockEmbedding μ
          (sourceFiniteParticleField μ h
            (DirectSum.lof ℂ ℕ (fun j => SymmetricSector μ j) N ψ))‖ ^ 2 ≤
        ε * (2 * (N : ℝ) + 1) * ‖h‖ ^ 2 := by
  have hmem := llfpQ0005_sector_mem_domain μ h N ψ
  have hΦ := llfpQ0005_field_isSelfAdjoint μ h
  have hB := llfpQ0005_exponentialWeyl_eq_spectralExp μ h hΦ ε hε.le
  have hd := norm_spectralExp_sub_le' hΦ (Real.sqrt ε) ⟨lp.single 2 N ψ, hmem⟩
  rw [llfpQ0005_sector_apply] at hd
  have hfield := llfpQ2019_field_sq_le μ h N ψ
  have hsq : |Real.sqrt ε| ^ 2 = ε := by
    rw [sq_abs, Real.sq_sqrt hε.le]
  constructor
  · rw [hB]
    calc
      _ ≤ (|Real.sqrt ε| * ‖sourceFiniteParticleFockEmbedding μ
          (sourceFiniteParticleField μ h
            (DirectSum.lof ℂ ℕ (fun j => SymmetricSector μ j) N ψ))‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hd 2
      _ = _ := by rw [mul_pow, hsq]
  · calc
      _ ≤ ε * ((2 * (N : ℝ) + 1) * ‖h‖ ^ 2 * ‖ψ‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hfield hε.le
      _ = ε * (2 * (N : ℝ) + 1) * ‖h‖ ^ 2 := by rw [hψ]; ring

/-- The same claim on the physical circle `AddCircle L` with its unnormalised length measure
(`volume`), the physical instance of the one-particle space. -/
theorem llfpQ2019_physicalCircle_weyl_increment_bound (L : ℝ) [Fact (0 < L)] (N : ℕ)
    (ψ : SymmetricSector (volume : Measure (AddCircle L)) N) (hψ : ‖ψ‖ = 1)
    (ε : ℝ) (hε : 0 < ε) (h : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    ‖exponentialWeyl (volume : Measure (AddCircle L)) ε h (lp.single 2 N ψ) -
          lp.single 2 N ψ‖ ^ 2 ≤
        ε * ‖sourceFiniteParticleFockEmbedding (volume : Measure (AddCircle L))
          (sourceFiniteParticleField (volume : Measure (AddCircle L)) h
            (DirectSum.lof ℂ ℕ (fun j => SymmetricSector (volume : Measure (AddCircle L)) j) N ψ))‖ ^ 2 ∧
      ε * ‖sourceFiniteParticleFockEmbedding (volume : Measure (AddCircle L))
          (sourceFiniteParticleField (volume : Measure (AddCircle L)) h
            (DirectSum.lof ℂ ℕ (fun j => SymmetricSector (volume : Measure (AddCircle L)) j) N ψ))‖ ^ 2 ≤
        ε * (2 * (N : ℝ) + 1) * ‖h‖ ^ 2 :=
  llfpQ2019_weyl_increment_bound (volume : Measure (AddCircle L)) N ψ hψ ε hε h

end LiebLiniger.FixedPeriod.Quantum
