import LiebLiniger.FixedPeriod.Atomic.EXT.LLFP_EXT_BetheChi

/-! LLFP-EXT-BETHE / EXT-TRANSFER-EIGENVALUE support (F2, G3), second module: `χ_k` as an element
of the accepted symmetric sector.

`betheChiLp L ε k` is the `L²` class of the coordinate Bethe vector on the centered interval box
`[-L/2, L/2]^N` with ordinary (unnormalized) Lebesgue measure `transferCoordinateMeasure L N`.
Pointwise permutation invariance (`betheChi_comp_perm`) makes it a fixed vector of the actual
permutation average `symmetrizeL2`, i.e. an element `betheChiSector L ε k` of
`SymmetricSector (transferIntervalMeasure L) N`.  Transport along the accepted unitary
`circleIntervalSymmetricSectorEquiv` gives the corresponding element of the physical
`SymmetricSector (volume : Measure (AddCircle L)) N`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped BigOperators

namespace LiebLiniger.FixedPeriod.EXT.BetheChi
open LiebLiniger.FixedPeriod.Quantum

variable {N : ℕ}

/-- The `L²(J^N)` class of the coordinate Bethe vector, `J = [-L/2, L/2]`. -/
def betheChiLp (L ε : ℝ) (k : Fin N → ℂ) : ProductL2 (transferIntervalMeasure L) (Fin N) :=
  (betheChi_memLp L ε k 2).toLp (betheChi ε k)

theorem betheChiLp_coeFn (L ε : ℝ) (k : Fin N → ℂ) :
    (betheChiLp L ε k : (Fin N → ℝ) → ℂ) =ᵐ[transferCoordinateMeasure L N] betheChi ε k :=
  MemLp.coeFn_toLp _

/-- `χ_k` is fixed by every actual coordinate permutation unitary. -/
theorem permutationL2_betheChiLp (L ε : ℝ) (k : Fin N → ℂ) (σ : Equiv.Perm (Fin N)) :
    permutationL2 (transferIntervalMeasure L) σ (betheChiLp L ε k) = betheChiLp L ε k := by
  apply Lp.ext
  have h1 : (permutationL2 (transferIntervalMeasure L) σ (betheChiLp L ε k) :
      (Fin N → ℝ) → ℂ) =ᵐ[transferCoordinateMeasure L N]
      fun x => betheChiLp L ε k (coordinatePermutation σ x) :=
    Lp.coeFn_compMeasurePreserving (betheChiLp L ε k)
      (coordinatePermutation_measurePreserving (transferIntervalMeasure L) σ)
  have h2 := (coordinatePermutation_measurePreserving
    (transferIntervalMeasure L) σ).quasiMeasurePreserving.ae_eq_comp (betheChiLp_coeFn L ε k)
  filter_upwards [h1, h2, betheChiLp_coeFn L ε k] with x hx1 hx2 hx3
  dsimp only [Function.comp_apply] at hx1 hx2
  rw [hx1, hx2, hx3]
  have : coordinatePermutation (X := ℝ) σ x = x ∘ σ := by
    funext i; simp
  rw [this, betheChi_comp_perm]

/-- **`χ_k` as an element of the accepted interval symmetric sector** (`G3`). -/
def betheChiSector (L ε : ℝ) (k : Fin N → ℂ) : SymmetricSector (transferIntervalMeasure L) N :=
  ⟨betheChiLp L ε k, (mem_symmetricSectorSpace _ _ _).mpr
    (symmetrizeL2_of_fixed _ _ (permutationL2_betheChiLp L ε k))⟩

@[simp] theorem betheChiSector_coe (L ε : ℝ) (k : Fin N → ℂ) :
    (betheChiSector L ε k : ProductL2 (transferIntervalMeasure L) (Fin N)) =
      betheChiLp L ε k := rfl

variable (L : ℝ) [Fact (0 < L)]

/-- `χ_k` transported to the physical symmetric sector on the mass-`L` circle by the accepted
unitary `circleIntervalSymmetricSectorEquiv`. -/
def betheChiCircleSector (ε : ℝ) (k : Fin N → ℂ) :
    SymmetricSector (volume : Measure (AddCircle L)) N :=
  (circleIntervalSymmetricSectorEquiv L N).symm (betheChiSector L ε k)

theorem circleIntervalSymmetricSectorEquiv_betheChiCircleSector (ε : ℝ) (k : Fin N → ℂ) :
    circleIntervalSymmetricSectorEquiv L N (betheChiCircleSector L ε k) =
      betheChiSector L ε k :=
  (circleIntervalSymmetricSectorEquiv L N).apply_symm_apply _

theorem norm_betheChiCircleSector (ε : ℝ) (k : Fin N → ℂ) :
    ‖betheChiCircleSector L ε k‖ = ‖betheChiSector L ε k‖ :=
  (circleIntervalSymmetricSectorEquiv L N).symm.norm_map _

end LiebLiniger.FixedPeriod.EXT.BetheChi
