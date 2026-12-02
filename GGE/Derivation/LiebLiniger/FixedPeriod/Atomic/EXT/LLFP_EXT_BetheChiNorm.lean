import LiebLiniger.FixedPeriod.Atomic.EXT.LLFP_EXT_BetheChiNonvanishing

/-! LLFP-EXT-BETHE / EXT-TRANSFER-EIGENVALUE support (F2), fourth module: positivity of
`‖χ_k‖` and the normalization `Ψ_k = χ_k / ‖χ_k‖`.

For real pairwise distinct `k` and `ε > 0` the coordinate Bethe vector is nonzero in
`L²([-L/2, L/2]^N, dx)` (ordinary Lebesgue measure; no `N!` or `L^{-N}` is inserted), so its
normalization in the norm of `SymmetricSector (transferIntervalMeasure L) N`, equivalently (via the
accepted isometry `circleIntervalSymmetricSectorEquiv`) of the physical circle sector, is a unit
vector.  The norm is the genuine `L²` norm `‖χ_k‖² = ∫ |χ_k|² dx`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped BigOperators InnerProductSpace

namespace LiebLiniger.FixedPeriod.EXT.BetheChi
open LiebLiniger.FixedPeriod.Quantum

variable {N : ℕ}

/-- The centered interval box `[-L/2, L/2]^N`. -/
def centeredBox (L : ℝ) (N : ℕ) : Set (Fin N → ℝ) := Set.univ.pi fun _ => Set.Icc (-L / 2) (L / 2)

theorem transferCoordinateMeasure_eq_restrict (L : ℝ) :
    transferCoordinateMeasure L N =
      (Measure.pi fun _ : Fin N => (volume : Measure ℝ)).restrict (centeredBox L N) := by
  unfold centeredBox
  rw [Measure.restrict_pi_pi]
  rfl

/-- An open subset of the increasing chamber lying in the open box. -/
def openChamberBox (L : ℝ) (N : ℕ) : Set (Fin N → ℝ) :=
  incrChamber N ∩ {x | ∀ a, -L / 2 < x a ∧ x a < L / 2}

theorem isOpen_openChamberBox (L : ℝ) (N : ℕ) : IsOpen (openChamberBox L N) := by
  refine (isOpen_incrChamber N).inter ?_
  have : {x : Fin N → ℝ | ∀ a, -L / 2 < x a ∧ x a < L / 2} =
      ⋂ a : Fin N, ({x : Fin N → ℝ | -L / 2 < x a} ∩ {x : Fin N → ℝ | x a < L / 2}) := by
    ext x; simp
  rw [this]
  exact isOpen_iInter_of_finite fun a =>
    (isOpen_lt continuous_const (continuous_apply a)).inter
      (isOpen_lt (continuous_apply a) continuous_const)

theorem openChamberBox_subset (L : ℝ) (N : ℕ) : openChamberBox L N ⊆ centeredBox L N := by
  intro x hx a _
  exact ⟨(hx.2 a).1.le, (hx.2 a).2.le⟩

/-- The equally spaced point `x_a = -L/2 + L (a+1)/(N+1)` lies in the open chamber-box. -/
theorem chamberPoint_mem {L : ℝ} (hL : 0 < L) (N : ℕ) :
    (fun a : Fin N => -L / 2 + L * (((a : ℕ) : ℝ) + 1) / ((N : ℝ) + 1)) ∈ openChamberBox L N := by
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  refine ⟨fun i j hij => ?_, fun a => ⟨?_, ?_⟩⟩
  · have : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) := by exact_mod_cast hij
    have h : L * (((i : ℕ) : ℝ) + 1) / ((N : ℝ) + 1) < L * (((j : ℕ) : ℝ) + 1) / ((N : ℝ) + 1) := by
      apply div_lt_div_of_pos_right _ hN
      nlinarith
    linarith
  · have : 0 < L * (((a : ℕ) : ℝ) + 1) / ((N : ℝ) + 1) := by positivity
    linarith
  · have ha : ((a : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast a.isLt
    have : L * (((a : ℕ) : ℝ) + 1) / ((N : ℝ) + 1) < L / 2 + L / 2 := by
      rw [div_lt_iff₀ hN]
      have : L * (((a : ℕ) : ℝ) + 1) ≤ L * N := mul_le_mul_of_nonneg_left ha hL.le
      nlinarith
    linarith

/-- If `χ_k = 0` a.e. on the box then `χ_k` vanishes a.e. on the open chamber-box w.r.t. Lebesgue
measure on `ℝ^N`. -/
theorem betheChiIncr_ae_zero_of_ae_zero {L ε : ℝ} (k : Fin N → ℂ)
    (h : betheChi ε k =ᵐ[transferCoordinateMeasure L N] 0) :
    betheChiIncr ε k =ᵐ[(Measure.pi fun _ : Fin N => (volume : Measure ℝ)).restrict
      (openChamberBox L N)] 0 := by
  have hmeas : MeasurableSet (openChamberBox L N) := (isOpen_openChamberBox L N).measurableSet
  rw [transferCoordinateMeasure_eq_restrict] at h
  have h1 := ae_restrict_of_ae (s := openChamberBox L N) h
  rw [Measure.restrict_restrict hmeas, Set.inter_eq_left.mpr (openChamberBox_subset L N)] at h1
  filter_upwards [h1, ae_restrict_mem hmeas] with x hx hxU
  rw [← betheChi_eq_incr ε k hxU.1]
  exact hx

/-- **Nonvanishing.**  For real injective `κ` and `ε ≠ 0` the coordinate Bethe vector is not
a.e. zero on the box. -/
theorem betheChi_not_ae_zero {L : ℝ} (hL : 0 < L) {ε : ℝ} (hε : ε ≠ 0) {κ : Fin N → ℝ}
    (hκ : Function.Injective κ) :
    ¬ (betheChi ε (fun a => (κ a : ℂ)) =ᵐ[transferCoordinateMeasure L N] 0) := by
  intro h
  have h1 := betheChiIncr_ae_zero_of_ae_zero (L := L) (fun a => (κ a : ℂ)) h
  have heq := Measure.eqOn_open_of_ae_eq h1 (isOpen_openChamberBox L N)
    (continuous_betheChiIncr ε _).continuousOn continuousOn_const
  have hz := chamberPoint_mem hL N
  refine not_eventuallyEq_zero_betheChiIncr hε hκ
    (fun a : Fin N => -L / 2 + L * (((a : ℕ) : ℝ) + 1) / ((N : ℝ) + 1)) ?_
  exact Filter.eventuallyEq_of_mem ((isOpen_openChamberBox L N).mem_nhds hz) heq

theorem betheChiLp_ne_zero {L : ℝ} (hL : 0 < L) {ε : ℝ} (hε : ε ≠ 0) {κ : Fin N → ℝ}
    (hκ : Function.Injective κ) : betheChiLp L ε (fun a => (κ a : ℂ)) ≠ 0 := by
  intro h
  apply betheChi_not_ae_zero hL hε hκ
  have h0 := betheChiLp_coeFn L ε (fun a => (κ a : ℂ))
  rw [h] at h0
  exact (h0.symm.trans (Lp.coeFn_zero _ _ _))

/-- `‖χ_k‖² = ∫ |χ_k|² dx` over the box with ordinary Lebesgue measure. -/
theorem norm_betheChiLp_sq (L ε : ℝ) (k : Fin N → ℂ) :
    ‖betheChiLp L ε k‖ ^ 2 = ∫ x, ‖betheChi ε k x‖ ^ 2 ∂(transferCoordinateMeasure L N) := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (betheChiLp L ε k)
  rw [L2.inner_def] at h
  have h2 : ∫ a, ⟪(betheChiLp L ε k : (Fin N → ℝ) → ℂ) a, (betheChiLp L ε k : (Fin N → ℝ) → ℂ) a⟫_ℂ
      ∂(transferCoordinateMeasure L N) =
      ∫ a, (((‖betheChi ε k a‖ ^ 2 : ℝ)) : ℂ) ∂(transferCoordinateMeasure L N) := by
    refine integral_congr_ae ?_
    filter_upwards [betheChiLp_coeFn L ε k] with a ha
    rw [ha, inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  rw [h2, integral_complex_ofReal] at h
  have h3 : ((‖betheChiLp L ε k‖ ^ 2 : ℝ) : ℂ) =
      ((∫ x, ‖betheChi ε k x‖ ^ 2 ∂(transferCoordinateMeasure L N) : ℝ) : ℂ) := by
    push_cast
    exact h.symm
  exact Complex.ofReal_injective h3

/-- **Positivity**: `0 < ‖χ_k‖` for real pairwise distinct `k` and `ε > 0`. -/
theorem norm_betheChiSector_pos {L : ℝ} (hL : 0 < L) {ε : ℝ} (hε : 0 < ε) {κ : Fin N → ℝ}
    (hκ : Function.Injective κ) :
    0 < ‖betheChiSector L ε (fun a => (κ a : ℂ))‖ := by
  apply norm_pos_iff.mpr
  intro h
  apply betheChiLp_ne_zero hL hε.ne' hκ
  exact congrArg Subtype.val h

/-- **The normalized coordinate Bethe vector** `Ψ_k = χ_k / ‖χ_k‖`, in the interval carrier. -/
def betheNormalizedSector (L ε : ℝ) (k : Fin N → ℂ) :
    SymmetricSector (transferIntervalMeasure L) N :=
  ((‖betheChiSector L ε k‖ : ℝ) : ℂ)⁻¹ • betheChiSector L ε k

theorem norm_betheNormalizedSector {L : ℝ} (hL : 0 < L) {ε : ℝ} (hε : 0 < ε) {κ : Fin N → ℝ}
    (hκ : Function.Injective κ) :
    ‖betheNormalizedSector L ε (fun a => (κ a : ℂ))‖ = 1 := by
  have hpos := norm_betheChiSector_pos hL hε hκ
  unfold betheNormalizedSector
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
  exact inv_mul_cancel₀ hpos.ne'

variable (L : ℝ) [Fact (0 < L)]

/-- The normalized coordinate Bethe vector on the physical circle carrier. -/
def betheNormalizedCircleSector (ε : ℝ) (k : Fin N → ℂ) :
    SymmetricSector (volume : Measure (AddCircle L)) N :=
  ((‖betheChiCircleSector L ε k‖ : ℝ) : ℂ)⁻¹ • betheChiCircleSector L ε k

theorem circleIntervalSymmetricSectorEquiv_betheNormalizedCircleSector (ε : ℝ) (k : Fin N → ℂ) :
    circleIntervalSymmetricSectorEquiv L N (betheNormalizedCircleSector L ε k) =
      betheNormalizedSector L ε k := by
  unfold betheNormalizedCircleSector betheNormalizedSector
  rw [map_smul, circleIntervalSymmetricSectorEquiv_betheChiCircleSector, norm_betheChiCircleSector]

theorem norm_betheNormalizedCircleSector {ε : ℝ} (hε : 0 < ε) {κ : Fin N → ℝ}
    (hκ : Function.Injective κ) :
    ‖betheNormalizedCircleSector L ε (fun a => (κ a : ℂ))‖ = 1 := by
  rw [← (circleIntervalSymmetricSectorEquiv L N).norm_map,
    circleIntervalSymmetricSectorEquiv_betheNormalizedCircleSector]
  exact norm_betheNormalizedSector (Fact.out : 0 < L) hε hκ

end LiebLiniger.FixedPeriod.EXT.BetheChi
