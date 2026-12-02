/-
`LLFP-Q4-014`, contract-free assembly core (CONDITIONAL node; providers EXT-BIRKHOFF / NLS-UNIT stay OPEN; no ledger credit).
Record `handoff/llfp/ATOMIC_TASKS.json` `LLFP-Q4-014` (frozen source l.1125-1143, `fld:eq:stationarity`, SHA-256
`25a483881c26ee04fa800ee5334abf5af5accd89bdc1f84459e09cafd36fd561`):
"For every nonreal zeta and every complex-valued global C1 function b on H, int {tau_zeta, b} dnu = 0."

This file is the three-step proof skeleton of the record, over an ABSTRACT measure `ν` (no Birkhoff contract, no Wigner data):

* `q4014_finite_coordinate` (record steps 2 and 3a): for an orthonormal finite family `e` and a `C¹` function `b`, if the bracket integral of `τ`
  against every finite-mode polynomial of the coordinates `⟨e_j, u⟩` vanishes (the exact `Q4-008` conclusion for the family `e`), then
  `∫ {τ, b(Σ_j ⟨e_j,u⟩ e_j)} dν = 0`.  Bernstein polynomials (accepted Q4-011, converted to `z/z̄`-polynomials by accepted Q4-012, both
  through `bernstein_finiteMode_uniform_C1_comp` on a cube containing the compact `K`) converge to the test in `C¹` uniformly on `K`;
  accepted Q4-013 (`LLFPQ4013_poisson_integral_C1_limit_of_compact`) passes the polynomial limit.
* `q4014_projection_limit` (record step 1 and 3b): accepted Q4-009 (`physicalFullFourierProjection_C1_uniform`) gives `b∘P_N → b` in `C¹`
  uniformly on `K`; accepted Q4-013 passes `N → ∞`.
* `q4014_of_stationary_support`: both combined with the physical Fourier family `e_N = (physicalFourierMode m)_{|m| ≤ N}`.
No hypothesis beyond: `ν` probability, `K` compact with `ν K = 1`, `StationaryLaw` (the `Q4-008` conclusion), `ζ` nonreal, `b ∈ C¹`.
-/
import LiebLiniger.FixedPeriod.Conditional.Q4013Headline
import LiebLiniger.FixedPeriod.Atomic.Q4.LLFP_Q4_008
import LiebLiniger.FixedPeriod.Quantum.BernsteinComplexHilbert
import LiebLiniger.FixedPeriod.Quantum.PhysicalFourierCompactCompression
import LiebLiniger.FixedPeriod.Quantum.TransferSymbolSeries
import LiebLiniger.FixedPeriod.Quantum.PeriodFourierConvention

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set Filter
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.LLFPQ4008
open scoped Topology ContDiff

section Core

variable (L : ℝ) [Fact (0 < L)]

/-- The real-linear coordinate map `u ↦ (⟨e_j, u⟩)_j`. -/
def q4014Coord {d : ℕ} (e : Fin d → Lp ℂ 2 (volume : Measure (AddCircle L))) :
    Lp ℂ 2 (volume : Measure (AddCircle L)) →L[ℝ] (Fin d → ℂ) :=
  ContinuousLinearMap.pi fun j => (innerSL ℂ (e j)).restrictScalars ℝ

theorem q4014Coord_apply {d : ℕ} (e : Fin d → Lp ℂ 2 (volume : Measure (AddCircle L)))
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (j : Fin d) :
    q4014Coord L e u j = inner ℂ (e j) u := rfl

/-- The synthesis map `z ↦ Σ_j z_j e_j`, real-linear and continuous. -/
def q4014Synth {d : ℕ} (e : Fin d → Lp ℂ 2 (volume : Measure (AddCircle L))) :
    (Fin d → ℂ) →L[ℝ] Lp ℂ 2 (volume : Measure (AddCircle L)) :=
  ∑ j, ((ContinuousLinearMap.proj j : (Fin d → ℂ) →L[ℂ] ℂ).smulRight (e j)).restrictScalars ℝ

theorem q4014Synth_apply {d : ℕ} (e : Fin d → Lp ℂ 2 (volume : Measure (AddCircle L)))
    (z : Fin d → ℂ) : q4014Synth L e z = ∑ j, z j • e j := by
  simp [q4014Synth]

/-- Each real coordinate of an orthonormal-frame coefficient vector is bounded by `‖u‖`. -/
theorem q4014_realCoord_abs_le {d : ℕ} {e : Fin d → Lp ℂ 2 (volume : Measure (AddCircle L))}
    (he : Orthonormal ℂ e) (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (i : Fin (2 * d)) :
    |realModeCoordinateCLM d (q4014Coord L e u) i| ≤ ‖u‖ := by
  obtain ⟨k, rfl⟩ := (realCoordinateIndexEquiv d).surjective i
  have hj : ∀ j : Fin d, ‖q4014Coord L e u j‖ ≤ ‖u‖ := fun j => by
    rw [q4014Coord_apply]
    calc ‖inner ℂ (e j) u‖ ≤ ‖e j‖ * ‖u‖ := norm_inner_le_norm _ _
      _ = ‖u‖ := by rw [he.1 j, one_mul]
  rcases k with j | j
  · have h : realModeCoordinateCLM d (q4014Coord L e u) (realCoordinateIndexEquiv d (Sum.inl j)) =
        (q4014Coord L e u j).re := by simp [realModeCoordinateCLM]
    rw [h]
    exact (Complex.abs_re_le_norm _).trans (hj j)
  · have h : realModeCoordinateCLM d (q4014Coord L e u) (realCoordinateIndexEquiv d (Sum.inr j)) =
        (q4014Coord L e u j).im := by simp [realModeCoordinateCLM]
    rw [h]
    exact (Complex.abs_im_le_norm _).trans (hj j)

variable {L}

/-- **Finite-coordinate step** (record steps 2-3a).  If every finite-mode polynomial of the coordinates of the orthonormal family `e`
has vanishing bracket integral, so has every `C¹` function of the finite-coordinate field `u ↦ Σ_j ⟨e_j,u⟩ e_j`. -/
theorem q4014_finite_coordinate {ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))}
    [IsProbabilityMeasure ν] {K : Set (Lp ℂ 2 (volume : Measure (AddCircle L)))}
    (hnu : ν K = 1) (hK : IsCompact K)
    {τ : Lp ℂ 2 (volume : Measure (AddCircle L)) → ℂ} (hτ : ContDiff ℝ 1 τ)
    {d : ℕ} {e : Fin d → Lp ℂ 2 (volume : Measure (AddCircle L))} (he : Orthonormal ℂ e)
    (hst : ∀ P : FiniteModeTestPolynomial d,
      ∫ u, q4001CanonicalRealPoisson (volume : Measure (AddCircle L)) τ
        (fun v => finiteModeTestFunction P (fun j => inner ℂ (e j) v)) u ∂ν = 0)
    {b : Lp ℂ 2 (volume : Measure (AddCircle L)) → ℂ} (hb : ContDiff ℝ 1 b) :
    ∫ u, q4001CanonicalRealPoisson (volume : Measure (AddCircle L)) τ
      (fun v => b (∑ j, inner ℂ (e j) v • e j)) u ∂ν = 0 := by
  set C := q4014Coord L e with hC
  let g : (Fin d → ℂ) → ℂ := fun z => b (q4014Synth L e z)
  have hg : ContDiff ℝ 1 g := hb.comp (q4014Synth L e).contDiff
  obtain ⟨R0, hR0⟩ := hK.isBounded.exists_norm_le
  set R : ℝ := max R0 0 with hR
  have hR0' : 0 ≤ R := le_max_right _ _
  have hKR : ∀ u ∈ K, ‖u‖ ≤ R := fun u hu => (hR0 u hu).trans (le_max_left _ _)
  have hab : -R - 1 < R + 1 := by linarith
  have hmain := bernstein_finiteMode_uniform_C1_comp (H := Lp ℂ 2 (volume : Measure (AddCircle L)))
    d (-R - 1) (R + 1) (-R) R hab (by linarith) (by linarith) (by linarith) g
    (fun x _ => hg.contDiffAt) C
  have hKS : K ⊆ (realModeCoordinateCLM d).comp C ⁻¹' bernsteinRealCube (2 * d) (-R) R := by
    intro u hu i _
    have h1 := q4014_realCoord_abs_le L he u i
    have h2 := abs_le.mp (h1.trans (hKR u hu))
    exact ⟨h2.1, h2.2⟩
  have hconv : LLFPQ4013UniformC1ConvergesOn (volume : Measure (AddCircle L))
      (fun n u => finiteModeTestFunction (bernsteinFiniteModePolynomial d (-R - 1) (R + 1) g (n + 1)) (C u))
      (fun u => g (C u)) K :=
    ⟨hmain.1.mono hKS, hmain.2.mono hKS⟩
  have hbseq : ∀ n, ContDiff ℝ 1 (fun u =>
      finiteModeTestFunction (bernsteinFiniteModePolynomial d (-R - 1) (R + 1) g (n + 1)) (C u)) :=
    fun n => (bernsteinFiniteModePolynomial_contDiff_comp d (-R - 1) (R + 1) g (n + 1) C).of_le
      (by exact_mod_cast le_top)
  have hgC : ContDiff ℝ 1 (fun u => g (C u)) := hg.comp C.contDiff
  have hlim := LLFPQ4013_poisson_integral_C1_limit_of_compact (volume : Measure (AddCircle L))
    hnu hK hτ hbseq hgC hconv
  have hzero : ∀ n, ∫ u, q4001CanonicalRealPoisson (volume : Measure (AddCircle L)) τ
      (fun u => finiteModeTestFunction (bernsteinFiniteModePolynomial d (-R - 1) (R + 1) g (n + 1))
        (C u)) u ∂ν = 0 := fun n =>
    hst (bernsteinFiniteModePolynomial d (-R - 1) (R + 1) g (n + 1))
  simp only [hzero] at hlim
  have h0 := tendsto_nhds_unique hlim tendsto_const_nhds
  have hfun : (fun v => b (∑ j, inner ℂ (e j) v • e j)) = fun u => g (C u) := by
    funext v
    simp only [g, q4014Synth_apply]
    rfl
  rw [hfun]
  exact h0

/-- The physical Fourier family `e_N = (physicalFourierMode m)_{|m| ≤ N}`, indexed by `Fin (2N+1)`. -/
def q4014FourierFamily (N : ℕ) :
    Fin (fullFourierModes N).card → Lp ℂ 2 (volume : Measure (AddCircle L)) :=
  fun j => physicalFourierMode L (((fullFourierModes N).equivFin.symm j : fullFourierModes N) : ℤ)

theorem q4014FourierFamily_orthonormal (N : ℕ) : Orthonormal ℂ (q4014FourierFamily (L := L) N) :=
  (orthonormal_physicalFourierMode L).comp _ (fun a b h => by
    have := Subtype.ext h
    exact (fullFourierModes N).equivFin.symm.injective this)

/-- The literal Fourier cut-off `P_N u = Σ_{|m| ≤ N} ⟨e_m,u⟩ e_m` is the finite-coordinate field of the family `e_N`. -/
theorem q4014FourierFamily_sum (N : ℕ) (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    ∑ j, inner ℂ (q4014FourierFamily (L := L) N j) u • q4014FourierFamily (L := L) N j =
      physicalFullFourierProjection L N u := by
  rw [physicalFullFourierProjection_sum, ← Finset.sum_coe_sort (fullFourierModes N)]
  exact Equiv.sum_comp (fullFourierModes N).equivFin.symm
    (fun x : fullFourierModes N => inner ℂ (physicalFourierMode L (x : ℤ)) u • physicalFourierMode L (x : ℤ))

/-- **Projection limit** (record steps 1 and 3b).  If the bracket integral vanishes for every finite Fourier cut-off `b∘P_N` of a `C¹`
function `b`, it vanishes for `b` (accepted Q4-009 `C¹` convergence on the compact `K`, accepted Q4-013). -/
theorem q4014_projection_limit {ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))}
    [IsProbabilityMeasure ν] {K : Set (Lp ℂ 2 (volume : Measure (AddCircle L)))}
    (hnu : ν K = 1) (hK : IsCompact K)
    {τ : Lp ℂ 2 (volume : Measure (AddCircle L)) → ℂ} (hτ : ContDiff ℝ 1 τ)
    {b : Lp ℂ 2 (volume : Measure (AddCircle L)) → ℂ} (hb : ContDiff ℝ 1 b)
    (hN : ∀ N : ℕ, ∫ u, q4001CanonicalRealPoisson (volume : Measure (AddCircle L)) τ
      (fun v => b (physicalFullFourierProjection L N v)) u ∂ν = 0) :
    ∫ u, q4001CanonicalRealPoisson (volume : Measure (AddCircle L)) τ b u ∂ν = 0 := by
  have hbN : ∀ N : ℕ, ContDiff ℝ 1 (fun v => b (physicalFullFourierProjection L N v)) := fun N =>
    hb.comp ((physicalFullFourierProjection L N).restrictScalars ℝ).contDiff
  have hconv : LLFPQ4013UniformC1ConvergesOn (volume : Measure (AddCircle L))
      (fun N v => b (physicalFullFourierProjection L N v)) b K :=
    physicalFullFourierProjection_C1_uniform L K hK b hb
  have hlim := LLFPQ4013_poisson_integral_C1_limit_of_compact (volume : Measure (AddCircle L))
    hnu hK hτ hbN hb hconv
  simp only [hN] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- `τ_ζ` is `C¹` (indeed `C^∞`) on the whole physical one-particle space. -/
theorem q4014_transferSymbolSeries_contDiff (ζ : ℂ) :
    ContDiff ℝ 1 (transferSymbolSeries L ζ) :=
  (transferSymbolSeries_contDiff_real L ζ).of_le (by exact_mod_cast le_top)

/-- **`LLFP-Q4-014`, contract-free assembly**: a probability law `ν` with `ν K = 1` on a compact `K` that is stationary against all
finite-mode polynomials (the conclusion of Q4-008, `StationaryLaw`) is stationary against every GLOBAL `C¹` test `b`, for every nonreal
`ζ`: `∫ {τ_ζ, b} dν = 0` (and the bracket is integrable). -/
theorem q4014_of_stationary_support {ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))}
    [IsProbabilityMeasure ν] {K : Set (Lp ℂ 2 (volume : Measure (AddCircle L)))}
    (hnu : ν K = 1) (hK : IsCompact K) (hst : StationaryLaw L ν) {ζ : ℂ} (hζ : ζ.im ≠ 0)
    {b : Lp ℂ 2 (volume : Measure (AddCircle L)) → ℂ} (hb : ContDiff ℝ 1 b) :
    Integrable (q4001CanonicalRealPoisson (volume : Measure (AddCircle L)) (transferSymbolSeries L ζ) b) ν ∧
    ∫ u, q4001CanonicalRealPoisson (volume : Measure (AddCircle L)) (transferSymbolSeries L ζ) b u ∂ν = 0 := by
  have hτ := q4014_transferSymbolSeries_contDiff (L := L) ζ
  refine ⟨q4013_poisson_integrable (volume : Measure (AddCircle L)) hK
    ((prob_compl_eq_zero_iff hK.measurableSet).2 hnu) hτ hb, ?_⟩
  refine q4014_projection_limit hnu hK hτ hb (fun N => ?_)
  have h := q4014_finite_coordinate (L := L) hnu hK hτ (q4014FourierFamily_orthonormal (L := L) N)
    (fun P => (hst ζ hζ _ (q4014FourierFamily_orthonormal (L := L) N) P).2) hb
  simpa only [q4014FourierFamily_sum] using h

end Core

end LiebLiniger.FixedPeriod.Conditional
