import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_010Two

/-!
LLFP-A-010 support lemmas.

* `dGammaForm_single`: the extended `dΓ` form of a vector concentrated in one sector is that sector's form.
* `sectorTwo_energy_ge`: on the two-particle sector, if `w(r) ≥ β r⁴` then the `dΓ(w(D))` form dominates
  `β` times the accepted A-009 physical fourth Fourier energy.
* `dGammaForm_smul_real`: real homogeneity of the form.
* `sqrt_boundedDiag`, `extendedTrace_boundedDiag_eq`: spectral expansion `Tr(Γ q) = ∑ gⱼ q(bⱼ)` of the
  extended trace against a diagonal density.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory
open scoped ENNReal InnerProductSpace
namespace LiebLiniger.FixedPeriod.A010
open LiebLiniger.FixedPeriod.Quantum AddCircle LLFP.A009Reuse LiebLiniger.FixedPeriod

variable (L : ℝ) [Fact (0 < L)]

theorem dGammaForm_single (w : ℝ → ℝ) (N : ℕ)
    (v : SymmetricSector (volume : Measure (AddCircle L)) N) :
    dGammaForm L w (lp.single (E := fun n : ℕ => SymmetricSector (volume : Measure (AddCircle L)) n)
        2 N v) =
      ∑' m : Fin N → ℤ, ENNReal.ofReal ((∑ i, w (freq L (m i))) *
        ‖⟪productMode L N m, (v : ProductL2 (volume : Measure (AddCircle L)) (Fin N))⟫_ℂ‖ ^ 2) := by
  unfold dGammaForm
  rw [tsum_eq_single N]
  · simp
  · intro n hn
    have h0 : (lp.single (E := fun n : ℕ => SymmetricSector (volume : Measure (AddCircle L)) n)
        2 N v) n = 0 := lp.single_apply_ne _ _ _ hn
    simp [Pi.single_eq_of_ne hn]

/-- Sanity: the vacuum sector has `dΓ` energy `0` (empty one-body sum). -/
theorem dGammaForm_vacuum (w : ℝ → ℝ) (v : SymmetricSector (volume : Measure (AddCircle L)) 0) :
    dGammaForm L w (lp.single (E := fun n : ℕ => SymmetricSector (volume : Measure (AddCircle L)) n)
        2 0 v) = 0 := by
  rw [dGammaForm_single]
  simp

/-- Reindexing of the two-particle modes `Fin 2 → ℤ ≃ ℤ × ℤ`. -/
theorem sectorTwo_tsum_reindex (w : ℝ → ℝ) (v : SymmetricSector (volume : Measure (AddCircle L)) 2) :
    (∑' m : Fin 2 → ℤ, ENNReal.ofReal ((∑ i, w (freq L (m i))) *
        ‖⟪productMode L 2 m, (v : ProductL2 (volume : Measure (AddCircle L)) (Fin 2))⟫_ℂ‖ ^ 2)) =
      ∑' p : ℤ × ℤ, ENNReal.ofReal ((w (freq L p.1) + w (freq L p.2)) *
        ‖⟪physicalTwoCoordinateTransport L (physicalTwoParticleFourierModeLp L p),
          (v : ProductL2 (volume : Measure (AddCircle L)) (Fin 2))⟫_ℂ‖ ^ 2) := by
  rw [← (piFinTwoEquiv fun _ : Fin 2 => ℤ).tsum_eq]
  refine tsum_congr fun m => ?_
  rw [productMode_two, Fin.sum_univ_two]
  rfl

theorem sectorTwo_energy_ge (w : ℝ → ℝ) (β : ℝ) (hβ : 0 < β) (hw : ∀ r, β * r ^ 4 ≤ w r)
    (v : SymmetricSector (volume : Measure (AddCircle L)) 2) :
    ENNReal.ofReal β * physicalSymmetricFourthEnergy L v ≤
      dGammaForm L w (lp.single (E := fun n : ℕ => SymmetricSector (volume : Measure (AddCircle L)) n)
        2 2 v) := by
  rw [dGammaForm_single, sectorTwo_tsum_reindex]
  unfold physicalSymmetricFourthEnergy
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun p => ?_
  rw [← ENNReal.ofReal_mul hβ.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := hw (freq L p.1)
  have h2 := hw (freq L p.2)
  have hx : 0 ≤ ‖⟪physicalTwoCoordinateTransport L (physicalTwoParticleFourierModeLp L p),
      (v : ProductL2 (volume : Measure (AddCircle L)) (Fin 2))⟫_ℂ‖ ^ 2 := by positivity
  have : β * physicalFreeFourthFourierWeight L p ≤ w (freq L p.1) + w (freq L p.2) := by
    simp only [freq, physicalFreeFourthFourierWeight] at h1 h2 ⊢
    linarith
  calc β * (physicalFreeFourthFourierWeight L p *
        ‖⟪physicalTwoCoordinateTransport L (physicalTwoParticleFourierModeLp L p),
          (v : ProductL2 (volume : Measure (AddCircle L)) (Fin 2))⟫_ℂ‖ ^ 2)
      = (β * physicalFreeFourthFourierWeight L p) * ‖⟪physicalTwoCoordinateTransport L
          (physicalTwoParticleFourierModeLp L p),
          (v : ProductL2 (volume : Measure (AddCircle L)) (Fin 2))⟫_ℂ‖ ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right this hx

theorem dGammaForm_smul_real (w : ℝ → ℝ) (t : ℝ) (ψ : FockSpace (volume : Measure (AddCircle L))) :
    dGammaForm L w (((t : ℝ) : ℂ) • ψ) = ENNReal.ofReal (t ^ 2) * dGammaForm L w ψ := by
  unfold dGammaForm
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun N => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun m => ?_
  have h : ((((t : ℂ) • ψ) N : SymmetricSector (volume : Measure (AddCircle L)) N) :
      ProductL2 (volume : Measure (AddCircle L)) (Fin N)) =
      (t : ℂ) • (ψ N : ProductL2 (volume : Measure (AddCircle L)) (Fin N)) := rfl
  rw [h, inner_smul_right, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs,
    ← ENNReal.ofReal_mul (sq_nonneg t)]
  congr 1
  ring

section Diag
variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (b : HilbertBasis ι ℂ H) (g : ι → ℝ) (hg : ∀ i, |g i| ≤ 1)

theorem sqrt_boundedDiag (hg0 : ∀ i, 0 ≤ g i) (i : ι) :
    CFC.sqrt (S5003.boundedDiag b g hg) (b i) = ((Real.sqrt (g i) : ℝ) : ℂ) • b i := by
  have hs : ∀ i, |Real.sqrt (g i)| ≤ 1 := fun i => by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.mpr (le_trans (le_abs_self _) (hg i))
  have hR : S5003.boundedDiag b (fun i => Real.sqrt (g i)) hs *
      S5003.boundedDiag b (fun i => Real.sqrt (g i)) hs = S5003.boundedDiag b g hg := by
    refine S5003.boundedDiag_unique b g hg _ fun j => ?_
    rw [mul_apply_eq_comp, S5003.boundedDiag_basis, map_smul, S5003.boundedDiag_basis,
      smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt (hg0 j)]
  have hD : 0 ≤ S5003.boundedDiag b g hg :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr (S5003.boundedDiag_isPositive b g hg hg0)
  have hRn : 0 ≤ S5003.boundedDiag b (fun i => Real.sqrt (g i)) hs :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (S5003.boundedDiag_isPositive b _ hs fun i => Real.sqrt_nonneg _)
  have hsq : CFC.sqrt (S5003.boundedDiag b g hg) =
      S5003.boundedDiag b (fun i => Real.sqrt (g i)) hs :=
    (CFC.sqrt_eq_iff _ _ hD hRn).mpr hR
  rw [hsq, S5003.boundedDiag_basis]

theorem extendedTrace_boundedDiag_eq (hg0 : ∀ i, 0 ≤ g i) (q : H → ℝ≥0∞)
    (hq : ∀ (t : ℝ) (v : H), q (((t : ℝ) : ℂ) • v) = ENNReal.ofReal (t ^ 2) * q v) :
    extendedTrace b (S5003.boundedDiag b g hg) q = ∑' i, ENNReal.ofReal (g i) * q (b i) := by
  unfold extendedTrace
  refine tsum_congr fun i => ?_
  rw [sqrt_boundedDiag b g hg hg0 i, hq, Real.sq_sqrt (hg0 i)]

end Diag

end LiebLiniger.FixedPeriod.A010
