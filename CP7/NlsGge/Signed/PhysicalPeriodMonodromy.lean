import NlsGge.Signed.PhysicalPeriodDefinitions
import NlsGge.Hierarchy.A01Spectral38
import NlsGge.Spectral.ActualComplexZsDysonRepresentativeInvarianceV1
import NlsGge.Spectral.ActualContinuousPotentialCompactNormBoundV2

/-! Scaling the actual ordered monodromy on [0,L]. The proof follows its
integral recurrence, and compares representatives only by the proved a.e.
invariance theorem. No physical spectral identity is assumed. -/
set_option autoImplicit false
open MeasureTheory
open NlsGge.Pilot NlsGge.GKDefinitionDesign NlsGge.SpectralFoundations
open NlsGge.HierarchyRiccati.Core
open scoped Matrix ContDiff
noncomputable section
namespace NlsGge.Signed.Periodic
open CP7PhysicalPeriodProbe

theorem continuous_zsCoefficientComplex_entry (u : ℝ → ℂ) (hu : Continuous u)
    (z : ℂ) (i j : Fin 2) : Continuous (fun x => zsCoefficientComplex u z x i j) := by
  fin_cases i <;> fin_cases j <;> simp only [zsCoefficientComplex, Matrix.of_apply]
  · exact continuous_const
  · exact continuous_const.mul hu
  · exact continuous_const.mul hu.star
  · exact continuous_const

/-- Every finite iterate is continuous on the full real line. -/
theorem continuous_physical_dysonTerm (u : ℝ → ℂ) (hu : Continuous u) (z : ℂ)
    (n : ℕ) (i j : Fin 2) : Continuous (fun t => actualComplexZsDysonTerm u z n t i j) := by
  induction n generalizing i j with
  | zero => exact continuous_const
  | succ n ih =>
      have hc : Continuous (fun t =>
          (zsCoefficientComplex u z t * actualComplexZsDysonTerm u z n t) i j) := by
        have hh := ((continuous_zsCoefficientComplex_entry u hu z i 0).mul (ih 0 j)).add
          ((continuous_zsCoefficientComplex_entry u hu z i 1).mul (ih 1 j))
        exact hh.congr (fun t => by simp only [Pi.add_apply, Pi.mul_apply,
          Matrix.mul_apply, Fin.sum_univ_two])
      exact intervalIntegral.continuous_primitive (fun a b => hc.intervalIntegrable a b) 0

theorem zsCoefficientComplex_period_scaling (L : ℝ) (u : ℝ → ℂ) (z : ℂ) (t : ℝ) :
    zsCoefficientComplex (fun y => (L : ℂ) * u (L * y)) ((L : ℂ) * z) t =
      L • zsCoefficientComplex u z (L * t) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [zsCoefficientComplex, Complex.real_smul, Complex.conj_ofReal] <;> ring

/-- Integral substitution for every ordered iterate, before taking its sum. -/
theorem physical_dysonTerm_period_scaling (L : ℝ) (_hL : 0 < L) (u : ℝ → ℂ)
    (hu : Continuous u) (z : ℂ) (n : ℕ) (t : ℝ) :
    actualComplexZsDysonTerm (fun y => (L : ℂ) * u (L * y)) ((L : ℂ) * z) n t =
      actualComplexZsDysonTerm u z n (L * t) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
      ext i j
      have hc : Continuous (fun s =>
          (zsCoefficientComplex u z s * actualComplexZsDysonTerm u z n s) i j) := by
        have hh := ((continuous_zsCoefficientComplex_entry u hu z i 0).mul
          (continuous_physical_dysonTerm u hu z n 0 j)).add
          ((continuous_zsCoefficientComplex_entry u hu z i 1).mul
            (continuous_physical_dysonTerm u hu z n 1 j))
        exact hh.congr (fun t => by simp only [Pi.add_apply, Pi.mul_apply,
          Matrix.mul_apply, Fin.sum_univ_two])
      have _hphysical := hc.intervalIntegrable (μ := volume) 0 (L * t)
      have _hunit := (hc.comp (continuous_const.mul continuous_id : Continuous (fun x : ℝ => L * x))).intervalIntegrable (μ := volume) 0 t
      change (∫ s in (0 : ℝ)..t,
        (zsCoefficientComplex (fun y => (L : ℂ) * u (L * y)) ((L : ℂ) * z) s *
          actualComplexZsDysonTerm (fun y => (L : ℂ) * u (L * y)) ((L : ℂ) * z) n s) i j) = _
      have he (s : ℝ) :
          (zsCoefficientComplex (fun y => (L : ℂ) * u (L * y)) ((L : ℂ) * z) s *
            actualComplexZsDysonTerm (fun y => (L : ℂ) * u (L * y)) ((L : ℂ) * z) n s) i j =
          L • ((zsCoefficientComplex u z (L * s) *
            actualComplexZsDysonTerm u z n (L * s)) i j) := by
        rw [zsCoefficientComplex_period_scaling, ih, Matrix.smul_mul]
        rfl
      simp_rw [he]
      rw [intervalIntegral.integral_smul]
      simpa only [mul_zero, actualComplexZsDysonTerm] using
        (intervalIntegral.smul_integral_comp_mul_left
          (fun s : ℝ => (zsCoefficientComplex u z s * actualComplexZsDysonTerm u z n s) i j)
          (a := 0) (b := t) L)

/-- Smooth physical fields produce the same actual L² class as the unit spectral API. -/
theorem physical_unitL2_eq_smoothL2 (L : ℝ) (u : SmoothPeriodic L) :
    unitL2 L u = smoothL2_38 (periodUnitize L u).val.toFun
      (smoothPeriodic_contDiff 1 (periodUnitize L u)) (periodUnitize L u).property := by
  unfold unitL2 smoothL2_38 spatialMeasure
  congr 1
  ext x
  obtain ⟨y, hy, rfl⟩ : ∃ y ∈ Set.Ioc (0 : ℝ) (0 + 1),
      ((y : AddCircle (1 : ℝ))) = x :=
    ⟨_, (AddCircle.equivIoc 1 0 x).2, AddCircle.coe_equivIoc⟩
  rw [smoothCircle_coe]
  show (periodUnitize L u).val.toFun y =
    AddCircle.liftIoc 1 0 (periodUnitize L u).val.toFun y
  rw [AddCircle.liftIoc_coe_apply hy]

/-- The physical ordered series is summable at its genuine endpoint L. -/
theorem physical_dyson_summable (L : ℝ) (hL : 0 < L) (u : SmoothPeriodic L)
    (z : ℂ) (i j : Fin 2) :
    Summable (fun n : ℕ => actualComplexZsDysonTerm u.val.toFun z n L i j) := by
  let v := periodUnitize L u
  obtain ⟨C, hC, hv⟩ := exists_nonneg_actualPotential_norm_bound v.val.toFun
    (smoothPeriodic_contDiff 1 v).continuous.continuousOn
  have hs := (hasSumUniformlyOn_actualComplexZsDysonSeries_entry
    v.val.toFun ‖(L : ℂ) * z‖ C (norm_nonneg _) hC hv i j).hasSum
      (show ((L : ℂ) * z, (1 : ℝ)) ∈
        {p : ℂ × ℝ | ‖p.1‖ ≤ ‖(L : ℂ) * z‖ ∧ p.2 ∈ Set.Icc (0 : ℝ) 2} by
          exact ⟨le_rfl, by norm_num⟩)
  have heq : v.val.toFun = (fun y => (L : ℂ) * u.val.toFun (L * y)) := rfl
  rw [heq] at hs
  convert hs.summable using 1
  funext n
  exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M i j)
    (by simpa only [mul_one, periodUnitize, NlsGge.InfiniteVolume.SmoothField.ofContDiff] using
      (physical_dysonTerm_period_scaling L hL u.val.toFun
        (smoothPeriodic_contDiff L u).continuous z n 1).symm)

/-- The actual physical [0,L] half trace equals the same unit spectral trace at Lζ. -/
theorem physicalHalfTrace_period_scaling (L : ℝ) (hL : 0 < L) (u : SmoothPeriodic L)
    (z : ℂ) :
    physicalHalfTrace L u z = actualPhysicalUnitHalfTrace32 (unitL2 L u) ((L : ℂ) * z) := by
  have hs := physical_dyson_summable L hL u z
  have hv := smoothL2_38_cover_ae (periodUnitize L u).val.toFun
    (smoothPeriodic_contDiff 1 (periodUnitize L u)) (periodUnitize L u).property
  rw [← physical_unitL2_eq_smoothL2 L u] at hv
  have he := actualComplexZsDysonTsum_eq_of_ae_eq _ _ ((L : ℂ) * z) hv 1 (by norm_num)
  unfold physicalHalfTrace actualPhysicalUnitHalfTrace32
  rw [he]
  congr 2
  ext i j
  unfold actualComplexZsDysonTsum
  apply tsum_congr
  intro n
  exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M i j)
    (by simpa only [mul_one, periodUnitize, NlsGge.InfiniteVolume.SmoothField.ofContDiff] using
      (physical_dysonTerm_period_scaling L hL u.val.toFun
        (smoothPeriodic_contDiff L u).continuous z n 1).symm)

/-- Height normalization includes the physical prefactor 1/L. -/
theorem physicalHeight_period_scaling (L : ℝ) (hL : 0 < L) (u : SmoothPeriodic L)
    (lam : ℝ) :
    actualGapHeightE02_38 (unitL2 L u) (L * lam) = L * physicalHeight L u lam := by
  unfold actualGapHeightE02_38 physicalHeight
  rw [physicalHalfTrace_period_scaling L hL, mul_inv_cancel_left₀ hL.ne', Complex.ofReal_mul]

end NlsGge.Signed.Periodic
