import LiebLiniger.FixedPeriod.Quantum.PeriodFourierConvention
import NlsGge.Spectral.GenericRoughMatrixVolterraIdentification32V2
import NlsGge.Spectral.FreeZakharovShabatFundamentalComplexV4
import NlsGge.Spectral.ActualHalfTraceLipschitzE02_38
import NlsGge.Schur.SourceInterval
import Mathlib.Tactic

/-! F0-005 actual period-L spectral monodromy at source basepoint0.
The coefficient is the literal ZS matrix of u(x mod L), not a discriminant
transported by definition. Actual physical L2 membership earns interval L1;
finite Picard time change and L1 Volterra uniqueness identify the SAME
q(y)=L*u(L*y) unit physical spectral cover and the full trace, including2.
SOURCE ONLY / UNCOMPILED. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate
namespace LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open NlsGge.SpectralFoundations NlsGge.Analysis NlsGge.Pilot NlsGge.Schur
open LiebLiniger.FixedPeriod.Quantum
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
/-- Affine time scaling of every actual finite Picard term. This is proved
from the recurrence and the genuine interval-integral change of variables. -/
theorem roughDysonTerm_time_scale (B : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (c : ℝ) (n : ℕ) (t : ℝ) :
    genericRoughMatrixDysonTerm32 (fun s => c • B (c*s)) n t =
      genericRoughMatrixDysonTerm32 B n (c*t) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
      ext i j
      change (∫ s in (0 : ℝ)..t,
        ((c • B (c*s)) * genericRoughMatrixDysonTerm32 (fun s => c • B (c*s)) n s) i j) =
        ∫ s in (0 : ℝ)..(c*t), (B s * genericRoughMatrixDysonTerm32 B n s) i j
      simp_rw [ih, Matrix.smul_mul]
      change (∫ s in (0 : ℝ)..t,
        c • ((B (c*s) * genericRoughMatrixDysonTerm32 B n (c*s)) i j)) = _
      rw [intervalIntegral.integral_smul]
      simpa only [mul_zero] using
        intervalIntegral.smul_integral_comp_mul_left
          (fun s => (B s * genericRoughMatrixDysonTerm32 B n s) i j) c
          (a := (0 : ℝ)) (b := t)

/-- Equality of the same-index actual Dyson sums, without a rearrangement. -/
theorem roughDysonTsum_time_scale (B : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (c t : ℝ) :
    genericRoughMatrixDysonTsum32 (fun s => c • B (c*s)) t =
      genericRoughMatrixDysonTsum32 B (c*t) := by
  ext i j
  change (∑' n, genericRoughMatrixDysonTerm32 (fun s => c • B (c*s)) n t i j) =
    ∑' n, genericRoughMatrixDysonTerm32 B n (c*t) i j
  apply tsum_congr
  intro n
  exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M i j)
    (roughDysonTerm_time_scale B c n t)

theorem roughDyson_continuousOn
    (B : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (T : ℝ) (hT : 0 ≤ T)
    (hB : ∀ i j, IntervalIntegrable (fun s => B s i j) volume 0 T) :
    ContinuousOn (genericRoughMatrixDysonTsum32 B) (Icc (0 : ℝ) T) := by
  have h := (genericRoughMatrixDysonTsum_wellPosed32 B T hT hB).1
  exact continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => h i j

/-- True L¹ coefficients equal AE give the same actual normalized Volterra
state; this uses uniqueness after proving both Volterra equations. -/
theorem roughDyson_eq_of_ae_on_unit
    (B C : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hB : ∀ i j, IntervalIntegrable (fun s => B s i j) volume 0 1)
    (hC : ∀ i j, IntervalIntegrable (fun s => C s i j) volume 0 1)
    (hBC : B =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] C) :
    EqOn (genericRoughMatrixDysonTsum32 B) (genericRoughMatrixDysonTsum32 C)
      (Icc (0 : ℝ) 1) := by
  have hX := roughDyson_continuousOn B 1 (by norm_num) hB
  apply genericRoughMatrixVolterraSolution_eq_Dyson32 C 1 (by norm_num) hC
    (genericRoughMatrixDysonTsum32 B) hX
  intro t ht i j
  rw [(genericRoughMatrixDysonTsum_wellPosed32 B 1 (by norm_num) hB).2 t ht i j]
  congr 1
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le ht.1]
  have hAE := hBC.filter_mono (ae_mono
    (Measure.restrict_mono (show Ioc (0 : ℝ) t ⊆ Ioc (0 : ℝ) 1 from
      fun s hs => ⟨hs.1, hs.2.trans ht.2⟩) le_rfl))
  filter_upwards [hAE] with s hs
  exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ =>
    (M * genericRoughMatrixDysonTsum32 B s) i j) hs


variable (L : ℝ) [Fact (0 < L)]

/-- The actual physical representative on any real period cell. -/
def periodRawPotential (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (t : ℝ) : ℂ :=
  u (t : AddCircle L)

/-- Physical L2, actual quotient measure preservation and finite cell length
provide L1 before any Volterra equation is used. -/
theorem periodRawPotential_intervalIntegrable
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (a : ℝ) :
    IntervalIntegrable (periodRawPotential L u) volume a (a+L) := by
  have h := (Lp.memLp u).comp_measurePreserving (AddCircle.measurePreserving_mk L a)
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le
    (le_add_of_nonneg_right (Fact.out : 0 < L).le)).mpr (h.integrable (by norm_num))

/-- Literal classical spatial coefficient with its physical spectral parameter. -/
def periodRawCoefficient (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (z : ℂ)
    (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  zsCoefficientComplex (periodRawPotential L u) z t

theorem periodRawCoefficient_intervalIntegrable
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (z : ℂ) (a : ℝ) (i j : Fin 2) :
    IntervalIntegrable (fun t => periodRawCoefficient L u z t i j) volume a (a+L) := by
  have hw := periodRawPotential_intervalIntegrable L u a
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le
    (le_add_of_nonneg_right (Fact.out : 0 < L).le)).mp hw
  have hic : Integrable (fun t => conj (periodRawPotential L u t))
      (volume.restrict (Ioc a (a+L))) :=
    ((starL ℝ : ℂ ≃L⋆[ℝ] ℂ).toContinuousLinearMap).integrable_comp hi
  have hc := (intervalIntegrable_iff_integrableOn_Ioc_of_le
    (le_add_of_nonneg_right (Fact.out : 0 < L).le)).mpr hic
  fin_cases i <;> fin_cases j
  · exact intervalIntegrable_const
  · change IntervalIntegrable (fun t => Complex.I * periodRawPotential L u t) volume a (a+L)
    exact hw.const_mul Complex.I
  · change IntervalIntegrable (fun t => -Complex.I * conj (periodRawPotential L u t)) volume a (a+L)
    exact hc.const_mul (-Complex.I)
  · exact intervalIntegrable_const

/-- Actual fundamental solution normalized at spatial0 by the rough Dyson construction. -/
def periodRawFundamental (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (z : ℂ) :=
  genericRoughMatrixDysonTsum32 (periodRawCoefficient L u z)

/-- Full physical Floquet discriminant: unhalved trace of that actual monodromy. -/
def periodRawDiscriminant (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (z : ℂ) : ℂ :=
  Matrix.trace (periodRawFundamental L u z L)

theorem periodRawFundamental_wellPosed
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (z : ℂ) :
    (∀ i j, ContinuousOn (fun t => periodRawFundamental L u z t i j) (Icc (0 : ℝ) L)) ∧
    (∀ t ∈ Icc (0 : ℝ) L, ∀ i j,
      periodRawFundamental L u z t i j = (1 : Matrix (Fin 2) (Fin 2) ℂ) i j +
        ∫ s in (0 : ℝ)..t, (periodRawCoefficient L u z s * periodRawFundamental L u z s) i j) := by
  exact genericRoughMatrixDysonTsum_wellPosed32 _ L (Fact.out : 0 < L).le
    (fun i j => by simpa only [zero_add] using periodRawCoefficient_intervalIntegrable L u z 0 i j)

/-- The chosen unit-q representative equals L*u(L*y) on the actual real cell. -/
theorem periodQ_raw_ae (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    (fun t : ℝ => periodRescaledPhysicalPotential L u (t : AddCircle (1 : ℝ)))
      =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] fun t => (L : ℂ)*u ((L*t : ℝ) : AddCircle L) := by
  have hq : periodRescaledPhysicalPotential L u =ᵐ[(volume : Measure (AddCircle (1 : ℝ)))]
      fun y : AddCircle (1 : ℝ) => (L : ℂ)*u (periodDilationEquiv L y) := by
    rw [periodOne_volume_eq_haar]
    exact periodRescaledPhysicalPotential_coeFn L u
  have h := (AddCircle.measurePreserving_mk (1 : ℝ) 0).quasiMeasurePreserving.ae_eq_comp hq
  have h' : (fun t : ℝ => periodRescaledPhysicalPotential L u (t : AddCircle (1 : ℝ)))
      =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
        fun t => (L : ℂ)*u (periodDilationEquiv L (t : AddCircle (1 : ℝ))) := by
    simpa only [zero_add,Function.comp_def] using h
  filter_upwards [h'] with t ht
  simpa only [periodDilationEquiv_apply_coe] using ht

/-- Actual spectral coefficients agree almost everywhere after spatial and
spectral scaling; this is genuine matrix algebra, not a supplied identity. -/
theorem periodQ_rawCoefficient_ae (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (z : ℂ) :
    (fun t => zsCoefficientComplex
      (fun s => periodRescaledPhysicalPotential L u (s : AddCircle (1 : ℝ))) ((L : ℂ)*z) t)
      =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] fun t => L • periodRawCoefficient L u z (L*t) := by
  filter_upwards [periodQ_raw_ae L u] with t ht
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [zsCoefficientComplex,periodRawCoefficient,periodRawPotential,ht,Complex.real_smul] <;> ring

/-- The actual unit spectral cover is the same chosen q, with no amplitude change. -/
theorem periodQ_cover_ae (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    (fun t : ℝ => naturalPhysicalCoverL2 (periodRescaledPhysicalPotential L u) (t : SpectralCircle))
      =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
      fun t => periodRescaledPhysicalPotential L u (t : AddCircle (1 : ℝ)) := by
  have h := spectral_ae_pullback_first_half
    (naturalPhysicalCoverL2_ae (periodRescaledPhysicalPotential L u))
  filter_upwards [h] with t ht
  change naturalPhysicalCoverL2 (periodRescaledPhysicalPotential L u)
    (t : SpectralCircle) = (periodRescaledPhysicalPotential L u : PhysicalL2)
      (naturalPhysicalCover (t : SpectralCircle)) at ht
  rw [naturalPhysicalCover_coe] at ht
  change naturalPhysicalCoverL2 (periodRescaledPhysicalPotential L u)
    (t : SpectralCircle) = (periodRescaledPhysicalPotential L u : PhysicalL2) (t : PhysicalCircle)
  exact ht

/-- Whole SAME-state monodromy comparison at ALL complex spectral parameters.
Both L1 Volterra states are realized before uniqueness is used. -/
theorem periodRawFundamental_eq_unit
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (z : ℂ)
    (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
    periodRawFundamental L u z (L*y) = actualComplexZsDysonTsum
      (fun t => naturalPhysicalCoverL2 (periodRescaledPhysicalPotential L u) (t : SpectralCircle))
      ((L : ℂ)*z) y := by
  let B := periodRawCoefficient L u z
  let C : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun t => L • B (L*t)
  let U : ℝ → ℂ := fun t => naturalPhysicalCoverL2 (periodRescaledPhysicalPotential L u)
    (t : SpectralCircle)
  let D := zsCoefficientComplex U ((L : ℂ)*z)
  have hC : ∀ i j, IntervalIntegrable (fun t => C t i j) volume 0 1 := by
    intro i j
    have h := (periodRawCoefficient_intervalIntegrable L u z 0 i j).comp_mul_left (c := L)
    have hs := h.smul L
    change IntervalIntegrable (fun t => L • (periodRawCoefficient L u z (L*t) i j))
      volume (0/L) ((0+L)/L) at hs
    change IntervalIntegrable (fun t => L • (periodRawCoefficient L u z (L*t) i j)) volume 0 1
    simpa only [zero_add,zero_div,div_self (Fact.out : 0 < L).ne'] using hs
  have hDC : D =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] C := by
    filter_upwards [periodQ_cover_ae L u,periodQ_rawCoefficient_ae L u z] with t hcover hscale
    change zsCoefficientComplex U ((L : ℂ)*z) t = C t
    rw [show zsCoefficientComplex U ((L : ℂ)*z) t =
      zsCoefficientComplex (fun s => periodRescaledPhysicalPotential L u
        (s : AddCircle (1 : ℝ))) ((L : ℂ)*z) t by
          dsimp only [U]
          simp only [zsCoefficientComplex]
          rw [hcover]]
    exact hscale
  have hD : ∀ i j, IntervalIntegrable (fun t => D t i j) volume 0 1 := by
    intro i j
    apply (hC i j).congr_ae
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    filter_upwards [hDC] with t ht
    exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M i j) ht.symm
  have heq := roughDyson_eq_of_ae_on_unit C D hC hD hDC.symm
  have hactual : actualComplexZsDysonTsum U ((L : ℂ)*z) y =
      genericRoughMatrixDysonTsum32 D y := by
    ext i j
    change (∑' n, actualComplexZsDysonTerm U ((L : ℂ)*z) n y i j) =
      ∑' n, genericRoughMatrixDysonTerm32 D n y i j
    apply tsum_congr
    intro n
    exact congrArg (fun f : ℝ → Matrix (Fin 2) (Fin 2) ℂ => f y i j)
      (actualComplexZsDysonTerm_eq_generic_E02_38 U ((L : ℂ)*z) n)
  calc
    _ = genericRoughMatrixDysonTsum32 C y := (roughDysonTsum_time_scale B L y).symm
    _ = genericRoughMatrixDysonTsum32 D y := heq hy
    _ = _ := hactual.symm

/-- Full unhalved period discriminant at the SAME actual unit-q parameter. -/
theorem periodRawDiscriminant_eq_unit
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (z : ℂ) :
    periodRawDiscriminant L u z =
      2*actualPhysicalUnitHalfTrace32 (periodRescaledPhysicalPotential L u) ((L : ℂ)*z) := by
  have h := periodRawFundamental_eq_unit L u z 1 (by norm_num)
  change periodRawFundamental L u z (L*1) = _ at h
  rw [mul_one] at h
  change Matrix.trace (periodRawFundamental L u z L) =
    2*(Matrix.trace (actualComplexZsDysonTsum
      (fun t => naturalPhysicalCoverL2 (periodRescaledPhysicalPotential L u) (t : SpectralCircle))
      ((L : ℂ)*z) 1)/2)
  rw [h]
  ring

end LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
