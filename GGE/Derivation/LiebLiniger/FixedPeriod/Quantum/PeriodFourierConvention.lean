import LiebLiniger.FixedPeriod.Quantum.PhysicalFourierCompactCompression
import NlsGge.Sobolev.PeriodicBridge
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! Whole F0-020: actual physical-volume Fourier normalization, genuine mass
Parseval and actual q(y)=L*u(L*y) coefficient scaling. The checked physical
Haar unitary and normalized modes are reused. The source circle dilation and
its actual MemLp q are constructed below; no uncompiled period norm provider,
coefficient identity, Birkhoff map, regularity or mass premise is imported.
SOURCE ONLY / UNCOMPILED pending independent source and exact kernel gates. -/
/-! Actual physical carrier for q(y)=L*u(L*y). The dilation is the genuine
additive-circle equivalence. Probability Haar transport proves L² membership;
physical volume is related explicitly to Haar before changing a measure. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace LiebLiniger.FixedPeriod.Quantum
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
variable (L : ℝ) [Fact (0 < L)]

/-- The source geometric dilation y mod1 ↦ L*y modL. -/
def periodDilationEquiv : AddCircle (1 : ℝ) ≃+ AddCircle L :=
  AddCircle.equivAddCircle 1 L one_ne_zero (ne_of_gt (Fact.out : 0 < L))

theorem periodDilationEquiv_apply_coe (y : ℝ) :
    periodDilationEquiv L (y : AddCircle (1 : ℝ)) = (L*y : ℝ) := by
  change AddCircle.equivAddCircle 1 L one_ne_zero (ne_of_gt (Fact.out : 0 < L))
    (y : AddCircle (1 : ℝ)) = _
  rw [AddCircle.equivAddCircle_apply_mk]
  simp only [inv_one, one_mul]
  congr 1
  exact mul_comm y L

/-- The dilation preserves normalized Haar probability. This does not assert
that it preserves physical volume of two different masses. -/
theorem periodDilationEquiv_measurePreserving_haar :
    MeasurePreserving (periodDilationEquiv L)
      (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ)))
      (AddCircle.haarAddCircle : Measure (AddCircle L)) := by
  let e := AddCircle.homeomorphAddCircle 1 L one_ne_zero (ne_of_gt (Fact.out : 0 < L))
  have hc : Continuous (periodDilationEquiv L) := e.continuous
  have hci : Continuous (periodDilationEquiv L).symm := e.symm.continuous
  letI : (Measure.map (periodDilationEquiv L)
      (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ)))).IsAddHaarMeasure :=
    AddEquiv.isAddHaarMeasure_map
      (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ)))
      (periodDilationEquiv L) hc hci
  refine ⟨hc.measurable, ?_⟩
  exact Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure _ _

/-- The literal source scaled field belongs to the actual unit physical L²
carrier; no L² hypothesis for q is added. -/
theorem periodRescaledPhysicalPotential_memLp
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    MemLp (fun y : AddCircle (1 : ℝ) => (L : ℂ) * u (periodDilationEquiv L y))
      2 AddCircle.haarAddCircle := by
  have hu : MemLp (fun x : AddCircle L => u x) 2 AddCircle.haarAddCircle :=
    (Lp.memLp u).haarAddCircle
  exact (hu.comp_measurePreserving (periodDilationEquiv_measurePreserving_haar L)).const_mul
    (L : ℂ)

/-- The actual unit physical field q. Positive-degree scalar L is part of the
PDE/spectral scaling; this map is not declared an isometry. -/
def periodRescaledPhysicalPotential
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    Lp ℂ 2 (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))) :=
  (periodRescaledPhysicalPotential_memLp L u).toLp
    (fun y => (L : ℂ) * u (periodDilationEquiv L y))

/-- The chosen L² representative agrees AE with the literal geometric source
formula, before any monodromy/branch identification uses it. -/
theorem periodRescaledPhysicalPotential_coeFn
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    periodRescaledPhysicalPotential L u =ᵐ[AddCircle.haarAddCircle]
      fun y : AddCircle (1 : ℝ) => (L : ℂ) * u (periodDilationEquiv L y) :=
  (periodRescaledPhysicalPotential_memLp L u).coeFn_toLp

/-- At period one, the actual unnormalized physical volume equals the
probability Haar measure; the equality is not assumed for arbitrary L. -/
theorem periodOne_volume_eq_haar :
    (volume : Measure (AddCircle (1 : ℝ))) = AddCircle.haarAddCircle := by
  rw [AddCircle.volume_eq_smul_haarAddCircle]
  simp only [ENNReal.ofReal_one, one_smul]

end LiebLiniger.FixedPeriod.Quantum

noncomputable section
open MeasureTheory AddCircle
open scoped ComplexConjugate BigOperators
namespace LiebLiniger.FixedPeriod.Quantum
open NlsGge.Pilot
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
variable (L : ℝ) [Fact (0 < L)]

/-- Literal source hat(u), using Haar-mean coefficient times sqrt(L).
Its physical normalized-mode inner-product characterization is earned below. -/
def periodFourierCoefficient
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (m : ℤ) : ℂ :=
  (Real.sqrt L : ℂ) * fourierCoeff u m

/-- Reflection and minus sign belong to the Birkhoff linearization, separately
from the ordinary physical Fourier normalization. -/
def periodReflectedFourier
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (n : ℤ) : ℂ :=
  -periodFourierCoefficient L u (-n)

/-- The SAME checked actual physical modes are orthonormal for physical
length-L volume. Their AE formula is physicalFourierMode_coeFn, with 1/sqrtL. -/
theorem orthonormal_physicalFourierMode : Orthonormal ℂ (physicalFourierMode L) := by
  rw [orthonormal_iff_ite]
  intro m n
  change inner ℂ ((physicalHaarL2Equiv L).symm (fourierBasis (T := L) m))
    ((physicalHaarL2Equiv L).symm (fourierBasis (T := L) n)) = _
  rw [(physicalHaarL2Equiv L).symm.inner_map_map]
  exact (orthonormal_iff_ite.mp (fourierBasis (T := L)).orthonormal) m n

private theorem physicalHaar_fourierCoeff
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (m : ℤ) :
    fourierCoeff (physicalHaarL2Equiv L u) m = periodFourierCoefficient L u m := by
  rw [congrFun (fourierCoeff_congr_ae (physicalHaarL2Equiv_coeFn L u)) m,
    fourierCoeff.const_mul]
  rfl

/-- Binds hat(u) to the actual physical basis, rather than defining a
coefficient by an assumed scaling conclusion. -/
theorem periodFourierCoefficient_eq_physicalInner
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (m : ℤ) :
    periodFourierCoefficient L u m = inner ℂ (physicalFourierMode L m) u := by
  have hBasis := fourierBasis_repr (physicalHaarL2Equiv L u) m
  simp only [HilbertBasis.repr_apply_apply] at hBasis
  calc
    _ = fourierCoeff (physicalHaarL2Equiv L u) m := (physicalHaar_fourierCoeff L u m).symm
    _ = inner ℂ (fourierBasis (T := L) m) (physicalHaarL2Equiv L u) := hBasis.symm
    _ = inner ℂ (physicalFourierMode L m) u := by
      simpa only [physicalFourierMode,(physicalHaarL2Equiv L).apply_symm_apply] using
        (physicalHaarL2Equiv L).inner_map_map (physicalFourierMode L m) u

/-- Genuine physical mass HasSum, earned before using a real tsum. -/
theorem hasSum_periodFourierCoefficient_sq
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    HasSum (fun m : ℤ => ‖periodFourierCoefficient L u m‖^2) (‖u‖^2) := by
  let v := physicalHaarL2Equiv L u
  have h := lp.hasSum_norm (p := 2) (by norm_num)
    ((fourierBasis (T := L)).repr v)
  have hTerm (m : ℤ) : (fourierBasis (T := L)).repr v m = periodFourierCoefficient L u m :=
    (fourierBasis_repr v m).trans (physicalHaar_fourierCoeff L u m)
  have hNorm : ‖(fourierBasis (T := L)).repr v‖ = ‖u‖ :=
    ((fourierBasis (T := L)).repr.norm_map v).trans ((physicalHaarL2Equiv L).norm_map u)
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two,hTerm,hNorm] using h

theorem tsum_periodFourierCoefficient_sq
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    (∑' m : ℤ, ‖periodFourierCoefficient L u m‖^2) = ‖u‖^2 :=
  (hasSum_periodFourierCoefficient_sq L u).tsum_eq

/-- L2 membership earns integrability of the literal physical mass BEFORE
its integral is identified with the norm and the Fourier HasSum. -/
theorem hasSum_periodFourierCoefficient_sq_mass
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    Integrable (fun x : AddCircle L => ‖u x‖^2) volume ∧
      HasSum (fun m : ℤ => ‖periodFourierCoefficient L u m‖^2)
        (∫ x : AddCircle L, ‖u x‖^2) := by
  have hi := (Lp.memLp u).norm.integrable_sq
  have hm : (∫ x : AddCircle L, ‖u x‖^2) = ‖u‖^2 := by
    calc
      _ = ∫ x : AddCircle L, Complex.re (inner ℂ (u x) (u x)) :=
        integral_congr_ae (ae_of_all _ fun x => norm_sq_eq_re_inner (𝕜 := ℂ) (u x))
      _ = Complex.re (inner ℂ u u) := by
        rw [MeasureTheory.L2.inner_def]
        exact integral_re (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) u u)
      _ = ‖u‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) u).symm
  exact ⟨hi,hm.symm ▸ hasSum_periodFourierCoefficient_sq L u⟩

/-- Actual Fourier coefficient integrands are L1 before interval identities. -/
theorem periodFourierCoefficient_integrable
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (m : ℤ) :
    Integrable (fun x : AddCircle L => fourier (-m) x * u x)
      (volume : Measure (AddCircle L)) := by
  have hu : Integrable (fun x : AddCircle L => u x) haarAddCircle :=
    ((Lp.memLp u).haarAddCircle).integrable (by norm_num)
  have hi : Integrable (fun x : AddCircle L => fourier (-m) x * u x) haarAddCircle := by
    simpa only [smul_eq_mul] using hu.fourier_smul (-m)
  let f : AddCircle L → ℂ := fun x => fourier (-m) x * u x
  have hf : Integrable f haarAddCircle := hi
  change Integrable f (volume : Measure (AddCircle L))
  rw [AddCircle.volume_eq_smul_haarAddCircle]
  exact hf.smul_measure (by finiteness)

/-- Physical integral convention with negative exponent and arbitrary
period-cell basepoint; all modes including0 are retained. -/
theorem periodFourierCoefficient_eq_intervalIntegral
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (m : ℤ) (a : ℝ) :
    periodFourierCoefficient L u m = (Real.sqrt L : ℂ)⁻¹ *
      ∫ x in a..a+L, fourier (-m) (x : AddCircle L) * u (x : AddCircle L) := by
  have hL : 0 < L := Fact.out
  have hrootne : (Real.sqrt L : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr hL)
  have hroot : (Real.sqrt L : ℂ)^2 = (L : ℂ) := by
    exact_mod_cast Real.sq_sqrt hL.le
  have hscalar : (Real.sqrt L : ℂ) * (1/(L : ℂ)) = (Real.sqrt L : ℂ)⁻¹ := by
    rw [← hroot]
    field_simp [hrootne] <;> ring
  have _hi := periodFourierCoefficient_integrable L u m
  rw [periodFourierCoefficient,fourierCoeff_eq_intervalIntegral u m a]
  simp only [smul_eq_mul,Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one]
  rw [← mul_assoc,hscalar]

/-- Exact characters commute with the geometric quotient-circle dilation. -/
theorem periodDilationEquiv_fourier (m : ℤ) (y : AddCircle (1 : ℝ)) :
    fourier (T := L) m (periodDilationEquiv L y) = fourier (T := (1 : ℝ)) m y := by
  induction y using QuotientAddGroup.induction_on
  rw [periodDilationEquiv_apply_coe,fourier_coe_apply,fourier_coe_apply]
  congr 1
  simp only [Complex.ofReal_mul,Complex.ofReal_one,div_one]
  field_simp [show (L : ℂ) ≠ 0 by exact_mod_cast ne_of_gt (Fact.out : 0 < L)] <;> ring

/-- q is the actual L2 class of L*u(Ly), with its AE representative proved
before Haar transport. No coefficient-scaling premise is supplied. -/
theorem physicalFourier_periodRescaledPhysicalPotential
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (m : ℤ) :
    physicalFourier (periodRescaledPhysicalPotential L u) m = (L : ℂ)*fourierCoeff u m := by
  change fourierCoeff (periodRescaledPhysicalPotential L u) m = _
  rw [congrFun (fourierCoeff_congr_ae (periodRescaledPhysicalPotential_coeFn L u)) m,
    fourierCoeff.const_mul]
  congr 1
  unfold fourierCoeff
  simp only [smul_eq_mul]
  let e := AddCircle.homeomorphAddCircle 1 L one_ne_zero (ne_of_gt (Fact.out : 0 < L))
  have he : MeasurableEmbedding (periodDilationEquiv L) := e.measurableEmbedding
  have hchange := (periodDilationEquiv_measurePreserving_haar L).integral_comp he
    (fun x : AddCircle L => fourier (-m) x*u x)
  simpa only [periodDilationEquiv_fourier] using hchange

/-- Whole F0-020 physical normalization for the SAME actual q=L*u(Ly). -/
theorem period_fourier_coefficient_scale
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (m : ℤ) :
    physicalFourier (periodRescaledPhysicalPotential L u) m/(Real.sqrt L : ℂ) =
      periodFourierCoefficient L u m := by
  have hL : 0 < L := Fact.out
  have hrootne : (Real.sqrt L : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr hL)
  have hroot : (Real.sqrt L : ℂ)^2 = (L : ℂ) := by
    exact_mod_cast Real.sq_sqrt hL.le
  rw [physicalFourier_periodRescaledPhysicalPotential,periodFourierCoefficient]
  apply (div_eq_iff hrootne).mpr
  rw [← hroot]
  ring

/-- Unit compatibility does not identify physical volume with Haar at other L. -/
theorem periodFourierCoefficient_one
    (u : Lp ℂ 2 (volume : Measure (AddCircle (1 : ℝ)))) (m : ℤ) :
    periodFourierCoefficient 1 u m = physicalFourier u m := by
  simp only [periodFourierCoefficient,Real.sqrt_one,Complex.ofReal_one,one_mul,physicalFourier]

/-- Separate reflected Birkhoff convention, with the source minus sign. -/
theorem period_reflected_fourier_scale
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (n : ℤ) :
    reflectedFourier (periodRescaledPhysicalPotential L u) n/(Real.sqrt L : ℂ) =
      periodReflectedFourier L u n := by
  rw [reflectedFourier,neg_div,period_fourier_coefficient_scale,periodReflectedFourier]

/-- Whole physical F0-020 contract on the actual carrier and SAME literal q.
Mass integrability and HasSum precede all real tsum uses. -/
theorem period_fourier_convention
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    Orthonormal ℂ (physicalFourierMode L) ∧
    Integrable (fun x : AddCircle L => ‖u x‖^2) volume ∧
    HasSum (fun m : ℤ => ‖periodFourierCoefficient L u m‖^2)
      (∫ x : AddCircle L, ‖u x‖^2) ∧
    (∀ m : ℤ, periodFourierCoefficient L u m = inner ℂ (physicalFourierMode L m) u ∧
      physicalFourier (periodRescaledPhysicalPotential L u) m/(Real.sqrt L : ℂ) =
        periodFourierCoefficient L u m) ∧
    (∀ n : ℤ, reflectedFourier (periodRescaledPhysicalPotential L u) n/(Real.sqrt L : ℂ) =
      periodReflectedFourier L u n) := by
  obtain ⟨hInt,hSum⟩ := hasSum_periodFourierCoefficient_sq_mass L u
  exact ⟨orthonormal_physicalFourierMode L,hInt,hSum,
    fun m => ⟨periodFourierCoefficient_eq_physicalInner L u m,
      period_fourier_coefficient_scale L u m⟩,
    fun n => period_reflected_fourier_scale L u n⟩

end LiebLiniger.FixedPeriod.Quantum
