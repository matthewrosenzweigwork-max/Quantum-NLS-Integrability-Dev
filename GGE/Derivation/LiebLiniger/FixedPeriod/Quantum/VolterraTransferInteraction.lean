import LiebLiniger.FixedPeriod.Quantum.VolterraTransfer
import LiebLiniger.FixedPeriod.Quantum.GenericOffDiagonalDyson
import NlsGge.Spectral.ComplexAbsolutelyContinuousAEODEIntegralIdentityV1
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Actual free-diagonal removal for the literal LLFP transfer matrix. The
proof follows the existing owned rough AC gauge route, with arbitrary L and
our SAME physical unscaled L² potential. No interaction identification or
monodromy trace formula is a premise. The generic parity/pair recurrences are
consumed only after the true off-diagonal coefficient is constructed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace LiebLiniger.FixedPeriod.Quantum
open NlsGge.SpectralFoundations

/-- The two literal diagonal rates of Uζ. -/
def transferFreeRate (ζ : ℂ) (i : Fin 2) : ℂ :=
  if i = 0 then -Complex.I * ζ / 2 else Complex.I * ζ / 2
/-- The inverse of the source free evolution, everywhere nonzero. -/
def transferInverseFreeWeight (ζ : ℂ) (t : ℝ) (i : Fin 2) : ℂ :=
  Complex.exp (t • (-transferFreeRate ζ i))

theorem transferInverseFreeWeight_ne_zero (ζ : ℂ) (t : ℝ) (i : Fin 2) :
    transferInverseFreeWeight ζ t i ≠ 0 := Complex.exp_ne_zero _

theorem contDiff_transferInverseFreeWeight (ζ : ℂ) (i : Fin 2) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (fun t => transferInverseFreeWeight ζ t i) := by
  have h : ContDiff ℝ (⊤ : WithTop ℕ∞)
      (fun t : ℝ => t • (-transferFreeRate ζ i)) := contDiff_smul_const _
  exact h.cexp

variable (L : ℝ) [Fact (0 < L)]

/-- Genuine source interaction coefficient: remove only the diagonal free rate. -/
def transferInteractionCoefficient (ζ : ℂ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ := fun i k =>
  transferInverseFreeWeight ζ t i *
    (if i = k then 0 else shiftedTransferSystemCoefficient L ζ u t i k) /
      transferInverseFreeWeight ζ t k

/-- The actual constructed source state with its free evolution removed. -/
def transferInteractionState (ζ : ℂ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ := fun i j =>
  transferInverseFreeWeight ζ t i * transferDysonShifted L ζ u t i j

/-- The integrand used by the actual Volterra equation is genuinely L¹. -/
theorem transferDysonShifted_product_intervalIntegrable (ζ : ℂ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (i j : Fin 2) :
    IntervalIntegrable (fun t =>
      (shiftedTransferSystemCoefficient L ζ u t * transferDysonShifted L ζ u t) i j)
      volume 0 L := by
  have hc : ContinuousOn (transferDysonShifted L ζ u) (Icc (0 : ℝ) L) :=
    continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j =>
      (transferDysonShifted_wellPosed L ζ u).1 i j
  exact intervalIntegrable_genericRoughMatrixProduct32 _ _ L (Fact.out : 0 < L).le
    (shiftedTransferSystemCoefficient_intervalIntegrable L ζ u) hc i j

theorem transferDysonShifted_initial (ζ : ℂ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    transferDysonShifted L ζ u 0 = 1 := by
  ext i j
  have h := (transferDysonShifted_wellPosed L ζ u).2 0
    ⟨le_rfl, (Fact.out : 0 < L).le⟩ i j
  simpa only [intervalIntegral.integral_same, add_zero] using h

/-- AEODE for the actual source Dyson state, excluding both endpoint null sets. -/
theorem transferDysonShifted_ae_hasDerivAt (ζ : ℂ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (i j : Fin 2) :
    ∀ᵐ t ∂volume, t ∈ uIcc (0 : ℝ) L →
      HasDerivAt (fun s => transferDysonShifted L ζ u s i j)
        ((shiftedTransferSystemCoefficient L ζ u t * transferDysonShifted L ζ u t) i j) t := by
  let g : ℝ → ℂ := fun t =>
    (shiftedTransferSystemCoefficient L ζ u t * transferDysonShifted L ζ u t) i j
  have hg : IntervalIntegrable g volume 0 L :=
    transferDysonShifted_product_intervalIntegrable L ζ u i j
  have h0 : ∀ᵐ t ∂volume, t ≠ (0 : ℝ) := by simp [ae_iff, measure_singleton]
  have hL : ∀ᵐ t ∂volume, t ≠ L := by simp [ae_iff, measure_singleton]
  filter_upwards [hg.ae_hasDerivAt_integral, h0, hL] with t ht ht0 htL
  intro hmem
  have hcc : t ∈ Icc (0 : ℝ) L := by
    simpa only [uIcc_of_le (Fact.out : 0 < L).le] using hmem
  have hlo : (0 : ℝ) < t := lt_of_le_of_ne hcc.1 (Ne.symm ht0)
  have hhi : t < L := lt_of_le_of_ne hcc.2 htL
  have hd := (ht hmem 0 (Set.left_mem_uIcc : (0 : ℝ) ∈ uIcc (0 : ℝ) L)).const_add
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j)
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hlo hhi] with s hs
  exact (transferDysonShifted_wellPosed L ζ u).2 s ⟨hs.1.le, hs.2.le⟩ i j

/-- Algebraic cancellation of the two true free diagonal rates. -/
theorem transferInteractionGauge_derivative_algebra (ζ : ℂ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (t : ℝ) (i j : Fin 2) :
    (transferInverseFreeWeight ζ t i * (-transferFreeRate ζ i)) *
        transferDysonShifted L ζ u t i j +
      transferInverseFreeWeight ζ t i *
        (shiftedTransferSystemCoefficient L ζ u t * transferDysonShifted L ζ u t) i j =
      (transferInteractionCoefficient L ζ u t * transferInteractionState L ζ u t) i j := by
  have h0 := transferInverseFreeWeight_ne_zero ζ t 0
  have h1 := transferInverseFreeWeight_ne_zero ζ t 1
  fin_cases i <;>
    simp [transferInteractionCoefficient, transferInteractionState,
      Matrix.mul_apply, Fin.sum_univ_two, shiftedTransferSystemCoefficient,
      transferSystemCoefficient, transferFreeRate] <;>
    field_simp [h0, h1] <;> ring

/-- Actual rough interaction state satisfies the interaction equation AE. -/
theorem transferInteractionState_ae_hasDerivAt (ζ : ℂ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (i j : Fin 2) :
    ∀ᵐ t ∂volume, t ∈ uIcc (0 : ℝ) L →
      HasDerivAt (fun s => transferInteractionState L ζ u s i j)
        ((transferInteractionCoefficient L ζ u t * transferInteractionState L ζ u t) i j) t := by
  filter_upwards [transferDysonShifted_ae_hasDerivAt L ζ u i j] with t ht
  intro hmem
  have hw := ((hasDerivAt_id' t).smul_const (-transferFreeRate ζ i)).cexp
  have hp := hw.mul (ht hmem)
  apply hp.congr_deriv
  simpa only [transferInteractionState, transferInverseFreeWeight, one_smul] using
    transferInteractionGauge_derivative_algebra L ζ u t i j

/-- Smooth free weights preserve the actual solution's absolute continuity. -/
theorem transferInteractionState_absolutelyContinuous (ζ : ℂ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (i j : Fin 2) :
    AbsolutelyContinuousOnInterval (fun t => transferInteractionState L ζ u t i j) 0 L := by
  have hcd : ContDiff ℝ 1 (fun t => transferInverseFreeWeight ζ t i) :=
    (contDiff_transferInverseFreeWeight ζ i).of_le (by simp)
  have hw : AbsolutelyContinuousOnInterval (fun t => transferInverseFreeWeight ζ t i) 0 L :=
    hcd.contDiffOn.absolutelyContinuousOnInterval
  simpa only [transferInteractionState, Pi.smul_apply, smul_eq_mul] using!
    hw.smul (transferDysonShifted_absolutelyContinuous L ζ u i j)

/-- Integrability uses only original L¹ entries and nonvanishing smooth ratios. -/
theorem transferInteractionCoefficient_intervalIntegrable (ζ : ℂ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (i k : Fin 2) :
    IntervalIntegrable (fun t => transferInteractionCoefficient L ζ u t i k) volume 0 L := by
  by_cases hik : i = k
  · simpa [transferInteractionCoefficient, hik] using
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0 : ℂ)) volume 0 L)
  · have hw : ContinuousOn
        (fun t => transferInverseFreeWeight ζ t i / transferInverseFreeWeight ζ t k)
        (uIcc (0 : ℝ) L) :=
      (contDiff_transferInverseFreeWeight ζ i).continuous.continuousOn.div
        (contDiff_transferInverseFreeWeight ζ k).continuous.continuousOn
        (fun t _ => transferInverseFreeWeight_ne_zero ζ t k)
    have hp := (shiftedTransferSystemCoefficient_intervalIntegrable L ζ u i k).mul_continuousOn hw
    convert hp using 1
    ext t
    simp only [transferInteractionCoefficient, hik, ite_false]
    ring

theorem transferInteractionState_product_intervalIntegrable (ζ : ℂ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (i j : Fin 2) :
    IntervalIntegrable (fun t =>
      (transferInteractionCoefficient L ζ u t * transferInteractionState L ζ u t) i j)
      volume 0 L := by
  have hB (k : Fin 2) := transferInteractionCoefficient_intervalIntegrable L ζ u i k
  have hG (k : Fin 2) := (transferInteractionState_absolutelyContinuous L ζ u k j).continuousOn
  simpa only [Matrix.mul_apply, Fin.sum_univ_two] using
    ((hB 0).mul_continuousOn (hG 0)).add ((hB 1).mul_continuousOn (hG 1))

theorem transferInteractionState_initial (ζ : ℂ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    transferInteractionState L ζ u 0 = 1 := by
  ext i j
  simp only [transferInteractionState, transferInverseFreeWeight, zero_smul,
    Complex.exp_zero, one_mul, transferDysonShifted_initial]

/-- Actual interaction Volterra equation, earned from AC and the AEODE. -/
theorem transferInteractionState_integral_equation (ζ : ℂ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L)))
    (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) L) (i j : Fin 2) :
    transferInteractionState L ζ u t i j = (1 : Matrix (Fin 2) (Fin 2) ℂ) i j +
      ∫ s in (0 : ℝ)..t,
        (transferInteractionCoefficient L ζ u s * transferInteractionState L ζ u s) i j := by
  have h := complex_absolutelyContinuous_eq_initial_add_integral_of_ae_hasDerivAt
    (transferInteractionState_absolutelyContinuous L ζ u i j)
    (transferInteractionState_product_intervalIntegrable L ζ u i j)
    (transferInteractionState_ae_hasDerivAt L ζ u i j) t ht
  rw [transferInteractionState_initial] at h
  exact h

/-- The free-diagonal removal equals the actual constructed off-diagonal Dyson
series on the full physical interval, by proved rough L¹ uniqueness. -/
theorem transferInteractionState_eq_dyson (ζ : ℂ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    ∀ t ∈ Icc (0 : ℝ) L, transferInteractionState L ζ u t =
      genericRoughMatrixDysonTsum32 (transferInteractionCoefficient L ζ u) t := by
  have hc : ContinuousOn (transferInteractionState L ζ u) (Icc (0 : ℝ) L) := by
    apply continuousOn_pi.mpr
    intro i
    apply continuousOn_pi.mpr
    intro j
    simpa only [uIcc_of_le (Fact.out : 0 < L).le] using
      (transferInteractionState_absolutelyContinuous L ζ u i j).continuousOn
  apply genericRoughMatrixVolterraSolution_eq_Dyson32 _ L (Fact.out : 0 < L).le
    (transferInteractionCoefficient_intervalIntegrable L ζ u) _ hc
  intro t ht i j
  apply transferInteractionState_integral_equation L ζ u t
  simpa only [uIcc_of_le (Fact.out : 0 < L).le] using ht

/-- Odd diagonal terms vanish for the actual source coefficient, with no parity premise. -/
theorem transferInteractionDyson_odd_diagonal_zero (ζ : ℂ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (k : ℕ) (t : ℝ) :
    genericRoughMatrixDysonTerm32 (transferInteractionCoefficient L ζ u) (2*k+1) t 0 0 = 0 ∧
    genericRoughMatrixDysonTerm32 (transferInteractionCoefficient L ζ u) (2*k+1) t 1 1 = 0 := by
  exact (genericOffDiagonalDyson_parity32 (transferInteractionCoefficient L ζ u)
    (fun s => by simp [transferInteractionCoefficient]) k t).2.2

/-- Actual even diagonal terms obey the alternating two-switch recurrence. -/
theorem transferInteractionDyson_pair_recurrence (ζ : ℂ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (k : ℕ) (t : ℝ) :
    genericRoughMatrixDysonTerm32 (transferInteractionCoefficient L ζ u) (2*k+2) t 0 0 =
      (∫ s in (0 : ℝ)..t, transferInteractionCoefficient L ζ u s 0 1 *
        (∫ v in (0 : ℝ)..s, transferInteractionCoefficient L ζ u v 1 0 *
          genericRoughMatrixDysonTerm32 (transferInteractionCoefficient L ζ u) (2*k) v 0 0)) ∧
    genericRoughMatrixDysonTerm32 (transferInteractionCoefficient L ζ u) (2*k+2) t 1 1 =
      (∫ s in (0 : ℝ)..t, transferInteractionCoefficient L ζ u s 1 0 *
        (∫ v in (0 : ℝ)..s, transferInteractionCoefficient L ζ u v 0 1 *
          genericRoughMatrixDysonTerm32 (transferInteractionCoefficient L ζ u) (2*k) v 1 1)) := by
  apply genericOffDiagonalDyson_pair_recurrence32
  intro s
  simp [transferInteractionCoefficient]

end LiebLiniger.FixedPeriod.Quantum
