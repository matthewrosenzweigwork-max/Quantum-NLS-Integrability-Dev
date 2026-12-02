import NlsGge.Spectral.ActualHalfTraceStripAsymptoticE02_38
import LiebLiniger.FixedPeriod.Quantum.PeriodMonodromyRescalingWhole
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic

/-! The real-axis spectral height bound for the literal Zakharov--Shabat
monodromy. The free diagonal is removed by the existing actual physical gauge;
the remaining off-diagonal Dyson series admits a sharp factorial bound with
no dimension-two loss. This bound will be assembled with the actual
normalized period-L quasimomentum and physical spatial measure. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
namespace LiebLiniger.FixedPeriod.SpectralHeightS2002
open NlsGge.SpectralFoundations NlsGge.Schur NlsGge.Pilot NlsGge.Analysis
open CumulativePowerV3 CumulativePowerGeneralEndpointV1

/-- A two-channel off-diagonal Volterra system has factorial majorant with
constant one, rather than the dimension-two constant from the general
matrix-entry estimate. This is the exact mechanism for the sharp spectral
height bound, to be applied below to the original physical ZS system. -/
private theorem offDiagonalDyson_factorial
    (B : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (q : ℝ → ℝ) (T : ℝ)
    (hq : IntervalIntegrable q volume 0 T)
    (hqpos : ∀ s, 0 ≤ q s)
    (hdiag : ∀ s, B s 0 0 = 0 ∧ B s 1 1 = 0)
    (hentry : ∀ s ∈ Icc (0 : ℝ) T, ∀ i j : Fin 2, ‖B s i j‖ ≤ q s) :
    ∀ (n : ℕ) (t : ℝ), t ∈ Icc (0 : ℝ) T → ∀ i j : Fin 2,
      ‖genericRoughMatrixDysonTerm32 B n t i j‖ ≤
        actualCumulativeRealIntegral q t ^ n / (n.factorial : ℝ) := by
  let Q : ℝ → ℝ := actualCumulativeRealIntegral q
  intro n
  induction n with
  | zero =>
      intro t ht i j
      fin_cases i <;> fin_cases j <;>
        simp [genericRoughMatrixDysonTerm32]
  | succ n ih =>
      intro t ht i j
      have hnorm (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) :
          ‖(B s * genericRoughMatrixDysonTerm32 B n s) i j‖ ≤
            (1 / (n.factorial : ℝ)) * (q s * Q s ^ n) := by
        have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans ht.2⟩
        have hscalar (a b : ℂ) (ha : ‖a‖ ≤ q s)
            (hb : ‖b‖ ≤ Q s ^ n / (n.factorial : ℝ)) :
            ‖a * b‖ ≤ (1 / (n.factorial : ℝ)) * (q s * Q s ^ n) := by
          rw [norm_mul]
          calc
            ‖a‖ * ‖b‖ ≤ q s * (Q s ^ n / (n.factorial : ℝ)) :=
              mul_le_mul ha hb (norm_nonneg _) (hqpos s)
            _ = _ := by ring
        fin_cases i
        · simpa [Matrix.mul_apply, Fin.sum_univ_two, (hdiag s).1] using
            hscalar (B s 0 1) (genericRoughMatrixDysonTerm32 B n s 1 j)
              (hentry s hsT 0 1) (ih s hsT 1 j)
        · simpa [Matrix.mul_apply, Fin.sum_univ_two, (hdiag s).2] using
            hscalar (B s 1 0) (genericRoughMatrixDysonTerm32 B n s 0 j)
              (hentry s hsT 1 0) (ih s hsT 0 j)
      have hint : IntervalIntegrable
          (fun s => (1 / (n.factorial : ℝ)) * (q s * Q s ^ n)) volume 0 t :=
        (intervalIntegrable_cumulativePower q T hq n t ht.1 ht.2).const_mul _
      have hstep := intervalIntegral.norm_integral_le_of_norm_le ht.1
        (Filter.Eventually.of_forall (fun s (hs : s ∈ Ioc (0 : ℝ) t) =>
          hnorm s ⟨le_of_lt hs.1, hs.2⟩)) hint
      have hcum := intervalIntegral_cumulativePower_eq q T hq n t ht.1 ht.2
      have hfactor : ((n + 1).factorial : ℝ) =
          (n + 1 : ℝ) * (n.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      change ‖∫ s in (0 : ℝ)..t,
        (B s * genericRoughMatrixDysonTerm32 B n s) i j‖ ≤
          Q t ^ (n + 1) / ((n + 1).factorial : ℝ)
      calc
        _ ≤ ∫ s in (0 : ℝ)..t,
            (1 / (n.factorial : ℝ)) * (q s * Q s ^ n) := hstep
        _ = (1 / (n.factorial : ℝ)) * (Q t ^ (n + 1) / (n + 1 : ℝ)) := by
          rw [intervalIntegral.integral_const_mul, hcum]
        _ = _ := by
          rw [hfactor]
          have hn : (n + 1 : ℝ) ≠ 0 := by positivity
          have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
          field_simp [hn, hf]


/-- The two literal diagonal entries of the normalized interaction monodromy
are bounded by cosh of the L¹ norm of the coefficient. The odd diagonal terms
vanish by the off-diagonal matrix algebra; the even terms have the sharp
factorial bound above. -/
private theorem offDiagonalDyson_diag_le_cosh
    (B : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (q : ℝ → ℝ) (T : ℝ)
    (hq : IntervalIntegrable q volume 0 T)
    (hqpos : ∀ s, 0 ≤ q s)
    (hdiag : ∀ s, B s 0 0 = 0 ∧ B s 1 1 = 0)
    (hentry : ∀ s ∈ Icc (0 : ℝ) T, ∀ i j : Fin 2, ‖B s i j‖ ≤ q s)
    (hT : (1 : ℝ) ∈ Icc (0 : ℝ) T) (i : Fin 2) :
    ‖genericRoughMatrixDysonTsum32 B 1 i i‖ ≤
      Real.cosh (actualCumulativeRealIntegral q 1) := by
  let A : ℝ := actualCumulativeRealIntegral q 1
  let f : ℕ → ℂ := fun n => genericRoughMatrixDysonTerm32 B n 1 i i
  have hf (n : ℕ) : ‖f n‖ ≤ A ^ n / (n.factorial : ℝ) :=
    offDiagonalDyson_factorial B q T hq hqpos hdiag hentry n 1 hT i i
  have hs : Summable f :=
    Summable.of_norm_bounded (Real.summable_pow_div_factorial A) hf
  have hEvenInj : Function.Injective (fun k : ℕ => 2*k) := by
    intro a b hab
    change 2*a = 2*b at hab
    omega
  have hOddInj : Function.Injective (fun k : ℕ => 2*k+1) := by
    intro a b hab
    change 2*a+1 = 2*b+1 at hab
    omega
  have hsEven : Summable (f ∘ fun k : ℕ => 2*k) := hs.comp_injective hEvenInj
  have hsOdd : Summable (f ∘ fun k : ℕ => 2*k+1) := hs.comp_injective hOddInj
  have hodd (k : ℕ) : f (2*k+1) = 0 := by
    dsimp only [f]
    fin_cases i
    · exact (genericOffDiagonalDyson_parity32 B hdiag k 1).2.2.1
    · exact (genericOffDiagonalDyson_parity32 B hdiag k 1).2.2.2
  have hsum : (genericRoughMatrixDysonTsum32 B 1) i i = ∑' k, f (2*k) := by
    change (∑' n, f n) = _
    rw [← tsum_even_add_odd hsEven hsOdd]
    simp only [hodd, tsum_zero, add_zero]
  rw [hsum]
  exact tsum_of_norm_bounded (Real.hasSum_cosh A) (fun k => hf (2*k))



/-- The original rough physical Zakharov--Shabat monodromy, not an abstract
bounded matrix or a substituted spectral record, has real-axis half-trace
bounded by cosh of the genuine unit-cell L¹ mass. -/
private theorem actualUnitHalfTrace_norm_le_cosh (u : PhysicalL2) (x : ℝ) :
    ‖actualPhysicalUnitHalfTrace32 u (x : ℂ)‖ ≤
      Real.cosh (actualCumulativeRealIntegral
        (actualPhysicalInteractionStripMajorant36V3 u 0) 1) := by
  let U : ℝ → ℂ := fun s => naturalPhysicalCoverL2 u (s : SpectralCircle)
  let B : ℝ → Matrix (Fin 2) (Fin 2) ℂ := actualZsInteractionCoefficient32 U (x : ℂ)
  let q : ℝ → ℝ := actualPhysicalInteractionStripMajorant36V3 u 0
  have hq : IntervalIntegrable q volume 0 1 :=
    actualPhysicalInteractionStripMajorant36V3_intervalIntegrable u 0
  have hqpos : ∀ s, 0 ≤ q s :=
    actualPhysicalInteractionStripMajorant36V3_nonneg u 0
  have hdiag (s : ℝ) : B s 0 0 = 0 ∧ B s 1 1 = 0 := by
    constructor <;> simp [B, actualZsInteractionCoefficient32]
  have hentry : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i j : Fin 2, ‖B s i j‖ ≤ q s := by
    intro s hs i j
    have hsup := actualPhysicalInteraction_entrySup_boundedHeight36V3
      u (x : ℂ) 0 s (by norm_num) (by simp) (by simp) hs
    exact (norm_entry_le_actualComplexMatrixEntrySup (B s) i j).trans hsup
  have h00 := offDiagonalDyson_diag_le_cosh B q 1 hq hqpos hdiag hentry
    (by norm_num : (1 : ℝ) ∈ Icc (0 : ℝ) 1) 0
  have h11 := offDiagonalDyson_diag_le_cosh B q 1 hq hqpos hdiag hentry
    (by norm_num : (1 : ℝ) ∈ Icc (0 : ℝ) 1) 1
  have hres := actualPhysicalUnitHalfTrace_generalRescaling35 u (x : ℂ)
  rw [actualPhysicalInteractionState_unit_eq_Dyson32 u (x : ℂ)] at hres
  change Complex.exp (Complex.I*(x : ℂ))*actualPhysicalUnitHalfTrace32 u (x : ℂ) =
    ((genericRoughMatrixDysonTsum32 B 1) 0 0 +
      Complex.exp (2*Complex.I*(x : ℂ))*(genericRoughMatrixDysonTsum32 B 1) 1 1)/2 at hres
  have hphase : ‖Complex.exp (Complex.I*(x : ℂ))‖ = 1 := by
    simp
  have hphase2 : ‖Complex.exp (2*Complex.I*(x : ℂ))‖ = 1 := by
    simpa using e02_norm_exp_two_I38 x 0
  have htrace := congrArg norm hres
  rw [norm_mul, hphase, one_mul] at htrace
  have hnum :
      ‖((genericRoughMatrixDysonTsum32 B 1) 0 0 +
        Complex.exp (2*Complex.I*(x : ℂ)) *
          (genericRoughMatrixDysonTsum32 B 1) 1 1)/2‖ ≤
      (‖(genericRoughMatrixDysonTsum32 B 1) 0 0‖ +
        ‖(genericRoughMatrixDysonTsum32 B 1) 1 1‖)/2 := by
    rw [norm_div]
    have htwo : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [htwo]
    calc
      _ ≤ (‖(genericRoughMatrixDysonTsum32 B 1) 0 0‖ +
          ‖Complex.exp (2*Complex.I*(x : ℂ)) *
            (genericRoughMatrixDysonTsum32 B 1) 1 1‖)/2 :=
        div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
      _ = _ := by rw [norm_mul, hphase2, one_mul]
  calc
    ‖actualPhysicalUnitHalfTrace32 u (x : ℂ)‖ =
      ‖((genericRoughMatrixDysonTsum32 B 1) 0 0 +
        Complex.exp (2*Complex.I*(x : ℂ)) *
          (genericRoughMatrixDysonTsum32 B 1) 1 1)/2‖ := htrace
    _ ≤ (‖(genericRoughMatrixDysonTsum32 B 1) 0 0‖ +
        ‖(genericRoughMatrixDysonTsum32 B 1) 1 1‖)/2 := hnum
    _ ≤ Real.cosh (actualCumulativeRealIntegral q 1) := by linarith



/-- Sharp source height estimate at every real spectral parameter for the
actual unit-period physical monodromy and its actual normalized quasimomentum
boundary. The coefficient is precisely the original physical field. -/
theorem actualUnitGapHeight_le_physicalL1 (u : PhysicalL2) (x : ℝ) :
    0 ≤ actualGapHeightE02_38 u x ∧
      actualGapHeightE02_38 u x ≤
        ∫ s in (0 : ℝ)..1, ‖naturalPhysicalCoverL2 u (s : SpectralCircle)‖ := by
  let q : ℝ → ℝ := actualPhysicalInteractionStripMajorant36V3 u 0
  let A : ℝ := actualCumulativeRealIntegral q 1
  have hA : 0 ≤ A := by
    exact intervalIntegral.integral_nonneg (by norm_num)
      (fun s hs => actualPhysicalInteractionStripMajorant36V3_nonneg u 0 s)
  have htrace : ‖actualPhysicalUnitHalfTrace32 u (x : ℂ)‖ ≤ Real.cosh A :=
    actualUnitHalfTrace_norm_le_cosh u x
  have hmax : max 1 ‖actualPhysicalUnitHalfTrace32 u (x : ℂ)‖ ≤
      Real.cosh A := max_le (Real.one_le_cosh A) htrace
  have harcosh :
      Real.arcosh (max 1 ‖actualPhysicalUnitHalfTrace32 u (x : ℂ)‖) ≤
        Real.arcosh (Real.cosh A) :=
    (Real.arcosh_le_arcosh
      (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
      (lt_of_lt_of_le zero_lt_one (Real.one_le_cosh A))).mpr hmax
  rw [Real.arcosh_cosh hA] at harcosh
  have hAeq : A = ∫ s in (0 : ℝ)..1,
      ‖naturalPhysicalCoverL2 u (s : SpectralCircle)‖ := by
    simp [A, q, actualCumulativeRealIntegral,
      actualPhysicalInteractionStripMajorant36V3]
  exact ⟨actualGapHeightE02_38_nonneg u x, by
    simpa only [actualGapHeightE02_38, hAeq] using harcosh⟩



open LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open LiebLiniger.FixedPeriod.Quantum

/-- The actual unit-cell gauge potential is the literal physical field
q(y)=L*u(Ly). Its L¹ mass equals the physical length-L integral, with no
lost Haar/volume or reciprocal-period factor. The equality is proved from
the same-field a.e. identity used to identify the original monodromies. -/
theorem periodUnitCoverL1_eq_rawPhysicalL1 (L : ℝ) [Fact (0 < L)]
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    (∫ y in (0 : ℝ)..1,
      ‖naturalPhysicalCoverL2 (periodRescaledPhysicalPotential L u)
        (y : SpectralCircle)‖) =
      ∫ t in (0 : ℝ)..L, ‖periodRawPotential L u t‖ := by
  have hcover := (periodQ_cover_ae L u).trans (periodQ_raw_ae L u)
  have hnorm :
      (fun y : ℝ => ‖naturalPhysicalCoverL2
        (periodRescaledPhysicalPotential L u) (y : SpectralCircle)‖)
        =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
      fun y : ℝ => L * ‖periodRawPotential L u (L*y)‖ := by
    filter_upwards [hcover] with y hy
    dsimp only [periodRawPotential]
    rw [hy, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Fact.out : 0 < L)]
  calc
    (∫ y in (0 : ℝ)..1,
        ‖naturalPhysicalCoverL2 (periodRescaledPhysicalPotential L u)
          (y : SpectralCircle)‖) =
        ∫ y in (0 : ℝ)..1, L * ‖periodRawPotential L u (L*y)‖ := by
      apply intervalIntegral.integral_congr_ae_restrict
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact hnorm
    _ = L * ∫ y in (0 : ℝ)..1, ‖periodRawPotential L u (L*y)‖ :=
      intervalIntegral.integral_const_mul L _
    _ = ∫ t in (0 : ℝ)..L, ‖periodRawPotential L u t‖ := by
      simpa only [smul_eq_mul, mul_zero, mul_one] using
        (intervalIntegral.smul_integral_comp_mul_left
          (fun t : ℝ => ‖periodRawPotential L u t‖) L (a := 0) (b := 1))



/-- The source `v(λ)` is the imaginary boundary height of the actual
period-L normalized quasimomentum, independently defined from the full
physical monodromy discriminant. The original `L` factor is retained. -/
theorem actualPeriodHeight_le_physicalL1 (L : ℝ) [Fact (0 < L)]
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (x : ℝ) :
    0 ≤ rescaledPeriodHeight L u x ∧
      rescaledPeriodHeight L u x ≤
        (1 / L) * (∫ t in (0 : ℝ)..L, ‖periodRawPotential L u t‖) := by
  have hunit := actualUnitGapHeight_le_physicalL1
    (periodRescaledPhysicalPotential L u) (L*x)
  have hL : 0 < L := Fact.out
  rw [rescaledPeriodHeight_eq_unit]
  constructor
  · exact div_nonneg hunit.1 hL.le
  · have hdiv := (div_le_div_of_nonneg_right hunit.2 hL.le)
    rw [periodUnitCoverL1_eq_rawPhysicalL1] at hdiv
    simpa [one_div, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hdiv




/-- For the *same* physical L² representative of a continuous field on the
period-L circle, its spatial L¹ mass is at most the physical length times
its ordinary sup norm.  No normalization of Haar measure by the period is
introduced: this is the actual physical volume and the original field. -/
theorem periodRawPotential_continuous_L1_le_supNorm
    (L : ℝ) [Fact (0 < L)] (f : C(AddCircle L, ℂ)) :
    (∫ t in (0 : ℝ)..L,
      ‖periodRawPotential L
        ((ContinuousMap.toLp (E := ℂ) 2
          (volume : Measure (AddCircle L)) ℂ) f) t‖) ≤ L * ‖f‖ := by
  let u : Lp ℂ 2 (volume : Measure (AddCircle L)) :=
    (ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (AddCircle L)) ℂ) f
  have hL : 0 < L := Fact.out
  have hcoe : (fun y : AddCircle L => u y) =ᵐ[(volume : Measure (AddCircle L))]
      (fun y => f y) := by
    exact ContinuousMap.coeFn_toLp
      (p := 2) (μ := (volume : Measure (AddCircle L))) (𝕜 := ℂ) f
  have hraw : (fun t : ℝ => periodRawPotential L u t)
      =ᵐ[volume.restrict (Ioc (0 : ℝ) L)]
      (fun t : ℝ => f (t : AddCircle L)) := by
    have hpull := (AddCircle.measurePreserving_mk L (0 : ℝ)).quasiMeasurePreserving.ae_eq_comp hcoe
    simpa only [zero_add, Function.comp_def, periodRawPotential] using hpull
  have hnorm : (fun t : ℝ => ‖periodRawPotential L u t‖)
      =ᵐ[volume.restrict (Ioc (0 : ℝ) L)]
      (fun t : ℝ => ‖f (t : AddCircle L)‖) :=
    hraw.mono (fun _ h => congrArg norm h)
  have hint : IntervalIntegrable
      (fun t : ℝ => ‖f (t : AddCircle L)‖) volume 0 L :=
    ((f.continuous.comp (AddCircle.continuous_mk' L)).norm).intervalIntegrable 0 L
  change (∫ t in (0 : ℝ)..L, ‖periodRawPotential L u t‖) ≤ _
  calc
    _ = ∫ t in (0 : ℝ)..L, ‖f (t : AddCircle L)‖ := by
      apply intervalIntegral.integral_congr_ae_restrict
      rw [uIoc_of_le hL.le]
      exact hnorm
    _ ≤ ∫ t in (0 : ℝ)..L, ‖f‖ := by
      apply intervalIntegral.integral_mono_on hL.le hint intervalIntegrable_const
      intro t ht
      exact f.norm_coe_le_norm (t : AddCircle L)
    _ = L * ‖f‖ := by
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]

/-- The full sharp source height estimate for every continuous physical field
on the actual period-L circle. In particular it applies without an extra
spectral or Birkhoff assumption to any smooth inverse-Birkhoff field
already constructed elsewhere. The height is extracted from the original
physical monodromy, with the factor 1/L from the full period-L trace. -/
theorem actualPeriodHeight_le_physicalSupNorm
    (L : ℝ) [Fact (0 < L)] (f : C(AddCircle L, ℂ)) (x : ℝ) :
    let u : Lp ℂ 2 (volume : Measure (AddCircle L)) :=
      (ContinuousMap.toLp (E := ℂ) 2
        (volume : Measure (AddCircle L)) ℂ) f
    0 ≤ rescaledPeriodHeight L u x ∧
      rescaledPeriodHeight L u x ≤
        (1 / L) * (∫ t in (0 : ℝ)..L, ‖periodRawPotential L u t‖) ∧
      (1 / L) * (∫ t in (0 : ℝ)..L, ‖periodRawPotential L u t‖) ≤ ‖f‖ := by
  dsimp only
  let u : Lp ℂ 2 (volume : Measure (AddCircle L)) :=
    (ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (AddCircle L)) ℂ) f
  obtain ⟨h0, h1⟩ := actualPeriodHeight_le_physicalL1 L u x
  have hL : 0 < L := Fact.out
  have hmass : (∫ t in (0 : ℝ)..L, ‖periodRawPotential L u t‖) ≤
      L * ‖f‖ := periodRawPotential_continuous_L1_le_supNorm L f
  have hdiv : (∫ t in (0 : ℝ)..L, ‖periodRawPotential L u t‖) / L ≤ ‖f‖ :=
    (div_le_iff₀ hL).2 (by simpa only [mul_comm] using hmass)
  exact ⟨h0, h1, by simpa only [one_div, one_mul, mul_one, mul_assoc, div_eq_mul_inv, mul_comm, u] using hdiv⟩


end LiebLiniger.FixedPeriod.SpectralHeightS2002
