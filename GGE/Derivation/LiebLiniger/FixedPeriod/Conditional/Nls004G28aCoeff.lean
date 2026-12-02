import LiebLiniger.FixedPeriod.Conditional.Nls004Defs
import LiebLiniger.FixedPeriod.Conditional.Q3009Conditional
import LiebLiniger.FixedPeriod.Quantum.PeriodFourierConvention

/-! Support-only G28a: literal Fourier coefficient and Sobolev norm transport.
The physical unit-circle carrier uses volume, whereas the literal rescaling
returns probability Haar. Every occurrence below transports by the existing
`periodOne_volume_eq_haar` equality; no new carrier or rescaling is defined.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace LiebLiniger.FixedPeriod.Conditional.Nls004
open LiebLiniger.FixedPeriod.Quantum NlsGge.Pilot
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem cast_lp_coe {A : Type*} [MeasurableSpace A]
    {μ ν : Measure A} (h : μ = ν) (u : Lp ℂ 2 μ) :
    ⇑(h ▸ u : Lp ℂ 2 ν) = ⇑u := by
  subst ν
  rfl

/-- Normalized coefficients of the same literal rescaling, including mode zero. -/
theorem periodFourierCoefficient_rescaled (L : ℝ) [Fact (0 < L)]
    (u : LLFPPeriodPhysicalL2 L) (n : ℤ) :
    periodFourierCoefficient 1
      (periodOne_volume_eq_haar.symm ▸ periodRescaledPhysicalPotential L u :
        Lp ℂ 2 (volume : Measure (AddCircle (1 : ℝ)))) n =
      (Real.sqrt L : ℂ) * periodFourierCoefficient L u n := by
  rw [periodFourierCoefficient_one]
  change physicalFourier (⇑(periodOne_volume_eq_haar.symm ▸
    periodRescaledPhysicalPotential L u : Lp ℂ 2 (volume : Measure (AddCircle (1 : ℝ))))) n = _
  rw [cast_lp_coe]
  exact (div_eq_iff (Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (Fact.out : 0 < L)).ne')).mp
    (period_fourier_coefficient_scale L u n) |>.trans (mul_comm _ _)

/-- The literal Sobolev multiplier is strictly positive for every real order. -/
theorem sobolevWeight_pos (L s : ℝ) (n : ℤ) :
    0 < LLFPQ3009SobolevWeight L s n := by
  exact Real.rpow_pos_of_pos (by positivity) _

/-- The underlying frequency-square ratio has bounds independent of the mode. -/
theorem sobolevBase_ratio_bounds (L : ℝ) [Fact (0 < L)] (n : ℤ) :
    min 1 (L ^ 2) ≤
      (1 + (2 * Real.pi * (n : ℝ)) ^ 2) /
        (1 + (2 * Real.pi * (n : ℝ) / L) ^ 2) ∧
    (1 + (2 * Real.pi * (n : ℝ)) ^ 2) /
        (1 + (2 * Real.pi * (n : ℝ) / L) ^ 2) ≤ max 1 (L ^ 2) := by
  have hL : 0 < L := Fact.out
  have hL2 : 0 < L ^ 2 := sq_pos_of_pos hL
  have hx : 0 ≤ (2 * Real.pi * (n : ℝ)) ^ 2 := sq_nonneg _
  have heq : (1 + (2 * Real.pi * (n : ℝ)) ^ 2) /
      (1 + (2 * Real.pi * (n : ℝ) / L) ^ 2) =
      (L ^ 2 + (2 * Real.pi * (n : ℝ)) ^ 2 * L ^ 2) /
        (L ^ 2 + (2 * Real.pi * (n : ℝ)) ^ 2) := by
    field_simp [hL.ne', (show 0 < L ^ 2 + (2 * Real.pi * (n : ℝ)) ^ 2 from
      add_pos_of_pos_of_nonneg hL2 hx).ne']
  rw [heq]
  constructor
  · apply (le_div_iff₀ (by positivity)).mpr
    have h1 := min_le_left (1 : ℝ) (L ^ 2)
    have h2 := min_le_right (1 : ℝ) (L ^ 2)
    nlinarith [mul_le_mul_of_nonneg_right h1 hL2.le,
      mul_le_mul_of_nonneg_right h2 hx]
  · apply (div_le_iff₀ (by positivity)).mpr
    have h1 := le_max_left (1 : ℝ) (L ^ 2)
    have h2 := le_max_right (1 : ℝ) (L ^ 2)
    nlinarith [mul_le_mul_of_nonneg_right h1 hL2.le,
      mul_le_mul_of_nonneg_right h2 hx]

/-- Explicit constants valid for all real orders (negative orders included). -/
theorem sobolevWeight_ratio_bounds (L : ℝ) [Fact (0 < L)] (s : ℝ) :
    0 < min (1 : ℝ) (L ^ s) ∧
    min (1 : ℝ) (L ^ s) ≤ max (1 : ℝ) (L ^ s) ∧
    ∀ n : ℤ, min (1 : ℝ) (L ^ s) ≤
      LLFPQ3009SobolevWeight 1 s n / LLFPQ3009SobolevWeight L s n ∧
      LLFPQ3009SobolevWeight 1 s n / LLFPQ3009SobolevWeight L s n ≤
        max (1 : ℝ) (L ^ s) := by
  have hL : 0 < L := Fact.out
  refine ⟨lt_min zero_lt_one (Real.rpow_pos_of_pos hL s), min_le_max, ?_⟩
  intro n
  have hbase := sobolevBase_ratio_bounds L n
  have hratio : LLFPQ3009SobolevWeight 1 s n / LLFPQ3009SobolevWeight L s n =
      ((1 + (2 * Real.pi * (n : ℝ)) ^ 2) /
        (1 + (2 * Real.pi * (n : ℝ) / L) ^ 2)) ^ (s / 2) := by
    unfold LLFPQ3009SobolevWeight
    rw [Real.div_rpow (by positivity) (by positivity)]
    simp only [div_one]
  have hp : 0 < (1 + (2 * Real.pi * (n : ℝ)) ^ 2) /
      (1 + (2 * Real.pi * (n : ℝ) / L) ^ 2) := by positivity
  have hsquare : (L ^ 2) ^ (s / 2) = L ^ s := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]
    congr 1
    ring
  rw [hratio]
  rcases le_total (0 : ℝ) s with hs | hs
  · have hmono := Real.monotoneOn_rpow_Ici_of_exponent_nonneg (show 0 ≤ s / 2 by linarith)
    have hmin : (min 1 (L ^ 2)) ^ (s / 2) = min 1 (L ^ s) := by
      rw [hmono.map_min (Set.mem_Ici.mpr (show (0 : ℝ) ≤ 1 from zero_le_one))
        (show L ^ 2 ∈ Set.Ici 0 from sq_nonneg L)]
      simp only [Real.one_rpow, hsquare]
    have hmax : (max 1 (L ^ 2)) ^ (s / 2) = max 1 (L ^ s) := by
      rw [hmono.map_max (Set.mem_Ici.mpr (show (0 : ℝ) ≤ 1 from zero_le_one))
        (show L ^ 2 ∈ Set.Ici 0 from sq_nonneg L)]
      simp only [Real.one_rpow, hsquare]
    exact ⟨hmin ▸ Real.rpow_le_rpow (by positivity) hbase.1 (by linarith),
      hmax ▸ Real.rpow_le_rpow hp.le hbase.2 (by linarith)⟩
  · have hanti : AntitoneOn (fun x : ℝ => x ^ (s / 2)) (Set.Ioi 0) := by
      intro x hx y hy hxy
      exact Real.rpow_le_rpow_of_nonpos hx hxy (by linarith)
    have hmin : (max 1 (L ^ 2)) ^ (s / 2) = min 1 (L ^ s) := by
      rw [hanti.map_max (Set.mem_Ioi.mpr (show (0 : ℝ) < 1 from zero_lt_one))
        (show L ^ 2 ∈ Set.Ioi 0 from sq_pos_of_pos hL)]
      simp only [Real.one_rpow, hsquare]
    have hmax : (min 1 (L ^ 2)) ^ (s / 2) = max 1 (L ^ s) := by
      rw [hanti.map_min (Set.mem_Ioi.mpr (show (0 : ℝ) < 1 from zero_lt_one))
        (show L ^ 2 ∈ Set.Ioi 0 from sq_pos_of_pos hL)]
      simp only [Real.one_rpow, hsquare]
    exact ⟨hmin ▸ Real.rpow_le_rpow_of_nonpos hp hbase.2 (by linarith),
      hmax ▸ Real.rpow_le_rpow_of_nonpos (by positivity) hbase.1 (by linarith)⟩

/-- Exact coordinate relation, with only the existing measure-equality cast. -/
theorem sobolevSeq_rescaled (L : ℝ) [Fact (0 < L)] (s : ℝ)
    (u : LLFPPeriodPhysicalL2 L) (n : ℤ) :
    LLFPSobolevSeq 1 s
      (periodOne_volume_eq_haar.symm ▸ periodRescaledPhysicalPotential L u :
        Lp ℂ 2 (volume : Measure (AddCircle (1 : ℝ)))) n =
      ((Real.sqrt L * LLFPQ3009SobolevWeight 1 s n /
        LLFPQ3009SobolevWeight L s n : ℝ) : ℂ) * LLFPSobolevSeq L s u n := by
  unfold LLFPSobolevSeq
  rw [periodFourierCoefficient_rescaled]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr (sobolevWeight_pos L s n).ne']

/-- Uniform bounds on the norms of the actual weighted coefficients. -/
theorem sobolevSeq_rescaled_norm_bounds (L : ℝ) [Fact (0 < L)] (s : ℝ)
    (u : LLFPPeriodPhysicalL2 L) (n : ℤ) :
    Real.sqrt L * min (1 : ℝ) (L ^ s) * ‖LLFPSobolevSeq L s u n‖ ≤
      ‖LLFPSobolevSeq 1 s
        (periodOne_volume_eq_haar.symm ▸ periodRescaledPhysicalPotential L u :
        Lp ℂ 2 (volume : Measure (AddCircle (1 : ℝ)))) n‖ ∧
    ‖LLFPSobolevSeq 1 s
        (periodOne_volume_eq_haar.symm ▸ periodRescaledPhysicalPotential L u :
        Lp ℂ 2 (volume : Measure (AddCircle (1 : ℝ)))) n‖ ≤
      Real.sqrt L * max (1 : ℝ) (L ^ s) * ‖LLFPSobolevSeq L s u n‖ := by
  rw [sobolevSeq_rescaled, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (div_pos
      (mul_pos (Real.sqrt_pos.mpr (Fact.out : 0 < L)) (sobolevWeight_pos 1 s n))
      (sobolevWeight_pos L s n)), mul_div_assoc]
  have h := (sobolevWeight_ratio_bounds L s).2.2 n
  exact ⟨mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h.1 (Real.sqrt_nonneg _)) (norm_nonneg _),
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h.2 (Real.sqrt_nonneg _)) (norm_nonneg _)⟩

/-- Membership transport for every real Sobolev order, with no sign restriction. -/
theorem isInSobolev_rescaled_iff (L : ℝ) [Fact (0 < L)] (s : ℝ)
    (u : LLFPPeriodPhysicalL2 L) :
    LLFPIsInSobolev L s u ↔ LLFPIsInSobolev 1 s
      (periodOne_volume_eq_haar.symm ▸ periodRescaledPhysicalPotential L u :
        Lp ℂ 2 (volume : Measure (AddCircle (1 : ℝ)))) := by
  have hc : 0 < Real.sqrt L * min (1 : ℝ) (L ^ s) :=
    mul_pos (Real.sqrt_pos.mpr (Fact.out : 0 < L))
      (sobolevWeight_ratio_bounds L s).1
  constructor
  · intro hu
    exact (hu.norm.const_smul (Real.sqrt L * max (1 : ℝ) (L ^ s))).mono
      (fun n => (sobolevSeq_rescaled_norm_bounds L s u n).2)
  · intro hq
    apply (hq.norm.const_smul (Real.sqrt L * min (1 : ℝ) (L ^ s))⁻¹).mono
    intro n
    change ‖LLFPSobolevSeq L s u n‖ ≤
      (Real.sqrt L * min (1 : ℝ) (L ^ s))⁻¹ * _
    rw [← div_eq_inv_mul]
    apply (le_div_iff₀ hc).mpr
    simpa only [mul_comm] using (sobolevSeq_rescaled_norm_bounds L s u n).1

private theorem sobolevCoords_apply_of_mem (L : ℝ) [Fact (0 < L)] (s : ℝ)
    (u : LLFPPeriodPhysicalL2 L) (hu : LLFPIsInSobolev L s u) (n : ℤ) :
    LLFPSobolevCoords L s u n = LLFPSobolevSeq L s u n := by
  rw [LLFPSobolevCoords, dite_eq_left hu]

/-- Two-sided norm transport on the existing coefficient-based Sobolev objects. -/
theorem sobolevCoords_rescaled_norm_bounds (L : ℝ) [Fact (0 < L)] (s : ℝ)
    (u : LLFPPeriodPhysicalL2 L) (hu : LLFPIsInSobolev L s u) :
    Real.sqrt L * min (1 : ℝ) (L ^ s) * ‖LLFPSobolevCoords L s u‖ ≤
      ‖LLFPSobolevCoords 1 s
        (periodOne_volume_eq_haar.symm ▸ periodRescaledPhysicalPotential L u :
        Lp ℂ 2 (volume : Measure (AddCircle (1 : ℝ))))‖ ∧
    ‖LLFPSobolevCoords 1 s
        (periodOne_volume_eq_haar.symm ▸ periodRescaledPhysicalPotential L u :
        Lp ℂ 2 (volume : Measure (AddCircle (1 : ℝ))))‖ ≤
      Real.sqrt L * max (1 : ℝ) (L ^ s) * ‖LLFPSobolevCoords L s u‖ := by
  have hq := (isInSobolev_rescaled_iff L s u).mp hu
  have hmin : 0 < Real.sqrt L * min (1 : ℝ) (L ^ s) :=
    mul_pos (Real.sqrt_pos.mpr (Fact.out : 0 < L)) (sobolevWeight_ratio_bounds L s).1
  have hmax : 0 < Real.sqrt L * max (1 : ℝ) (L ^ s) :=
    hmin.trans_le (mul_le_mul_of_nonneg_left min_le_max (Real.sqrt_nonneg _))
  constructor
  · have h := lp.norm_mono (by norm_num : (2 : ENNReal) ≠ 0)
        (x := (Real.sqrt L * min (1 : ℝ) (L ^ s)) • LLFPSobolevCoords L s u)
        (y := LLFPSobolevCoords 1 s
          (periodOne_volume_eq_haar.symm ▸ periodRescaledPhysicalPotential L u :
        Lp ℂ 2 (volume : Measure (AddCircle (1 : ℝ)))))
        (fun n => by
          simp only [lp.coeFn_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
            abs_of_pos hmin, sobolevCoords_apply_of_mem L s u hu,
            sobolevCoords_apply_of_mem 1 s _ hq]
          exact (sobolevSeq_rescaled_norm_bounds L s u n).1)
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos hmin] using h
  · have h := lp.norm_mono (by norm_num : (2 : ENNReal) ≠ 0)
        (x := LLFPSobolevCoords 1 s
          (periodOne_volume_eq_haar.symm ▸ periodRescaledPhysicalPotential L u :
        Lp ℂ 2 (volume : Measure (AddCircle (1 : ℝ)))))
        (y := (Real.sqrt L * max (1 : ℝ) (L ^ s)) • LLFPSobolevCoords L s u)
        (fun n => by
          simp only [lp.coeFn_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
            abs_of_pos hmax, sobolevCoords_apply_of_mem L s u hu,
            sobolevCoords_apply_of_mem 1 s _ hq]
          exact (sobolevSeq_rescaled_norm_bounds L s u n).2)
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos hmax] using h

/-- At order zero the multiplier ratio is exactly one. -/
theorem sobolevWeight_zero_ratio (L : ℝ) (n : ℤ) :
    LLFPQ3009SobolevWeight 1 0 n / LLFPQ3009SobolevWeight L 0 n = 1 := by
  simp only [LLFPQ3009SobolevWeight, zero_div, Real.rpow_zero, div_self (one_ne_zero)]

/-- Exact H⁰ norm scaling; both norms are those of the literal Fourier coordinates. -/
theorem sobolevCoords_zero_rescaled_norm (L : ℝ) [Fact (0 < L)]
    (u : LLFPPeriodPhysicalL2 L) :
    ‖LLFPSobolevCoords 1 0
      (periodOne_volume_eq_haar.symm ▸ periodRescaledPhysicalPotential L u :
        Lp ℂ 2 (volume : Measure (AddCircle (1 : ℝ))))‖ =
      Real.sqrt L * ‖LLFPSobolevCoords L 0 u‖ := by
  have h := sobolevCoords_rescaled_norm_bounds L 0 u (LLFPSobolevCoords_zero_norm L u).1
  simp only [Real.rpow_zero, min_self, max_self, mul_one] at h
  exact le_antisymm h.2 h.1

/-- Consistent with the physical mass convention: norm squared scales by L. -/
theorem sobolevCoords_zero_rescaled_norm_sq (L : ℝ) [Fact (0 < L)]
    (u : LLFPPeriodPhysicalL2 L) :
    ‖LLFPSobolevCoords 1 0
      (periodOne_volume_eq_haar.symm ▸ periodRescaledPhysicalPotential L u :
        Lp ℂ 2 (volume : Measure (AddCircle (1 : ℝ))))‖ ^ 2 =
      L * ‖u‖ ^ 2 := by
  rw [sobolevCoords_zero_rescaled_norm, mul_pow,
    Real.sq_sqrt (Fact.out : 0 < L).le, (LLFPSobolevCoords_zero_norm L u).2]

end LiebLiniger.FixedPeriod.Conditional.Nls004
