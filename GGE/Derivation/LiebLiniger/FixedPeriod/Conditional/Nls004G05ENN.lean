import LiebLiniger.FixedPeriod.Conditional.Nls004G05Majorant
import LiebLiniger.FixedPeriod.Conditional.Nls004G25Charge
import LiebLiniger.FixedPeriod.Quantum.PeriodFourierConvention

/-!
# NLS-004 G05 P4: the extended-nonnegative clause (SUPPORT-ONLY)

`QENN1 N z j` is the G25 spectral charge `QENN 1 j` of the unit-period physical L² class of the
smooth periodic representative `planeReal N z` (the class `smoothPeriodL2 1 (planeReal N z) _ _`;
`QENN1_class_ae_planeL2` shows it is the class of `planeL2 N z`). `EENN1` is the nonnegative
extended sum `∑' j, ofReal (alpha_j) * QENN1 N z j`. Finiteness is proved before `toReal`.
No frozen statement is changed; the only hypotheses are `hb`, `hlo`, `hlu`.
-/

set_option autoImplicit false
noncomputable section
open scoped ENNReal
namespace LiebLiniger.FixedPeriod.Conditional.Nls004

open MeasureTheory NlsGge NlsGge.Pilot NlsGge.HierarchyRiccati.Core
open LiebLiniger.FixedPeriod.Conditional.F0007Chain

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- The unit-period physical L² class of the smooth representative `planeReal N z`. -/
def planeClass1 (N : ℕ) (z : FourierPlane N) : PeriodL2 1 :=
  smoothPeriodL2 1 (planeReal N z) (planeReal_smooth38 N z) (planeReal_periodic N z)

/-- The extended spectral charge of order `2*j` of the plane field (period one, G25's `QENN`). -/
def QENN1 (N : ℕ) (z : FourierPlane N) (j : ℕ) : ℝ≥0∞ :=
  QENN 1 j (planeClass1 N z)

/-- The extended geometric energy, a nonnegative extended-real sum. -/
def EENN1 (b : ℝ) (c : ℕ → ℝ) (N : ℕ) (z : FourierPlane N) : ℝ≥0∞ :=
  ∑' j, ENNReal.ofReal (alpha b c j) * QENN1 N z j

/-- `planeClass1 N z` is the class of the actual plane field `planeL2 N z` (a.e. for the unit
circle's volume, which is the spatial Haar measure). -/
theorem QENN1_class_ae_planeL2 (N : ℕ) (z : FourierPlane N) :
    (planeClass1 N z : AddCircle (1 : ℝ) → ℂ) =ᵐ[(volume : Measure (AddCircle (1 : ℝ)))]
      (planeL2 N z : PhysicalCircle → ℂ) := by
  have h1 := smoothPeriodL2_coeFn 1 (planeReal N z) (planeReal_smooth38 N z)
    (planeReal_periodic N z)
  have h2 : (volume : Measure (AddCircle (1 : ℝ))) = spatialMeasure :=
    LiebLiniger.FixedPeriod.Quantum.periodOne_volume_eq_haar
  have h3 : (planeL2 N z : PhysicalCircle → ℂ) =ᵐ[(volume : Measure (AddCircle (1 : ℝ)))]
      planeField N z := by
    rw [h2]; exact planeL2_ae N z
  have h4 : AddCircle.liftIoc 1 0 (planeReal N z) = planeField N z := by
    funext t
    obtain ⟨s, -, rfl⟩ := LLFPCond_aux_F7_exists_Ioc_rep t
    exact LLFPCond_aux_F7_liftIoc_coe 1 (planeReal N z) (planeReal_periodic N z) s
  exact h1.trans ((Filter.EventuallyEq.of_eq h4).trans h3.symm)

/-- `periodLocalCharge 1` is `localCharge38` (both are the integral over `[0,1]` of the same
Riccati charge integrand). -/
theorem periodLocalCharge_one_eq_localCharge38 (U : ℝ → ℂ) (j : ℕ) :
    periodLocalCharge 1 U j = localCharge38 U j := rfl

/-- (a) The extended charge of the plane field is the extended value of the Riccati charge, and
is finite. -/
theorem QENN1_eq_ofReal_localCharge38 (N : ℕ) (z : FourierPlane N) (j : ℕ) :
    QENN1 N z j = ENNReal.ofReal (localCharge38 (planeReal N z) j) ∧ QENN1 N z j ≠ ⊤ := by
  have heq := G25_QENN_eq_ofReal_periodLocalCharge 1 (planeReal N z) (planeReal_smooth38 N z)
    (planeReal_periodic N z) (planeClass1 N z)
    (smoothPeriodL2_coeFn 1 (planeReal N z) (planeReal_smooth38 N z) (planeReal_periodic N z)) j
  refine ⟨heq, ?_⟩
  unfold QENN1
  rw [heq]
  exact ENNReal.ofReal_ne_top

/-- (a) with `toReal`. -/
theorem QENN1_toReal (N : ℕ) (z : FourierPlane N) (j : ℕ) :
    (QENN1 N z j).toReal = localCharge38 (planeReal N z) j :=
  (G25_QENN_finite_toReal 1 (planeReal N z) (planeReal_smooth38 N z) (planeReal_periodic N z)
    (planeClass1 N z)
    (smoothPeriodL2_coeFn 1 (planeReal N z) (planeReal_smooth38 N z)
      (planeReal_periodic N z)) j).2

/-- Literal G05 clause (a). -/
theorem G05_QENN1_clause_a (lo up b : ℝ) (_hb : 0 < b) (_hlo : 0 < lo) (_hlu : lo ≤ up)
    (_d : BoundedCoefficients lo up) (N : ℕ) (z : FourierPlane N) :
    ∀ j : ℕ, QENN1 N z j = ENNReal.ofReal (localCharge38 (planeReal N z) j) ∧
      QENN1 N z j ≠ ⊤ :=
  fun j => QENN1_eq_ofReal_localCharge38 N z j

/-- The extended energy is the `ofReal` of the real geometric energy. -/
theorem EENN1_eq_ofReal_geomEnergy (lo up b : ℝ) (hb : 0 < b) (hlo : 0 < lo) (hlu : lo ≤ up)
    (d : BoundedCoefficients lo up) (N : ℕ) (z : FourierPlane N) :
    EENN1 b d.val N z = ENNReal.ofReal (geomEnergy b d.val N z) := by
  have hs := geomEnergy_summable lo up b hb hlo hlu d N z
  have hnn : ∀ j, 0 ≤ geomEnergyTerm b d.val N z j := fun j =>
    mul_nonneg (alpha_nonneg lo up b hb hlo hlu d j) (localCharge38_plane_nonneg N z j)
  have hterm : ∀ j, ENNReal.ofReal (alpha b d.val j) * QENN1 N z j =
      ENNReal.ofReal (geomEnergyTerm b d.val N z j) := fun j => by
    rw [(QENN1_eq_ofReal_localCharge38 N z j).1, geomEnergyTerm_def,
      ENNReal.ofReal_mul (alpha_nonneg lo up b hb hlo hlu d j)]
  unfold EENN1
  rw [tsum_congr hterm]
  exact (ENNReal.ofReal_tsum_of_nonneg hnn hs).symm

/-- Literal G05 clause (b): finiteness, then the real series sums to the real value. -/
theorem G05_EENN1_clause_b (lo up b : ℝ) (hb : 0 < b) (hlo : 0 < lo) (hlu : lo ≤ up)
    (d : BoundedCoefficients lo up) (N : ℕ) (z : FourierPlane N) :
    EENN1 b d.val N z ≠ ⊤ ∧
      HasSum (fun j => alpha b d.val j * localCharge38 (planeReal N z) j)
        (EENN1 b d.val N z).toReal := by
  have h := EENN1_eq_ofReal_geomEnergy lo up b hb hlo hlu d N z
  refine ⟨by rw [h]; exact ENNReal.ofReal_ne_top, ?_⟩
  rw [h, ENNReal.toReal_ofReal (geomEnergy_nonneg lo up b hb hlo hlu d N z)]
  exact geomEnergy_hasSum lo up b hb hlo hlu d N z

/-- `toReal` of the extended energy is the real geometric energy. -/
theorem EENN1_toReal_eq_geomEnergy (lo up b : ℝ) (hb : 0 < b) (hlo : 0 < lo) (hlu : lo ≤ up)
    (d : BoundedCoefficients lo up) (N : ℕ) (z : FourierPlane N) :
    (EENN1 b d.val N z).toReal = geomEnergy b d.val N z := by
  rw [EENN1_eq_ofReal_geomEnergy lo up b hb hlo hlu d N z,
    ENNReal.toReal_ofReal (geomEnergy_nonneg lo up b hb hlo hlu d N z)]

end LiebLiniger.FixedPeriod.Conditional.Nls004

end
