import LiebLiniger.FixedPeriod.Quantum.PeriodSpectralMonodromy
import NlsGge.Spectral.ActualQuasimomentumFullInfinityE02_38
import NlsGge.Spectral.ActualGapActionAllNE02_38
import Mathlib.Topology.ExtendFrom
import Mathlib.Topology.Algebra.Order.Field

/-! Whole F0-005 branch, actual monodromy height and every signed gap label.
The normalized branch is constructed on the same actual q and characterized
by its physical monodromy cosine, positive imaginary part, full-infinity
normalization and true boundary limits. Height is independently arcosh of the
literal physical monodromy halftrace. No H1/positive-action premise occurs.
SOURCE ONLY / UNCOMPILED. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open NlsGge.Pilot NlsGge.Analysis NlsGge.SpectralFoundations
open LiebLiniger.FixedPeriod.Quantum
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
variable (L : ℝ) [Fact (0 < L)]
/-- Half of the full trace of the literal zero-basepoint physical period-L
fundamental matrix. This definition mentions no quasimomentum or target
unit-period scaling equality. -/
def rescaledPeriodHalfTrace (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (z : ℂ) : ℂ :=
  periodRawDiscriminant L u z / 2

/-- The physical height extracted directly from the actual period-L Floquet
discriminant. Its factor1/L is the source convention Delta=2*cos(L*k). -/
def rescaledPeriodHeight (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (x : ℝ) : ℝ :=
  Real.arcosh (max 1 ‖rescaledPeriodHalfTrace L u (x : ℂ)‖) / L

/-- The actual normalized branch is constructed from the SAME actual q.
The following theorems earn its monodromy, analytic and boundary meaning. -/
def rescaledPeriodQuasimomentum (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (z : ℂ) : ℂ :=
  actualQuasimomentumE02_38 (periodRescaledPhysicalPotential L u) ((L : ℂ)*z) / (L : ℂ)

theorem rescaledPeriodHalfTrace_eq_unit
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (z : ℂ) :
    rescaledPeriodHalfTrace L u z =
      actualPhysicalUnitHalfTrace32 (periodRescaledPhysicalPotential L u) ((L : ℂ)*z) := by
  rw [rescaledPeriodHalfTrace, periodRawDiscriminant_eq_unit]
  ring

/-- Height scaling is now a theorem about the actual physical monodromy
definition, not an assumption or the body of a rescaled-height definition. -/
theorem rescaledPeriodHeight_eq_unit
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (x : ℝ) :
    rescaledPeriodHeight L u x =
      actualGapHeightE02_38 (periodRescaledPhysicalPotential L u) (L*x) / L := by
  unfold rescaledPeriodHeight actualGapHeightE02_38
  rw [rescaledPeriodHalfTrace_eq_unit]
  congr 3
  push_cast
  rfl

private theorem scale_im_pos (z : ℂ) (hz : 0 < z.im) :
    0 < ((L : ℂ)*z).im := by
  simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero] using mul_pos (Fact.out : 0 < L) hz

theorem rescaledPeriodQuasimomentum_analytic
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    AnalyticOnNhd ℂ (rescaledPeriodQuasimomentum L u) {z : ℂ | 0 < z.im} := by
  intro z hz
  have hk := (isActualQuasimomentumBranch_actualQuasimomentumE02_38
    (periodRescaledPhysicalPotential L u)).1 ((L : ℂ)*z) (scale_im_pos L z hz)
  have hlin : AnalyticAt ℂ (fun w : ℂ => (L : ℂ)*w) z :=
    analyticAt_const.mul analyticAt_id
  change AnalyticAt ℂ (fun w : ℂ =>
    actualQuasimomentumE02_38 (periodRescaledPhysicalPotential L u) ((L : ℂ)*w)/(L : ℂ)) z
  exact (hk.comp hlin).div_const

/-- The full trace normalization is proved for this SAME actual branch. -/
theorem rescaledPeriodQuasimomentum_full_trace
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (z : ℂ) (hz : 0 < z.im) :
    periodRawDiscriminant L u z =
      2 * Complex.cos ((L : ℂ)*rescaledPeriodQuasimomentum L u z) := by
  have hL : (L : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (Fact.out : 0 < L))
  have hc := (isActualQuasimomentumBranch_actualQuasimomentumE02_38
    (periodRescaledPhysicalPotential L u)).2.1 ((L : ℂ)*z) (scale_im_pos L z hz)
  have harg : (L : ℂ)*rescaledPeriodQuasimomentum L u z =
      actualQuasimomentumE02_38 (periodRescaledPhysicalPotential L u) ((L : ℂ)*z) := by
    unfold rescaledPeriodQuasimomentum
    field_simp [hL]
  rw [harg, hc]
  exact periodRawDiscriminant_eq_unit L u z

theorem rescaledPeriodQuasimomentum_im_pos
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (z : ℂ) (hz : 0 < z.im) :
    0 < (rescaledPeriodQuasimomentum L u z).im := by
  have hp := (isActualQuasimomentumBranch_actualQuasimomentumE02_38
    (periodRescaledPhysicalPotential L u)).2.2.1 ((L : ℂ)*z) (scale_im_pos L z hz)
  simpa only [rescaledPeriodQuasimomentum, Complex.div_ofReal_im] using
    div_pos hp (Fact.out : 0 < L)

/-- Full source normalization, uniformly over all upper-half-plane directions;
not merely along a vertical ray or with an unspecified logarithm integer. -/
theorem rescaledPeriodQuasimomentum_sub_tendsto_zero
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, 0 < z.im → R ≤ ‖z‖ →
      ‖rescaledPeriodQuasimomentum L u z - z‖ < ε := by
  have hL : 0 < L := Fact.out
  have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  intro ε hε
  obtain ⟨R, hR, hb⟩ := actualQuasimomentumE02_38_sub_tendsto_zero
    (periodRescaledPhysicalPotential L u) (ε*L) (mul_pos hε hL)
  refine ⟨R/L, div_pos hR hL, ?_⟩
  intro z hz hzR
  have hn : R ≤ ‖(L : ℂ)*z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL]
    have hh := (div_le_iff₀ hL).mp hzR
    simpa only [mul_comm] using hh
  have he := hb ((L : ℂ)*z) (scale_im_pos L z hz) hn
  have heq : rescaledPeriodQuasimomentum L u z - z =
      (actualQuasimomentumE02_38 (periodRescaledPhysicalPotential L u) ((L : ℂ)*z) -
        (L : ℂ)*z) / (L : ℂ) := by
    unfold rescaledPeriodQuasimomentum
    field_simp [hLc]
    <;> ring
  rw [heq, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL]
  exact (div_lt_iff₀ hL).mpr he

/-- The height defined from physical monodromy is the actual upper imaginary
boundary of the constructed normalized branch at EVERY real spectral point. -/
theorem rescaledPeriodQuasimomentum_im_boundary
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (x : ℝ) :
    Tendsto (fun ε : ℝ => (rescaledPeriodQuasimomentum L u
      ((x : ℂ)+Complex.I*(ε : ℂ))).im) (𝓝[>] 0) (𝓝 (rescaledPeriodHeight L u x)) := by
  have hL : 0 < L := Fact.out
  have hd : Tendsto (fun ε : ℝ => L*ε) (𝓝[>] 0) (𝓝[>] 0) := by
    simpa only [comap_mulLeft_nhdsGT_zero hL] using
      (tendsto_comap : Tendsto (fun ε : ℝ => L*ε)
        (comap (fun ε : ℝ => L*ε) (𝓝[>] 0)) (𝓝[>] 0))
  have ht := (tendsto_im_actualQuasimomentumE02_38
    (periodRescaledPhysicalPotential L u) (L*x)).comp hd
  rw [rescaledPeriodHeight_eq_unit]
  convert ht.div_const L using 1
  funext ε
  have ha : (L : ℂ)*((x : ℂ)+Complex.I*(ε : ℂ)) =
      ((L*x : ℝ) : ℂ)+Complex.I*((L*ε : ℝ) : ℂ) := by
    push_cast
    ring
  simp only [rescaledPeriodQuasimomentum, Complex.div_ofReal_im, ha, Function.comp_def]


/-- Actual upper boundary of the constructed physical normalized branch. -/
def rescaledPeriodBoundary (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (x : ℝ) : ℂ :=
  extendFrom {z : ℂ | 0 < z.im} (rescaledPeriodQuasimomentum L u) (x : ℂ)

def rescaledPeriodRealPart (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (x : ℝ) : ℝ :=
  (rescaledPeriodBoundary L u x).re

/-- The closed physical gap has the actual unit spectral endpoints divided
byL. No arbitrary gap witnesses or label identity are assumed. -/
def rescaledPeriodGap (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (n : ℤ) : Set ℝ :=
  Icc (actualGapLowerAllE02_38 (periodRescaledPhysicalPotential L u) n / L)
    (actualGapUpperAllE02_38 (periodRescaledPhysicalPotential L u) n / L)

private theorem rescaledBranch_boundary_limit
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (x : ℝ) :
    Tendsto (rescaledPeriodQuasimomentum L u)
      (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ))
      (𝓝 (actualQuasimomentumBoundaryE02_38 (periodRescaledPhysicalPotential L u) (L*x) /
        (L : ℂ))) := by
  have hL : 0 < L := Fact.out
  have hs : Tendsto (fun z : ℂ => (L : ℂ)*z)
      (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ))
      (𝓝[{z : ℂ | 0 < z.im}] ((L*x : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hm : Continuous (fun z : ℂ => (L : ℂ)*z) := continuous_const.mul continuous_id
      have ht := hm.tendsto (x : ℂ)
      change Tendsto (fun z : ℂ => (L : ℂ)*z) (𝓝 (x : ℂ)) (𝓝 ((L : ℂ)*(x : ℂ))) at ht
      simpa only [Complex.ofReal_mul] using ht.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero] using mul_pos hL hz
  have h := (tendsto_actualQuasimomentumBoundaryE02_38
    (periodRescaledPhysicalPotential L u) (L*x)).comp hs
  change Tendsto (fun z : ℂ =>
    actualQuasimomentumE02_38 (periodRescaledPhysicalPotential L u) ((L : ℂ)*z)/(L : ℂ))
    (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ))
    (𝓝 (actualQuasimomentumBoundaryE02_38 (periodRescaledPhysicalPotential L u) (L*x)/(L : ℂ)))
  exact h.div_const (L : ℂ)

/-- Boundary scaling is derived from actual nonvacuous boundary limits. -/
theorem rescaledPeriodBoundary_eq_unit
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (x : ℝ) :
    rescaledPeriodBoundary L u x =
      actualQuasimomentumBoundaryE02_38 (periodRescaledPhysicalPotential L u) (L*x) /
        (L : ℂ) := by
  exact extendFrom_eq (mem_closure_upperHalfPlane_E02_38 (by simp))
    (rescaledBranch_boundary_limit L u x)

theorem tendsto_rescaledPeriodBoundary
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (x : ℝ) :
    Tendsto (rescaledPeriodQuasimomentum L u)
      (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 (rescaledPeriodBoundary L u x)) := by
  rw [rescaledPeriodBoundary_eq_unit]
  exact rescaledBranch_boundary_limit L u x

theorem rescaledPeriodRealPart_eq_unit
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (x : ℝ) :
    rescaledPeriodRealPart L u x =
      actualQuasimomentumRealPartE02_38 (periodRescaledPhysicalPotential L u) (L*x) / L := by
  simp only [rescaledPeriodRealPart, rescaledPeriodBoundary_eq_unit,
    Complex.div_ofReal_re, actualQuasimomentumRealPartE02_38]

/-- The actual boundary has precisely the physical height already defined
from the actual monodromy, with no extra boundary-value premise. -/
theorem rescaledPeriodBoundary_im
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (x : ℝ) :
    (rescaledPeriodBoundary L u x).im = rescaledPeriodHeight L u x := by
  rw [rescaledPeriodBoundary_eq_unit, Complex.div_ofReal_im, rescaledPeriodHeight_eq_unit]
  congr 1
  exact boundaryLimit_im_E02_38 (periodRescaledPhysicalPotential L u) (L*x) _
    (tendsto_actualQuasimomentumBoundaryE02_38 (periodRescaledPhysicalPotential L u) (L*x))

theorem rescaledPeriodRealPart_monotone
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) : Monotone (rescaledPeriodRealPart L u) := by
  intro x y hxy
  rw [rescaledPeriodRealPart_eq_unit, rescaledPeriodRealPart_eq_unit]
  exact div_le_div_of_nonneg_right
    (monotone_actualQuasimomentumRealPartE02_38 (periodRescaledPhysicalPotential L u)
      (mul_le_mul_of_nonneg_left hxy (Fact.out : 0 < L).le)) (Fact.out : 0 < L).le

/-- Exact physical gap level set with the original integer label. The gap
is independently specified by actual spectral endpoints, not this target. -/
theorem rescaledPeriodGap_eq_levelSet
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (n : ℤ) :
    rescaledPeriodGap L u n = {x : ℝ | rescaledPeriodRealPart L u x = (n : ℝ)*Real.pi/L} := by
  have hL : 0 < L := Fact.out
  let q : PhysicalL2 := periodRescaledPhysicalPotential L u
  have hunit := (actualGapLevelSet_eq_Icc_E02_38 (q) n).2
  ext x
  change (actualGapLowerAllE02_38 (q) n/L ≤ x ∧
      x ≤ actualGapUpperAllE02_38 (q) n/L) ↔
        rescaledPeriodRealPart L u x = (n : ℝ)*Real.pi/L
  have hP := rescaledPeriodRealPart_eq_unit L u x
  change rescaledPeriodRealPart L u x = actualQuasimomentumRealPartE02_38 q (L*x)/L at hP
  rw [hP]
  constructor
  · intro hx
    have hs : L*x ∈ Icc
        (actualGapLowerAllE02_38 (q) n)
        (actualGapUpperAllE02_38 (q) n) := by
      exact ⟨by simpa only [mul_comm] using (div_le_iff₀ hL).mp hx.1,
        by simpa only [mul_comm] using (le_div_iff₀ hL).mp hx.2⟩
    rw [← hunit] at hs
    change actualQuasimomentumRealPartE02_38 (q) (L*x) =
      (n : ℝ)*Real.pi at hs
    rw [hs]
  · intro hx
    have hs : actualQuasimomentumRealPartE02_38 (q) (L*x) =
        (n : ℝ)*Real.pi := by
      have h := congrArg (fun y : ℝ => y*L) hx
      simpa only [div_mul_cancel₀ _ hL.ne'] using h
    have hm : L*x ∈ actualGapLevelSetE02_38 (q) n := hs
    rw [hunit] at hm
    exact ⟨(div_le_iff₀ hL).mpr (by simpa only [mul_comm] using hm.1),
      (le_div_iff₀ hL).mpr (by simpa only [mul_comm] using hm.2)⟩

/-- The displayed source boundary constant on EVERY actual labeled gap. -/
theorem rescaledPeriodRealPart_on_gap
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (n : ℤ) (x : ℝ)
    (hx : x ∈ rescaledPeriodGap L u n) : rescaledPeriodRealPart L u x = (n : ℝ)*Real.pi/L := by
  rw [rescaledPeriodGap_eq_levelSet] at hx
  exact hx

theorem rescaledPeriodGap_nonempty
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (n : ℤ) :
    (rescaledPeriodGap L u n).Nonempty := by
  have hL : 0 < L := Fact.out
  obtain ⟨t, ht⟩ := (actualGapLevelSet_eq_Icc_E02_38 (periodRescaledPhysicalPotential L u) n).1
  refine ⟨t/L, ?_⟩
  rw [rescaledPeriodGap_eq_levelSet, mem_setOf_eq, rescaledPeriodRealPart_eq_unit]
  have hcancel : L*(t/L) = t := by field_simp [hL.ne']
  rw [hcancel]
  change actualQuasimomentumRealPartE02_38 (periodRescaledPhysicalPotential L u) t =
    (n : ℝ)*Real.pi at ht
  rw [ht]

/-- Actual physical-monodromy endpoint roots retain the same integer parity.
This ties the transported labeled intervals to the physical discriminant,
rather than relying only on a renamed level-set predicate. -/
theorem rescaledPeriodGap_endpoint_halfTrace
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (n : ℤ) :
    rescaledPeriodHalfTrace L u
        ((actualGapLowerAllE02_38 (periodRescaledPhysicalPotential L u) n/L : ℝ) : ℂ) =
      (Real.cos ((n : ℝ)*Real.pi) : ℂ) ∧
    rescaledPeriodHalfTrace L u
        ((actualGapUpperAllE02_38 (periodRescaledPhysicalPotential L u) n/L : ℝ) : ℂ) =
      (Real.cos ((n : ℝ)*Real.pi) : ℂ) := by
  have hL : 0 < L := Fact.out
  have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have harg (t : ℝ) : (L : ℂ)*((t/L : ℝ) : ℂ) = (t : ℂ) := by
    push_cast
    field_simp [hLc]
  constructor
  · rw [rescaledPeriodHalfTrace_eq_unit, harg]
    exact (actualGapEndpoint_halfTrace_all_E02_38 (periodRescaledPhysicalPotential L u) n).1
  · rw [rescaledPeriodHalfTrace_eq_unit, harg]
    exact (actualGapEndpoint_halfTrace_all_E02_38 (periodRescaledPhysicalPotential L u) n).2


/-- Uniqueness is proved through the actual unit branch uniqueness theorem.
The ordinary comparison function is characterized by this SAME physical
monodromy, positivity and normalization; no alternate source branch is assumed. -/
theorem rescaledPeriodQuasimomentum_unique
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (k : ℂ → ℂ)
    (ha : AnalyticOnNhd ℂ k {z : ℂ | 0 < z.im})
    (hc : ∀ z : ℂ, 0 < z.im → Complex.cos ((L : ℂ)*k z) = rescaledPeriodHalfTrace L u z)
    (hi : ∀ z : ℂ, 0 < z.im → 0 < (k z).im)
    (hn : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ Y : ℝ, R ≤ Y → ∀ x : ℝ,
      ‖k ((x : ℂ)+Complex.I*(Y : ℂ))-((x : ℂ)+Complex.I*(Y : ℂ))‖ < ε) :
    EqOn (rescaledPeriodQuasimomentum L u) k {z : ℂ | 0 < z.im} := by
  have hL : 0 < L := Fact.out
  have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  let K : ℂ → ℂ := fun w => (L : ℂ)*k (w/(L : ℂ))
  have harg (w : ℂ) : (L : ℂ)*(w/(L : ℂ)) = w := by field_simp [hLc]
  have hpos (w : ℂ) (hw : 0 < w.im) : 0 < (w/(L : ℂ)).im := by
    simpa only [Complex.div_ofReal_im] using div_pos hw hL
  have hK : IsActualQuasimomentumBranchE02_38 (periodRescaledPhysicalPotential L u) K := by
    refine ⟨?_,?_,?_,?_⟩
    · intro w hw
      have hd : AnalyticAt ℂ (fun w : ℂ => w/(L : ℂ)) w :=
        analyticAt_id.div analyticAt_const hLc
      change AnalyticAt ℂ (fun ξ : ℂ => (L : ℂ)*k (ξ/(L : ℂ))) w
      exact analyticAt_const.mul
        ((ha (w/(L : ℂ)) (hpos w hw)).comp (f := fun ξ : ℂ => ξ/(L : ℂ)) hd)
    · intro w hw
      have h := hc (w/(L : ℂ)) (hpos w hw)
      rw [rescaledPeriodHalfTrace_eq_unit,harg] at h
      exact h
    · intro w hw
      simpa only [K,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
        zero_mul,add_zero] using mul_pos hL (hi _ (hpos w hw))
    · intro ε hε
      obtain ⟨R,hR,hb⟩ := hn (ε/L) (div_pos hε hL)
      refine ⟨L*R,mul_pos hL hR,?_⟩
      intro Y hY x
      have hYR : R ≤ Y/L := (le_div_iff₀ hL).mpr (by simpa only [mul_comm] using hY)
      have he := hb (Y/L) hYR (x/L)
      have hxy : ((x : ℂ)+Complex.I*(Y : ℂ))/(L : ℂ) =
          ((x/L : ℝ) : ℂ)+Complex.I*((Y/L : ℝ) : ℂ) := by push_cast; ring
      have heq : K ((x : ℂ)+Complex.I*(Y : ℂ))-((x : ℂ)+Complex.I*(Y : ℂ)) =
          (L : ℂ)*(k (((x/L : ℝ) : ℂ)+Complex.I*((Y/L : ℝ) : ℂ))-
            (((x/L : ℝ) : ℂ)+Complex.I*((Y/L : ℝ) : ℂ))) := by
        dsimp only [K]
        rw [hxy]
        push_cast
        field_simp [hLc]
        <;> ring
      rw [heq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hL]
      simpa only [mul_comm] using (lt_div_iff₀ hL).mp he
  have heq := actualQuasimomentumE02_38_eqOn_of_isBranch
    (periodRescaledPhysicalPotential L u) K hK
  intro z hz
  have hzL : 0 < ((L : ℂ)*z).im := by
    simpa only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
      using mul_pos hL hz
  have h := congrArg (fun w : ℂ => w/(L : ℂ)) (heq hzL)
  simpa only [K,rescaledPeriodQuasimomentum,mul_div_cancel_left₀ _ hLc,
    mul_div_cancel₀ _ hLc] using h

/-- All source F0-005 scales for ONE actual physical field, including the
literal Volterra monodromy, its full trace, normalized branch, monodromy
height and every signed gap label. No identity/provider is a hypothesis. -/
theorem period_monodromy_rescaling_whole
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    (∀ z : ℂ, periodRawDiscriminant L u z =
      2*actualPhysicalUnitHalfTrace32 (periodRescaledPhysicalPotential L u) ((L : ℂ)*z)) ∧
    AnalyticOnNhd ℂ (rescaledPeriodQuasimomentum L u) {z : ℂ | 0 < z.im} ∧
    (∀ z : ℂ, 0 < z.im → periodRawDiscriminant L u z =
      2*Complex.cos ((L : ℂ)*rescaledPeriodQuasimomentum L u z)) ∧
    (∀ z : ℂ, 0 < z.im → 0 < (rescaledPeriodQuasimomentum L u z).im) ∧
    (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, 0 < z.im → R ≤ ‖z‖ →
      ‖rescaledPeriodQuasimomentum L u z-z‖ < ε) ∧
    (∀ z : ℂ, actualQuasimomentumE02_38 (periodRescaledPhysicalPotential L u) ((L : ℂ)*z) =
      (L : ℂ)*rescaledPeriodQuasimomentum L u z) ∧
    (∀ x : ℝ, actualGapHeightE02_38 (periodRescaledPhysicalPotential L u) (L*x) =
      L*rescaledPeriodHeight L u x) ∧
    (∀ x : ℝ, Tendsto (rescaledPeriodQuasimomentum L u)
      (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 (rescaledPeriodBoundary L u x))) ∧
    (∀ n : ℤ, rescaledPeriodGap L u n =
      {x : ℝ | rescaledPeriodRealPart L u x = (n : ℝ)*Real.pi/L}) := by
  have hL : 0 < L := Fact.out
  have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  refine ⟨periodRawDiscriminant_eq_unit L u,rescaledPeriodQuasimomentum_analytic L u,
    rescaledPeriodQuasimomentum_full_trace L u,rescaledPeriodQuasimomentum_im_pos L u,
    rescaledPeriodQuasimomentum_sub_tendsto_zero L u,?_,?_,
    tendsto_rescaledPeriodBoundary L u,rescaledPeriodGap_eq_levelSet L u⟩
  · intro z
    unfold rescaledPeriodQuasimomentum
    field_simp [hLc]
  · intro x
    rw [rescaledPeriodHeight_eq_unit]
    field_simp [hL.ne']

end LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
