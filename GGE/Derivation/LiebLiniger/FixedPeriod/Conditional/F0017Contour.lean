import LiebLiniger.FixedPeriod.Conditional.F0007Chain
import NlsGge.GK38.ContourActionDeformation
import NlsGge.GK38.ActionContourGeometry
import NlsGge.GK38.StdRootBranchesProducts
import NlsGge.GK38.TauGamma
import NlsGge.GK38.IsolatingFamily

/-!
# LLFP-F0-017, converse half (Birkhoff-free): equal entire discriminants imply equal actions

SUPPORT-ONLY, no ledger credit.  Providers EXT-BIRKHOFF / NLS-UNIT stay OPEN; nothing in this file mentions a Birkhoff map.

Original statement (atomic record `LLFP-F0-017`, source l.243-244): "Conversely equal entire discriminants imply equal actions by the
same contour formula and canonical branch."  Skeleton: "For the converse choose the common discriminant gap contours and canonical
branch; evaluate the identical action integrals."  Hazard: "The reverse implication uses equality as entire functions and the same gap
labeling/branch normalization."

Proof (no added hypothesis):
1. `lamSeq`, hence the gap labels `lamMinus`/`lamPlus`, the segments `gapSegments38`, `tauN`, `gamma2` and the canonical root
   `canonRoot38 phi` depend on `phi` only through the entire function `discrim phi`
   (`lamSeq_congr_discrim`, `canonRoot38_congr_discrim`: this is the "same gap labeling / branch normalization").
2. Hence the contour integrand `actionIntegrand38` coincides for two potentials with the same discriminant.
3. Two isolating circle families, one of each potential, are joined by the affine circle homotopy; its spheres avoid the (common) cuts
   (`sphere_avoids_cuts_cross`, a two-potential version of `contour_sphere_avoids_cuts38`), so the two action integrals agree
   (`circleIntegral_cross_eq`, via `circleIntegral_eq_of_affine_circle_homotopy`).
4. F0-008 (`LLFPF0008_period_action_contour`) expresses the period-`L` action of each potential as `1/pi` times its own circle integral;
   the dilation `z = L lambda` converts both to the unit plane.
-/

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional.F0017

open MeasureTheory NlsGge.Pilot
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open NlsGge.SpectralFoundations
open LiebLiniger.FixedPeriod.Conditional.F0007Chain
open Metric Set Filter Topology
open NlsGge.Schur NlsGge.Analysis NlsGge.GK38

/-! ### Step 1: labels and canonical root depend on `phi` only through `discrim phi` -/

theorem perChar_congr_discrim {φ ψ : PotPair} (h : discrim φ = discrim ψ) : perChar φ = perChar ψ := by
  unfold perChar
  rw [h]

theorem lamSeq_congr_discrim {φ ψ : PotPair} (h : discrim φ = discrim ψ) : lamSeq φ = lamSeq ψ := by
  have hp := perChar_congr_discrim h
  have hspec := (canonicalCountingCutoff_spec38 ψ).1
  rw [← hp] at hspec
  rw [lamSeq_eq_candidate38 φ hspec]
  unfold lamSeq
  rw [hp]

theorem lamMinus_congr_discrim {φ ψ : PotPair} (h : discrim φ = discrim ψ) (n : ℤ) :
    lamMinus φ n = lamMinus ψ n := by
  unfold lamMinus
  rw [lamSeq_congr_discrim h]

theorem lamPlus_congr_discrim {φ ψ : PotPair} (h : discrim φ = discrim ψ) (n : ℤ) :
    lamPlus φ n = lamPlus ψ n := by
  unfold lamPlus
  rw [lamSeq_congr_discrim h]

theorem gapSegments38_congr_discrim {φ ψ : PotPair} (h : discrim φ = discrim ψ) :
    gapSegments38 φ = gapSegments38 ψ := by
  unfold gapSegments38
  simp only [lamMinus_congr_discrim h, lamPlus_congr_discrim h]

/-- The canonical square root of `Delta^2 - 4` is determined by the entire discriminant (for potentials in `gkW`). -/
theorem canonRoot38_congr_discrim {φ ψ : PotPair} (hφ : φ ∈ gkW) (hψ : ψ ∈ gkW)
    (h : discrim φ = discrim ψ) : canonRoot38 φ = canonRoot38 ψ := by
  funext z
  have hrf : ∀ n : ℤ, rootFactor38 n (φ, z) = rootFactor38 n (ψ, z) := by
    intro n
    simp only [rootFactor38]
    rw [tauN_value38 φ hφ n, tauN_value38 ψ hψ n, gamma2_value38 φ hφ n, gamma2_value38 ψ hψ n,
      lamPlus_congr_discrim h n, lamMinus_congr_discrim h n]
  unfold canonRoot38
  simp_rw [hrf]

theorem actionIntegrand38_congr_discrim {φ ψ : PotPair} (hφ : φ ∈ gkW) (hψ : ψ ∈ gkW)
    (h : discrim φ = discrim ψ) : actionIntegrand38 φ = actionIntegrand38 ψ := by
  funext z
  unfold actionIntegrand38
  rw [h, canonRoot38_congr_discrim hφ hψ h]

/-! ### Step 3: the cross-potential homotopy -/

/-- Two-potential version of `contour_sphere_avoids_cuts38`: `C0, R0` isolating for `φ0`, `C1, R1` isolating for `φ1`,
with the same gap labels. -/
theorem sphere_avoids_cuts_cross (φ0 φ1 : PotPair) (C0 C1 : ℤ → ℂ) (R0 R1 : ℤ → ℝ)
    (h0 : IsolatingFamily38 φ0 C0 R0) (h1 : IsolatingFamily38 φ1 C1 R1)
    (hlm : ∀ m, lamMinus φ0 m = lamMinus φ1 m) (hlp : ∀ m, lamPlus φ0 m = lamPlus φ1 m)
    (n : ℤ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ∀ z ∈ sphere (contourCenter38 C0 C1 n t) (contourRadius38 R0 R1 n t),
      z ∉ gapSegments38 φ0 := by
  intro z hz hcut
  obtain ⟨c0, N0, hg0, hs0⟩ := h0
  obtain ⟨c1, N1, hg1, hs1⟩ := h1
  obtain ⟨m, hzm⟩ := mem_iUnion.mp hcut
  have hzm1 : z ∈ segment ℝ (lamMinus φ1 m) (lamPlus φ1 m) := by
    rw [← hlm m, ← hlp m]; exact hzm
  have hb0 := (hs0.1 m).1 hzm
  have hb1 := (hs1.1 m).1 hzm1
  have hnorm := mem_sphere_iff_norm.mp hz
  have hre : |z.re - (contourCenter38 C0 C1 n t).re| ≤ contourRadius38 R0 R1 n t := by
    simpa only [Complex.sub_re, hnorm] using Complex.abs_re_le_norm (z - contourCenter38 C0 C1 n t)
  rcases lt_trichotomy m n with hmn | hmn | hnm
  · have hl0 := contour_left_bound38 C0 R0 c0 N0 hg0 hmn hb0
    have hl1 := contour_left_bound38 C1 R1 c1 N1 hg1 hmn hb1
    have hl := contour_combo_lt38 hl0 hl1 ht
    have hcalc : (1 - t) * z.re + t * z.re = z.re := by ring
    rw [hcalc] at hl
    have hc : (contourCenter38 C0 C1 n t).re =
        (1 - t) * (C0 n).re + t * (C1 n).re := by
      simp only [contourCenter38, Complex.add_re, Complex.smul_re, smul_eq_mul]
    rw [abs_le] at hre
    unfold contourRadius38 at hre
    rw [hc] at hre
    nlinarith [hre.1]
  · subst m
    have hb := contour_own_ball38 hb0 hb1 ht
    have hlt := mem_ball_iff_norm.mp hb
    exact (ne_of_lt hlt) hnorm
  · have hr0 := contour_right_bound38 C0 R0 c0 N0 hg0 hnm hb0
    have hr1 := contour_right_bound38 C1 R1 c1 N1 hg1 hnm hb1
    have hr := contour_combo_lt38 hr0 hr1 ht
    have hcalc : (1 - t) * z.re + t * z.re = z.re := by ring
    rw [hcalc] at hr
    have hc : (contourCenter38 C0 C1 n t).re =
        (1 - t) * (C0 n).re + t * (C1 n).re := by
      simp only [contourCenter38, Complex.add_re, Complex.smul_re, smul_eq_mul]
    rw [abs_le] at hre
    unfold contourRadius38 at hre
    rw [hc] at hre
    nlinarith [hre.2]

/-- The action integrals of the (common) integrand over an isolating circle of `φ0` and over an isolating circle of `φ1` agree
when `discrim φ0 = discrim φ1`. -/
theorem circleIntegral_cross_eq {φ0 φ1 : PotPair} (hφ0 : φ0 ∈ gkW)
    (hd : discrim φ0 = discrim φ1) {C0 C1 : ℤ → ℂ} {R0 R1 : ℤ → ℝ}
    (h0 : IsolatingFamily38 φ0 C0 R0) (h1 : IsolatingFamily38 φ1 C1 R1) (n : ℤ) :
    circleIntegral (actionIntegrand38 φ0) (C0 n) (R0 n) =
      circleIntegral (actionIntegrand38 φ0) (C1 n) (R1 n) := by
  have hr0 := isolating_radius_pos38 h0 n
  have hr1 := isolating_radius_pos38 h1 n
  have hsph : ∀ t ∈ Icc (0 : ℝ) 1,
      sphere (((1 - t) : ℝ) • C0 n + t • C1 n) ((1 - t) * R0 n + t * R1 n) ⊆
        actionCutDomain38 φ0 := by
    intro t ht z hz
    exact sphere_avoids_cuts_cross φ0 φ1 C0 C1 R0 R1 h0 h1 (lamMinus_congr_discrim hd)
      (lamPlus_congr_discrim hd) n t ht z hz
  exact (circleIntegral_eq_of_affine_circle_homotopy (isOpen_actionCutDomain38 φ0 hφ0)
    (actionIntegrand_analytic38 φ0 hφ0) hr0 hr1 hsph).2.2

/-! ### Step 4: the converse at period `L` -/

/-- The unit discriminant of `S_L u` is determined by the period discriminant of `u`. -/
theorem discrim_unit_eq_of_period (L : ℝ) [Fact (0 < L)] (u v : PeriodL2 L)
    (hΔ : ∀ ζ : ℂ, periodRawDiscriminant L u ζ = periodRawDiscriminant L v ζ) :
    discrim (realSlice (periodRescaledPhysicalPotential L u)) =
      discrim (realSlice (periodRescaledPhysicalPotential L v)) := by
  have hL : 0 < L := Fact.out
  have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  funext w
  have h1 := congrFun (LLFPCond_aux_F7_discrim_eq L u) (w / (L : ℂ))
  have h2 := congrFun (LLFPCond_aux_F7_discrim_eq L v) (w / (L : ℂ))
  have hw : (L : ℂ) * (w / (L : ℂ)) = w := by field_simp
  simp only [hw] at h1 h2
  rw [← h1, ← h2]
  exact hΔ _

/-- The period-`L` contour integral equals `1/L` times the unit-plane action integral over the dilated circle. -/
theorem circleIntegral_period_eq (L : ℝ) [Fact (0 < L)] (w : PeriodL2 L) (c : ℂ) (r : ℝ) :
    circleIntegral (fun z : ℂ => z * deriv (periodRawDiscriminant L w) z / periodCanonicalRoot L w z) c r =
      (L : ℂ)⁻¹ * circleIntegral (actionIntegrand38 (realSlice (periodRescaledPhysicalPotential L w)))
        ((L : ℂ) * c) (L * r) := by
  have hL : 0 < L := Fact.out
  have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hfun : (fun z : ℂ => z * deriv (periodRawDiscriminant L w) z / periodCanonicalRoot L w z) =
      fun z => actionIntegrand38 (realSlice (periodRescaledPhysicalPotential L w)) ((L : ℂ) * z) :=
    LLFPCond_aux_F7_integrand_dilate L w
  rw [hfun, LLFPCond_aux_F7_circleIntegral_dilate]
  field_simp

/-- **LLFP-F0-017, converse half** (Birkhoff-free): equality of the entire period-`L` discriminants implies equality of all
period-`L` gap actions `I_n^{(L)}` (the `1/pi` contour formula of F0-008 with the common canonical branch). -/
theorem LLFPF0017_actions_eq_of_discriminant_eq (L : ℝ) [Fact (0 < L)] (u v : PeriodL2 L)
    (hΔ : ∀ ζ : ℂ, periodRawDiscriminant L u ζ = periodRawDiscriminant L v ζ) (n : ℤ) :
    periodGapAction L u n = periodGapAction L v n := by
  have hφ : realSlice (periodRescaledPhysicalPotential L u) ∈ gkW := realSlice_mem_gkW _
  have hψ : realSlice (periodRescaledPhysicalPotential L v) ∈ gkW := realSlice_mem_gkW _
  have hd := discrim_unit_eq_of_period L u v hΔ
  obtain ⟨Wu, hWu, cu, ru, hu⟩ := LLFPF0008_period_action_contour L u
  obtain ⟨Wv, hWv, cv, rv, hv⟩ := LLFPF0008_period_action_contour L v
  obtain ⟨-, hu'⟩ := hu n
  obtain ⟨-, hv'⟩ := hv n
  obtain ⟨hisoU, -, -, hactU⟩ := hu' u (mem_of_mem_nhds hWu)
  obtain ⟨hisoV, -, -, hactV⟩ := hv' v (mem_of_mem_nhds hWv)
  rw [circleIntegral_period_eq] at hactU hactV
  have hcross := circleIntegral_cross_eq hφ hd hisoU hisoV n
  have hcongr := actionIntegrand38_congr_discrim hφ hψ hd
  rw [← hcongr] at hactV
  have : (periodGapAction L u n : ℂ) = (periodGapAction L v n : ℂ) := by
    rw [hactU, hactV]
    exact congrArg (fun x : ℂ => 1 / (Real.pi : ℂ) * ((L : ℂ)⁻¹ * x)) hcross
  exact_mod_cast this

end LiebLiniger.FixedPeriod.Conditional.F0017
