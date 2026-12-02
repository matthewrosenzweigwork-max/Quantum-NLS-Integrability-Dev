/-
Batch005 E5 (completeness) statement skeleton, Part 10 of 16 (support-only, not rooted, no node credit).
Pieces: 0013-301, 0013-302, 0013-303, 0013-364, 0013-304, 0013-305, 0013-306, 0013-307.
`E5Statements.lean` (monolithic reference) is NOT imported: it declares the same `LLFPB4_B5_*` names as the parts.
Auxiliary lemmas must be named `LLFPB5_aux_E5P10_*` and wrapped in `-- AUX-BEGIN <name>` / `-- AUX-END` markers.
-/
import Mathlib
import LiebLiniger.FixedPeriod.Quantum.BetheOccupationLabels
import LiebLiniger.FixedPeriod.Quantum.BetheOccupationConfigurations
import LiebLiniger.FixedPeriod.Quantum.FockSpace
import LiebLiniger.FixedPeriod.Spectral.LocalizationTheorem
import LiebLiniger.FixedPeriod.Consultations.Batch004b.P1Part09
import LiebLiniger.FixedPeriod.Atomic.EXT.LLFP_EXT_BetheHamN

noncomputable section
open scoped BigOperators ComplexConjugate InnerProductSpace Topology NNReal
open MeasureTheory Filter
open LiebLiniger.FixedPeriod.EXT.HamN
universe u
namespace LiebLiniger.FixedPeriod.Quantum

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

-- B4-0013-301
-- NEW (name proposed)
-- AUX-BEGIN LLFPB4_B5_physical_form_mono
theorem LLFPB5_aux_E5P10_re_inner_self {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (x : K) : (inner ℂ x x).re = ‖x‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K]
  simp [sq, Complex.mul_re]

theorem LLFPB5_aux_E5P10_re_formQN_self (L : ℝ) [Fact (0 < L)] (N : ℕ) (ε : ℝ) (hε : 0 ≤ ε)
    (u : SymSec L N) :
    (formQN L N ε u u).re =
      (∑' i, (hamKato L N 0 le_rfl).wt i * ‖(hamKato L N 0 le_rfl).cI u i‖ ^ 2) +
        (2 * ε / L) * ∑ j : PairIdx N, ∑' r, ‖(hamKato L N 0 le_rfl).trK j u r‖ ^ 2 := by
  have h := (hamKato L N ε hε).formQ_self u
  have e : formQN L N ε u u = (hamKato L N ε hε).formQ u u := rfl
  have hc : ∑ j : PairIdx N, (hamKato L N ε hε).c j * ∑' r, ‖(hamKato L N ε hε).trK j u r‖ ^ 2 =
      (2 * ε / L) * ∑ j : PairIdx N, ∑' r, ‖(hamKato L N 0 le_rfl).trK j u r‖ ^ 2 := by
    rw [Finset.mul_sum]; rfl
  rw [e, h, Complex.ofReal_re]
  exact congrArg₂ (· + ·) rfl hc
-- AUX-END
theorem LLFPB4_B5_physical_form_mono
    (L : ℝ) [Fact (0 < L)] (N : ℕ)
    (s t : ℝ≥0) (hst : s ≤ t) (u : SymSec L N)
    (hu : IsH1N L N u) :
    (formQN L N (s : ℝ) u u).re ≤
      (formQN L N (t : ℝ) u u).re := by
  have h1 := LLFPB5_aux_E5P10_re_formQN_self L N (s : ℝ) s.property u
  have h2 := LLFPB5_aux_E5P10_re_formQN_self L N (t : ℝ) t.property u
  rw [h1, h2]
  have hB : 0 ≤ ∑ j : PairIdx N, ∑' r, ‖(hamKato L N 0 le_rfl).trK j u r‖ ^ 2 :=
    Finset.sum_nonneg fun j _ => tsum_nonneg fun r => sq_nonneg _
  have hL : 0 < L := Fact.out
  have hst' : (s : ℝ) ≤ t := by exact_mod_cast hst
  have : 2 * (s : ℝ) / L ≤ 2 * (t : ℝ) / L := by
    apply div_le_div_of_nonneg_right _ hL.le
    linarith
  linarith [mul_le_mul_of_nonneg_right this hB]

-- B4-0013-302
-- NEW (names proposed)
noncomputable def LLFPB4_B5_tracePairing
    (L : ℝ) [Fact (0 < L)] (N : ℕ) (u v : SymSec L N) : ℂ :=
  (formQN L N 1 u v - formQN L N 0 u v) / 2

noncomputable def LLFPB4_B5_traceBoundConstant (L : ℝ) (N : ℕ) : ℝ :=
  (Fintype.card (PairIdx N) : ℝ) / L *
      ∑' n : ℤ, (1 + waveNumber L n ^ 2)⁻¹

-- NEW (name proposed)
-- AUX-BEGIN LLFPB4_B5_trace_pairing_bound
theorem LLFPB5_aux_E5P10_form_diff (L : ℝ) [Fact (0 < L)] (N : ℕ) (ε₁ ε₂ : ℝ)
    (u v : SymSec L N) :
    formQN L N ε₁ u v - formQN L N ε₂ u v =
      ∑ p : PairIdx N, (((2 * ε₁ / L - 2 * ε₂ / L : ℝ)) : ℂ) *
        ∑' r : PairLat N p.1.2, (starRingEnd ℂ) (diagTraceN L N p v r) * diagTraceN L N p u r := by
  unfold formQN
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  push_cast
  ring

theorem LLFPB5_aux_E5P10_pairing_formula (L : ℝ) [Fact (0 < L)] (N : ℕ) (u v : SymSec L N) :
    LLFPB4_B5_tracePairing L N u v =
      ∑ p : PairIdx N, ((1 / L : ℝ) : ℂ) *
        ∑' r : PairLat N p.1.2, (starRingEnd ℂ) (diagTraceN L N p v r) * diagTraceN L N p u r := by
  unfold LLFPB4_B5_tracePairing
  rw [LLFPB5_aux_E5P10_form_diff, Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ => ?_
  push_cast
  ring

theorem LLFPB5_aux_E5P10_trace_term_bound (L : ℝ) [Fact (0 < L)] (N : ℕ) (u v : SymSec L N)
    (hu : IsH1N L N u) (hv : IsH1N L N v) (p : PairIdx N) :
    ‖∑' r : PairLat N p.1.2, (starRingEnd ℂ) (diagTraceN L N p v r) * diagTraceN L N p u r‖ ≤
      (∑' n : ℤ, (1 + waveNumber L n ^ 2)⁻¹) *
        (Real.sqrt (h1NormSqN L N u) * Real.sqrt (h1NormSqN L N v)) := by
  set D := hamKato L N 0 le_rfl with hD
  have hS : ∑' r : PairLat N p.1.2, (starRingEnd ℂ) (diagTraceN L N p v r) * diagTraceN L N p u r =
      inner ℂ (D.Tt p (D.xi ⟨v, hv⟩)) (D.Tt p (D.xi ⟨u, hu⟩)) :=
    D.tsum_trace p ⟨u, hu⟩ ⟨v, hv⟩
  rw [hS]
  have hB : D.B = ∑' n : ℤ, (1 + waveNumber L n ^ 2)⁻¹ := rfl
  have hB0 : 0 ≤ D.B := D.B_nonneg
  have hT : ∀ ξ : Ell2 D.ι, ‖D.Tt p ξ‖ ≤ Real.sqrt D.B * ‖ξ‖ := by
    intro ξ
    have h := D.norm_sq_Tt_le p ξ
    have h2 : ‖D.Tt p ξ‖ ^ 2 ≤ (Real.sqrt D.B * ‖ξ‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hB0]; exact h
    have h3 := abs_le_of_sq_le_sq h2 (by positivity)
    rwa [abs_of_nonneg (norm_nonneg _)] at h3
  have hxu : ‖D.xi ⟨u, hu⟩‖ = Real.sqrt (h1NormSqN L N u) := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    congr 1
    exact D.norm_sq_xi ⟨u, hu⟩
  have hxv : ‖D.xi ⟨v, hv⟩‖ = Real.sqrt (h1NormSqN L N v) := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    congr 1
    exact D.norm_sq_xi ⟨v, hv⟩
  have e := Real.mul_self_sqrt hB0
  rw [← hB]
  calc ‖inner ℂ (D.Tt p (D.xi ⟨v, hv⟩)) (D.Tt p (D.xi ⟨u, hu⟩))‖
      ≤ ‖D.Tt p (D.xi ⟨v, hv⟩)‖ * ‖D.Tt p (D.xi ⟨u, hu⟩)‖ := norm_inner_le_norm (𝕜 := ℂ) _ _
    _ ≤ (Real.sqrt D.B * ‖D.xi ⟨v, hv⟩‖) * (Real.sqrt D.B * ‖D.xi ⟨u, hu⟩‖) :=
        mul_le_mul (hT _) (hT _) (norm_nonneg _) (by positivity)
    _ = (Real.sqrt D.B * Real.sqrt D.B) * (Real.sqrt (h1NormSqN L N u) * Real.sqrt (h1NormSqN L N v)) := by
        rw [hxu, hxv]; ring
    _ = D.B * (Real.sqrt (h1NormSqN L N u) * Real.sqrt (h1NormSqN L N v)) := by rw [e]

theorem LLFPB5_aux_E5P10_formQN_sub_left (L : ℝ) [Fact (0 < L)] (N : ℕ) (ε : ℝ) (hε : 0 ≤ ε)
    (u u' v : SymSec L N) (hu : IsH1N L N u) (hu' : IsH1N L N u') (hv : IsH1N L N v) :
    formQN L N ε (u - u') v = formQN L N ε u v - formQN L N ε u' v := by
  set D := hamKato L N ε hε with hD
  have hs : ((-1 : ℂ) • u') ∈ D.domH1 := D.domH1.smul_mem _ hu'
  have h1 := D.formQ_add_left ⟨u, hu⟩ ⟨(-1 : ℂ) • u', hs⟩ ⟨v, hv⟩
  have h2 := D.formQ_smul_left (-1 : ℂ) ⟨u', hu'⟩ ⟨v, hv⟩
  have e : u - u' = u + (-1 : ℂ) • u' := by rw [neg_one_smul ℂ u', sub_eq_add_neg]
  show D.formQ (u - u') v = D.formQ u v - D.formQ u' v
  rw [e]
  have h2' : D.formQ ((-1 : ℂ) • u') v = -1 * D.formQ u' v := h2
  have h1' : D.formQ (u + (-1 : ℂ) • u') v = D.formQ u v + D.formQ ((-1 : ℂ) • u') v := h1
  rw [h1', h2']
  ring
-- AUX-END
theorem LLFPB4_B5_trace_pairing_bound
    (L : ℝ) [Fact (0 < L)] (N : ℕ)
    (u v : SymSec L N) (hu : IsH1N L N u) (hv : IsH1N L N v) :
    ‖LLFPB4_B5_tracePairing L N u v‖ ≤
      LLFPB4_B5_traceBoundConstant L N *
        Real.sqrt (h1NormSqN L N u) * Real.sqrt (h1NormSqN L N v) := by
  rw [LLFPB5_aux_E5P10_pairing_formula]
  refine (norm_sum_le _ _).trans ?_
  have hL : 0 < L := Fact.out
  have hterm : ∀ p : PairIdx N,
      ‖((1 / L : ℝ) : ℂ) * ∑' r : PairLat N p.1.2, (starRingEnd ℂ) (diagTraceN L N p v r) *
        diagTraceN L N p u r‖ ≤
      (1 / L) * ((∑' n : ℤ, (1 + waveNumber L n ^ 2)⁻¹) *
        (Real.sqrt (h1NormSqN L N u) * Real.sqrt (h1NormSqN L N v))) := by
    intro p
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (LLFPB5_aux_E5P10_trace_term_bound L N u v hu hv p) (by positivity)
  refine (Finset.sum_le_card_nsmul _ _ _ fun p _ => hterm p).trans (le_of_eq ?_)
  rw [Finset.card_univ, nsmul_eq_mul]
  unfold LLFPB4_B5_traceBoundConstant
  field_simp

-- B4-0013-303
-- NEW (name proposed)
theorem LLFPB4_B5_shifted_solution_unique
    (L : ℝ) [Fact (0 < L)] (N : ℕ) (t : ℝ≥0) (f : SymSec L N) :
    ∃! u : (hamOpN L N (t : ℝ) t.property).domain,
      hamOpN L N (t : ℝ) t.property u + (u : SymSec L N) = f := by
  classical
  refine existsUnique_of_exists_of_unique (hamOpN_add_one_surj (L := L) (N := N) (t : ℝ) t.property f) ?_
  intro u1 u2 h1 h2
  set w : (hamOpN L N (t : ℝ) t.property).domain := u1 - u2 with hw
  have hHw : hamOpN L N (t : ℝ) t.property w = -(w : SymSec L N) := by
    have e : hamOpN L N (t : ℝ) t.property w =
        hamOpN L N (t : ℝ) t.property u1 - hamOpN L N (t : ℝ) t.property u2 :=
      (hamOpN L N (t : ℝ) t.property).toFun.map_sub u1 u2
    have : (w : SymSec L N) = (u1 : SymSec L N) - (u2 : SymSec L N) := rfl
    rw [e, this]
    have h3 : hamOpN L N (t : ℝ) t.property u1 - hamOpN L N (t : ℝ) t.property u2 +
        ((u1 : SymSec L N) - (u2 : SymSec L N)) = 0 := by
      calc _ = (hamOpN L N (t : ℝ) t.property u1 + (u1 : SymSec L N)) -
            (hamOpN L N (t : ℝ) t.property u2 + (u2 : SymSec L N)) := by abel
        _ = 0 := by rw [h1, h2, sub_self]
    exact eq_neg_of_add_eq_zero_left h3
  have hnn := (hamOpN_nonneg (L := L) (N := N) (t : ℝ) t.property w).1
  rw [hHw, inner_neg_right, Complex.neg_re] at hnn
  have hw0 : (w : SymSec L N) = 0 := by
    have hre := LLFPB5_aux_E5P10_re_inner_self (w : SymSec L N)
    have : ‖(w : SymSec L N)‖ ^ 2 ≤ 0 := by linarith
    have : ‖(w : SymSec L N)‖ = 0 := by nlinarith [norm_nonneg (w : SymSec L N)]
    exact norm_eq_zero.1 this
  have : w = 0 := Subtype.ext hw0
  exact sub_eq_zero.1 this

-- NEW (names proposed)
noncomputable def LLFPB4_B5_resolventDomainVector
    (L : ℝ) [Fact (0 < L)] (N : ℕ) (t : ℝ≥0) (f : SymSec L N) :
    (hamOpN L N (t : ℝ) t.property).domain :=
  Classical.choose (LLFPB4_B5_shifted_solution_unique L N t f).exists

noncomputable def LLFPB4_B5_resolventVector
    (L : ℝ) [Fact (0 < L)] (N : ℕ) (t : ℝ≥0) (f : SymSec L N) :
    SymSec L N :=
  (LLFPB4_B5_resolventDomainVector L N t f : SymSec L N)

-- B4-0013-364
-- NEW (name proposed)
-- AUX-BEGIN LLFPB4_B5_resolventVector_variational
theorem LLFPB5_aux_E5P10_domVec_spec (L : ℝ) [Fact (0 < L)] (N : ℕ) (t : ℝ≥0) (f : SymSec L N) :
    hamOpN L N (t : ℝ) t.property (LLFPB4_B5_resolventDomainVector L N t f) +
      (LLFPB4_B5_resolventDomainVector L N t f : SymSec L N) = f :=
  Classical.choose_spec (LLFPB4_B5_shifted_solution_unique L N t f).exists
-- AUX-END
theorem LLFPB4_B5_resolventVector_variational
    (L : ℝ) [Fact (0 < L)] (N : ℕ) (t : ℝ≥0) (f : SymSec L N) :
    IsH1N L N (LLFPB4_B5_resolventVector L N t f) ∧
      ∀ v : SymSec L N, IsH1N L N v →
        formQN L N (t : ℝ) (LLFPB4_B5_resolventVector L N t f) v +
          inner ℂ v (LLFPB4_B5_resolventVector L N t f) = inner ℂ v f := by
  have hspec := LLFPB5_aux_E5P10_domVec_spec L N t f
  set x := LLFPB4_B5_resolventDomainVector L N t f with hx
  refine ⟨(kato_iff_domainN (L := L) (N := N) (t : ℝ) t.property _).2 x.2 |>.1, fun v hv => ?_⟩
  have hH : hamOpN L N (t : ℝ) t.property x = f - (x : SymSec L N) := by
    rw [← hspec]; abel
  have hform := (hamOpN_eq_iff_form (L := L) (N := N) (t : ℝ) t.property x _).1 hH v hv
  show formQN L N (t : ℝ) (x : SymSec L N) v + inner ℂ v (x : SymSec L N) = inner ℂ v f
  rw [hform, inner_sub_right]
  ring

-- B4-0013-304
-- NEW (name proposed)
theorem LLFPB4_B5_resolvent_energy
    (L : ℝ) [Fact (0 < L)] (N : ℕ) (t : ℝ≥0) (f : SymSec L N) :
    h1NormSqN L N (LLFPB4_B5_resolventVector L N t f) ≤ ‖f‖ ^ 2 := by
  obtain ⟨hH1, hvar⟩ := LLFPB4_B5_resolventVector_variational L N t f
  set u := LLFPB4_B5_resolventVector L N t f with hu
  have h1 := hvar u hH1
  have hform := formNormN_equiv (L := L) (N := N) (t : ℝ) t.property u hH1
  have hq := (formQN_self_nonneg (L := L) (N := N) (t : ℝ) t.property u).1
  have hre : (inner ℂ u f).re = (formQN L N (t : ℝ) u u).re + ‖u‖ ^ 2 := by
    rw [← h1, Complex.add_re, LLFPB5_aux_E5P10_re_inner_self]
  have hcs : (inner ℂ u f).re ≤ ‖u‖ * ‖f‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) u f)
  have hn : ‖u‖ ^ 2 ≤ ‖u‖ * ‖f‖ := by linarith
  have hu_le : ‖u‖ ≤ ‖f‖ := by
    rcases (norm_nonneg u).eq_or_lt with h | h
    · rw [← h]; exact norm_nonneg f
    · nlinarith
  have hfn : formNormN L N (t : ℝ) u = (formQN L N (t : ℝ) u u).re + ‖u‖ ^ 2 := rfl
  calc h1NormSqN L N u ≤ formNormN L N (t : ℝ) u := hform.1
    _ = (inner ℂ u f).re := by rw [hfn, hre]
    _ ≤ ‖u‖ * ‖f‖ := hcs
    _ ≤ ‖f‖ * ‖f‖ := mul_le_mul_of_nonneg_right hu_le (norm_nonneg f)
    _ = ‖f‖ ^ 2 := by ring

-- B4-0013-305
-- NEW (names proposed)
theorem LLFPB4_B5_resolventVector_add
    (L : ℝ) [Fact (0 < L)] (N : ℕ) (t : ℝ≥0) (f g : SymSec L N) :
    LLFPB4_B5_resolventVector L N t (f + g) =
      LLFPB4_B5_resolventVector L N t f + LLFPB4_B5_resolventVector L N t g := by
  have hu := (LLFPB4_B5_shifted_solution_unique L N t (f + g)).unique
    (LLFPB5_aux_E5P10_domVec_spec L N t (f + g))
    (y₂ := LLFPB4_B5_resolventDomainVector L N t f + LLFPB4_B5_resolventDomainVector L N t g) (by
      have e : hamOpN L N (t : ℝ) t.property (LLFPB4_B5_resolventDomainVector L N t f +
          LLFPB4_B5_resolventDomainVector L N t g) =
          hamOpN L N (t : ℝ) t.property (LLFPB4_B5_resolventDomainVector L N t f) +
          hamOpN L N (t : ℝ) t.property (LLFPB4_B5_resolventDomainVector L N t g) :=
        (hamOpN L N (t : ℝ) t.property).toFun.map_add _ _
      rw [e, Submodule.coe_add]
      have h1 := LLFPB5_aux_E5P10_domVec_spec L N t f
      have h2 := LLFPB5_aux_E5P10_domVec_spec L N t g
      calc _ = (hamOpN L N (t : ℝ) t.property (LLFPB4_B5_resolventDomainVector L N t f) +
            (LLFPB4_B5_resolventDomainVector L N t f : SymSec L N)) +
          (hamOpN L N (t : ℝ) t.property (LLFPB4_B5_resolventDomainVector L N t g) +
            (LLFPB4_B5_resolventDomainVector L N t g : SymSec L N)) := by abel
        _ = f + g := by rw [h1, h2])
  unfold LLFPB4_B5_resolventVector
  rw [hu, Submodule.coe_add]

theorem LLFPB4_B5_resolventVector_smul
    (L : ℝ) [Fact (0 < L)] (N : ℕ) (t : ℝ≥0) (c : ℂ) (f : SymSec L N) :
    LLFPB4_B5_resolventVector L N t (c • f) =
      c • LLFPB4_B5_resolventVector L N t f := by
  have hu := (LLFPB4_B5_shifted_solution_unique L N t (c • f)).unique
    (LLFPB5_aux_E5P10_domVec_spec L N t (c • f))
    (y₂ := c • LLFPB4_B5_resolventDomainVector L N t f) (by
      have e : hamOpN L N (t : ℝ) t.property (c • LLFPB4_B5_resolventDomainVector L N t f) =
          c • hamOpN L N (t : ℝ) t.property (LLFPB4_B5_resolventDomainVector L N t f) :=
        (hamOpN L N (t : ℝ) t.property).toFun.map_smul _ _
      rw [e, Submodule.coe_smul]
      have h1 := LLFPB5_aux_E5P10_domVec_spec L N t f
      rw [← smul_add, h1])
  unfold LLFPB4_B5_resolventVector
  rw [hu, Submodule.coe_smul]

theorem LLFPB4_B5_resolventVector_norm_le
    (L : ℝ) [Fact (0 < L)] (N : ℕ) (t : ℝ≥0) (f : SymSec L N) :
    ‖LLFPB4_B5_resolventVector L N t f‖ ≤ ‖f‖ := by
  obtain ⟨hH1, hvar⟩ := LLFPB4_B5_resolventVector_variational L N t f
  set u := LLFPB4_B5_resolventVector L N t f with hu
  have h1 := hvar u hH1
  have hq := (formQN_self_nonneg (L := L) (N := N) (t : ℝ) t.property u).1
  have hre : (inner ℂ u f).re = (formQN L N (t : ℝ) u u).re + ‖u‖ ^ 2 := by
    rw [← h1, Complex.add_re, LLFPB5_aux_E5P10_re_inner_self]
  have hcs : (inner ℂ u f).re ≤ ‖u‖ * ‖f‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) u f)
  have hn : ‖u‖ ^ 2 ≤ ‖u‖ * ‖f‖ := by linarith
  rcases (norm_nonneg u).eq_or_lt with h | h
  · rw [← h]; exact norm_nonneg f
  · nlinarith

-- NEW (name proposed); full body, no inverse/boundedness axiom.
noncomputable def LLFPB4_B5_resolvent
    (L : ℝ) [Fact (0 < L)] (N : ℕ) (t : ℝ≥0) :
    SymSec L N →L[ℂ] SymSec L N :=
  ({ toFun := LLFPB4_B5_resolventVector L N t
     map_add' := LLFPB4_B5_resolventVector_add L N t
     map_smul' := LLFPB4_B5_resolventVector_smul L N t } :
      SymSec L N →ₗ[ℂ] SymSec L N).mkContinuous 1
    (fun f => by rw [one_mul]; exact
      LLFPB4_B5_resolventVector_norm_le L N t f)

-- B4-0013-306
-- NEW (name proposed)
theorem LLFPB4_B5_resolvent_difference_form
    (L : ℝ) [Fact (0 < L)] (N : ℕ) (s t : ℝ≥0)
    (f v : SymSec L N) (hv : IsH1N L N v) :
    let us := LLFPB4_B5_resolventVector L N s f
    let ut := LLFPB4_B5_resolventVector L N t f
    formQN L N (t : ℝ) (ut - us) v + inner ℂ v (ut - us) =
      ((2 * ((s : ℝ) - (t : ℝ)) : ℝ) : ℂ) *
        LLFPB4_B5_tracePairing L N us v := by
  intro us ut
  obtain ⟨hus, hvs⟩ := LLFPB4_B5_resolventVector_variational L N s f
  obtain ⟨hut, hvt⟩ := LLFPB4_B5_resolventVector_variational L N t f
  have e1 := hvs v hv
  have e2 := hvt v hv
  have hsub := LLFPB5_aux_E5P10_formQN_sub_left L N (t : ℝ) t.property ut us v hut hus hv
  have hd := LLFPB5_aux_E5P10_form_diff L N (s : ℝ) (t : ℝ) us v
  rw [hsub, inner_sub_right]
  rw [LLFPB5_aux_E5P10_pairing_formula, Finset.mul_sum]
  have hd' : formQN L N (s : ℝ) us v - formQN L N (t : ℝ) us v =
      ∑ p : PairIdx N, ((2 * ((s : ℝ) - (t : ℝ)) : ℝ) : ℂ) * (((1 / L : ℝ) : ℂ) *
        ∑' r : PairLat N p.1.2, (starRingEnd ℂ) (diagTraceN L N p v r) * diagTraceN L N p us r) := by
    rw [hd]
    refine Finset.sum_congr rfl fun p _ => ?_
    push_cast
    ring
  rw [← hd']
  linear_combination e2 - e1

-- B4-0013-307
-- NEW (name proposed)
theorem LLFPB4_B5_resolvent_lipschitz
    (L : ℝ) [Fact (0 < L)] (N : ℕ) (s t : ℝ≥0) :
    ‖LLFPB4_B5_resolvent L N t - LLFPB4_B5_resolvent L N s‖ ≤
      2 * LLFPB4_B5_traceBoundConstant L N *
        |(t : ℝ) - (s : ℝ)| := by
  have hL : 0 < L := Fact.out
  have hC0 : 0 ≤ LLFPB4_B5_traceBoundConstant L N := by
    unfold LLFPB4_B5_traceBoundConstant
    exact mul_nonneg (by positivity) (tsum_nonneg fun n => inv_nonneg.2 (by positivity))
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
  have happ : ∀ r : ℝ≥0, LLFPB4_B5_resolvent L N r f = LLFPB4_B5_resolventVector L N r f :=
    fun r => rfl
  show ‖LLFPB4_B5_resolvent L N t f - LLFPB4_B5_resolvent L N s f‖ ≤ _
  rw [happ, happ]
  obtain ⟨hus, _⟩ := LLFPB4_B5_resolventVector_variational L N s f
  obtain ⟨hut, _⟩ := LLFPB4_B5_resolventVector_variational L N t f
  set us := LLFPB4_B5_resolventVector L N s f with hus_def
  set ut := LLFPB4_B5_resolventVector L N t f with hut_def
  have hwH : IsH1N L N (ut - us) :=
    (hamKato L N (t : ℝ) t.property).domH1.sub_mem hut hus
  set w := ut - us with hw
  have hdiff : formQN L N (t : ℝ) w w + inner ℂ w w =
      ((2 * ((s : ℝ) - (t : ℝ)) : ℝ) : ℂ) * LLFPB4_B5_tracePairing L N us w :=
    LLFPB4_B5_resolvent_difference_form L N s t f w hwH
  have hP := LLFPB4_B5_trace_pairing_bound L N us w hus hwH
  have hh1s := LLFPB4_B5_resolvent_energy L N s f
  have hform := formNormN_equiv (L := L) (N := N) (t : ℝ) t.property w hwH
  have hq := (formQN_self_nonneg (L := L) (N := N) (t : ℝ) t.property w).1
  have hre : (formQN L N (t : ℝ) w w).re + ‖w‖ ^ 2 =
      (2 * ((s : ℝ) - (t : ℝ))) * (LLFPB4_B5_tracePairing L N us w).re := by
    have := congrArg Complex.re hdiff
    rw [Complex.add_re, LLFPB5_aux_E5P10_re_inner_self, Complex.re_ofReal_mul] at this
    exact this
  have hh0 : 0 ≤ h1NormSqN L N w := by
    unfold h1NormSqN
    exact tsum_nonneg fun m => mul_nonneg (by linarith [wtN_nonneg L N m]) (sq_nonneg _)
  set C := LLFPB4_B5_traceBoundConstant L N with hC
  set a := Real.sqrt (h1NormSqN L N w) with ha
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have haa : a * a = h1NormSqN L N w := Real.mul_self_sqrt hh0
  have hs1 : Real.sqrt (h1NormSqN L N us) ≤ ‖f‖ :=
    Real.sqrt_le_iff.2 ⟨norm_nonneg f, hh1s⟩
  have hPn : ‖LLFPB4_B5_tracePairing L N us w‖ ≤ C * ‖f‖ * a := by
    calc ‖LLFPB4_B5_tracePairing L N us w‖ ≤ C * Real.sqrt (h1NormSqN L N us) * a := hP
      _ ≤ C * ‖f‖ * a := by
          apply mul_le_mul_of_nonneg_right _ ha0
          exact mul_le_mul_of_nonneg_left hs1 hC0
  set δ := 2 * C * |(t : ℝ) - (s : ℝ)| * ‖f‖ with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hQ : (2 * ((s : ℝ) - (t : ℝ))) * (LLFPB4_B5_tracePairing L N us w).re ≤ δ * a := by
    have h1 : (LLFPB4_B5_tracePairing L N us w).re ≤ ‖LLFPB4_B5_tracePairing L N us w‖ :=
      Complex.re_le_norm _
    have h2 : (2 * ((s : ℝ) - (t : ℝ))) * (LLFPB4_B5_tracePairing L N us w).re ≤
        |2 * ((s : ℝ) - (t : ℝ))| * ‖LLFPB4_B5_tracePairing L N us w‖ := by
      calc _ ≤ |(2 * ((s : ℝ) - (t : ℝ))) * (LLFPB4_B5_tracePairing L N us w).re| := le_abs_self _
        _ = |2 * ((s : ℝ) - (t : ℝ))| * |(LLFPB4_B5_tracePairing L N us w).re| := abs_mul _ _
        _ ≤ |2 * ((s : ℝ) - (t : ℝ))| * ‖LLFPB4_B5_tracePairing L N us w‖ :=
            mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg _)
    have h3 : |2 * ((s : ℝ) - (t : ℝ))| = 2 * |(t : ℝ) - (s : ℝ)| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_sub_comm]
    rw [h3] at h2
    calc _ ≤ _ := h2
      _ ≤ 2 * |(t : ℝ) - (s : ℝ)| * (C * ‖f‖ * a) :=
          mul_le_mul_of_nonneg_left hPn (by positivity)
      _ = δ * a := by rw [hδ]; ring
  have hfn : formNormN L N (t : ℝ) w = (formQN L N (t : ℝ) w w).re + ‖w‖ ^ 2 := rfl
  have h_a : a ≤ δ := by
    by_contra hcon
    have hcon' : δ < a := not_le.1 hcon
    have h4 : h1NormSqN L N w ≤ δ * a := by
      calc h1NormSqN L N w ≤ formNormN L N (t : ℝ) w := hform.1
        _ = _ := by rw [hfn, hre]
        _ ≤ δ * a := hQ
    nlinarith
  have h_w : ‖w‖ ≤ δ := by
    by_contra hcon
    have hcon' : δ < ‖w‖ := not_le.1 hcon
    have h5 : ‖w‖ ^ 2 ≤ δ * a := by
      calc ‖w‖ ^ 2 ≤ (formQN L N (t : ℝ) w w).re + ‖w‖ ^ 2 := by linarith
        _ = _ := hre
        _ ≤ δ * a := hQ
    nlinarith [mul_le_mul_of_nonneg_left h_a hδ0]
  calc ‖ut - us‖ ≤ δ := h_w
    _ = 2 * C * |(t : ℝ) - (s : ℝ)| * ‖f‖ := rfl

end LiebLiniger.FixedPeriod.Quantum
