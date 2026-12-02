/-
Batch005 E5 (completeness) statement skeleton, Part 11 of 16 (support-only, not rooted, no node credit).
Pieces: 0013-308, 0013-309, 0013-310, 0013-311, 0013-359, 0013-360, 0013-361, 0013-362, 0013-363.
`E5Statements.lean` (monolithic reference) is NOT imported: it declares the same `LLFPB4_B5_*` names as the parts.
Auxiliary lemmas must be named `LLFPB5_aux_E5P11_*` and wrapped in `-- AUX-BEGIN <name>` / `-- AUX-END` markers.
-/
import Mathlib
import LiebLiniger.FixedPeriod.Quantum.BetheOccupationLabels
import LiebLiniger.FixedPeriod.Quantum.BetheOccupationConfigurations
import LiebLiniger.FixedPeriod.Quantum.FockSpace
import LiebLiniger.FixedPeriod.Spectral.LocalizationTheorem
import LiebLiniger.FixedPeriod.Consultations.Batch004b.P1Part09
import LiebLiniger.FixedPeriod.Atomic.EXT.LLFP_EXT_BetheHamN
import LiebLiniger.FixedPeriod.Consultations.Batch005.E5Part10

noncomputable section
open scoped BigOperators ComplexConjugate InnerProductSpace Topology NNReal
open MeasureTheory Filter
open LiebLiniger.FixedPeriod.EXT.HamN
universe u
namespace LiebLiniger.FixedPeriod.Quantum

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

-- B4-0013-308
-- NEW (name proposed)
noncomputable def LLFPB4_B5_cubeTrunc
    (L : ℝ) [Fact (0 < L)] (N : ℕ) (u : SymSec L N) (K : ℕ) :
    SymSec L N :=
  ⟨truncN (L := L) (N := N) u K,
    truncN_mem (L := L) (N := N) u K⟩

-- NEW (name proposed)
theorem LLFPB4_B5_fourier_cube_tail
    (L : ℝ) [Fact (0 < L)] (N : ℕ)
    (u : SymSec L N) (hu : IsH1N L N u) (K : ℕ) :
    ‖u - LLFPB4_B5_cubeTrunc L N u K‖ ^ 2 ≤
      h1NormSqN L N u /
        (1 + (2 * Real.pi * ((K : ℝ) + 1) / L) ^ 2) := by
  classical
  set T := LLFPB4_B5_cubeTrunc L N u K with hT
  set d := u - T with hd
  have hL : 0 < L := Fact.out
  -- Fourier coefficients of the tail
  have hcoef : ∀ m : Fin N → ℤ, cSector L N d m =
      if m ∈ boxN N K then 0 else cSector L N u m := by
    intro m
    have h1 : cSector L N d m = cSector L N u m - cSector L N T m := by
      rw [hd, map_sub]; rfl
    have h2 : cSector L N T m = if m ∈ boxN N K then cSector L N u m else 0 :=
      repr_truncN u K m
    rw [h1, h2]
    split_ifs <;> simp
  have hnd : ‖d‖ ^ 2 = ∑' m, ‖cSector L N d m‖ ^ 2 := by
    rw [← (cSector L N).norm_map d]
    exact norm_sq_Ell2 _
  have hsum_u : Summable fun m => ‖cSector L N u m‖ ^ 2 := summable_sq_Ell2 _
  have hsum_h : Summable fun m => (1 + wtN L N m) * ‖cSector L N u m‖ ^ 2 := by
    have : Summable fun m => wtN L N m * ‖cSector L N u m‖ ^ 2 := hu
    simpa [add_mul] using hsum_u.add this
  set a : ℝ := 2 * Real.pi * ((K : ℝ) + 1) / L with ha
  have hsum_d : Summable fun m => ‖cSector L N d m‖ ^ 2 := summable_sq_Ell2 _
  have hterm : ∀ m, (1 + a ^ 2) * ‖cSector L N d m‖ ^ 2 ≤
      (1 + wtN L N m) * ‖cSector L N u m‖ ^ 2 := by
    intro m
    rw [hcoef m]
    by_cases hm : m ∈ boxN N K
    · simp only [hm, ite_true, norm_zero]
      have : 0 ≤ (1 + wtN L N m) * ‖cSector L N u m‖ ^ 2 :=
        mul_nonneg (by linarith [wtN_nonneg L N m]) (sq_nonneg _)
      simpa using this
    · simp only [hm, ite_false]
      have hw : a ^ 2 ≤ wtN L N m := by
        have : ∃ i, ¬ (m i ∈ Finset.Icc (-(K : ℤ)) K) := by
          by_contra hcon
          push Not at hcon
          exact hm (by simp [boxN, Fintype.mem_piFinset, hcon])
        obtain ⟨i, hi⟩ := this
        have hi' : (K : ℤ) + 1 ≤ |m i| := by
          rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hi
          rcases hi with h | h
          · rw [abs_of_neg (by omega)]; omega
          · rw [abs_of_pos (by omega)]; omega
        have hi'' : (K : ℝ) + 1 ≤ |(m i : ℝ)| := by exact_mod_cast hi'
        have h1 : a ^ 2 ≤ waveNumber L (m i) ^ 2 := by
          have hwn : |waveNumber L (m i)| = 2 * Real.pi * |(m i : ℝ)| / L := by
            unfold waveNumber
            rw [abs_div, abs_mul, abs_mul, abs_of_pos hL, abs_of_pos (by norm_num : (0 : ℝ) < 2),
              abs_of_pos Real.pi_pos]
          have : a ≤ |waveNumber L (m i)| := by
            rw [hwn, ha]
            apply div_le_div_of_nonneg_right _ hL.le
            have := Real.pi_pos
            nlinarith
          have h0 : 0 ≤ a := by rw [ha]; positivity
          nlinarith [sq_abs (waveNumber L (m i))]
        calc a ^ 2 ≤ waveNumber L (m i) ^ 2 := h1
          _ ≤ ∑ j, waveNumber L (m j) ^ 2 :=
              Finset.single_le_sum (f := fun j => waveNumber L (m j) ^ 2)
                (fun j _ => sq_nonneg _) (Finset.mem_univ i)
          _ = wtN L N m := rfl
      have := mul_le_mul_of_nonneg_right (by linarith : 1 + a ^ 2 ≤ 1 + wtN L N m) (sq_nonneg ‖cSector L N u m‖)
      exact this
  have hmain : (1 + a ^ 2) * ‖d‖ ^ 2 ≤ h1NormSqN L N u := by
    rw [hnd, ← tsum_mul_left]
    exact (hsum_d.mul_left (1 + a ^ 2)).tsum_le_tsum hterm hsum_h
  rw [le_div_iff₀ (by positivity)]
  linarith

-- B4-0013-309
-- NEW (name proposed)
-- AUX-BEGIN LLFPB4_B5_h1_unitBall_compactClosure
theorem LLFPB5_aux_E5P11_norm_sq_le_h1 (L : ℝ) [Fact (0 < L)] (N : ℕ) (u : SymSec L N)
    (hu : IsH1N L N u) : ‖u‖ ^ 2 ≤ h1NormSqN L N u := by
  have hnd : ‖u‖ ^ 2 = ∑' m, ‖cSector L N u m‖ ^ 2 := by
    rw [← (cSector L N).norm_map u]
    exact norm_sq_Ell2 _
  have hsum_u : Summable fun m => ‖cSector L N u m‖ ^ 2 := summable_sq_Ell2 _
  have hsum_h : Summable fun m => (1 + wtN L N m) * ‖cSector L N u m‖ ^ 2 := by
    have : Summable fun m => wtN L N m * ‖cSector L N u m‖ ^ 2 := hu
    simpa [add_mul] using hsum_u.add this
  rw [hnd]
  refine hsum_u.tsum_le_tsum (fun m => ?_) hsum_h
  have := mul_le_mul_of_nonneg_right (by linarith [wtN_nonneg L N m] : (1 : ℝ) ≤ 1 + wtN L N m)
    (sq_nonneg ‖cSector L N u m‖)
  exact (by simpa using this : ‖cSector L N u m‖ ^ 2 ≤ (1 + wtN L N m) * ‖cSector L N u m‖ ^ 2)

theorem LLFPB5_aux_E5P11_trunc_norm_le (L : ℝ) [Fact (0 < L)] (N : ℕ) (u : SymSec L N) (K : ℕ) :
    ‖LLFPB4_B5_cubeTrunc L N u K‖ ≤ ‖u‖ := by
  classical
  have hc : ∀ m, cSector L N (LLFPB4_B5_cubeTrunc L N u K) m =
      if m ∈ boxN N K then cSector L N u m else 0 := fun m => repr_truncN u K m
  have hn : ∀ x : SymSec L N, ‖x‖ ^ 2 = ∑' m, ‖cSector L N x m‖ ^ 2 := fun x => by
    rw [← (cSector L N).norm_map x]
    exact norm_sq_Ell2 _
  have hle : ‖LLFPB4_B5_cubeTrunc L N u K‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [hn, hn u]
    refine (summable_sq_Ell2 _).tsum_le_tsum (fun m => ?_) (summable_sq_Ell2 _)
    rw [hc m]
    split_ifs <;> simp
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).1 hle
-- AUX-END
theorem LLFPB4_B5_h1_unitBall_compactClosure
    (L : ℝ) [Fact (0 < L)] (N : ℕ) :
    IsCompact (closure
      {u : SymSec L N | IsH1N L N u ∧ h1NormSqN L N u ≤ 1}) := by
  classical
  set X : Set (SymSec L N) := {u : SymSec L N | IsH1N L N u ∧ h1NormSqN L N u ≤ 1} with hX
  have hL : 0 < L := Fact.out
  have htb : TotallyBounded X := by
    rw [Metric.totallyBounded_iff]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (L / (Real.pi * ε))
    set a : ℝ := 2 * Real.pi * ((K : ℝ) + 1) / L with ha
    have hapos : 4 / ε ^ 2 < a ^ 2 := by
      have h1 : 2 / ε < a := by
        rw [ha, div_lt_div_iff₀ hε hL]
        have := Real.pi_pos
        have h2 : L / (Real.pi * ε) * (Real.pi * ε) = L := by field_simp
        nlinarith [mul_lt_mul_of_pos_right hK (mul_pos Real.pi_pos hε)]
      have h3 : 0 < 2 / ε := by positivity
      calc 4 / ε ^ 2 = (2 / ε) ^ 2 := by ring
        _ < a ^ 2 := by nlinarith
    -- the finite-dimensional space of vectors with Fourier support in the box
    let V : Submodule ℂ (Ell2 (Fin N → ℤ)) :=
      { carrier := {ξ | ∀ m, m ∉ boxN N K → ξ m = 0}
        add_mem' := fun {a b} ha hb m hm => by simp [ha m hm, hb m hm]
        zero_mem' := fun m hm => rfl
        smul_mem' := fun c a ha m hm => by simp [ha m hm] }
    have hV : FiniteDimensional ℂ V := by
      let r : V →ₗ[ℂ] (↥(boxN N K) → ℂ) :=
        { toFun := fun ξ m => (ξ : Ell2 (Fin N → ℤ)) m
          map_add' := fun x y => rfl
          map_smul' := fun c x => rfl }
      have hinj : Function.Injective r := by
        intro ξ η h
        refine Subtype.ext (lp.ext (funext fun m => ?_))
        by_cases hm : m ∈ boxN N K
        · exact congrFun h ⟨m, hm⟩
        · rw [ξ.2 m hm, η.2 m hm]
      exact Module.Finite.of_injective r hinj
    let W : Submodule ℂ (SymSec L N) := V.comap (cSector L N).toLinearMap
    have hW : FiniteDimensional ℂ W := by
      let r : W →ₗ[ℂ] V :=
        { toFun := fun x => ⟨cSector L N x, x.2⟩
          map_add' := fun x y => Subtype.ext (map_add _ _ _)
          map_smul' := fun c x => Subtype.ext (map_smul _ _ _) }
      exact Module.Finite.of_injective r fun x y h =>
        Subtype.ext ((cSector L N).injective (congrArg Subtype.val h))
    have hprop : ProperSpace W := FiniteDimensional.proper_rclike ℂ W
    have hKc : IsCompact (((↑) : W → SymSec L N) '' Metric.closedBall (0 : W) 1) :=
      (isCompact_closedBall (0 : W) 1).image continuous_subtype_val
    obtain ⟨t, htfin, hcover⟩ := Metric.totallyBounded_iff.1 hKc.totallyBounded (ε / 2) (by positivity)
    refine ⟨t, htfin, fun u hu => ?_⟩
    have hT : LLFPB4_B5_cubeTrunc L N u K ∈ W := by
      show cSector L N (LLFPB4_B5_cubeTrunc L N u K) ∈ V
      intro m hm
      have : cSector L N (LLFPB4_B5_cubeTrunc L N u K) m = if m ∈ boxN N K then cSector L N u m else 0 :=
        repr_truncN u K m
      rw [this]; simp [hm]
    have hTn : ‖LLFPB4_B5_cubeTrunc L N u K‖ ≤ 1 := by
      refine (LLFPB5_aux_E5P11_trunc_norm_le L N u K).trans ?_
      have h1 := LLFPB5_aux_E5P11_norm_sq_le_h1 L N u hu.1
      have h2 : ‖u‖ ^ 2 ≤ 1 := h1.trans hu.2
      nlinarith [norm_nonneg u]
    have hmem : LLFPB4_B5_cubeTrunc L N u K ∈
        ((↑) : W → SymSec L N) '' Metric.closedBall (0 : W) 1 :=
      ⟨⟨_, hT⟩, Metric.mem_closedBall.2 ((dist_zero_right (⟨_, hT⟩ : W)).le.trans hTn), rfl⟩
    obtain ⟨y, hyt, hy⟩ := Set.mem_iUnion₂.1 (hcover hmem)
    refine Set.mem_iUnion₂.2 ⟨y, hyt, ?_⟩
    rw [Metric.mem_ball] at hy ⊢
    have htail := LLFPB4_B5_fourier_cube_tail L N u hu.1 K
    have hdist : dist u (LLFPB4_B5_cubeTrunc L N u K) < ε / 2 := by
      rw [dist_eq_norm]
      have h1 : ‖u - LLFPB4_B5_cubeTrunc L N u K‖ ^ 2 < (ε / 2) ^ 2 := by
        calc ‖u - LLFPB4_B5_cubeTrunc L N u K‖ ^ 2 ≤ h1NormSqN L N u / (1 + a ^ 2) := htail
          _ ≤ 1 / (1 + a ^ 2) := div_le_div_of_nonneg_right hu.2 (by positivity)
          _ < (ε / 2) ^ 2 := by
              rw [div_lt_iff₀ (by positivity)]
              have : 4 / ε ^ 2 * (ε / 2) ^ 2 = 1 := by field_simp; norm_num
              nlinarith [sq_nonneg (ε / 2), mul_lt_mul_of_pos_right hapos (by positivity : 0 < (ε / 2) ^ 2)]
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) h1
    calc dist u y ≤ dist u (LLFPB4_B5_cubeTrunc L N u K) + dist (LLFPB4_B5_cubeTrunc L N u K) y :=
          dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add hdist hy
      _ = ε := by ring
  exact isCompact_iff_totallyBounded_isComplete.2 ⟨htb.closure, isClosed_closure.isComplete⟩

-- B4-0013-310
-- NEW (name proposed)
theorem LLFPB4_B5_resolvent_compact
    (L : ℝ) [Fact (0 < L)] (N : ℕ) (t : ℝ≥0) :
    IsCompactOperator (LLFPB4_B5_resolvent L N t) := by
  have hX := LLFPB4_B5_h1_unitBall_compactClosure L N
  have hc : IsCompact (closure (LLFPB4_B5_resolvent L N t '' Metric.ball 0 1)) := by
    refine hX.of_isClosed_subset isClosed_closure (closure_mono ?_)
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨hH1, _⟩ := LLFPB4_B5_resolventVector_variational L N t f
    refine ⟨hH1, ?_⟩
    have h1 := LLFPB4_B5_resolvent_energy L N t f
    have hf1 : ‖f‖ ≤ 1 := by
      rw [mem_ball_zero_iff] at hf; exact hf.le
    have : ‖f‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg f]
    exact h1.trans this
  exact (isCompactOperator_iff_isCompact_closure_image_ball _ one_pos).2 hc

-- B4-0013-311
-- NEW (name proposed)
theorem LLFPB4_B5_resolvent_order_reverse
    (L : ℝ) [Fact (0 < L)] (N : ℕ) (s t : ℝ≥0) (hst : s ≤ t)
    (f : SymSec L N) :
    (inner ℂ f (LLFPB4_B5_resolvent L N t f)).re ≤
      (inner ℂ f (LLFPB4_B5_resolvent L N s f)).re := by
  have happ : ∀ r : ℝ≥0, LLFPB4_B5_resolvent L N r f = LLFPB4_B5_resolventVector L N r f :=
    fun r => rfl
  rw [happ, happ]
  obtain ⟨hus, hvs⟩ := LLFPB4_B5_resolventVector_variational L N s f
  obtain ⟨hut, hvt⟩ := LLFPB4_B5_resolventVector_variational L N t f
  set us := LLFPB4_B5_resolventVector L N s f with hus_def
  set ut := LLFPB4_B5_resolventVector L N t f with hut_def
  have hdH : IsH1N L N (ut - us) := (hamKato L N (s : ℝ) s.property).domH1.sub_mem hut hus
  set d := ut - us with hd
  -- real parts of ⟪ · , f⟫ for the two resolvent vectors
  have hret : (inner ℂ ut f).re = (formQN L N (t : ℝ) ut ut).re + ‖ut‖ ^ 2 := by
    rw [← hvt ut hut, Complex.add_re, LLFPB5_aux_E5P10_re_inner_self]
  -- the six identities at s
  have b := LLFPB5_aux_E5P10_formQN_sub_left L N (s : ℝ) s.property ut us d hut hus hdH
  have c := hvs d hdH
  have e2 := LLFPB5_aux_E5P10_formQN_sub_left L N (s : ℝ) s.property ut us ut hut hus hut
  have f1 := hvs ut hut
  have hconj := formQN_conj (L := L) (N := N) (s : ℝ) s.property d ut hdH hut
  have hq0 := (formQN_self_nonneg (L := L) (N := N) (s : ℝ) s.property d).1
  have hdd : formQN L N (s : ℝ) d d = formQN L N (s : ℝ) ut d - formQN L N (s : ℝ) us d := b
  have hdu : formQN L N (s : ℝ) d ut = formQN L N (s : ℝ) ut ut - formQN L N (s : ℝ) us ut := e2
  have hre1 : (formQN L N (s : ℝ) ut d).re = (formQN L N (s : ℝ) d ut).re := by
    rw [hconj, Complex.conj_re]
  -- real parts of the inner products
  have i1 : (inner ℂ d f).re = (inner ℂ ut f).re - (inner ℂ us f).re := by
    rw [hd, inner_sub_left, Complex.sub_re]
  have i2 : (inner ℂ d us).re = (inner ℂ ut us).re - ‖us‖ ^ 2 := by
    have := LLFPB5_aux_E5P10_re_inner_self us
    rw [hd, inner_sub_left, Complex.sub_re]
    linarith
  have i3 : (inner ℂ ut us).re = (inner ℂ us ut).re := by
    rw [← inner_conj_symm ut us, Complex.conj_re]
  have hn : ‖d‖ ^ 2 = ‖ut‖ ^ 2 - 2 * (inner ℂ ut us).re + ‖us‖ ^ 2 := by
    have := norm_sub_sq (𝕜 := ℂ) ut us
    simpa [hd] using this
  have hc := congrArg Complex.re c
  have hf1 := congrArg Complex.re f1
  rw [Complex.add_re] at hc hf1
  rw [hdd, Complex.sub_re] at hq0
  rw [hdu, Complex.sub_re] at hre1
  have hmono := LLFPB4_B5_physical_form_mono L N s t hst ut hut
  have hmax : 0 ≤ (formQN L N (s : ℝ) ut ut).re + ‖ut‖ ^ 2 - 2 * (inner ℂ ut f).re + (inner ℂ us f).re := by
    nlinarith [sq_nonneg ‖d‖]
  have hfin : (inner ℂ ut f).re ≤ (inner ℂ us f).re := by linarith
  have e3 : ∀ x : SymSec L N, (inner ℂ f x).re = (inner ℂ x f).re := fun x => by
    rw [← inner_conj_symm f x, Complex.conj_re]
  rw [e3, e3]
  exact hfin

-- B4-0013-359
-- NEW (name proposed)
-- AUX-BEGIN LLFPB4_B5_resolvent_adjoint
theorem LLFPB5_aux_E5P11_resolvent_apply (L : ℝ) [Fact (0 < L)] (N : ℕ) (t : ℝ≥0) (f : SymSec L N) :
    LLFPB4_B5_resolvent L N t f = LLFPB4_B5_resolventVector L N t f := rfl

theorem LLFPB5_aux_E5P11_symm (L : ℝ) [Fact (0 < L)] (N : ℕ) (t : ℝ≥0) (f g : SymSec L N) :
    inner ℂ (LLFPB4_B5_resolventVector L N t f) g = inner ℂ f (LLFPB4_B5_resolventVector L N t g) := by
  obtain ⟨hu, hvu⟩ := LLFPB4_B5_resolventVector_variational L N t f
  obtain ⟨hw, hvw⟩ := LLFPB4_B5_resolventVector_variational L N t g
  set u := LLFPB4_B5_resolventVector L N t f with hu_def
  set w := LLFPB4_B5_resolventVector L N t g with hw_def
  have e1 := hvu w hw
  have e2 := hvw u hu
  have hc := formQN_conj (L := L) (N := N) (t : ℝ) t.property u w hu hw
  rw [← e2, hc]
  have h1 : inner ℂ u w = (starRingEnd ℂ) (inner ℂ w u) := (inner_conj_symm u w).symm
  rw [h1, ← map_add, e1]
  exact inner_conj_symm f w
-- AUX-END
theorem LLFPB4_B5_resolvent_adjoint
    (L : ℝ) [Fact (0 < L)] (N : ℕ) (t : ℝ≥0) :
    ContinuousLinearMap.adjoint (LLFPB4_B5_resolvent L N t) =
      LLFPB4_B5_resolvent L N t := by
  have hsym : (LLFPB4_B5_resolvent L N t).IsSymmetric := fun f g =>
    LLFPB5_aux_E5P11_symm L N t f g
  have hsa : IsSelfAdjoint (LLFPB4_B5_resolvent L N t) :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 hsym
  exact (ContinuousLinearMap.star_eq_adjoint _).symm.trans hsa

-- NEW (name proposed); direct pairing form for the abstract continuation API.
theorem LLFPB4_B5_resolvent_symmetric
    (L : ℝ) [Fact (0 < L)] (N : ℕ) (t : ℝ≥0) :
    (LLFPB4_B5_resolvent L N t).IsSymmetric := by
  intro f g
  exact LLFPB5_aux_E5P11_symm L N t f g

-- B4-0013-360
-- NEW (name proposed)
theorem LLFPB4_B5_resolvent_positive
    (L : ℝ) [Fact (0 < L)] (N : ℕ) (t : ℝ≥0) (f : SymSec L N) :
    0 ≤ (inner ℂ f (LLFPB4_B5_resolvent L N t f)).re ∧
      (inner ℂ f (LLFPB4_B5_resolvent L N t f)).im = 0 := by
  obtain ⟨hu, hvu⟩ := LLFPB4_B5_resolventVector_variational L N t f
  set u := LLFPB4_B5_resolventVector L N t f with hu_def
  have h1 := hvu u hu
  have hq := formQN_self_nonneg (L := L) (N := N) (t : ℝ) t.property u
  have hre : (inner ℂ u f).re = (formQN L N (t : ℝ) u u).re + ‖u‖ ^ 2 := by
    rw [← h1, Complex.add_re, LLFPB5_aux_E5P10_re_inner_self]
  have him : (inner ℂ u f).im = 0 := by
    rw [← h1, Complex.add_im, hq.2]
    have : (inner ℂ u u).im = 0 := Complex.conj_eq_iff_im.1 (inner_conj_symm u u)
    rw [this]; simp
  have hff : inner ℂ f (LLFPB4_B5_resolvent L N t f) = (starRingEnd ℂ) (inner ℂ u f) :=
    (inner_conj_symm f u).symm
  rw [hff, Complex.conj_re, Complex.conj_im, him]
  exact ⟨by rw [hre]; exact add_nonneg hq.1 (sq_nonneg _), by simp⟩

-- B4-0013-361
-- NEW (name proposed)
theorem LLFPB4_B5_resolvent_injective
    (L : ℝ) [Fact (0 < L)] (N : ℕ) (t : ℝ≥0) :
    Function.Injective (LLFPB4_B5_resolvent L N t) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have hRf : LLFPB4_B5_resolventVector L N t f = 0 := hf
  obtain ⟨hu, hvu⟩ := LLFPB4_B5_resolventVector_variational L N t f
  rw [hRf] at hvu
  have hzero : ∀ v : SymSec L N, IsH1N L N v → inner ℂ f v = 0 := by
    intro v hv
    have := hvu v hv
    have hq : formQN L N (t : ℝ) 0 v = 0 := (hamKato L N (t : ℝ) t.property).formQ_zero_left v
    rw [hq, inner_zero_right, zero_add] at this
    have h3 : inner ℂ f v = (starRingEnd ℂ) (inner ℂ v f) := (inner_conj_symm f v).symm
    rw [h3, ← this]
    simp
  have hdense := dense_domH1 (L := L) (N := N) 0 le_rfl
  have hfun : (fun v : SymSec L N => innerSL ℂ f v) = fun _ => (0 : ℂ) :=
    Continuous.ext_on hdense (innerSL ℂ f).continuous continuous_const
      (fun v hv => by simpa using hzero v hv)
  have := congrFun hfun f
  simpa using this

-- B4-0013-362
-- NEW (name proposed)
theorem LLFPB4_B5_resolvent_opNorm_le_one
    (L : ℝ) [Fact (0 < L)] (N : ℕ) (t : ℝ≥0) :
    ‖LLFPB4_B5_resolvent L N t‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
  rw [one_mul]
  exact LLFPB4_B5_resolventVector_norm_le L N t f

-- B4-0013-363
-- NEW (name proposed)
theorem LLFPB4_B5_ham_resolvent_eigen_iff
    (L : ℝ) [Fact (0 < L)] (N : ℕ) (t : ℝ≥0)
    (u : (hamOpN L N (t : ℝ) t.property).domain)
    (lam : ℝ) (hlam : 0 ≤ lam) :
    (hamOpN L N (t : ℝ) t.property u = (lam : ℂ) • (u : SymSec L N)) ↔
      (LLFPB4_B5_resolvent L N t (u : SymSec L N) =
        ((1 + (lam : ℂ))⁻¹) • (u : SymSec L N)) := by
  have hc : (1 + (lam : ℂ)) ≠ 0 := by
    have : (0 : ℝ) < 1 + lam := by linarith
    exact_mod_cast this.ne'
  set c : ℂ := 1 + (lam : ℂ) with hcdef
  have hcl : (lam : ℂ) + 1 = c := by rw [hcdef, add_comm]
  have hRu : LLFPB4_B5_resolvent L N t (u : SymSec L N) =
      LLFPB4_B5_resolventVector L N t (u : SymSec L N) := rfl
  constructor
  · intro h
    have hsol : hamOpN L N (t : ℝ) t.property (c⁻¹ • u) +
        ((c⁻¹ • u : (hamOpN L N (t : ℝ) t.property).domain) : SymSec L N) = (u : SymSec L N) := by
      have e : hamOpN L N (t : ℝ) t.property (c⁻¹ • u) = c⁻¹ • hamOpN L N (t : ℝ) t.property u :=
        (hamOpN L N (t : ℝ) t.property).toFun.map_smul _ _
      rw [e, h, Submodule.coe_smul]
      calc c⁻¹ • ((lam : ℂ) • (u : SymSec L N)) + c⁻¹ • (u : SymSec L N)
          = c⁻¹ • (((lam : ℂ) + 1) • (u : SymSec L N)) := by rw [add_smul, one_smul, smul_add]
        _ = (u : SymSec L N) := by rw [hcl, smul_smul, inv_mul_cancel₀ hc, one_smul]
    have hu1 := (LLFPB4_B5_shifted_solution_unique L N t (u : SymSec L N)).unique
      (LLFPB5_aux_E5P10_domVec_spec L N t (u : SymSec L N)) hsol
    rw [hRu]
    unfold LLFPB4_B5_resolventVector
    rw [hu1, Submodule.coe_smul]
  · intro h
    have h' : ((LLFPB4_B5_resolventDomainVector L N t (u : SymSec L N) :
        (hamOpN L N (t : ℝ) t.property).domain) : SymSec L N) = c⁻¹ • (u : SymSec L N) := by
      rw [hRu] at h
      exact h
    have hx : LLFPB4_B5_resolventDomainVector L N t (u : SymSec L N) = c⁻¹ • u :=
      Subtype.ext (by rw [h', Submodule.coe_smul])
    have hspec := LLFPB5_aux_E5P10_domVec_spec L N t (u : SymSec L N)
    have e : hamOpN L N (t : ℝ) t.property (c⁻¹ • u) = c⁻¹ • hamOpN L N (t : ℝ) t.property u :=
      (hamOpN L N (t : ℝ) t.property).toFun.map_smul _ _
    rw [hx, e, Submodule.coe_smul, ← smul_add] at hspec
    have h2 : hamOpN L N (t : ℝ) t.property u + (u : SymSec L N) = c • (u : SymSec L N) := by
      have := congrArg (fun z => c • z) hspec
      simp only [smul_inv_smul₀ hc] at this
      exact this
    calc hamOpN L N (t : ℝ) t.property u
        = (hamOpN L N (t : ℝ) t.property u + (u : SymSec L N)) - (u : SymSec L N) := by abel
      _ = c • (u : SymSec L N) - (u : SymSec L N) := by rw [h2]
      _ = (lam : ℂ) • (u : SymSec L N) := by
          rw [hcdef, add_smul, one_smul]; abel

end LiebLiniger.FixedPeriod.Quantum
