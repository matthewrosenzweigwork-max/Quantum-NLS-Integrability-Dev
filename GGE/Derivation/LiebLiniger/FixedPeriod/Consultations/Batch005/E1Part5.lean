/-
Batch005 E1, Part 5 of 5 (support-only, not rooted, no node credit). Status: ALL TEN HEADS PROVED (328, 335 via `E1Bridges.lean` from the Part 3 heads 325, 332, 348; 336-343 as before); standard axioms only.
Pieces: B4-0012-328, B4-0012-335, B4-0012-336, B4-0012-337, B4-0012-338, B4-0012-339, B4-0012-340, B4-0012-341, B4-0012-342, B4-0012-343.
`E1Statements.lean` (monolithic reference) is NOT imported: it declares the same `LLFPB4_B5_*` names as the parts.
Auxiliary lemmas must be named `LLFPB5_aux_E1P5_*` and lie between `-- AUX-BEGIN` / `-- AUX-END` lines.
-/
import Mathlib
import LiebLiniger.FixedPeriod.Consultations.Batch004b.P1Part09
import LiebLiniger.FixedPeriod.Atomic.EXT.LLFP_EXT_BetheHamNRestrictForm
import LiebLiniger.FixedPeriod.Atomic.EXT.LLFP_EXT_BetheHamNBridge
import LiebLiniger.FixedPeriod.Atomic.EXT.LLFP_EXT_BetheChiSector
import LiebLiniger.FixedPeriod.Atomic.EXT.LLFP_EXT_BetheChiNorm
import LiebLiniger.FixedPeriod.Consultations.Batch005.E1Part2
import LiebLiniger.FixedPeriod.Consultations.Batch005.E1Part3
import LiebLiniger.FixedPeriod.Consultations.Batch005.E1Part4
import LiebLiniger.FixedPeriod.Consultations.Batch005.E1Bridges

noncomputable section
open scoped BigOperators ComplexConjugate InnerProductSpace NNReal
open MeasureTheory
open LiebLiniger.FixedPeriod.EXT
namespace LiebLiniger.FixedPeriod.Quantum

-- B4-0012-328
theorem LLFPB4_B5_circleChi_H1
    {N : ℕ} (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε)
    (k : Fin N → ℝ) (hB : LLFPB4_B5_BetheEq L ε k) :
    HamN.IsH1N L N (LLFPB4_circleChi L ε (fun j => (k j : ℂ))) := by
  exact LLFPB5_E1B_328_of_325 L ε hε k hB
    (fun p φ Dφ hφ hDφ hdφ hperiod =>
      LLFPB4_B5_box_first_derivative_ibp L ε Fact.out hε k hB p φ Dφ hφ hDφ hdφ hperiod)

-- B4-0012-335
-- NEW: accepted Fourier-cube truncation, packaged in the existing symmetric sector.
def LLFPB4_B5_truncSec {N : ℕ} (L : ℝ) [Fact (0 < L)]
    (v : HamN.SymSec L N) (n : ℕ) : HamN.SymSec L N :=
  ⟨HamN.truncN v n, HamN.truncN_mem v n⟩
theorem LLFPB4_B5_form_identity_trunc_test
    {N : ℕ} (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε)
    (k : Fin N → ℝ) (hB : LLFPB4_B5_BetheEq L ε k)
    (v : HamN.SymSec L N) (n : ℕ) :
    HamN.formQN L N ε (LLFPB4_circleChi L ε (fun j => (k j : ℂ)))
        (LLFPB4_B5_truncSec L v n) =
      ⟪LLFPB4_B5_truncSec L v n,
        ((∑ a, k a ^ 2 : ℝ) : ℂ) • LLFPB4_circleChi L ε (fun j => (k j : ℂ))⟫_ℂ := by
  exact LLFPB5_E1B_335_of_325_332_348 L ε hε k hB
    (fun p φ Dφ hφ hDφ hdφ hperiod =>
      LLFPB4_B5_box_first_derivative_ibp L ε Fact.out hε k hB p φ Dφ hφ hDφ hdφ hperiod)
    (fun n α β hαβ h K φ Dφ hφ hDφ hdφ =>
      LLFPB4_B5_chamber_second_ibp n α β hαβ h K φ Dφ hφ hDφ hdφ)
    (fun n L hL G hG => LLFPB4_B5_internal_face_integral_partition n L hL G hG)
    v n (LLFPB4_B5_truncSec L v n) rfl

-- B4-0012-336
theorem LLFPB4_B5_H1_truncation_convergence
    {N : ℕ} (L : ℝ) [Fact (0 < L)] (v : HamN.SymSec L N)
    (hv : HamN.IsH1N L N v) :
    (∀ n : ℕ, HamN.IsH1N L N (LLFPB4_B5_truncSec L v n)) ∧
    Filter.Tendsto
      (fun n => HamN.h1NormSqN L N (v - LLFPB4_B5_truncSec L v n))
      Filter.atTop (nhds 0) := by
  have hcoef : ∀ (n : ℕ) (m : Fin N → ℤ), HamN.coefSec L N (LLFPB4_B5_truncSec L v n) m =
      if m ∈ HamN.boxN N n then HamN.coefSec L N v m else 0 := by
    intro n m
    show (HamN.fourierBasisN L N).repr (HamN.truncN v n) m = _
    rw [HamN.repr_truncN]
    rfl
  have hsub : ∀ (n : ℕ) (m : Fin N → ℤ), HamN.coefSec L N (v - LLFPB4_B5_truncSec L v n) m =
      if m ∈ HamN.boxN N n then 0 else HamN.coefSec L N v m := by
    intro n m
    have : HamN.coefSec L N (v - LLFPB4_B5_truncSec L v n) m =
        HamN.coefSec L N v m - HamN.coefSec L N (LLFPB4_B5_truncSec L v n) m := by
      unfold HamN.coefSec
      rw [map_sub]
      rfl
    rw [this, hcoef]
    by_cases hm : m ∈ HamN.boxN N n <;> simp [hm]
  refine ⟨fun n => ?_, ?_⟩
  · unfold HamN.IsH1N
    refine summable_of_ne_finset_zero (s := HamN.boxN N n) fun m hm => ?_
    rw [hcoef, if_neg hm]
    simp
  · set g : (Fin N → ℤ) → ℝ := fun m => (1 + HamN.wtN L N m) * ‖HamN.coefSec L N v m‖ ^ 2 with hg
    have hgs : Summable g := by
      have h1 : Summable fun m => ‖HamN.coefSec L N v m‖ ^ 2 := HamN.summable_sq_Ell2 (HamN.cSector L N v)
      have : g = fun m => ‖HamN.coefSec L N v m‖ ^ 2 + HamN.wtN L N m * ‖HamN.coefSec L N v m‖ ^ 2 := by
        funext m; simp only [hg]; ring
      rw [this]
      exact h1.add hv
    have hexp : ∀ n, HamN.h1NormSqN L N (v - LLFPB4_B5_truncSec L v n) =
        ∑' m, g m - ∑ m ∈ HamN.boxN N n, g m := by
      intro n
      unfold HamN.h1NormSqN
      have h1 : ∀ m, (1 + HamN.wtN L N m) * ‖HamN.coefSec L N (v - LLFPB4_B5_truncSec L v n) m‖ ^ 2 =
          (((HamN.boxN N n : Finset (Fin N → ℤ)) : Set (Fin N → ℤ))ᶜ).indicator g m := by
        intro m
        rw [hsub]
        by_cases hm : m ∈ HamN.boxN N n <;> simp [hm, hg, Set.indicator]
      simp_rw [h1]
      rw [← tsum_subtype (((HamN.boxN N n : Finset (Fin N → ℤ)) : Set (Fin N → ℤ))ᶜ) g]
      have h2 := hgs.sum_add_tsum_compl (s := HamN.boxN N n)
      linarith
    have hb := Filter.tendsto_atTop_finset_of_monotone (HamN.boxN_mono N) (HamN.exists_mem_boxN N)
    have hlim : Filter.Tendsto (fun n => ∑ m ∈ HamN.boxN N n, g m) Filter.atTop (nhds (∑' m, g m)) :=
      (hgs.hasSum.comp hb)
    simp_rw [hexp]
    simpa using (tendsto_const_nhds (x := ∑' m, g m)).sub hlim

-- B4-0012-337
theorem LLFPB4_B5_extend_form_identity
    {N : ℕ} (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 ≤ ε)
    (u : HamN.SymSec L N) (hu : HamN.IsH1N L N u) (E : ℂ)
    (hfinite : ∀ (v : HamN.SymSec L N) (n : ℕ),
      HamN.formQN L N ε u (LLFPB4_B5_truncSec L v n) =
        ⟪LLFPB4_B5_truncSec L v n, E • u⟫_ℂ) :
    ∀ v : HamN.SymSec L N, HamN.IsH1N L N v →
      HamN.formQN L N ε u v = ⟪v, E • u⟫_ℂ := by
  intro v hv
  obtain ⟨hw, hconv⟩ := LLFPB4_B5_H1_truncation_convergence L v hv
  set D := HamN.hamKato L N ε hε with hD
  let U : D.domH1 := ⟨u, hu⟩
  let V : D.domH1 := ⟨v, hv⟩
  let W : ℕ → D.domH1 := fun n => ⟨LLFPB4_B5_truncSec L v n, hw n⟩
  have hq : ∀ x : D.domH1, HamN.formQN L N ε u (x : HamN.SymSec L N) =
      ⟪D.xi x, D.xi U⟫_ℂ + ∑ j, (D.c j : ℂ) * ⟪D.Tt j (D.xi x), D.Tt j (D.xi U)⟫_ℂ -
        ⟪(x : HamN.SymSec L N), u⟫_ℂ := by
    intro x
    have h := D.formQ_add_inner U x
    have e : D.formQ (U : HamN.SymSec L N) (x : HamN.SymSec L N) =
        HamN.formQN L N ε u (x : HamN.SymSec L N) := rfl
    rw [e] at h
    linear_combination h
  -- ξ_{W n} → ξ_V
  have hxi : Filter.Tendsto (fun n => D.xi (W n)) Filter.atTop (nhds (D.xi V)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm : ∀ n, ‖D.xi (W n) - D.xi V‖ =
        Real.sqrt (HamN.h1NormSqN L N (v - LLFPB4_B5_truncSec L v n)) := by
      intro n
      have hsub : D.xi (W n) - D.xi V = - D.xi (⟨v - LLFPB4_B5_truncSec L v n,
          Submodule.sub_mem _ hv (hw n)⟩ : D.domH1) := by
        have := D.xi_add (⟨v - LLFPB4_B5_truncSec L v n, Submodule.sub_mem _ hv (hw n)⟩ : D.domH1)
          (W n)
        have e : (⟨v - LLFPB4_B5_truncSec L v n, Submodule.sub_mem _ hv (hw n)⟩ + W n : D.domH1) = V :=
          Subtype.ext (sub_add_cancel _ _)
        rw [e] at this
        rw [this]; abel
      rw [hsub, norm_neg, ← Real.sqrt_sq (norm_nonneg _)]
      congr 1
      exact ((D.norm_sq_xi ⟨v - LLFPB4_B5_truncSec L v n, Submodule.sub_mem _ hv (hw n)⟩).symm ▸ rfl)
    simp_rw [hnorm]
    have := (Real.continuous_sqrt.tendsto 0).comp hconv
    rw [Real.sqrt_zero] at this
    exact this
  -- W n → v in L²
  have hL2 : Filter.Tendsto (fun n => (W n : HamN.SymSec L N)) Filter.atTop (nhds v) :=
    tendsto_subtype_rng.2 (HamN.truncN_tendsto v)
  have hlim1 : Filter.Tendsto (fun n => HamN.formQN L N ε u (W n : HamN.SymSec L N)) Filter.atTop
      (nhds (HamN.formQN L N ε u v)) := by
    have e1 : ∀ n, HamN.formQN L N ε u (W n : HamN.SymSec L N) = _ := fun n => hq (W n)
    have e2 : HamN.formQN L N ε u v = _ := hq V
    simp_rw [e1]
    rw [e2]
    refine Filter.Tendsto.sub (Filter.Tendsto.add (hxi.inner tendsto_const_nhds) ?_)
      (hL2.inner tendsto_const_nhds)
    exact tendsto_finsetSum _ fun j _ => Filter.Tendsto.const_mul _
      (((D.Tt j).continuous.tendsto _ |>.comp hxi).inner tendsto_const_nhds)
  have hlim2 : Filter.Tendsto (fun n => ⟪(W n : HamN.SymSec L N), E • u⟫_ℂ) Filter.atTop
      (nhds ⟪v, E • u⟫_ℂ) := hL2.inner tendsto_const_nhds
  have hfin : ∀ n, HamN.formQN L N ε u (W n : HamN.SymSec L N) = ⟪(W n : HamN.SymSec L N), E • u⟫_ℂ :=
    fun n => hfinite v n
  simp_rw [hfin] at hlim1
  exact tendsto_nhds_unique hlim1 hlim2

-- B4-0012-338
theorem LLFPB4_B5_circleChi_inKato
    {N : ℕ} (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε)
    (k : Fin N → ℝ) (hB : LLFPB4_B5_BetheEq L ε k) :
    HamN.InKatoDomainN L N ε (LLFPB4_circleChi L ε (fun j => (k j : ℂ))) := by
  have hH1 := LLFPB4_B5_circleChi_H1 L ε hε k hB
  have hall := LLFPB4_B5_extend_form_identity L ε hε.le
    (LLFPB4_circleChi L ε (fun j => (k j : ℂ))) hH1 ((∑ a, k a ^ 2 : ℝ) : ℂ)
    (fun v n => LLFPB4_B5_form_identity_trunc_test L ε hε k hB v n)
  exact ⟨hH1, _, hall⟩

-- B4-0012-339
theorem LLFPB4_B5_circleChi_hamiltonian
    {N : ℕ} (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε)
    (k : Fin N → ℝ) (hB : LLFPB4_B5_BetheEq L ε k)
    (hu : LLFPB4_circleChi L ε (fun j => (k j : ℂ)) ∈
      (HamN.hamOpN L N ε (le_of_lt hε)).domain) :
    HamN.hamOpN L N ε (le_of_lt hε)
        ⟨LLFPB4_circleChi L ε (fun j => (k j : ℂ)), hu⟩ =
      ((∑ a, k a ^ 2 : ℝ) : ℂ) • LLFPB4_circleChi L ε (fun j => (k j : ℂ)) := by
  have hH1 := LLFPB4_B5_circleChi_H1 L ε hε k hB
  have hall := LLFPB4_B5_extend_form_identity L ε hε.le
    (LLFPB4_circleChi L ε (fun j => (k j : ℂ))) hH1 ((∑ a, k a ^ 2 : ℝ) : ℂ)
    (fun v n => LLFPB4_B5_form_identity_trunc_test L ε hε k hB v n)
  exact (HamN.hamOpN_eq_iff_form (L := L) (N := N) ε hε.le _ _).2 hall

-- B4-0012-340
theorem LLFPB4_B5_betheVec_hamiltonian
    {N : ℕ} (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε)
    (k : Fin N → ℝ) (hB : LLFPB4_B5_BetheEq L ε k) :
    (LLFPB4_betheVec L ε (fun j => (k j : ℂ))) ∈
      (HamN.hamOpN L N ε (le_of_lt hε)).domain ∧
    ∀ hu : LLFPB4_betheVec L ε (fun j => (k j : ℂ)) ∈
      (HamN.hamOpN L N ε (le_of_lt hε)).domain,
      HamN.hamOpN L N ε (le_of_lt hε)
          ⟨LLFPB4_betheVec L ε (fun j => (k j : ℂ)), hu⟩ =
        ((∑ a, k a ^ 2 : ℝ) : ℂ) • LLFPB4_betheVec L ε (fun j => (k j : ℂ)) := by
  have hdomU : LLFPB4_circleChi L ε (fun j => (k j : ℂ)) ∈
      (HamN.hamOpN L N ε (le_of_lt hε)).domain :=
    (HamN.kato_iff_domainN (L := L) (N := N) ε hε.le _).1 (LLFPB4_B5_circleChi_inKato L ε hε k hB)
  have hdomV : LLFPB4_betheVec L ε (fun j => (k j : ℂ)) ∈
      (HamN.hamOpN L N ε (le_of_lt hε)).domain := by
    unfold LLFPB4_betheVec
    exact Submodule.smul_mem _ _ hdomU
  refine ⟨hdomV, fun hu => ?_⟩
  have hsm : (⟨LLFPB4_betheVec L ε (fun j => (k j : ℂ)), hu⟩ :
      (HamN.hamOpN L N ε (le_of_lt hε)).domain) =
      (((‖LLFPB4_circleChi L ε (fun j => (k j : ℂ))‖ : ℝ) : ℂ)⁻¹) •
        (⟨LLFPB4_circleChi L ε (fun j => (k j : ℂ)), hdomU⟩ :
          (HamN.hamOpN L N ε (le_of_lt hε)).domain) := rfl
  rw [hsm, LinearPMap.map_smul, LLFPB4_B5_circleChi_hamiltonian L ε hε k hB hdomU]
  unfold LLFPB4_betheVec
  rw [smul_comm]

-- B4-0012-341
theorem LLFPB4_B5_vacuum_hamiltonian
    (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 ≤ ε) :
    (LLFPB4_betheVec L ε (fun a : Fin 0 => Fin.elim0 a), 0) ∈
      (HamN.hamOpN L 0 ε hε).graph := by
  have hform : ∀ u v : HamN.SymSec L 0, HamN.formQN L 0 ε u v = 0 := by
    intro u v
    unfold HamN.formQN
    have h1 : ∀ m : Fin 0 → ℤ, (HamN.wtN L 0 m : ℂ) = 0 := by
      intro m; simp [HamN.wtN]
    simp [h1]
  have hH1 : ∀ u : HamN.SymSec L 0, HamN.IsH1N L 0 u := by
    intro u
    unfold HamN.IsH1N
    have h1 : ∀ m : Fin 0 → ℤ, HamN.wtN L 0 m = 0 := by
      intro m; simp [HamN.wtN]
    simp only [h1, zero_mul]
    exact summable_zero
  set ψ : HamN.SymSec L 0 := LLFPB4_betheVec L ε (fun a : Fin 0 => Fin.elim0 a) with hψ
  have hdom : ψ ∈ (HamN.hamOpN L 0 ε hε).domain :=
    (HamN.kato_iff_domainN (L := L) (N := 0) ε hε ψ).1
      ⟨hH1 ψ, 0, fun v _ => by rw [hform]; simp⟩
  have hact : HamN.hamOpN L 0 ε hε ⟨ψ, hdom⟩ = 0 := by
    rw [HamN.hamOpN_eq_iff_form]
    intro v _
    rw [hform]; simp
  rw [LinearPMap.mem_graph_iff]
  exact ⟨⟨ψ, hdom⟩, by simp [hact]⟩

-- B4-0012-342
theorem LLFPB4_B5_one_particle_hamiltonian
    (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε) (m : ℤ) :
    let K : Fin 1 → ℂ := fun _ => ((2 * Real.pi * (m : ℝ) / L : ℝ) : ℂ)
    let ψ := LLFPB4_betheVec L ε K
    (ψ, (((2 * Real.pi * (m : ℝ) / L) ^ 2 : ℝ) : ℂ) • ψ) ∈
      (HamN.hamOpN L 1 ε (le_of_lt hε)).graph := by
  intro K ψ
  have hL : (L : ℂ) ≠ 0 := by
    have : (0 : ℝ) < L := Fact.out
    exact_mod_cast this.ne'
  have hB : LLFPB4_B5_BetheEq L ε (fun _ : Fin 1 => 2 * Real.pi * (m : ℝ) / L) := by
    intro j
    have hj : Finset.univ.erase j = (∅ : Finset (Fin 1)) := by
      ext a
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.notMem_empty, iff_false]
      intro h
      exact h (Subsingleton.elim a j)
    rw [hj, Finset.prod_empty]
    have : Complex.I * ((2 * Real.pi * (m : ℝ) / L : ℝ) : ℂ) * (L : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      field_simp
    rw [this]
    exact Complex.exp_int_mul_two_pi_mul_I m
  obtain ⟨hdom, hact⟩ := LLFPB4_B5_betheVec_hamiltonian L ε hε
    (fun _ : Fin 1 => 2 * Real.pi * (m : ℝ) / L) hB
  rw [LinearPMap.mem_graph_iff]
  refine ⟨⟨_, hdom⟩, ?_⟩
  have := hact hdom
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at this
  exact ⟨rfl, this⟩

-- B4-0012-343
theorem LLFPB4_B5_two_particle_physical_crosscheck
    (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε)
    (k : Fin 2 → ℝ) (hB : LLFPB4_B5_BetheEq L ε k) :
    let K : Fin 2 → ℂ := fun j => (k j : ℂ)
    let ψ := LLFPB4_betheVec L ε K
    BetheChi.betheNormalizedCircleSector L ε K = ψ ∧
    (HamN.finToTwo L (ψ : ProductL2 (volume : Measure (AddCircle L)) (Fin 2)),
      HamN.finToTwo L
        ((((k 0 ^ 2 + k 1 ^ 2 : ℝ) : ℂ) • ψ) :
          ProductL2 (volume : Measure (AddCircle L)) (Fin 2))) ∈
        (LiebLiniger.FixedPeriod.A002.hamOp L ε).graph := by
  intro K ψ
  refine ⟨(LLFPB4_B5_circle_normalized_exact L ε K).2, ?_⟩
  obtain ⟨hdom, hact⟩ := LLFPB4_B5_betheVec_hamiltonian L ε hε k hB
  have hmem : (ψ, (((k 0 ^ 2 + k 1 ^ 2 : ℝ) : ℂ)) • ψ) ∈ (HamN.hamOpN L 2 ε hε.le).graph := by
    rw [LinearPMap.mem_graph_iff]
    refine ⟨⟨_, hdom⟩, ⟨rfl, ?_⟩⟩
    have := hact hdom
    simpa [Fin.sum_univ_two] using this
  exact (HamN.hamOpN_two_graph L ε hε.le ψ _).1 hmem


end LiebLiniger.FixedPeriod.Quantum
