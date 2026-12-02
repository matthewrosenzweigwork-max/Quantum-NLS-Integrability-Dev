/-
Batch005 E5 (completeness) statement skeleton, Part 15 of 16 (support-only, not rooted, no node credit).
Pieces: 0013-349, 0013-350, 0013-351, 0013-352.
`E5Statements.lean` (monolithic reference) is NOT imported: it declares the same `LLFPB4_B5_*` names as the parts.
Auxiliary lemmas must be named `LLFPB5_aux_E5P15_*` and wrapped in `-- AUX-BEGIN <name>` / `-- AUX-END` markers.
-/
import Mathlib
import LiebLiniger.FixedPeriod.Quantum.BetheOccupationLabels
import LiebLiniger.FixedPeriod.Quantum.BetheOccupationConfigurations
import LiebLiniger.FixedPeriod.Quantum.FockSpace
import LiebLiniger.FixedPeriod.Spectral.LocalizationTheorem
import LiebLiniger.FixedPeriod.Consultations.Batch004b.P1Part09
import LiebLiniger.FixedPeriod.Atomic.EXT.LLFP_EXT_BetheHamN
import LiebLiniger.FixedPeriod.Consultations.Batch005.E234Part4
import LiebLiniger.FixedPeriod.Consultations.Batch005.E5Part3
import LiebLiniger.FixedPeriod.Consultations.Batch005.E234Part4
import LiebLiniger.FixedPeriod.Consultations.Batch005.E5Part13
import LiebLiniger.FixedPeriod.Consultations.Batch005.E5Part14
import LiebLiniger.FixedPeriod.Consultations.Batch005.E5Part9
import LiebLiniger.FixedPeriod.Consultations.Batch005.E5Part10
import LiebLiniger.FixedPeriod.Consultations.Batch005.E5Part11
import LiebLiniger.FixedPeriod.Consultations.Batch005.E5Helpers
import LiebLiniger.FixedPeriod.Consultations.Batch005.E1Part5

noncomputable section
open scoped BigOperators ComplexConjugate InnerProductSpace Topology NNReal
open MeasureTheory Filter
open LiebLiniger.FixedPeriod.EXT.HamN
universe u
namespace LiebLiniger.FixedPeriod.Quantum

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

-- B4-0013-349
theorem LLFPB4_B5_bethe_family_linearIndependent
    {ι : Type*} {N : ℕ}
    (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε)
    (m : ι → Fin N → ℤ) (hm : Function.Injective m)
    (k : ι → Fin N → ℝ) (hk : ∀ i, StrictMono (k i))
    (hres : ∀ (i : ι) (a : Fin N),
      LiebLiniger.FixedPeriod.Spectral.betheResidual L ε
        (fun a => 2 * Real.pi * (m i a : ℝ) / L) (k i) a = 0) :
    LinearIndependent ℂ
      (fun i => LLFPB4_betheVec L ε (fun a => (k i a : ℂ))) := by
  exact (LLFPB4_B5_sector_family_orthonormal L ε hε m hm k hk hres).linearIndependent

-- B4-0013-351
-- NEW (names proposed)
theorem LLFPB4_B5_vacuum_continuation (L : ℝ) [Fact (0 < L)]
    (m : Fin 0 → ℤ) (hm : Monotone m) (t : ℝ) :
    LLFPB4_B5_continuationVec L m hm t =
      (zeroSymmetricSectorEquiv (volume : Measure (AddCircle L))).symm 1 := by
  classical
  have hmeq : m = (fun _ : Fin 0 => 0) := by
    funext a
    exact Fin.elim0 a
  subst m
  let μ : Measure (AddCircle L) := volume
  have hfreq :
      (fun a : Fin 0 => physicalFourierMode L ((fun _ : Fin 0 => 0) a)) =
        fun _ : Fin 0 => physicalFourierMode L 0 := by
    funext a
    exact Fin.elim0 a
  have htensor :
      mixedTensorL2 μ (fun a : Fin 0 => physicalFourierMode L 0) =
        zeroSectorConst μ 1 := by
    rw [mixedTensorL2_diagonal, pureTensorL2_zero_eq_one]
  have hcircle :
      LLFPB4_B5_freeCircle L (fun _ : Fin 0 => 0) =
        (zeroSymmetricSectorEquiv μ).symm 1 := by
    apply (zeroSymmetricSectorEquiv μ).injective
    rw [(zeroSymmetricSectorEquiv μ).apply_symm_apply]
    change zeroProductL2Equiv μ
      (zeroSymmetricSectorInclusionEquiv μ
        (LLFPB4_B5_freeCircle L (fun _ : Fin 0 => 0))) = 1
    change zeroProductL2Equiv μ
      (symmetricSectorInclusion μ 0
        (LLFPB4_B5_freeCircle L (fun _ : Fin 0 => 0))) = 1
    rw [LLFPB4_B5_freeCircle, pow_zero, one_smul, hfreq, htensor]
    change zeroProductL2Equiv μ (symmetrizeL2 μ (zeroSectorConst μ 1)) = 1
    rw [zeroProductL2Equiv_symmetrize, zeroProductL2Equiv_const]
  have hfree :
      LLFPB4_B5_freeUnitVec L (fun _ : Fin 0 => 0) =
        (zeroSymmetricSectorEquiv μ).symm 1 := by
    rw [LLFPB4_B5_freeUnitVec, hcircle]
    simp
  by_cases ht : 0 < t
  · let K : Fin 0 → ℂ := fun a =>
      (LLFPB4_B5_modeRoots L (Fact.out : 0 < L)
        (fun _ : Fin 0 => 0) (by intro a b hab; exact Fin.elim0 a) t a : ℂ)
    have hbethe := (LLFPB4_vacuum L t 0 K).1
    simpa [LLFPB4_B5_continuationVec, ht, K] using hbethe
  · simpa [LLFPB4_B5_continuationVec, ht, μ] using hfree

theorem LLFPB4_B5_vacuum_continuation_span
    (L : ℝ) [Fact (0 < L)] (t : ℝ) :
    Submodule.span ℂ
      (Set.range (fun m : {m : Fin 0 → ℤ // Monotone m} =>
        LLFPB4_B5_continuationVec L m.val m.property t)) = ⊤ := by
  classical
  let μ : Measure (AddCircle L) := volume
  let m : Fin 0 → ℤ := fun _ => 0
  have hm : Monotone m := by
    intro a
    exact Fin.elim0 a
  let v : SymmetricSector μ 0 := (zeroSymmetricSectorEquiv μ).symm 1
  have hv : v ∈ Submodule.span ℂ
      (Set.range (fun q : {q : Fin 0 → ℤ // Monotone q} =>
        LLFPB4_B5_continuationVec L q.val q.property t)) := by
    apply Submodule.subset_span
    exact ⟨⟨m, hm⟩, LLFPB4_B5_vacuum_continuation L m hm t⟩
  apply Submodule.eq_top_iff'.2
  intro w
  have hw : w = (zeroSymmetricSectorEquiv μ w) • v := by
    dsimp [v]
    calc
      w = (zeroSymmetricSectorEquiv μ).symm (zeroSymmetricSectorEquiv μ w) :=
        ((zeroSymmetricSectorEquiv μ).symm_apply_apply w).symm
      _ = (zeroSymmetricSectorEquiv μ).symm
          ((zeroSymmetricSectorEquiv μ w) • (1 : ℂ)) := by simp
      _ = (zeroSymmetricSectorEquiv μ w) •
          (zeroSymmetricSectorEquiv μ).symm 1 := by rw [map_smul]
  rw [hw]
  exact Submodule.smul_mem _ _ hv

-- B4-0013-352
-- AUX-BEGIN LLFPB5_aux_E5P15_wave_one
theorem LLFPB5_aux_E5P15_wave_one (h : ℂ) (K : Fin 1 → ℂ) (x : Fin 1 → ℝ) :
    LLFPB4_wave h K x = Complex.exp (Complex.I * (K 0 * (x 0 : ℂ))) := by
  have hs : Tuple.sort x = 1 := Subsingleton.elim _ _
  have hsort : LLFPB4_sort x = x := by
    funext i
    simp [LLFPB4_sort, hs]
  have hamp : LLFPB4_amp h K (1 : Equiv.Perm (Fin 1)) = 1 := by
    unfold LLFPB4_amp
    rw [Fintype.prod_unique]
    have : (Finset.univ.filter (fun b : Fin 1 => (default : Fin 1) < b)) = ∅ := by
      ext b; simp [Subsingleton.elim b default]
    rw [this]
    simp
  unfold LLFPB4_wave LLFPB4_chi
  rw [hsort, Fintype.sum_unique]
  have hd : (default : Equiv.Perm (Fin 1)) = 1 := Subsingleton.elim _ _
  rw [hd, hamp]
  simp
-- AUX-END

-- AUX-BEGIN LLFPB5_aux_E5P15_modeRoots_one
theorem LLFPB5_aux_E5P15_modeRoots_one (L : ℝ) (hL : 0 < L) (m : Fin 1 → ℤ)
    (hm : Monotone m) (t : ℝ) :
    LLFPB4_B5_modeRoots L hL m hm t 0 = 2 * Real.pi * (m 0 : ℝ) / L := by
  by_cases ht : 0 < t
  · obtain ⟨_, hres⟩ := LLFPB5_aux_E5P3_residual L hL m hm t ht
    have h0 := hres 0
    have he : (Finset.univ : Finset (Fin 1)).erase 0 = ∅ := by
      ext a; simp [Subsingleton.elim a 0]
    rw [he, Finset.sum_empty] at h0
    have h1 : LLFPB4_B5_modeRoots L hL m hm t 0 - LLFPB4_B5_modeFrequencies L m 0 = 0 := by
      have : L * (LLFPB4_B5_modeRoots L hL m hm t 0 - LLFPB4_B5_modeFrequencies L m 0) = 0 := by
        linarith
      exact (mul_eq_zero.mp this).resolve_left hL.ne'
    have := sub_eq_zero.mp h1
    rw [this]; rfl
  · simp [LLFPB4_B5_modeRoots, ht, LLFPB4_B5_modeFrequencies]
-- AUX-END

-- AUX-BEGIN LLFPB5_aux_E5P15_circleChi_one
theorem LLFPB5_aux_E5P15_circleChi_one (L : ℝ) [Fact (0 < L)] (m : Fin 1 → ℤ) (t : ℝ) :
    LLFPB4_circleChi L t (fun a : Fin 1 =>
      ((2 * Real.pi * (m 0 : ℝ) / L : ℝ) : ℂ)) = LLFPB4_B5_freeCircle L m := by
  apply (circleIntervalSymmetricSectorEquiv L 1).injective
  apply Subtype.ext
  apply Lp.ext
  have h1 := LLFPB5_aux_E5H_circleChi_rep L t (fun a : Fin 1 =>
      ((2 * Real.pi * (m 0 : ℝ) / L : ℝ) : ℂ))
  have h2 := physicalTransferWavefunction_ae L 1 (LLFPB4_B5_freeCircle L m)
  have h3 := LLFPB4_B5_freeCircle_representative L m
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  rw [hx1, ← hx2, hx3, LLFPB5_aux_E5P15_wave_one]
  simp [LLFPB4_B5_freeWave, Complex.ofReal_div, Complex.ofReal_mul]
-- AUX-END

theorem LLFPB4_B5_one_continuation_constant
    (L : ℝ) [Fact (0 < L)] (m : Fin 1 → ℤ)
    (hm : Monotone m) (t : ℝ) :
    LLFPB4_B5_continuationVec L m hm t =
      LLFPB4_B5_freeUnitVec L m := by
  by_cases ht : 0 < t
  · have hK : (fun a : Fin 1 => (LLFPB4_B5_modeRoots L (Fact.out : 0 < L) m hm t a : ℂ)) =
        fun a : Fin 1 => ((2 * Real.pi * (m 0 : ℝ) / L : ℝ) : ℂ) := by
      funext a
      rw [Subsingleton.elim a 0, LLFPB5_aux_E5P15_modeRoots_one]
    simp only [LLFPB4_B5_continuationVec, ht, ↓reduceDIte]
    unfold LLFPB4_betheVec LLFPB4_B5_freeUnitVec
    rw [hK, LLFPB5_aux_E5P15_circleChi_one]
  · simp [LLFPB4_B5_continuationVec, ht]

theorem LLFPB4_B5_one_continuation_dense_span
    (L : ℝ) [Fact (0 < L)] (t : ℝ) :
    (Submodule.span ℂ
      (Set.range (fun m : {m : Fin 1 → ℤ // Monotone m} =>
        LLFPB4_B5_continuationVec L m.val m.property t))).topologicalClosure = ⊤ := by
  have h : (fun m : {m : Fin 1 → ℤ // Monotone m} =>
        LLFPB4_B5_continuationVec L m.val m.property t) =
      fun m : {m : Fin 1 → ℤ // Monotone m} => LLFPB4_B5_freeUnitVec L m.val := by
    funext m
    exact LLFPB4_B5_one_continuation_constant L m.val m.property t
  rw [h]
  exact LLFPB4_B5_freeUnitVec_dense_span L

-- B4-0013-350
theorem LLFPB4_B5_bethe_sector_dense
    {N : ℕ} (hN : 1 ≤ N) (L : ℝ) [Fact (0 < L)]
    (ε : ℝ) (hε : 0 < ε) :
    (Submodule.span ℂ (Set.range
      (fun m : {m : Fin N → ℤ // Monotone m} =>
        LLFPB4_betheVec L ε (fun a =>
          (LLFPB4_B5_modeRoots L (show 0 < L from Fact.out)
            m.val m.property ε a : ℂ))))).topologicalClosure = ⊤ := by
  classical
  have hL : 0 < L := Fact.out
  by_cases hN1 : N = 1
  · subst N
    simpa [LLFPB4_B5_continuationVec, hε] using
      (LLFPB4_B5_one_continuation_dense_span L ε)
  · have hN2 : 2 ≤ N := by omega
    let T : ℝ≥0 := ⟨ε, hε.le⟩
    let ι := {m : Fin N → ℤ // Monotone m}
    let u : ι → ℝ≥0 → SymSec L N := fun q t =>
      LLFPB4_B5_continuationVec L q.val q.property (t : ℝ)
    let e : ι → ℝ≥0 → ℝ := fun q t =>
      if 0 < (t : ℝ) then
        ∑ a : Fin N, (LLFPB4_B5_modeRoots L hL q.val q.property (t : ℝ) a) ^ 2
      else LLFPB4_B5_freeEnergy L q.val
    let R : ℝ≥0 → SymSec L N →L[ℂ] SymSec L N :=
      fun t => LLFPB4_B5_resolvent L N t
    have hR : ContinuousOn R (Set.Iic T) := by
      have hC : 0 ≤ 2 * LLFPB4_B5_traceBoundConstant L N := by
        unfold LLFPB4_B5_traceBoundConstant
        apply mul_nonneg
        · positivity
        · apply mul_nonneg
          · exact div_nonneg (by positivity) hL.le
          · apply tsum_nonneg
            intro n
            apply inv_nonneg.mpr
            positivity
      let C : ℝ≥0 := ⟨2 * LLFPB4_B5_traceBoundConstant L N, hC⟩
      have hLip : LipschitzWith C
          (fun t : ℝ≥0 => LLFPB4_B5_resolvent L N t) := by
        apply LipschitzWith.of_dist_le_mul
        intro s t
        have h := LLFPB4_B5_resolvent_lipschitz L N s t
        rw [dist_comm (R s) (R t)]
        rw [dist_eq_norm (R t) (R s)]
        rw [NNReal.dist_eq]
        change ‖LLFPB4_B5_resolvent L N t - LLFPB4_B5_resolvent L N s‖ ≤
          2 * LLFPB4_B5_traceBoundConstant L N * |(s : ℝ) - (t : ℝ)|
        simpa [abs_sub_comm] using h
      exact hLip.continuous.continuousOn
    have hc : ∀ t ≤ T, IsCompactOperator (R t) := by
      intro t ht
      simpa [R] using LLFPB4_B5_resolvent_compact L N t
    have hs : ∀ t ≤ T, (R t).IsSymmetric := by
      intro t ht
      simpa [R] using LLFPB4_B5_resolvent_symmetric L N t
    have hp : ∀ t ≤ T, ∀ x : SymSec L N,
        0 ≤ (inner ℂ x (R t x)).re := by
      intro t ht x
      exact (LLFPB4_B5_resolvent_positive L N t x).1
    have hi : ∀ t ≤ T, Function.Injective (R t) := by
      intro t ht
      simpa [R] using LLFPB4_B5_resolvent_injective L N t
    have hn : ∀ t ≤ T, ‖R t‖ ≤ 1 := by
      intro t ht
      simpa [R] using LLFPB4_B5_resolvent_opNorm_le_one L N t
    have ho : ∀ s ≤ T, ∀ t ≤ T, s ≤ t → ∀ x : SymSec L N,
        (inner ℂ x (R t x)).re ≤ (inner ℂ x (R s x)).re := by
      intro s hs t ht hst x
      simpa [R] using LLFPB4_B5_resolvent_order_reverse L N s t hst x
    have hinf : ¬ FiniteDimensional ℂ (SymSec L N) :=
      LLFPB4_B5_sector_not_finiteDimensional N (by omega) L
    have hu : ∀ q : ι, ContinuousOn (u q) (Set.Iic T) := by
      intro q
      exact LLFPB5_aux_E5H_continuousOn_nnreal_of_pos_and_limit'
        (LLFPB4_B5_continuationVec L q.val q.property)
        (LLFPB4_B5_freeUnitVec L q.val) T
        (LLFPB4_B5_continuationVec_zero L q.val q.property)
        (LLFPB4_B5_continuationVec_continuousOn_pos L q.val q.property)
        (LLFPB4_B5_continuationVec_tendsto_zero hN2 L q.val q.property)
    have hON : ∀ t ≤ T, Orthonormal ℂ (fun q : ι => u q t) := by
      intro t ht
      by_cases ht0 : (t : ℝ) = 0
      · have ht' : t = 0 := Subtype.ext ht0
        subst t
        simpa [u, LLFPB4_B5_continuationVec_zero] using
          (LLFPB4_B5_freeUnitVec_orthonormal (N := N) L)
      · have htpos : 0 < (t : ℝ) := by
          apply lt_of_le_of_ne t.property
          exact fun h => ht0 h.symm
        have horth := LLFPB4_B5_sector_family_orthonormal
          (ι := ι) L (t : ℝ) htpos
          (fun q : ι => q.val) Subtype.val_injective
          (fun q => LLFPB4_B5_modeRoots L hL q.val q.property (t : ℝ))
          (fun q => (LLFPB4_B5_modeRoots_spec L hL q.val q.property
            (t : ℝ) htpos).1)
          (fun q a => (LLFPB5_aux_E5P3_residual L hL q.val q.property
            (t : ℝ) htpos).2 a)
        have hEq : (fun q : ι => u q t) = fun q : ι =>
            LLFPB4_betheVec L (t : ℝ) (fun a =>
              (LLFPB4_B5_modeRoots L hL q.val q.property (t : ℝ) a : ℂ)) := by
          funext q
          change LLFPB4_B5_continuationVec L q.val q.property (t : ℝ) = _
          unfold LLFPB4_B5_continuationVec
          rw [dif_pos htpos]
        rw [hEq]
        exact horth
    have he0 : ∀ t ≤ T, ∀ q : ι, 0 ≤ e q t := by
      intro t ht q
      simp only [e]
      split_ifs with htpos
      · exact Finset.sum_nonneg fun a _ => sq_nonneg _
      · simpa [LLFPB4_B5_freeEnergy] using
          (Finset.sum_nonneg fun a _ => sq_nonneg
            (LLFPB4_B5_modeFrequencies L q.val a))
    have he : ∀ t ≤ T, ∀ q : ι,
        R t (u q t) = ((1 + (e q t : ℂ))⁻¹) • u q t := by
      intro t ht q
      by_cases ht0 : (t : ℝ) = 0
      · have ht' : t = 0 := Subtype.ext ht0
        subst t
        have hfree := LLFPB4_B5_freeUnitVec_ham_zero L q.val
        have henergy : 0 ≤ LLFPB4_B5_freeEnergy L q.val :=
          Finset.sum_nonneg fun a _ => sq_nonneg _
        have hres := (LLFPB4_B5_ham_resolvent_eigen_iff L N 0
          ⟨LLFPB4_B5_freeUnitVec L q.val,
            LLFPB4_B5_freeUnitVec_domain_zero L q.val⟩
          (LLFPB4_B5_freeEnergy L q.val) henergy).1 hfree
        simpa [u, e, R, LLFPB4_B5_continuationVec_zero] using hres
      · have htpos : 0 < (t : ℝ) := by
          apply lt_of_le_of_ne t.property
          exact fun h => ht0 h.symm
        let k : Fin N → ℝ :=
          LLFPB4_B5_modeRoots L hL q.val q.property (t : ℝ)
        have hspec := LLFPB4_B5_modeRoots_spec L hL q.val q.property
          (t : ℝ) htpos
        have hI : BetheQuantumParity (betheQuantumOfIntegerLabels q.val) ∧
            StrictMono (betheQuantumOfIntegerLabels q.val) :=
          (bethe_strict_quantum_labels_iff_integer_occupations _).2
            ⟨q.val, q.property, rfl⟩
        have hB : LLFPB4_B5_BetheEq L (t : ℝ) k := by
          have h := LLFPB5_aux_E5H_betheEq_of_logBethe L (t : ℝ) hL htpos
            (betheQuantumOfIntegerLabels q.val) hI k hspec.1 hspec.2
          simpa [LLFPB4_B5_BetheEq, k] using h
        have hham := LLFPB4_B5_betheVec_hamiltonian L (t : ℝ) htpos k hB
        have heig := hham.2 hham.1
        have henergy : 0 ≤ ∑ a : Fin N, k a ^ 2 :=
          Finset.sum_nonneg fun a _ => sq_nonneg _
        have hres := (LLFPB4_B5_ham_resolvent_eigen_iff L N t
          ⟨LLFPB4_betheVec L (t : ℝ) (fun a => (k a : ℂ)), hham.1⟩
          (∑ a : Fin N, k a ^ 2) henergy).1 heig
        have hEq : u q t = LLFPB4_betheVec L (t : ℝ) (fun a => (k a : ℂ)) := by
          change LLFPB4_B5_continuationVec L q.val q.property (t : ℝ) = _
          unfold LLFPB4_B5_continuationVec
          rw [dif_pos htpos]
        rw [hEq]
        change LLFPB4_B5_resolvent L N t
          (LLFPB4_betheVec L (t : ℝ) (fun a => (k a : ℂ))) = _
        change LLFPB4_B5_resolvent L N t
          (LLFPB4_betheVec L (t : ℝ) (fun a => (k a : ℂ))) =
          ((1 + (if 0 < (t : ℝ) then
            ∑ a : Fin N, (LLFPB4_B5_modeRoots L hL q.val q.property
              (t : ℝ) a) ^ 2 else LLFPB4_B5_freeEnergy L q.val : ℝ) : ℂ)⁻¹) •
            LLFPB4_betheVec L (t : ℝ) (fun a => (k a : ℂ))
        rw [if_pos htpos]
        simpa [k] using hres
    have hcomplete0 :
        (Submodule.span ℂ (Set.range (fun q : ι => u q 0))).topologicalClosure = ⊤ := by
      simpa [u, LLFPB4_B5_continuationVec_zero] using
        (LLFPB4_B5_freeUnitVec_dense_span (N := N) L)
    have hcont := LLFPB4_B5_norm_resolvent_continuation T R u e hinf hR hc hs hp hi hn ho
      hu hON he0 he hcomplete0
    have hfinal := hcont T le_rfl
    have hEq : (fun q : ι => u q T) = fun q : ι =>
        LLFPB4_betheVec L ε (fun a =>
          (LLFPB4_B5_modeRoots L hL q.val q.property ε a : ℂ)) := by
      funext q
      change LLFPB4_B5_continuationVec L q.val q.property (T : ℝ) = _
      have hTc : (T : ℝ) = ε := rfl
      rw [hTc]
      unfold LLFPB4_B5_continuationVec
      rw [dif_pos hε]
    rw [hEq] at hfinal
    simpa [show 0 < L from Fact.out] using hfinal

end LiebLiniger.FixedPeriod.Quantum
