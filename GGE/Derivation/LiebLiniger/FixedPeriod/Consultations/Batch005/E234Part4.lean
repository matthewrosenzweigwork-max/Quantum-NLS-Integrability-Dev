/-
Batch005 E2/E3/E4 statement skeleton, Part 4 of 4 (support-only, not rooted, no node credit).
Pieces: 0015-211, 0015-212, 0015-213, 0015-214, 0015-215, 0015-216, 0015-217, 0015-218.
`E234Statements.lean` (monolithic reference) is NOT imported: it declares the same `LLFPB4_B5_*` names as the parts.
Auxiliary lemmas must be named `LLFPB5_aux_P4_*`.
-/
import Mathlib
import LiebLiniger.FixedPeriod.Quantum.BetheOccupationLabels
import LiebLiniger.FixedPeriod.Quantum.FockSpace
import LiebLiniger.FixedPeriod.Spectral.LocalizationTheorem
import LiebLiniger.FixedPeriod.Consultations.Batch004b.P1Part08
import LiebLiniger.FixedPeriod.Consultations.Batch004b.P1Part09
import LiebLiniger.FixedPeriod.Atomic.Q1.LLFP_Q1_018SupportAdjoint
import LiebLiniger.FixedPeriod.Consultations.Batch005.E234Part3

noncomputable section
open scoped BigOperators ComplexConjugate InnerProductSpace
open MeasureTheory Filter
namespace LiebLiniger.FixedPeriod.Quantum

-- B4-0015-211
-- NEW (name proposed)
noncomputable def LLFPB4_B5_rootIndexMap {N : ℕ}
    (k l : Fin N → ℝ)
    (hmem : ∀ a : Fin N, ∃ b : Fin N, k a = l b) : Fin N → Fin N :=
  fun a => Classical.choose (hmem a)

-- NEW (name proposed)
theorem LLFPB4_B5_ordered_tuple_recovery {N : ℕ}
    (k l : Fin N → ℝ) (hk : StrictMono k) (hl : StrictMono l)
    (hmem : ∀ a : Fin N, ∃ b : Fin N, k a = l b) :
    k = l := by
  classical
  have hcard : (Finset.univ.image l).card = N := by
    rw [Finset.card_image_of_injective _ hl.injective]
    simp
  have hks : ∀ a, k a ∈ Finset.univ.image l := fun a => by
    obtain ⟨b, hb⟩ := hmem a
    exact Finset.mem_image.2 ⟨b, Finset.mem_univ _, hb.symm⟩
  have hls : ∀ a, l a ∈ Finset.univ.image l := fun a =>
    Finset.mem_image.2 ⟨a, Finset.mem_univ _, rfl⟩
  exact (Finset.orderEmbOfFin_unique hcard hks hk).trans
    (Finset.orderEmbOfFin_unique hcard hls hl).symm

-- B4-0015-212
-- NEW (name proposed)
theorem LLFPB4_B5_transfer_scalar_separates {N M : ℕ}
    (L ε : ℝ) (hL : 0 < L) (hε : 0 < ε)
    (k : Fin N → ℝ) (l : Fin M → ℝ)
    (hk : StrictMono k) (hl : StrictMono l)
    (heq : ∀ y : ℝ, 0 < y →
      LLFPB4_eigenvalue L ε (fun a => (k a : ℂ))
          (Complex.I * (y : ℂ)) =
        LLFPB4_eigenvalue L ε (fun a => (l a : ℂ))
          (Complex.I * (y : ℂ))) :
    ∃ hNM : N = M, ∀ a : Fin N, k a = l (Fin.cast hNM a) := by
  have hid := LLFPB4_B5_extract_shift_identity L ε hL k l heq
  have hIε : Complex.I * (ε : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hε.ne')
  have hNM : N = M := LLFPB4_B5_shiftCross_degree_eq k l _ hIε hid
  subst hNM
  refine ⟨rfl, ?_⟩
  have hmem := LLFPB4_B5_shiftCross_root_membership ε hε k l hid
  have hkl := LLFPB4_B5_ordered_tuple_recovery k l hk hl hmem
  intro a
  exact congrFun hkl a

-- B4-0015-213
-- NEW (name proposed)
theorem LLFPB4_B5_residual_label_recovery {N : ℕ}
    (L ε : ℝ) (hL : L ≠ 0)
    (p q k : Fin N → ℝ)
    (hp : ∀ a : Fin N,
      LiebLiniger.FixedPeriod.Spectral.betheResidual L ε p k a = 0)
    (hq : ∀ a : Fin N,
      LiebLiniger.FixedPeriod.Spectral.betheResidual L ε q k a = 0) :
    p = q := by
  funext a
  have h1 := hp a
  have h2 := hq a
  simp only [LiebLiniger.FixedPeriod.Spectral.betheResidual] at h1 h2
  have h3 : L * (p a - q a) = 0 := by linear_combination h2 - h1
  have h4 := (mul_eq_zero.mp h3).resolve_left hL
  linarith

-- B4-0015-214
-- NEW (name proposed)
theorem LLFPB4_B5_integer_label_recovery {N : ℕ}
    (L ε : ℝ) (hL : L ≠ 0)
    (m n : Fin N → ℤ) (k : Fin N → ℝ)
    (hm : ∀ a : Fin N,
      LiebLiniger.FixedPeriod.Spectral.betheResidual L ε
        (fun a => 2 * Real.pi * (m a : ℝ) / L) k a = 0)
    (hn : ∀ a : Fin N,
      LiebLiniger.FixedPeriod.Spectral.betheResidual L ε
        (fun a => 2 * Real.pi * (n a : ℝ) / L) k a = 0) :
    m = n := by
  have h := LLFPB4_B5_residual_label_recovery L ε hL
    (fun a => 2 * Real.pi * (m a : ℝ) / L) (fun a => 2 * Real.pi * (n a : ℝ) / L) k hm hn
  funext a
  have h' := congrFun h a
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  have h'' := (div_left_inj' hL).mp h'
  have h3 := mul_left_cancel₀ hπ h''
  exact_mod_cast h3

-- B4-0015-215
-- NEW (name proposed)
theorem LLFPB4_B5_betheVec_orthogonal_roots {N : ℕ}
    (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε)
    (k l : Fin N → ℝ) (hk : StrictMono k) (hl : StrictMono l)
    (m n : Fin N → ℤ)
    (hm : ∀ a : Fin N,
      LiebLiniger.FixedPeriod.Spectral.betheResidual L ε
        (fun a => 2 * Real.pi * (m a : ℝ) / L) k a = 0)
    (hn : ∀ a : Fin N,
      LiebLiniger.FixedPeriod.Spectral.betheResidual L ε
        (fun a => 2 * Real.pi * (n a : ℝ) / L) l a = 0)
    (hne : k ≠ l) :
    inner ℂ (LLFPB4_betheVec L ε (fun a => (l a : ℂ)))
      (LLFPB4_betheVec L ε (fun a => (k a : ℂ))) = 0 := by
  have hL : 0 < L := Fact.out
  have hsep : ∃ y : ℝ, 0 < y ∧
      LLFPB4_eigenvalue L ε (fun a => (k a : ℂ)) (Complex.I * (y : ℂ)) ≠
        LLFPB4_eigenvalue L ε (fun a => (l a : ℂ)) (Complex.I * (y : ℂ)) := by
    by_contra hall
    push Not at hall
    obtain ⟨_, h⟩ := LLFPB4_B5_transfer_scalar_separates L ε hL hε k l hk hl hall
    exact hne (funext fun a => h a)
  obtain ⟨y, hy, hyne⟩ := hsep
  have hz : (Complex.I * (y : ℂ)).im ≠ 0 := by simpa using hy.ne'
  have hzbar : (conj (Complex.I * (y : ℂ))).im ≠ 0 := by simpa using hy.ne'
  have hu := (LLFPB4_betheVec_transfer L ε hε k hk m hm _ hz).2.2
  have hv := (LLFPB4_betheVec_transfer L ε hε l hl n hn _ hzbar).2.2
  have hadj := quantumTransferSector_adjoint L ε (Complex.I * (y : ℂ)) N
  have hpair := LLFPB4_B5_adjoint_pairing (fun w => quantumTransferSector L ε w N)
    (Complex.I * (y : ℂ)) _ _ _ _ hadj hu hv
  rw [LLFPB4_B5_transfer_scalar_conj] at hpair
  exact (mul_eq_zero.mp hpair).resolve_left (sub_ne_zero.2 hyne)

-- B4-0015-216
-- NEW (name proposed)
theorem LLFPB4_B5_betheVec_orthogonal_labels {N : ℕ}
    (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε)
    (m n : Fin N → ℤ) (hne : m ≠ n)
    (k l : Fin N → ℝ) (hk : StrictMono k) (hl : StrictMono l)
    (hm : ∀ a : Fin N,
      LiebLiniger.FixedPeriod.Spectral.betheResidual L ε
        (fun a => 2 * Real.pi * (m a : ℝ) / L) k a = 0)
    (hn : ∀ a : Fin N,
      LiebLiniger.FixedPeriod.Spectral.betheResidual L ε
        (fun a => 2 * Real.pi * (n a : ℝ) / L) l a = 0) :
    inner ℂ (LLFPB4_betheVec L ε (fun a => (l a : ℂ)))
      (LLFPB4_betheVec L ε (fun a => (k a : ℂ))) = 0 := by
  have hL : 0 < L := Fact.out
  have hkl : k ≠ l := by
    rintro rfl
    exact hne (LLFPB4_B5_integer_label_recovery L ε hL.ne' m n k hm hn)
  exact LLFPB4_B5_betheVec_orthogonal_roots L ε hε k l hk hl m n hm hn hkl

-- B4-0015-217
-- NEW (name proposed)
theorem LLFPB4_B5_fock_distinct_sector_orthogonal
    {X : Type*} [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    [MeasureTheory.SigmaFinite μ]
    (N M : ℕ) (hne : N ≠ M)
    (u : SymmetricSector μ N) (v : SymmetricSector μ M) :
    inner ℂ
      (lp.single (E := fun n : ℕ => SymmetricSector μ n) 2 M v)
      (lp.single (E := fun n : ℕ => SymmetricSector μ n) 2 N u) = 0 := by
  rw [lp.inner_single_left, lp.single_apply_ne _ _ _ hne.symm]
  simp

-- B4-0015-218
-- NEW (name proposed)
theorem LLFPB4_B5_sector_family_orthonormal
    {ι : Type*} {N : ℕ}
    (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε)
    (m : ι → Fin N → ℤ) (hm_inj : Function.Injective m)
    (k : ι → Fin N → ℝ) (hk : ∀ i : ι, StrictMono (k i))
    (hres : ∀ (i : ι) (a : Fin N),
      LiebLiniger.FixedPeriod.Spectral.betheResidual L ε
        (fun a => 2 * Real.pi * (m i a : ℝ) / L) (k i) a = 0) :
    Orthonormal ℂ
      (fun i : ι => LLFPB4_betheVec L ε (fun a => (k i a : ℂ))) := by
  refine ⟨fun i => LLFPB4_betheVec_norm L ε hε (k i) (hk i).injective, fun i j hij => ?_⟩
  have hm' : m j ≠ m i := fun h => hij (hm_inj h).symm
  exact LLFPB4_B5_betheVec_orthogonal_labels L ε hε (m j) (m i) hm' (k j) (k i) (hk j) (hk i)
    (hres j) (hres i)


end LiebLiniger.FixedPeriod.Quantum
