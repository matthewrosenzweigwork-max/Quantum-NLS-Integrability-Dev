/-
Batch005 E1, Part 1 of 5 (support-only, not rooted, no node credit). Status: all 10 heads PROVED (standard axioms only).
Pieces: B4-0012-301, B4-0012-305, B4-0012-306, B4-0012-307, B4-0012-308, B4-0012-309, B4-0012-310, B4-0012-311, B4-0012-312, B4-0012-313.
`E1Statements.lean` (monolithic reference) is NOT imported: it declares the same `LLFPB4_B5_*` names as the parts.
Auxiliary lemmas must be named `LLFPB5_aux_E1P1_*` and lie between `-- AUX-BEGIN` / `-- AUX-END` lines.
-/
import Mathlib
import LiebLiniger.FixedPeriod.Consultations.Batch004b.P1Part09
import LiebLiniger.FixedPeriod.Atomic.EXT.LLFP_EXT_BetheHamNRestrictForm
import LiebLiniger.FixedPeriod.Atomic.EXT.LLFP_EXT_BetheHamNBridgeCarrier
import LiebLiniger.FixedPeriod.Atomic.EXT.LLFP_EXT_BetheChiSector
import LiebLiniger.FixedPeriod.Atomic.EXT.LLFP_EXT_BetheChiNorm

noncomputable section
open scoped BigOperators ComplexConjugate InnerProductSpace NNReal
open MeasureTheory
open LiebLiniger.FixedPeriod.EXT
namespace LiebLiniger.FixedPeriod.Quantum

-- B4-0012-301
theorem LLFPB4_B5_hamiltonian_bethe_equations
    {N : ℕ} (L ε : ℝ) (hL : 0 < L) (k : Fin N → ℝ)
    (hk : Function.Injective k) (m : Fin N → ℤ)
    (hres : ∀ a, LiebLiniger.FixedPeriod.Spectral.betheResidual L ε
      (fun a => 2 * Real.pi * (m a : ℝ) / L) k a = 0) :
    ∀ j, Complex.exp (Complex.I * (k j : ℂ) * (L : ℂ)) =
      ∏ a ∈ Finset.univ.erase j,
        (((k j : ℂ) - (k a : ℂ) + Complex.I * (ε : ℂ)) /
         ((k j : ℂ) - (k a : ℂ) - Complex.I * (ε : ℂ))) := by
  exact LLFPB4_aux_P_mult_bethe L ε hL k hk m hres

-- B4-0012-305
theorem LLFPB4_B5_adjacent_contact_scalar
    {N : ℕ} (ε : ℝ) (K : Fin N → ℂ)
    (σ : Equiv.Perm (Fin N)) (p : Fin N) (hp : p.val + 1 < N) :
    let q : Fin N := ⟨p.val + 1, hp⟩
    let d := K (σ q) - K (σ p)
    Complex.I * d *
        (LLFPB4_amp (Complex.I * (ε : ℂ)) K σ -
         LLFPB4_amp (Complex.I * (ε : ℂ)) K
           ((LLFPB4_adjacentSwap p hp).trans σ)) =
      (ε : ℂ) *
        (LLFPB4_amp (Complex.I * (ε : ℂ)) K σ +
         LLFPB4_amp (Complex.I * (ε : ℂ)) K
           ((LLFPB4_adjacentSwap p hp).trans σ)) := by
  intro q d
  obtain ⟨h1, h2⟩ := LLFPB4_adjacent_common_factor (Complex.I * (ε : ℂ)) K σ p hp
  rw [h1, h2]
  simp only [d, q]
  generalize LLFPB4_externalAmp (Complex.I * (ε : ℂ)) K σ p hp = H
  linear_combination (-2 * (ε : ℂ) * (K (σ ⟨p.val + 1, hp⟩) - K (σ p)) * H) * Complex.I_sq

-- B4-0012-306
-- NEW: c(j)=j+1 for j<n and c(n)=0; inverse sends 0 to n.
def LLFPB4_B5_cycle (n : ℕ) : Equiv.Perm (Fin (n + 1)) where
  toFun i := if h : i.val < n then ⟨i.val + 1, by omega⟩ else 0
  invFun i := if h : i.val = 0 then ⟨n, by omega⟩
    else ⟨i.val - 1, by omega⟩
  left_inv i := by
    apply Fin.ext
    simp only
    split_ifs <;> simp_all <;> omega
  right_inv i := by
    apply Fin.ext
    simp only
    by_cases h : i.val = 0
    · simp [h]
    · have hi := i.isLt
      have h1 : i.val - 1 < n := by omega
      simp [h, h1]
      omega
theorem LLFPB4_B5_cycle_apply_inverse (n : ℕ) (j : Fin (n + 1)) :
    (LLFPB4_B5_cycle n).symm (LLFPB4_B5_cycle n j) = j ∧
    LLFPB4_B5_cycle n ((LLFPB4_B5_cycle n).symm j) = j ∧
    (LLFPB4_B5_cycle n j).val =
      (if j.val < n then j.val + 1 else 0) := by
  refine ⟨(LLFPB4_B5_cycle n).symm_apply_apply j, (LLFPB4_B5_cycle n).apply_symm_apply j, ?_⟩
  by_cases h : j.val < n
  · simp [LLFPB4_B5_cycle, h]
  · simp [LLFPB4_B5_cycle, h]

-- B4-0012-307
theorem LLFPB4_B5_cycle_sign (n : ℕ) :
    ((Equiv.Perm.sign (LLFPB4_B5_cycle n) : ℤ)) = (-1 : ℤ) ^ n := by
  have h : LLFPB4_B5_cycle n = finRotate (n + 1) := by
    ext i
    rw [finRotate_apply, Fin.val_add_one]
    by_cases hi : i = Fin.last n
    · simp [hi, LLFPB4_B5_cycle]
    · have hlt : i.val < n := by
        have := Fin.val_lt_last hi
        simpa using this
      simp [LLFPB4_B5_cycle, hi, hlt]
  rw [h, sign_finRotate]
  simp

-- B4-0012-308
-- AUX-BEGIN LLFPB4_B5_cyclic_amplitude_cleared
theorem LLFPB5_aux_E1P1_cycle_castSucc (n : ℕ) (i : Fin n) :
    LLFPB4_B5_cycle n i.castSucc = i.succ := by
  apply Fin.ext
  simp [LLFPB4_B5_cycle]

theorem LLFPB5_aux_E1P1_cycle_last (n : ℕ) :
    LLFPB4_B5_cycle n (Fin.last n) = 0 := by
  simp [LLFPB4_B5_cycle]

theorem LLFPB5_aux_E1P1_prod_filter_succ {n : ℕ} (P : Fin (n + 1) → Prop)
    [DecidablePred P] (hP : ¬ P 0) (f : Fin (n + 1) → ℂ) :
    ∏ b ∈ Finset.univ.filter P, f b =
      ∏ j ∈ Finset.univ.filter (fun j : Fin n => P j.succ), f j.succ := by
  rw [Finset.prod_filter, Finset.prod_filter, Fin.prod_univ_succ]
  simp [hP]

theorem LLFPB5_aux_E1P1_amp_succ {n : ℕ} (h : ℂ) (K : Fin (n + 1) → ℂ)
    (σ : Equiv.Perm (Fin (n + 1))) :
    LLFPB4_amp h K σ = ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      ((∏ j : Fin n, (K (σ j.succ) - K (σ 0) - h)) *
        ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          (K (σ j.succ) - K (σ i.succ) - h)) := by
  unfold LLFPB4_amp
  rw [Fin.prod_univ_succ]
  congr 2
  · rw [LLFPB5_aux_E1P1_prod_filter_succ (fun b : Fin (n + 1) => (0 : Fin (n + 1)) < b)
      (lt_irrefl _) (fun b => K (σ b) - K (σ 0) - h)]
    simp
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [LLFPB5_aux_E1P1_prod_filter_succ (fun b : Fin (n + 1) => i.succ < b)
      (by simp) (fun b => K (σ b) - K (σ i.succ) - h)]
    simp

theorem LLFPB5_aux_E1P1_amp_cycle {n : ℕ} (h : ℂ) (K : Fin (n + 1) → ℂ)
    (σ : Equiv.Perm (Fin (n + 1))) :
    LLFPB4_amp h K ((LLFPB4_B5_cycle n).trans σ) =
      ((Equiv.Perm.sign ((LLFPB4_B5_cycle n).trans σ) : ℤ) : ℂ) *
        ((∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
            (K (σ j.succ) - K (σ i.succ) - h)) *
          ∏ i : Fin n, (K (σ 0) - K (σ i.succ) - h)) := by
  unfold LLFPB4_amp
  rw [Fin.prod_univ_castSucc]
  have hlast : ∏ b ∈ Finset.univ.filter (fun b : Fin (n + 1) => Fin.last n < b),
      (K (((LLFPB4_B5_cycle n).trans σ) b) -
        K (((LLFPB4_B5_cycle n).trans σ) (Fin.last n)) - h) = 1 := by
    apply Finset.prod_eq_one
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    exact absurd hb (not_lt.2 (Fin.le_last b))
  rw [hlast, mul_one]
  have hi : ∀ i : Fin n, ∏ b ∈ Finset.univ.filter (fun b : Fin (n + 1) => i.castSucc < b),
      (K (((LLFPB4_B5_cycle n).trans σ) b) -
        K (((LLFPB4_B5_cycle n).trans σ) i.castSucc) - h) =
      (∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
        (K (σ j.succ) - K (σ i.succ) - h)) * (K (σ 0) - K (σ i.succ) - h) := by
    intro i
    rw [Finset.prod_filter, Fin.prod_univ_castSucc, ← Finset.prod_filter]
    simp [LLFPB5_aux_E1P1_cycle_castSucc, LLFPB5_aux_E1P1_cycle_last, Fin.castSucc_lt_last]
  simp_rw [hi]
  rw [Finset.prod_mul_distrib]
-- AUX-END LLFPB4_B5_cyclic_amplitude_cleared
theorem LLFPB4_B5_cyclic_amplitude_cleared
    (n : ℕ) (h : ℂ) (K : Fin (n + 1) → ℂ)
    (σ : Equiv.Perm (Fin (n + 1))) :
    LLFPB4_amp h K ((LLFPB4_B5_cycle n).trans σ) *
      (∏ j ∈ Finset.univ.erase (0 : Fin (n + 1)),
        (K (σ 0) - K (σ j) + h)) =
    LLFPB4_amp h K σ *
      (∏ j ∈ Finset.univ.erase (0 : Fin (n + 1)),
        (K (σ 0) - K (σ j) - h)) := by
  rw [LLFPB5_aux_E1P1_amp_cycle, LLFPB5_aux_E1P1_amp_succ]
  have hsgn : ((Equiv.Perm.sign ((LLFPB4_B5_cycle n).trans σ) : ℤ) : ℂ) =
      (-1) ^ n * ((Equiv.Perm.sign σ : ℤ) : ℂ) := by
    rw [Equiv.Perm.sign_trans, Units.val_mul, Int.cast_mul, LLFPB4_B5_cycle_sign]
    push_cast
    ring
  have herase : ∀ f : Fin (n + 1) → ℂ,
      ∏ j ∈ Finset.univ.erase (0 : Fin (n + 1)), f j = ∏ i : Fin n, f i.succ := by
    intro f
    have hset : (Finset.univ.erase (0 : Fin (n + 1))) =
        Finset.univ.map ⟨Fin.succ, Fin.succ_injective n⟩ := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      constructor
      · intro hj
        exact ⟨j.pred hj, trivial, Fin.succ_pred j hj⟩
      · rintro ⟨i, _, rfl⟩
        exact Fin.succ_ne_zero i
    rw [hset, Finset.prod_map]
    rfl
  rw [herase, herase, hsgn]
  have hneg : ∏ j : Fin n, (K (σ j.succ) - K (σ 0) - h) =
      (-1) ^ n * ∏ j : Fin n, (K (σ 0) - K (σ j.succ) + h) := by
    have : ∀ j : Fin n, K (σ j.succ) - K (σ 0) - h = (-1) * (K (σ 0) - K (σ j.succ) + h) := by
      intro j; ring
    simp_rw [this]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hneg]
  ring

-- B4-0012-309
theorem LLFPB4_B5_cyclic_amplitude_on_shell
    (n : ℕ) (L ε : ℝ) (hε : 0 < ε) (k : Fin (n + 1) → ℝ)
    (σ : Equiv.Perm (Fin (n + 1)))
    (hB : ∀ j, Complex.exp (Complex.I * (k j : ℂ) * (L : ℂ)) =
      ∏ a ∈ Finset.univ.erase j,
        (((k j : ℂ) - (k a : ℂ) + Complex.I * (ε : ℂ)) /
         ((k j : ℂ) - (k a : ℂ) - Complex.I * (ε : ℂ)))) :
    LLFPB4_amp (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ))
        ((LLFPB4_B5_cycle n).trans σ) *
      Complex.exp (Complex.I * (k (σ 0) : ℂ) * (L : ℂ)) =
    LLFPB4_amp (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ)) σ := by
  have h308 := LLFPB4_B5_cyclic_amplitude_cleared n (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ)) σ
  have hex := hB (σ 0)
  have himg : (Finset.univ.erase (σ 0)) = (Finset.univ.erase (0 : Fin (n + 1))).image σ := by
    ext a
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image]
    constructor
    · intro ha
      refine ⟨σ.symm a, ?_, σ.apply_symm_apply a⟩
      intro h0
      apply ha
      rw [← σ.apply_symm_apply a, h0]
    · rintro ⟨j, hj, rfl⟩
      exact fun h => hj (σ.injective h)
  have hprod : ∏ a ∈ Finset.univ.erase (σ 0),
      (((k (σ 0) : ℂ) - (k a : ℂ) + Complex.I * (ε : ℂ)) /
       ((k (σ 0) : ℂ) - (k a : ℂ) - Complex.I * (ε : ℂ))) =
      ∏ j ∈ Finset.univ.erase (0 : Fin (n + 1)),
      (((k (σ 0) : ℂ) - (k (σ j) : ℂ) + Complex.I * (ε : ℂ)) /
       ((k (σ 0) : ℂ) - (k (σ j) : ℂ) - Complex.I * (ε : ℂ))) := by
    rw [himg, Finset.prod_image]
    intro x _ y _ hxy
    exact σ.injective hxy
  have hne : ∏ j ∈ Finset.univ.erase (0 : Fin (n + 1)),
      ((k (σ 0) : ℂ) - (k (σ j) : ℂ) - Complex.I * (ε : ℂ)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j _ h0
    have := congrArg Complex.im h0
    simp at this
    exact hε.ne' this
  rw [hex, hprod, Finset.prod_div_distrib, ← mul_div_assoc, div_eq_iff hne]
  exact h308

-- B4-0012-310
-- NEW: the same chamber sum extended to complex coordinates, no sort.
def LLFPB4_B5_entireChi {N : ℕ} (h : ℂ) (K : Fin N → ℂ)
    (x : Fin N → ℂ) : ℂ :=
  ∑ σ : Equiv.Perm (Fin N), LLFPB4_amp h K σ *
    Complex.exp (Complex.I * ∑ a, K (σ a) * x a)
-- NEW: left cyclic coordinate rotation and length-L shift of the last entry.
def LLFPB4_B5_cyclicX (n : ℕ) (L : ℝ) (x : Fin (n + 1) → ℂ) :
    Fin (n + 1) → ℂ :=
  fun j => x (LLFPB4_B5_cycle n j) + if j.val = n then (L : ℂ) else 0
-- AUX-BEGIN LLFPB4_B5_entire_cyclic_matching
theorem LLFPB5_aux_E1P1_cyc_sum (n : ℕ) (L : ℝ) (K : Fin (n + 1) → ℂ)
    (F : Equiv.Perm (Fin (n + 1)) → ℂ) (x : Fin (n + 1) → ℂ) :
    ∑ σ : Equiv.Perm (Fin (n + 1)), F σ *
        Complex.exp (Complex.I * ∑ a, K (σ a) * LLFPB4_B5_cyclicX n L x a) =
      ∑ τ : Equiv.Perm (Fin (n + 1)), F ((LLFPB4_B5_cycle n).trans τ) *
        Complex.exp (Complex.I * K (τ 0) * (L : ℂ)) *
        Complex.exp (Complex.I * ∑ b, K (τ b) * x b) := by
  rw [← Equiv.sum_comp (Equiv.mulRight (LLFPB4_B5_cycle n))]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hsum : ∑ a, K ((Equiv.mulRight (LLFPB4_B5_cycle n) τ) a) *
        LLFPB4_B5_cyclicX n L x a = ∑ b, K (τ b) * x b + K (τ 0) * (L : ℂ) := by
    have h1 : ∀ a : Fin (n + 1), K ((Equiv.mulRight (LLFPB4_B5_cycle n) τ) a) *
        LLFPB4_B5_cyclicX n L x a =
        K (τ (LLFPB4_B5_cycle n a)) * x (LLFPB4_B5_cycle n a) +
          K (τ (LLFPB4_B5_cycle n a)) * (if a.val = n then (L : ℂ) else 0) := by
      intro a
      simp only [LLFPB4_B5_cyclicX, Equiv.coe_mulRight, Equiv.Perm.mul_apply]
      ring
    simp_rw [h1]
    rw [Finset.sum_add_distrib]
    congr 1
    · exact Equiv.sum_comp (LLFPB4_B5_cycle n) (fun b => K (τ b) * x b)
    · rw [Finset.sum_eq_single (Fin.last n)]
      · simp [LLFPB5_aux_E1P1_cycle_last]
      · intro a _ ha
        have : a.val ≠ n := fun h => ha (Fin.ext (by simpa using h))
        simp [this]
      · simp
  have hc : Equiv.mulRight (LLFPB4_B5_cycle n) τ = (LLFPB4_B5_cycle n).trans τ := rfl
  rw [hsum, hc, mul_add, Complex.exp_add]
  ring
-- AUX-END LLFPB4_B5_entire_cyclic_matching
theorem LLFPB4_B5_entire_cyclic_matching
    (n : ℕ) (L ε : ℝ) (hε : 0 < ε) (k : Fin (n + 1) → ℝ)
    (hB : ∀ j, Complex.exp (Complex.I * (k j : ℂ) * (L : ℂ)) =
      ∏ a ∈ Finset.univ.erase j,
        (((k j : ℂ) - (k a : ℂ) + Complex.I * (ε : ℂ)) /
         ((k j : ℂ) - (k a : ℂ) - Complex.I * (ε : ℂ))))
    (x : Fin (n + 1) → ℂ) :
    LLFPB4_B5_entireChi (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ)) x =
      LLFPB4_B5_entireChi (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ))
        (LLFPB4_B5_cyclicX n L x) := by
  unfold LLFPB4_B5_entireChi
  rw [LLFPB5_aux_E1P1_cyc_sum n L (fun j => (k j : ℂ))
    (fun σ => LLFPB4_amp (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ)) σ) x]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [LLFPB4_B5_cyclic_amplitude_on_shell n L ε hε k τ hB]

-- B4-0012-311
-- NEW: scalar periodic Bethe equations, not a domain assertion.
def LLFPB4_B5_BetheEq {N : ℕ} (L ε : ℝ) (k : Fin N → ℝ) : Prop :=
  ∀ j, Complex.exp (Complex.I * (k j : ℂ) * (L : ℂ)) =
    ∏ a ∈ Finset.univ.erase j,
      (((k j : ℂ) - (k a : ℂ) + Complex.I * (ε : ℂ)) /
       ((k j : ℂ) - (k a : ℂ) - Complex.I * (ε : ℂ)))
-- NEW: classical chamber derivatives before sorting.
def LLFPB4_B5_dChi {N : ℕ} (h : ℂ) (K : Fin N → ℂ)
    (p : Fin N) (x : Fin N → ℝ) : ℂ :=
  ∑ σ : Equiv.Perm (Fin N), (Complex.I * K (σ p)) *
    LLFPB4_amp h K σ *
      Complex.exp (Complex.I * ∑ a, K (σ a) * (x a : ℂ))
def LLFPB4_B5_ddChi {N : ℕ} (h : ℂ) (K : Fin N → ℂ)
    (p : Fin N) (x : Fin N → ℝ) : ℂ :=
  ∑ σ : Equiv.Perm (Fin N), (Complex.I * K (σ p)) ^ 2 *
    LLFPB4_amp h K σ *
      Complex.exp (Complex.I * ∑ a, K (σ a) * (x a : ℂ))
-- AUX-BEGIN LLFPB4_B5_chamber_derivatives
theorem LLFPB5_aux_E1P1_exp_deriv {N : ℕ} (K' : Fin N → ℂ) (x : Fin N → ℝ) (p : Fin N) :
    HasDerivAt
      (fun t : ℝ => Complex.exp (Complex.I * ∑ a, K' a * ((Function.update x p t a : ℝ) : ℂ)))
      (Complex.I * K' p * Complex.exp (Complex.I * ∑ a, K' a * (x a : ℂ))) (x p) := by
  have hfun : (fun t : ℝ => Complex.exp (Complex.I * ∑ a, K' a * ((Function.update x p t a : ℝ) : ℂ))) =
      fun t : ℝ => (fun w : ℂ => Complex.exp (Complex.I * (∑ a, K' a * (x a : ℂ) +
        K' p * (w - (x p : ℂ))))) (t : ℂ) := by
    funext t
    have hs : ∑ a, K' a * ((Function.update x p t a : ℝ) : ℂ) =
        ∑ a, K' a * (x a : ℂ) + K' p * ((t : ℂ) - (x p : ℂ)) := by
      have : ∑ a, K' a * ((Function.update x p t a : ℝ) : ℂ) -
          ∑ a, K' a * (x a : ℂ) = K' p * ((t : ℂ) - (x p : ℂ)) := by
        rw [← Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single p]
        · simp [mul_sub]
        · intro a _ ha
          simp [Function.update_of_ne ha]
        · simp
      linear_combination this
    simp only [hs]
  rw [hfun]
  have hd : HasDerivAt (fun w : ℂ => Complex.exp (Complex.I * (∑ a, K' a * (x a : ℂ) +
        K' p * (w - (x p : ℂ))))) (Complex.exp (Complex.I * (∑ a, K' a * (x a : ℂ) +
        K' p * ((x p : ℂ) - (x p : ℂ)))) * (Complex.I * K' p)) (x p : ℂ) := by
    have h1 : HasDerivAt (fun w : ℂ => Complex.I * (∑ a, K' a * (x a : ℂ) +
        K' p * (w - (x p : ℂ)))) (Complex.I * K' p) (x p : ℂ) := by
      have := (((hasDerivAt_id (x p : ℂ)).sub_const (x p : ℂ)).const_mul (K' p)).const_add
        (∑ a, K' a * (x a : ℂ))
      simpa using this.const_mul Complex.I
    exact h1.cexp
  have := hd.comp_ofReal
  convert this using 1
  simp only [sub_self, mul_zero, add_zero]
  ring
-- AUX-END LLFPB4_B5_chamber_derivatives
theorem LLFPB4_B5_chamber_derivatives
    {N : ℕ} (h : ℂ) (K : Fin N → ℂ) (x : Fin N → ℝ) :
    (∀ p : Fin N,
      HasDerivAt (fun t : ℝ => LLFPB4_chi h K (Function.update x p t))
        (LLFPB4_B5_dChi h K p x) (x p) ∧
      HasDerivAt (fun t : ℝ => LLFPB4_B5_dChi h K p (Function.update x p t))
        (LLFPB4_B5_ddChi h K p x) (x p)) ∧
    -(∑ p, LLFPB4_B5_ddChi h K p x) =
      (∑ a, K a ^ 2) * LLFPB4_chi h K x := by
  refine ⟨fun p => ⟨?_, ?_⟩, ?_⟩
  · unfold LLFPB4_chi LLFPB4_B5_dChi
    have := HasDerivAt.fun_sum (u := Finset.univ) (x := x p)
      (A := fun (σ : Equiv.Perm (Fin N)) (t : ℝ) => LLFPB4_amp h K σ *
        Complex.exp (Complex.I * ∑ a, K (σ a) * ((Function.update x p t a : ℝ) : ℂ)))
      (A' := fun σ => LLFPB4_amp h K σ * (Complex.I * K (σ p) *
        Complex.exp (Complex.I * ∑ a, K (σ a) * (x a : ℂ))))
      (fun σ _ => (LLFPB5_aux_E1P1_exp_deriv (fun a => K (σ a)) x p).const_mul (LLFPB4_amp h K σ))
    convert this using 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    ring
  · unfold LLFPB4_B5_dChi LLFPB4_B5_ddChi
    have := HasDerivAt.fun_sum (u := Finset.univ) (x := x p)
      (A := fun (σ : Equiv.Perm (Fin N)) (t : ℝ) => (Complex.I * K (σ p)) * LLFPB4_amp h K σ *
        Complex.exp (Complex.I * ∑ a, K (σ a) * ((Function.update x p t a : ℝ) : ℂ)))
      (A' := fun σ => (Complex.I * K (σ p)) * LLFPB4_amp h K σ * (Complex.I * K (σ p) *
        Complex.exp (Complex.I * ∑ a, K (σ a) * (x a : ℂ))))
      (fun σ _ => (LLFPB5_aux_E1P1_exp_deriv (fun a => K (σ a)) x p).const_mul
        ((Complex.I * K (σ p)) * LLFPB4_amp h K σ))
    convert this using 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    ring
  · unfold LLFPB4_B5_ddChi LLFPB4_chi
    rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hK : ∑ p, K (σ p) ^ 2 = ∑ a, K a ^ 2 := Equiv.sum_comp σ (fun a => K a ^ 2)
    have h2 : ∀ p : Fin N, (Complex.I * K (σ p)) ^ 2 * LLFPB4_amp h K σ *
        Complex.exp (Complex.I * ∑ a, K (σ a) * (x a : ℂ)) =
        (-(K (σ p) ^ 2)) * (LLFPB4_amp h K σ *
          Complex.exp (Complex.I * ∑ a, K (σ a) * (x a : ℂ))) := by
      intro p
      rw [mul_pow, Complex.I_sq]
      ring
    simp_rw [h2]
    rw [← Finset.sum_mul, Finset.sum_neg_distrib, hK]
    ring

-- B4-0012-312
theorem LLFPB4_B5_contact_face
    {N : ℕ} (ε : ℝ) (K : Fin N → ℂ)
    (p : Fin N) (hp : p.val + 1 < N) (x : Fin N → ℝ)
    (hx : x p = x ⟨p.val + 1, hp⟩) :
    LLFPB4_B5_dChi (Complex.I * (ε : ℂ)) K ⟨p.val + 1, hp⟩ x -
      LLFPB4_B5_dChi (Complex.I * (ε : ℂ)) K p x =
        (ε : ℂ) * LLFPB4_chi (Complex.I * (ε : ℂ)) K x := by
  have hxs : ∀ a, x (LLFPB4_adjacentSwap p hp a) = x a := by
    intro a
    unfold LLFPB4_adjacentSwap
    rw [Equiv.swap_apply_def]
    split_ifs with h1 h2
    · rw [h1]; exact hx.symm
    · rw [h2]; exact hx
    · rfl
  have hE : ∀ σ : Equiv.Perm (Fin N),
      Complex.exp (Complex.I * ∑ a, K (((LLFPB4_adjacentSwap p hp).trans σ) a) * (x a : ℂ)) =
      Complex.exp (Complex.I * ∑ a, K (σ a) * (x a : ℂ)) := by
    intro σ
    congr 2
    calc ∑ a, K (((LLFPB4_adjacentSwap p hp).trans σ) a) * (x a : ℂ)
        = ∑ a, K (σ (LLFPB4_adjacentSwap p hp a)) * (x (LLFPB4_adjacentSwap p hp a) : ℂ) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [hxs a]; rfl
      _ = ∑ b, K (σ b) * (x b : ℂ) :=
          Equiv.sum_comp (LLFPB4_adjacentSwap p hp) (fun b => K (σ b) * (x b : ℂ))
  obtain ⟨g, hg⟩ : ∃ g : Equiv.Perm (Fin N) → ℂ, ∀ σ, g σ =
      (Complex.I * (K (σ ⟨p.val + 1, hp⟩) - K (σ p))) *
        (LLFPB4_amp (Complex.I * (ε : ℂ)) K σ *
          Complex.exp (Complex.I * ∑ a, K (σ a) * (x a : ℂ))) := ⟨_, fun _ => rfl⟩
  have hdiff : LLFPB4_B5_dChi (Complex.I * (ε : ℂ)) K ⟨p.val + 1, hp⟩ x -
      LLFPB4_B5_dChi (Complex.I * (ε : ℂ)) K p x = ∑ σ, g σ := by
    unfold LLFPB4_B5_dChi
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [hg]
    ring
  have hrev : ∀ G : Equiv.Perm (Fin N) → ℂ, ∑ σ, G ((LLFPB4_adjacentSwap p hp).trans σ) = ∑ σ, G σ :=
    fun G => Equiv.sum_comp (Equiv.mulRight (LLFPB4_adjacentSwap p hp)) G
  have hkey : ∀ σ, g σ + g ((LLFPB4_adjacentSwap p hp).trans σ) =
      (ε : ℂ) * (LLFPB4_amp (Complex.I * (ε : ℂ)) K σ *
        Complex.exp (Complex.I * ∑ a, K (σ a) * (x a : ℂ)) +
      LLFPB4_amp (Complex.I * (ε : ℂ)) K ((LLFPB4_adjacentSwap p hp).trans σ) *
        Complex.exp (Complex.I * ∑ a, K (((LLFPB4_adjacentSwap p hp).trans σ) a) * (x a : ℂ))) := by
    intro σ
    have h305 := LLFPB4_B5_adjacent_contact_scalar ε K σ p hp
    simp only at h305
    rw [hg, hg, hE σ]
    have e1 : ((LLFPB4_adjacentSwap p hp).trans σ) ⟨p.val + 1, hp⟩ = σ p := by
      simp [LLFPB4_adjacentSwap]
    have e2 : ((LLFPB4_adjacentSwap p hp).trans σ) p = σ ⟨p.val + 1, hp⟩ := by
      simp [LLFPB4_adjacentSwap]
    rw [e1, e2]
    linear_combination (Complex.exp (Complex.I * ∑ a, K (σ a) * (x a : ℂ))) * h305
  have hsum : ∑ σ, (g σ + g ((LLFPB4_adjacentSwap p hp).trans σ)) = 2 * ∑ σ, g σ := by
    rw [Finset.sum_add_distrib, hrev g]
    ring
  have hchi : ∑ σ, LLFPB4_amp (Complex.I * (ε : ℂ)) K ((LLFPB4_adjacentSwap p hp).trans σ) *
        Complex.exp (Complex.I * ∑ a, K (((LLFPB4_adjacentSwap p hp).trans σ) a) * (x a : ℂ)) =
      LLFPB4_chi (Complex.I * (ε : ℂ)) K x :=
    hrev (fun σ => LLFPB4_amp (Complex.I * (ε : ℂ)) K σ *
        Complex.exp (Complex.I * ∑ a, K (σ a) * (x a : ℂ)))
  have h2 : 2 * ∑ σ, g σ = 2 * ((ε : ℂ) * LLFPB4_chi (Complex.I * (ε : ℂ)) K x) := by
    rw [← hsum]
    simp_rw [hkey]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hchi]
    unfold LLFPB4_chi
    ring
  rw [hdiff]
  exact mul_left_cancel₀ (two_ne_zero) h2

-- B4-0012-313
-- NEW: algebraic derivative of the complex-coordinate chamber sum.
def LLFPB4_B5_dEntire {N : ℕ} (h : ℂ) (K : Fin N → ℂ)
    (p : Fin N) (x : Fin N → ℂ) : ℂ :=
  ∑ σ : Equiv.Perm (Fin N), (Complex.I * K (σ p)) *
    LLFPB4_amp h K σ *
      Complex.exp (Complex.I * ∑ a, K (σ a) * x a)
theorem LLFPB4_B5_cyclic_gradient_matching
    (n : ℕ) (L ε : ℝ) (hε : 0 < ε) (k : Fin (n + 1) → ℝ)
    (hB : LLFPB4_B5_BetheEq L ε k)
    (p : Fin (n + 1)) (x : Fin (n + 1) → ℂ) :
    LLFPB4_B5_dEntire (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ)) p x =
      LLFPB4_B5_dEntire (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ))
        ((LLFPB4_B5_cycle n).symm p) (LLFPB4_B5_cyclicX n L x) := by
  unfold LLFPB4_B5_dEntire
  rw [LLFPB5_aux_E1P1_cyc_sum n L (fun j => (k j : ℂ))
    (fun σ => (Complex.I * (k (σ ((LLFPB4_B5_cycle n).symm p)) : ℂ)) *
      LLFPB4_amp (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ)) σ) x]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have h309 := LLFPB4_B5_cyclic_amplitude_on_shell n L ε hε k τ (hB)
  have hp : ((LLFPB4_B5_cycle n).trans τ) ((LLFPB4_B5_cycle n).symm p) = τ p := by simp
  rw [hp]
  linear_combination (-(Complex.I * (k (τ p) : ℂ)) *
    Complex.exp (Complex.I * ∑ b, (k (τ b) : ℂ) * x b)) * h309

end LiebLiniger.FixedPeriod.Quantum
