import Mathlib
import NlsGge.Hierarchy.Positive.Definitions
import NlsGge.Hierarchy.Positive.FormalResolvent
import NlsGge.Hierarchy.Positive.GradedSymmetry

set_option autoImplicit false

/-!
# IN-JACOBI: the special Jacobi identity




Proof route (source): apply finite-grade symmetry (IN-GRADED-SYMMETRY) `j` times to get
`⟨v_u, 𝒜^{2j} v_u⟩ = ⟨𝒜^j v_u, 𝒜^j v_u⟩ = ‖𝒜^j v_u‖²`; the zeroth component
`(𝒜^{2j} v_u)_0 = r_{2j+1} = (-1)^{j+1} \overline{p_{2j+1}}` (IN-FORMAL-RESOLVENT) gives
`⟨v_u, 𝒜^{2j} v_u⟩ = (-1)^{j+1} \overline{∫ u p_{2j+1}}`; the middle expression is real, so the
conjugation can be removed.
-/

namespace NlsGge.Hierarchy.Positive

open scoped ComplexConjugate ContDiff
open MeasureTheory

noncomputable section

/-- Abbreviation for the iterates `𝒜_u^m v_u`. -/
abbrev seedIterate (u : ℝ → ℂ) (m : ℕ) : GradedField :=
  (zeroBasedOperator u)^[m] (zeroBasedSeed u)

/-- Moving `i` factors of a symmetric operator across a pairing. -/
theorem pairing_shift (u : ℝ → ℂ) (P : GradedField → GradedField → ℂ)
    (hsym : ∀ a b, P (seedIterate u a) (seedIterate u (b + 1)) =
      P (seedIterate u (a + 1)) (seedIterate u b)) :
    ∀ i c, P (seedIterate u 0) (seedIterate u (i + c)) = P (seedIterate u i) (seedIterate u c) := by
  intro i
  induction i with
  | zero => intro c; simp
  | succ i ih =>
      intro c
      rw [show i + 1 + c = i + (c + 1) by omega, ih (c + 1), hsym]

theorem seedIterate_succ (u : ℝ → ℂ) (m : ℕ) :
    seedIterate u (m + 1) = zeroBasedOperator u (seedIterate u m) :=
  Function.iterate_succ_apply' _ _ _

/-! ### Regularity of the iterates -/

theorem contDiff_lowerGrade {h : GradedField} (hh : ∀ k, ContDiff ℝ ∞ (h k)) (k : ℕ) :
    ContDiff ℝ ∞ (lowerGrade h k) := by
  cases k with
  | zero => exact contDiff_const
  | succ k => exact hh k

theorem contDiff_zeroBasedOperator {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) {h : GradedField}
    (hh : ∀ k, ContDiff ℝ ∞ (h k)) (k : ℕ) : ContDiff ℝ ∞ (zeroBasedOperator u h k) := by
  unfold zeroBasedOperator
  exact ((contDiff_const.mul (contDiff_deriv_of_contDiff (hh k))).add
    (hu.mul (contDiff_lowerGrade hh k))).add ((contDiff_conj_comp hu).mul (hh (k + 1)))

theorem contDiff_seedIterate {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (m k : ℕ) :
    ContDiff ℝ ∞ (seedIterate u m k) := by
  induction m generalizing k with
  | zero =>
      show ContDiff ℝ ∞ (fun x => if k = 0 then u x else 0)
      split
      · exact hu
      · exact contDiff_const
  | succ m ih =>
      rw [seedIterate_succ]
      exact contDiff_zeroBasedOperator hu ih k

theorem periodic_deriv {f : ℝ → ℂ} {L : ℝ} (hf : Function.Periodic f L) :
    Function.Periodic (deriv f) L := by
  intro x
  have hshift : (fun y => f (y + L)) = f := funext hf
  rw [← deriv_comp_add_const, hshift]

theorem periodic_seedIterate {u : ℝ → ℂ} {L : ℝ} (hp : Function.Periodic u L) (m k : ℕ) :
    Function.Periodic (seedIterate u m k) L := by
  induction m generalizing k with
  | zero =>
      intro x
      show (if k = 0 then u (x + L) else 0) = if k = 0 then u x else 0
      rw [hp x]
  | succ m ih =>
      rw [seedIterate_succ]
      intro x
      have hlow : lowerGrade (seedIterate u m) k (x + L) = lowerGrade (seedIterate u m) k x := by
        cases k with
        | zero => rfl
        | succ k => exact ih k x
      simp only [zeroBasedOperator]
      rw [periodic_deriv (ih k) x, hp x, hlow, ih (k + 1) x]

theorem hasCompactSupport_seedIterate {u : ℝ → ℂ} (hc : HasCompactSupport u) (m k : ℕ) :
    HasCompactSupport (seedIterate u m k) := by
  induction m generalizing k with
  | zero =>
      show HasCompactSupport (fun x => if k = 0 then u x else 0)
      split
      · exact hc
      · exact HasCompactSupport.zero
  | succ m ih =>
      rw [seedIterate_succ]
      have hconj : HasCompactSupport (fun x => conj (u x)) :=
        hc.comp_left (g := fun z : ℂ => conj z) (map_zero _)
      have h1 : HasCompactSupport (fun x => Complex.I / ((k : ℂ) + 1) * deriv (seedIterate u m k) x) :=
        (ih k).deriv.mul_left
      have h2 : HasCompactSupport (fun x => u x * lowerGrade (seedIterate u m) k x) :=
        hc.mul_right
      have h3 : HasCompactSupport (fun x => conj (u x) * seedIterate u m (k + 1) x) :=
        hconj.mul_right
      exact (h1.add h2).add h3

theorem hasFiniteGrades_seedIterate (u : ℝ → ℂ) (m : ℕ) : HasFiniteGrades (seedIterate u m) :=
  ⟨m + 1, fun k hk => iterate_zeroBasedSeed_support u m k (by omega)⟩

/-! ### Squared norm and the grade-zero pairing -/

theorem pointwiseSqNorm_eq_sum {w : GradedField} {N : ℕ} (hN : ∀ k, N ≤ k → w k = 0) (x : ℝ) :
    pointwiseSqNorm w x = ∑ k ∈ Finset.range N, ‖w k x‖ ^ 2 := by
  unfold pointwiseSqNorm
  refine finsum_eq_sum_of_support_subset _ fun k hk => ?_
  by_contra hkn
  apply hk
  simp only [Finset.coe_range, Set.mem_Iio, not_lt] at hkn
  simp [hN k hkn]

theorem periodPairing_self {L : ℝ} {w : GradedField} {N : ℕ} (hN : ∀ k, N ≤ k → w k = 0)
    (hc : ∀ k, Continuous (w k)) :
    periodPairing L w w = ((∫ x in (0 : ℝ)..L, pointwiseSqNorm w x : ℝ) : ℂ) := by
  unfold periodPairing
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range N) (fun k hk => by
    by_contra hkn
    apply hk
    simp only [Finset.coe_range, Set.mem_Iio, not_lt] at hkn
    simp [hN k hkn])]
  simp_rw [pointwiseSqNorm_eq_sum hN, Complex.conj_mul']
  rw [intervalIntegral.integral_finsetSum (f := fun k x => ‖w k x‖ ^ 2) fun k _ =>
    ((hc k).norm.pow 2).intervalIntegrable _ _, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← intervalIntegral.integral_ofReal]
  simp only [Complex.ofReal_pow]

theorem linePairing_self {w : GradedField} {N : ℕ} (hN : ∀ k, N ≤ k → w k = 0)
    (hc : ∀ k, Continuous (w k)) (hcs : ∀ k, HasCompactSupport (w k)) :
    linePairing w w = ((∫ x, pointwiseSqNorm w x : ℝ) : ℂ) := by
  unfold linePairing
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range N) (fun k hk => by
    by_contra hkn
    apply hk
    simp only [Finset.coe_range, Set.mem_Iio, not_lt] at hkn
    simp [hN k hkn])]
  simp_rw [pointwiseSqNorm_eq_sum hN, Complex.conj_mul']
  rw [integral_finsetSum (f := fun k x => ‖w k x‖ ^ 2) _ fun k _ =>
    ((hc k).norm.pow 2).integrable_of_hasCompactSupport
      ((hcs k).mono fun x hx h0 => hx (by simp [h0])),
    Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := integral_complex_ofReal (μ := volume) (f := fun a => ‖w k a‖ ^ 2)
  rw [← h]
  simp only [Complex.ofReal_pow]

/-- `r_{2j+1} = (-1)^{j+1} \overline{p_{2j+1}}`. -/
theorem resolventCoefficient_odd (u : ℝ → ℂ) (j : ℕ) (x : ℝ) :
    resolventCoefficient u (2 * j + 1) x =
      (-1 : ℂ) ^ (j + 1) * conj (riccatiCoefficient u (2 * j + 1) x) := by
  have hI : Complex.I ^ (2 * j) = (-1) ^ j := by rw [pow_mul, Complex.I_sq]
  simp only [resolventCoefficient, show 2 * j + 1 - 1 = 2 * j by omega, hI]
  ring

/-- The pairing with the seed only sees grade zero. -/
theorem finsum_seed_pairing (Φ : (ℝ → ℂ) → ℂ) (hzero : Φ (fun _ => 0) = 0) (u : ℝ → ℂ)
    (g : GradedField) :
    (∑ᶠ k, Φ (fun x => conj (zeroBasedSeed u k x) * g k x)) =
      Φ (fun x => conj (u x) * g 0 x) := by
  rw [finsum_eq_single _ 0 fun k hk => by simp [zeroBasedSeed, hk, hzero]]
  simp [zeroBasedSeed]

/-- Formal statement. -/
theorem jacobi_charge_identity :
    -- periodic: (-1)^{j+1} ∫₀ᴸ u p_{2j+1} = ⟨v_u, 𝒜^{2j} v_u⟩ = ‖𝒜^j v_u‖²_{L²(𝕋_L; ℓ²)} ≥ 0
    (∀ (j : ℕ) (L : ℝ) (u : ℝ → ℂ), 0 < L → ContDiff ℝ ∞ u → Function.Periodic u L →
      (-1 : ℂ) ^ (j + 1) * (∫ x in (0 : ℝ)..L, u x * riccatiCoefficient u (2 * j + 1) x) =
          periodPairing L (zeroBasedSeed u)
            ((zeroBasedOperator u)^[2 * j] (zeroBasedSeed u)) ∧
      periodPairing L (zeroBasedSeed u) ((zeroBasedOperator u)^[2 * j] (zeroBasedSeed u)) =
          (((∫ x in (0 : ℝ)..L,
              pointwiseSqNorm ((zeroBasedOperator u)^[j] (zeroBasedSeed u)) x) : ℝ) : ℂ) ∧
      0 ≤ ∫ x in (0 : ℝ)..L, pointwiseSqNorm ((zeroBasedOperator u)^[j] (zeroBasedSeed u)) x) ∧
    -- line: the same identities for compactly supported smooth fields
    (∀ (j : ℕ) (u : ℝ → ℂ), ContDiff ℝ ∞ u → HasCompactSupport u →
      (-1 : ℂ) ^ (j + 1) * (∫ x, u x * riccatiCoefficient u (2 * j + 1) x) =
          linePairing (zeroBasedSeed u) ((zeroBasedOperator u)^[2 * j] (zeroBasedSeed u)) ∧
      linePairing (zeroBasedSeed u) ((zeroBasedOperator u)^[2 * j] (zeroBasedSeed u)) =
          (((∫ x, pointwiseSqNorm ((zeroBasedOperator u)^[j] (zeroBasedSeed u)) x) : ℝ) : ℂ) ∧
      0 ≤ ∫ x, pointwiseSqNorm ((zeroBasedOperator u)^[j] (zeroBasedSeed u)) x) := by
  constructor
  · intro j L u hL hu hp
    have hsmooth := contDiff_seedIterate hu
    have hper := periodic_seedIterate hp
    -- symmetry, j times
    have hsym : ∀ a b, periodPairing L (seedIterate u a) (seedIterate u (b + 1)) =
        periodPairing L (seedIterate u (a + 1)) (seedIterate u b) := by
      intro a b
      rw [seedIterate_succ u b, seedIterate_succ u a]
      exact graded_operator_symmetric.1 L u _ _ hL hu hp (fun k => ⟨hsmooth a k, hper a k⟩)
        (fun k => ⟨hsmooth b k, hper b k⟩) (hasFiniteGrades_seedIterate u a)
        (hasFiniteGrades_seedIterate u b)
    have hshift := pairing_shift u (periodPairing L) hsym j j
    rw [← two_mul] at hshift
    -- squared norm
    have hsq := periodPairing_self (L := L) (w := seedIterate u j) (N := j + 1)
      (fun k hk => iterate_zeroBasedSeed_support u j k (by omega)) fun k => (hsmooth j k).continuous
    -- grade-zero component
    have hzero0 : (zeroBasedOperator u)^[2 * j] (zeroBasedSeed u) 0 =
        resolventCoefficient u (2 * j + 1) :=
      ((formal_resolvent_identity u hu).2.2.2.2.2.2) (2 * j)
    have hv : periodPairing L (zeroBasedSeed u) ((zeroBasedOperator u)^[2 * j] (zeroBasedSeed u)) =
        (-1 : ℂ) ^ (j + 1) * conj (∫ x in (0 : ℝ)..L, u x * riccatiCoefficient u (2 * j + 1) x) := by
      unfold periodPairing
      rw [finsum_seed_pairing (fun f => ∫ x in (0 : ℝ)..L, f x) (by simp) u, hzero0]
      simp only [resolventCoefficient_odd]
      rw [intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_of_le hL.le,
        ← integral_conj, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [map_mul]
      ring
    set S : ℝ := ∫ x in (0 : ℝ)..L, pointwiseSqNorm (seedIterate u j) x with hS
    set A : ℂ := ∫ x in (0 : ℝ)..L, u x * riccatiCoefficient u (2 * j + 1) x with hA
    have hkey : (-1 : ℂ) ^ (j + 1) * conj A = (S : ℂ) := by
      rw [← hv, ← hsq]
      exact hshift
    have hkey' : (-1 : ℂ) ^ (j + 1) * A = (S : ℂ) := by
      have := congrArg (fun z => conj z) hkey
      simpa [map_mul, map_pow, map_neg, map_one, Complex.conj_conj, Complex.conj_ofReal] using this
    refine ⟨?_, ?_, ?_⟩
    · rw [hkey', ← hkey, hv]
    · rw [hv, hkey]
    · exact intervalIntegral.integral_nonneg hL.le fun x _ => finsum_nonneg fun k => by positivity
  · intro j u hu hc
    have hsmooth := contDiff_seedIterate hu
    have hcs := hasCompactSupport_seedIterate hc
    have hsym : ∀ a b, linePairing (seedIterate u a) (seedIterate u (b + 1)) =
        linePairing (seedIterate u (a + 1)) (seedIterate u b) := by
      intro a b
      rw [seedIterate_succ u b, seedIterate_succ u a]
      exact graded_operator_symmetric.2.2 u _ _ hu hc (fun k => ⟨hsmooth a k, hcs a k⟩)
        (fun k => ⟨hsmooth b k, hcs b k⟩) (hasFiniteGrades_seedIterate u a)
        (hasFiniteGrades_seedIterate u b)
    have hshift := pairing_shift u linePairing hsym j j
    rw [← two_mul] at hshift
    have hsq := linePairing_self (w := seedIterate u j) (N := j + 1)
      (fun k hk => iterate_zeroBasedSeed_support u j k (by omega))
      (fun k => (hsmooth j k).continuous) (hcs j)
    have hzero0 : (zeroBasedOperator u)^[2 * j] (zeroBasedSeed u) 0 =
        resolventCoefficient u (2 * j + 1) :=
      ((formal_resolvent_identity u hu).2.2.2.2.2.2) (2 * j)
    have hv : linePairing (zeroBasedSeed u) ((zeroBasedOperator u)^[2 * j] (zeroBasedSeed u)) =
        (-1 : ℂ) ^ (j + 1) * conj (∫ x, u x * riccatiCoefficient u (2 * j + 1) x) := by
      unfold linePairing
      rw [finsum_seed_pairing (fun f => ∫ x, f x) (by simp) u, hzero0]
      simp only [resolventCoefficient_odd]
      rw [← integral_conj, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [map_mul]
      ring
    set S : ℝ := ∫ x, pointwiseSqNorm (seedIterate u j) x with hS
    set A : ℂ := ∫ x, u x * riccatiCoefficient u (2 * j + 1) x with hA
    have hkey : (-1 : ℂ) ^ (j + 1) * conj A = (S : ℂ) := by
      rw [← hv, ← hsq]
      exact hshift
    have hkey' : (-1 : ℂ) ^ (j + 1) * A = (S : ℂ) := by
      have := congrArg (fun z => conj z) hkey
      simpa [map_mul, map_pow, map_neg, map_one, Complex.conj_conj, Complex.conj_ofReal] using this
    refine ⟨?_, ?_, ?_⟩
    · rw [hkey', ← hkey, hv]
    · rw [hv, hkey]
    · exact integral_nonneg fun x => finsum_nonneg fun k => by positivity

end

end NlsGge.Hierarchy.Positive
