import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_002TorusForm

/-! LLFP-A-002, torus layer (part 3): the Kato representation forces the Fourier mode equation.
The test vectors are the symmetrised Fourier modes `e_p + e_{(p₂,p₁)}`. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace LiebLiniger.FixedPeriod.A002
open LLFP.A009Reuse LiebLiniger.FixedPeriod.A009

variable (L : ℝ) [Fact (0 < L)]

/-- The symmetrised Fourier mode `e_p + e_{(p₂,p₁)}`. -/
def symMode (p : ℤ × ℤ) : PhysicalTwoParticleL2 L :=
  physicalTwoParticleFourierModeLp L p + physicalTwoParticleFourierModeLp L p.swap

theorem symMode_symmetric (p : ℤ × ℤ) : IsSymmetric L (symMode L p) := by
  unfold IsSymmetric symMode
  rw [map_add, swapL_mode, swapL_mode, Prod.swap_swap, add_comm]

theorem coef_symMode (p q : ℤ × ℤ) :
    coef L (symMode L p) q = (if q = p then 1 else 0) + (if q = p.swap then 1 else 0) := by
  unfold symMode
  rw [coef_add, coef_mode, coef_mode]

theorem symMode_isH1 (p : ℤ × ℤ) : IsH1 L (symMode L p) := by
  refine summable_of_ne_finset_zero (s := {p, p.swap}) fun q hq => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
  rw [coef_symMode, if_neg hq.1, if_neg hq.2]
  simp

theorem summable_ind_sector (M : ℤ) (q : ℤ × ℤ) :
    Summable fun n : ℤ => (if ((M - n, n) : ℤ × ℤ) = q then (1 : ℂ) else 0) := by
  refine summable_of_ne_finset_zero (s := {q.2}) fun n hn => ?_
  simp only [Finset.mem_singleton] at hn
  rw [if_neg]
  intro h
  exact hn (congrArg Prod.snd h)

theorem trace_symMode (p : ℤ × ℤ) (M : ℤ) :
    trace L (symMode L p) M = if M = p.1 + p.2 then 2 else 0 := by
  have key : ∀ q : ℤ × ℤ, (∑' n : ℤ, (if ((M - n, n) : ℤ × ℤ) = q then (1 : ℂ) else 0)) =
      if M = q.1 + q.2 then 1 else 0 := by
    intro q
    by_cases hM : M = q.1 + q.2
    · rw [if_pos hM]
      have : ∀ n : ℤ, (if ((M - n, n) : ℤ × ℤ) = q then (1 : ℂ) else 0) =
          if n = q.2 then 1 else 0 := by
        intro n
        by_cases hn : n = q.2
        · subst hn; rw [if_pos rfl, if_pos]; ext <;> simp [hM]
        · rw [if_neg hn, if_neg]; intro h; exact hn (congrArg Prod.snd h)
      simp_rw [this]
      exact tsum_ite_eq q.2 1
    · rw [if_neg hM]
      have : ∀ n : ℤ, (if ((M - n, n) : ℤ × ℤ) = q then (1 : ℂ) else 0) = 0 := by
        intro n
        rw [if_neg]
        intro h
        apply hM
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        simp only at h1 h2
        omega
      simp_rw [this]
      exact tsum_zero
  unfold trace
  simp_rw [coef_symMode]
  rw [Summable.tsum_add (summable_ind_sector M p) (summable_ind_sector M p.swap), key, key]
  by_cases h : M = p.1 + p.2
  · rw [if_pos h, if_pos h, if_pos (by simpa [add_comm] using h)]; norm_num
  · rw [if_neg h, if_neg h, if_neg (by simpa [add_comm] using h)]; norm_num

theorem summable_ind_mul (a : ℤ × ℤ → ℂ) (r : ℤ × ℤ) :
    Summable fun q => a q * (if q = r then (1 : ℂ) else 0) := by
  refine summable_of_ne_finset_zero (s := {r}) fun q hq => ?_
  simp only [Finset.mem_singleton] at hq
  simp [hq]

theorem tsum_ind_mul (a : ℤ × ℤ → ℂ) (r : ℤ × ℤ) :
    ∑' q, a q * (if q = r then (1 : ℂ) else 0) = a r := by
  rw [tsum_eq_single r]
  · simp
  · intro q hq; simp [hq]

theorem mode_of_kato (ε : ℝ) {u f : PhysicalTwoParticleL2 L} (hus : IsSymmetric L u)
    (hfs : IsSymmetric L f)
    (hK : ∀ v, IsSymmetric L v → IsH1 L v → formQ L ε u v = ⟪v, f⟫_ℂ) : ModeEq L ε u f := by
  intro p
  have h := hK (symMode L p) (symMode_symmetric L p) (symMode_isH1 L p)
  have hu' := (isSymmetric_iff L u).1 hus
  have hf' := (isSymmetric_iff L f).1 hfs
  have hR : ⟪symMode L p, f⟫_ℂ = 2 * coef L f p := by
    unfold symMode
    rw [inner_add_left]
    have : ⟪physicalTwoParticleFourierModeLp L p.swap, f⟫_ℂ = coef L f p.swap := rfl
    have h0 : ⟪physicalTwoParticleFourierModeLp L p, f⟫_ℂ = coef L f p := rfl
    rw [this, h0, hf' p]; ring
  have hL1 : ∑' q, (w2 L q : ℂ) * (conj (coef L (symMode L p) q) * coef L u q) =
      2 * (w2 L p : ℂ) * coef L u p := by
    set a : ℤ × ℤ → ℂ := fun q => (w2 L q : ℂ) * coef L u q with ha
    have : ∀ q, (w2 L q : ℂ) * (conj (coef L (symMode L p) q) * coef L u q) =
        a q * (if q = p then (1 : ℂ) else 0) + a q * (if q = p.swap then (1 : ℂ) else 0) := by
      intro q
      rw [coef_symMode, map_add]
      simp only [ha, apply_ite (starRingEnd ℂ), map_one, map_zero]
      ring
    simp_rw [this]
    rw [Summable.tsum_add (summable_ind_mul a p) (summable_ind_mul a p.swap), tsum_ind_mul,
      tsum_ind_mul]
    simp only [ha, w2_swap, hu' p]
    ring
  have hL2 : ∑' M : ℤ, conj (trace L (symMode L p) M) * trace L u M =
      2 * trace L u (p.1 + p.2) := by
    have : ∀ M : ℤ, conj (trace L (symMode L p) M) * trace L u M =
        (if M = p.1 + p.2 then (2 : ℂ) else 0) * trace L u M := by
      intro M
      rw [trace_symMode]
      split_ifs
      · rw [map_ofNat]
      · simp
    simp_rw [this]
    rw [tsum_eq_single (p.1 + p.2)]
    · simp
    · intro M hM; simp [hM]
  unfold formQ at h
  rw [hL1, hL2, hR] at h
  linear_combination (-1 / 2 : ℂ) * h

end LiebLiniger.FixedPeriod.A002
