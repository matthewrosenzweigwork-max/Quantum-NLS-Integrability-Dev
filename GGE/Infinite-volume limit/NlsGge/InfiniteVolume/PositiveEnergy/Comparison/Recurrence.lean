import Mathlib

/-!
# Interior-maximum bound for the finite energy recurrence (MO-09 helper, stage 1 E)


`z_k <= A_* sqrt(z_{k-1} z_{k+1}) + H z_{k-1}`, `1 <= k < s`), and the maximum-principle paragraph
after it: `R_* = 4 A_*`, `T = max{1, 4 H R_*^s}`, `g_k = T^k R_*^{k(s-k)}`. A maximum of `z_k/g_k`
at an interior index is impossible when it is positive, because the recurrence would force
`1 <= 1/4 + 1/4`. Hence `z_j <= g_j (z_0 + z_s)` for `0 <= j <= s`.
Generic: no NLS objects appear.
-/

namespace NlsGge.InfiniteVolume.PositiveEnergy.Comparison

/-- The weight sequence `g_i = T^i R^{i(s-i)}` of the maximum-principle argument. -/
noncomputable def gSeq (T R : ℝ) (s i : ℕ) : ℝ := T ^ i * R ^ (i * (s - i))

lemma gSeq_pos {T R : ℝ} (hT : 0 < T) (hR : 0 < R) (s i : ℕ) : 0 < gSeq T R s i := by
  unfold gSeq
  positivity

/-- Core form: `T` and `R` are arbitrary subject to the two spec inequalities. -/
theorem interior_max_core {A H T R : ℝ} {s : ℕ} (hR : R = 4 * A) (hA : 1 ≤ A) (hH : 0 ≤ H)
    (hT1 : 1 ≤ T) (hTR : 4 * H * R ^ s ≤ T) (z : ℕ → ℝ)
    (hz0 : ∀ i, i ≤ s → 0 ≤ z i)
    (hrec : ∀ k, 1 ≤ k → k < s → z k ≤ A * Real.sqrt (z (k - 1) * z (k + 1)) + H * z (k - 1)) :
    ∀ j, j ≤ s → z j ≤ gSeq T R s j * (z 0 + z s) := by
  have hR1 : 1 ≤ R := by rw [hR]; linarith
  have hRpos : 0 < R := by linarith
  have hTpos : 0 < T := by linarith
  have hgpos : ∀ i, 0 < gSeq T R s i := fun i => gSeq_pos hTpos hRpos s i
  have hg0 : gSeq T R s 0 = 1 := by simp [gSeq]
  have hgs : 1 ≤ gSeq T R s s := by
    unfold gSeq
    simp only [Nat.sub_self, mul_zero, pow_zero, mul_one]
    exact one_le_pow₀ hT1
  -- the maximum of z_i / g_i over 0..s
  obtain ⟨k, hk, hmax⟩ :=
    Finset.exists_max_image (Finset.range (s + 1)) (fun i => z i / gSeq T R s i) ⟨0, by simp⟩
  rw [Finset.mem_range] at hk
  set M := z k / gSeq T R s k with hM_def
  have hle : ∀ i, i ≤ s → z i ≤ M * gSeq T R s i := by
    intro i hi
    have h := hmax i (by simp; omega)
    rw [div_le_iff₀ (hgpos i)] at h
    exact h
  have hzsum : 0 ≤ z 0 + z s := add_nonneg (hz0 0 (Nat.zero_le _)) (hz0 s le_rfl)
  -- key bound: the maximum is at most z_0 + z_s
  have hMbound : M ≤ z 0 + z s := by
    by_cases hM : M ≤ 0
    · linarith
    push Not at hM
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · -- k = 0: M = z_0
      have : M = z 0 := by rw [hM_def, hk0, hg0, div_one]
      linarith [hz0 s le_rfl]
    rcases Nat.lt_or_ge k s with hks | hks
    · -- interior k: contradiction with the recurrence
      exfalso
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      obtain ⟨t, rfl⟩ : ∃ t, s = m + 2 + t := ⟨s - (m + 2), by omega⟩
      have hg0e : gSeq T R (m + 2 + t) m = T ^ m * R ^ (m * (t + 2)) := by
        unfold gSeq
        rw [show m + 2 + t - m = t + 2 by omega]
      have hgke : gSeq T R (m + 2 + t) (m + 1) = T ^ (m + 1) * R ^ ((m * t + m + t) + 1) := by
        unfold gSeq
        rw [show m + 2 + t - (m + 1) = t + 1 by omega]
        congr 2
        ring
      have hgkpe : gSeq T R (m + 2 + t) (m + 2) = T ^ (m + 2) * R ^ ((m + 2) * t) := by
        unfold gSeq
        rw [show m + 2 + t - (m + 2) = t by omega]
      set S : ℝ := T ^ (m + 1) * R ^ (m * t + m + t) with hS_def
      have I1 : gSeq T R (m + 2 + t) m * gSeq T R (m + 2 + t) (m + 2) = S ^ 2 := by
        rw [hg0e, hgkpe, hS_def]
        ring_nf
      have hSpos : 0 < S := by rw [hS_def]; positivity
      have I3 : gSeq T R (m + 2 + t) (m + 1) = R * S := by
        rw [hgke, hS_def]
        ring
      have I4 : A * S = gSeq T R (m + 2 + t) (m + 1) / 4 := by
        rw [I3, hR]
        ring
      have I5 : 4 * H * gSeq T R (m + 2 + t) m ≤ gSeq T R (m + 2 + t) (m + 1) := by
        have hexp : m * (t + 2) ≤ (m * t + m + t + 1) + (m + 2 + t) := by nlinarith
        have hRpow : R ^ (m * (t + 2)) ≤ R ^ ((m * t + m + t + 1) + (m + 2 + t)) :=
          pow_le_pow_right₀ hR1 hexp
        rw [pow_add] at hRpow
        have hT0 : 0 ≤ T ^ m := by positivity
        rw [hg0e, hgke]
        calc 4 * H * (T ^ m * R ^ (m * (t + 2)))
            ≤ 4 * H * (T ^ m * (R ^ (m * t + m + t + 1) * R ^ (m + 2 + t))) := by
              gcongr
          _ = T ^ m * R ^ (m * t + m + t + 1) * (4 * H * R ^ (m + 2 + t)) := by ring
          _ ≤ T ^ m * R ^ (m * t + m + t + 1) * T := by
              gcongr
          _ = T ^ (m + 1) * R ^ ((m * t + m + t) + 1) := by ring
      have hzk : z (m + 1) = M * gSeq T R (m + 2 + t) (m + 1) := by
        rw [hM_def, div_mul_cancel₀ _ (ne_of_gt (hgpos _))]
      have hz_m : z m ≤ M * gSeq T R (m + 2 + t) m := hle m (by omega)
      have hz_mp : z (m + 2) ≤ M * gSeq T R (m + 2 + t) (m + 2) := hle (m + 2) (by omega)
      have hr : z (m + 1) ≤ A * Real.sqrt (z m * z (m + 2)) + H * z m :=
        hrec (m + 1) (by omega) (by omega)
      have hprod : z m * z (m + 2) ≤ (M * S) ^ 2 := by
        have hnn : 0 ≤ M * gSeq T R (m + 2 + t) m := le_trans (hz0 m (by omega)) hz_m
        calc z m * z (m + 2)
            ≤ (M * gSeq T R (m + 2 + t) m) * (M * gSeq T R (m + 2 + t) (m + 2)) :=
              mul_le_mul hz_m hz_mp (hz0 (m + 2) (by omega)) hnn
          _ = (M * S) ^ 2 := by
              rw [show (M * gSeq T R (m + 2 + t) m) * (M * gSeq T R (m + 2 + t) (m + 2))
                  = M ^ 2 * (gSeq T R (m + 2 + t) m * gSeq T R (m + 2 + t) (m + 2)) by ring, I1]
              ring
      have hsq : Real.sqrt (z m * z (m + 2)) ≤ M * S :=
        (Real.sqrt_le_sqrt hprod).trans_eq (Real.sqrt_sq (by positivity))
      have hA1 : A * Real.sqrt (z m * z (m + 2)) ≤ A * (M * S) :=
        mul_le_mul_of_nonneg_left hsq (by linarith)
      have hHz : H * z m ≤ H * (M * gSeq T R (m + 2 + t) m) :=
        mul_le_mul_of_nonneg_left hz_m hH
      have hMS : A * (M * S) = M * (gSeq T R (m + 2 + t) (m + 1) / 4) := by
        rw [← I4]; ring
      have hHM : H * (M * gSeq T R (m + 2 + t) m) ≤ M * (gSeq T R (m + 2 + t) (m + 1) / 4) := by
        have := mul_le_mul_of_nonneg_left I5 hM.le
        nlinarith
      have hpos : 0 < M * gSeq T R (m + 2 + t) (m + 1) := mul_pos hM (hgpos _)
      rw [hzk] at hr
      linarith
    · -- k = s: M = z_s / g_s <= z_s
      have hks' : k = s := le_antisymm (by omega) hks
      have hMs : M ≤ z s := by
        rw [hM_def, hks']
        exact (div_le_self (hz0 s le_rfl) hgs)
      linarith [hz0 0 (Nat.zero_le _)]
  intro j hj
  calc z j ≤ M * gSeq T R s j := hle j hj
    _ ≤ (z 0 + z s) * gSeq T R s j := mul_le_mul_of_nonneg_right hMbound (hgpos j).le
    _ = gSeq T R s j * (z 0 + z s) := mul_comm _ _

/-- The spec's instance: `R_* = 4 A_*` and `T = max{1, 4 H R_*^s}` (spec `eq:C07-energy-finitez`
and the paragraph after it). -/
theorem interior_max_bound {A H : ℝ} {s : ℕ} (hA : 1 ≤ A) (hH : 0 ≤ H) (z : ℕ → ℝ)
    (hz0 : ∀ i, i ≤ s → 0 ≤ z i)
    (hrec : ∀ k, 1 ≤ k → k < s → z k ≤ A * Real.sqrt (z (k - 1) * z (k + 1)) + H * z (k - 1)) :
    ∀ j, j ≤ s →
      z j ≤ gSeq (max 1 (4 * H * (4 * A) ^ s)) (4 * A) s j * (z 0 + z s) :=
  interior_max_core rfl hA hH (le_max_left _ _) (le_max_right _ _) z hz0 hrec

end NlsGge.InfiniteVolume.PositiveEnergy.Comparison
