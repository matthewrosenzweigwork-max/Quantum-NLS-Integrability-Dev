import NlsGge.InfiniteVolume.Hierarchy.BorelClassEnergy

/-!
# HI-12, part 3: the energy characterization of `𝓗` (hard-chain, round 73)

`mem_canonicalPathClass_iff`: `f ∈ 𝓗` iff `f ∈ 𝒢` and for every level `n`, real `T > 0`, `ε > 0` there is `C` with
`sup_{t ∈ [-T,T]^{n+1}} ∫_{-L}^{L} e^H_{1/2}(f_n(t);x) dx ≤ C L^{1+ε}` for all real `L ≥ 1` (full energy).
Source route (proof:HI-12): monotone convergence in the density cutoff `N` (`positiveEnergy = ⨆_N` partial sums), the
constant precedes `N` and `L`; real radii `L ≤ ⌈L⌉ ≤ 2L`; integer boxes contain real boxes; `ε` versus `1/k`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal ContDiff

namespace NlsGge.InfiniteVolume.Hierarchy

theorem truncatedEnergy_le_positiveEnergy (c : ℕ → ℝ≥0) (aH rH : ℝ) (N : ℕ) (u : ℝ → ℂ) (x : ℝ) :
    truncatedEnergy c aH rH N u x ≤ positiveEnergy c aH rH u x :=
  ENNReal.sum_le_tsum _

theorem positiveEnergy_eq_iSup_truncated (c : ℕ → ℝ≥0) (aH rH : ℝ) (u : ℝ → ℂ) (x : ℝ) :
    positiveEnergy c aH rH u x = ⨆ N : ℕ, truncatedEnergy c aH rH N u x := by
  unfold positiveEnergy truncatedEnergy
  exact ENNReal.tsum_eq_iSup_nat' (tendsto_add_atTop_nat 1)

theorem lintegral_positiveEnergy_slice (c : ℕ → ℝ≥0) (aH rH : ℝ) (f : CompatiblePath) (n : ℕ)
    (t : Fin (n + 1) → ℝ) (s : Set ℝ) :
    ∫⁻ x in s, positiveEnergy c aH rH (levelSlice f n t) x =
      ⨆ N : ℕ, ∫⁻ x in s, truncatedEnergy c aH rH N (levelSlice f n t) x := by
  simp_rw [positiveEnergy_eq_iSup_truncated]
  refine lintegral_iSup (fun N => measurable_truncatedEnergy_at c aH rH n N f t) ?_
  intro N N' hNN' x
  exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (by omega))

theorem rpow_ceil_le {L : ℝ} (hL : 1 ≤ L) {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hkε : 1 / (k : ℝ) ≤ ε) :
    ((⌈L⌉₊ : ℕ) : ℝ) ^ (1 + 1 / (k : ℝ)) ≤ 4 * L ^ (1 + ε) := by
  have hL0 : 0 ≤ L := by linarith
  have hk1 : 1 / (k : ℝ) ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hk)]; exact_mod_cast hk
  have hk0 : 0 ≤ 1 / (k : ℝ) := by positivity
  have hc : ((⌈L⌉₊ : ℕ) : ℝ) ≤ 2 * L := by
    have := Nat.ceil_lt_add_one hL0; linarith
  calc ((⌈L⌉₊ : ℕ) : ℝ) ^ (1 + 1 / (k : ℝ)) ≤ (2 * L) ^ (1 + 1 / (k : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hc (by linarith)
    _ = 2 ^ (1 + 1 / (k : ℝ)) * L ^ (1 + 1 / (k : ℝ)) := Real.mul_rpow (by norm_num) hL0
    _ ≤ 4 * L ^ (1 + ε) := by
        have h2 : (2 : ℝ) ^ (1 + 1 / (k : ℝ)) ≤ 2 ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        have h4 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
        have hLp : L ^ (1 + 1 / (k : ℝ)) ≤ L ^ (1 + ε) := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
        have hp0 : 0 ≤ L ^ (1 + 1 / (k : ℝ)) := by positivity
        rw [h4] at h2
        nlinarith

/-- **the energy characterization of `𝓗`** -/
theorem mem_canonicalPathClass_iff (c : ℕ → ℝ≥0) (aH : ℝ) (f : CompatiblePath) :
    f ∈ canonicalPathClass c aH ↔
      f ∈ mixedJetClass ∧
      ∀ (n : ℕ) (T : ℝ), 0 < T → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ L : ℝ, 1 ≤ L →
        (⨆ t ∈ {t : Fin (n + 1) → ℝ | ∀ i, t i ∈ Icc (-T) T},
          ∫⁻ x in Icc (-L) L, positiveEnergy c aH (1 / 2) (levelSlice f n t) x) ≤
          ENNReal.ofReal (C * L ^ (1 + ε)) := by
  constructor
  · rintro ⟨hG, hE⟩
    refine ⟨hG, fun n T hT ε hε => ?_⟩
    have hT' : 1 ≤ ⌈T⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hT).ne'
    have hk : 1 ≤ ⌈1 / ε⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
    have hkε : 1 / ((⌈1 / ε⌉₊ : ℕ) : ℝ) ≤ ε := by
      rw [div_le_iff₀ (by exact_mod_cast Nat.lt_of_lt_of_le one_pos hk)]
      have := Nat.le_ceil (1 / ε)
      rw [div_le_iff₀ hε] at this
      linarith
    obtain ⟨M, hM⟩ := hE n ⌈T⌉₊ ⌈1 / ε⌉₊ hT' hk
    refine ⟨4 * M, fun L hL => iSup₂_le fun t ht => ?_⟩
    have hL0 : 0 ≤ L := by linarith
    have hL'1 : 1 ≤ ⌈L⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
    have hsub : Icc (-L) L ⊆ Icc (-((⌈L⌉₊ : ℕ) : ℝ)) ((⌈L⌉₊ : ℕ) : ℝ) :=
      Icc_subset_Icc (by linarith [Nat.le_ceil L]) (Nat.le_ceil L)
    have htT : t ∈ {t : Fin (n + 1) → ℝ | ∀ i, t i ∈ Icc (-((⌈T⌉₊ : ℕ) : ℝ)) ((⌈T⌉₊ : ℕ) : ℝ)} := by
      intro i
      have hi := ht i
      exact ⟨by linarith [hi.1, Nat.le_ceil T], le_trans hi.2 (Nat.le_ceil T)⟩
    calc ∫⁻ x in Icc (-L) L, positiveEnergy c aH (1 / 2) (levelSlice f n t) x
        ≤ ∫⁻ x in Icc (-((⌈L⌉₊ : ℕ) : ℝ)) ((⌈L⌉₊ : ℕ) : ℝ), positiveEnergy c aH (1 / 2) (levelSlice f n t) x :=
          lintegral_mono_set hsub
      _ = ⨆ N : ℕ, ∫⁻ x in Icc (-((⌈L⌉₊ : ℕ) : ℝ)) ((⌈L⌉₊ : ℕ) : ℝ),
            truncatedEnergy c aH (1 / 2) N (levelSlice f n t) x := lintegral_positiveEnergy_slice _ _ _ _ _ _ _
      _ ≤ ENNReal.ofReal ((M : ℝ) * ((⌈L⌉₊ : ℕ) : ℝ) ^ (1 + 1 / ((⌈1 / ε⌉₊ : ℕ) : ℝ))) := by
          refine iSup_le fun N => le_trans ?_ (hM ⌈L⌉₊ N hL'1)
          unfold levelBoxEnergy
          exact le_iSup₂_of_le (f := fun t (_ : t ∈ {t : Fin (n + 1) → ℝ | ∀ i,
              t i ∈ Icc (-((⌈T⌉₊ : ℕ) : ℝ)) ((⌈T⌉₊ : ℕ) : ℝ)}) =>
            ∫⁻ x in Icc (-((⌈L⌉₊ : ℕ) : ℝ)) ((⌈L⌉₊ : ℕ) : ℝ),
              truncatedEnergy c aH (1 / 2) N (levelSlice f n t) x) t htT le_rfl
      _ ≤ ENNReal.ofReal (4 * M * L ^ (1 + ε)) := by
          apply ENNReal.ofReal_le_ofReal
          have := rpow_ceil_le hL hk hkε
          have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
          nlinarith
  · rintro ⟨hG, hR⟩
    refine ⟨hG, fun n T k hT hk => ?_⟩
    obtain ⟨C, hC⟩ := hR n T (by exact_mod_cast Nat.lt_of_lt_of_le one_pos hT) (1 / (k : ℝ))
      (by have : (0 : ℝ) < k := by exact_mod_cast Nat.lt_of_lt_of_le one_pos hk
          positivity)
    refine ⟨⌈C⌉₊, fun L N hL => ?_⟩
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
    unfold levelBoxEnergy
    refine iSup₂_le fun t ht => ?_
    calc ∫⁻ x in Icc (-(L : ℝ)) L, truncatedEnergy c aH (1 / 2) N (levelSlice f n t) x
        ≤ ∫⁻ x in Icc (-(L : ℝ)) L, positiveEnergy c aH (1 / 2) (levelSlice f n t) x :=
          lintegral_mono fun x => truncatedEnergy_le_positiveEnergy _ _ _ _ _ _
      _ ≤ ⨆ t ∈ {t : Fin (n + 1) → ℝ | ∀ i, t i ∈ Icc (-(T : ℝ)) T},
            ∫⁻ x in Icc (-(L : ℝ)) L, positiveEnergy c aH (1 / 2) (levelSlice f n t) x :=
          le_iSup₂_of_le (f := fun t (_ : t ∈ {t : Fin (n + 1) → ℝ | ∀ i, t i ∈ Icc (-(T : ℝ)) T}) =>
            ∫⁻ x in Icc (-(L : ℝ)) L, positiveEnergy c aH (1 / 2) (levelSlice f n t) x) t ht le_rfl
      _ ≤ ENNReal.ofReal (C * (L : ℝ) ^ (1 + 1 / (k : ℝ))) := hC L hL1
      _ ≤ ENNReal.ofReal ((⌈C⌉₊ : ℝ) * (L : ℝ) ^ (1 + 1 / (k : ℝ))) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity))

end NlsGge.InfiniteVolume.Hierarchy
