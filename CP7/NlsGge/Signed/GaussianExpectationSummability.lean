import NlsGge.Signed.GaussianWords
import NlsGge.Signed.GaussianWordDefinitions
import NlsGge.Signed.GaussianWordMomentFiniteness
import NlsGge.Signed.CovarianceConvolutionFinal
import NlsGge.InfiniteVolume.Moments.CovarianceMoments
import NlsGge.Signed.GaussianExpectationSummabilityAux

/-!
# FP-18: absolute summability of the Gaussian nonlinear expectation (`thm:FP-18`)

Bridge lemma `covarianceMomentReal_eq_lattice` (the real value of the half-line covariance moment equals the
symmetric lattice sum controlled by MO-16), followed by the assembly (see the end of the file).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal

namespace NlsGge.Signed.Periodic

theorem evenSeries_neg_FP18 (sc : ℕ → ℝ) (r : ℝ) : evenSeries sc (-r) = evenSeries sc r := by
  unfold evenSeries
  congr 1
  funext j
  rw [pow_mul, pow_mul, neg_sq]

/-- The real value of `M_{2j,L}` is the symmetric lattice sum `L⁻¹ ∑_{n∈ℤ} |ξ_n|^{2j}/S(ξ_n)`. -/
theorem covarianceMomentReal_eq_lattice {p b η L : ℝ} {sc : ℕ → ℝ} (hp : 2 < p) (hb : 0 < b)
    (hη : 0 < η) (hL : 0 < L) (hS : ∀ r : ℝ, η * factorialSymbol p b r ≤ evenSeries sc r) (j : ℕ)
    (hfin : covarianceMoment (evenSeries sc) L (2 * j) < ⊤)
    (hsum : Summable (fun n : ℤ => |2 * Real.pi * n / L| ^ (2 * j) / evenSeries sc (2 * Real.pi * n / L))) :
    covarianceMomentRealOf hfin = (1 / L) * ∑' n : ℤ,
      |2 * Real.pi * n / L| ^ (2 * j) / evenSeries sc (2 * Real.pi * n / L) := by
  have hSpos : ∀ r : ℝ, 0 < evenSeries sc r := fun r => sourceSymbol_pos hp hb hη hS r
  set d : ℕ := 2 * j with hd
  have hξ : ∀ m : ℕ, 0 ≤ physicalFrequency L ((m : ℤ) + 1) := by
    intro m; dsimp [physicalFrequency]; positivity
  -- real series of the positive lattice
  set g : ℕ → ℝ := fun m => 2 / (L * evenSeries sc (physicalFrequency L ((m : ℤ) + 1))) *
    physicalFrequency L ((m : ℤ) + 1) ^ d with hg
  have hg0 : ∀ m, 0 ≤ g m := fun m => by
    have := hSpos (physicalFrequency L ((m : ℤ) + 1))
    have := hξ m
    simp only [hg]; positivity
  have hgs : Summable g := by
    have h1 := ((summable_source_covariance hp hb hη hL hS d).comp_injective
      (i := Nat.succ) Nat.succ_injective).mul_left (2 / L)
    convert h1 using 1
    ext m
    simp only [hg, Function.comp_apply, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
    field_simp
  -- the extended value
  have hlint : (∫⁻ x, ENNReal.ofReal (x ^ d) ∂(halfLineCovarianceMeasure (evenSeries sc) L)) =
      ENNReal.ofReal (1 / (L * evenSeries sc 0) * (0 : ℝ) ^ d) + ENNReal.ofReal (∑' m, g m) := by
    unfold halfLineCovarianceMeasure
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_dirac, lintegral_sum_measure,
      ENNReal.ofReal_tsum_of_nonneg hg0 hgs]
    congr 1
    · rw [smul_eq_mul, ← ENNReal.ofReal_mul (by
        have := hSpos 0
        positivity)]
    · apply tsum_congr
      intro m
      rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, ← ENNReal.ofReal_mul (by
        exact (div_pos (by norm_num) (mul_pos hL (hSpos _))).le)]
  unfold covarianceMomentRealOf
  rw [covarianceMoment_eq_lintegral hL, hlint,
    ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by
      have := hSpos 0
      positivity),
    ENNReal.toReal_ofReal (tsum_nonneg hg0)]
  -- lattice sum over ℤ
  set h : ℤ → ℝ := fun n => |2 * Real.pi * n / L| ^ (2 * j) / evenSeries sc (2 * Real.pi * n / L) with hh
  have hneg : ∀ n : ℤ, h (-n) = h n := by
    intro n
    simp only [hh]
    have : 2 * Real.pi * ((-n : ℤ) : ℝ) / L = -(2 * Real.pi * (n : ℝ) / L) := by push_cast; ring
    rw [this, abs_neg, evenSeries_neg_FP18]
  have hsum1 : Summable (fun m : ℕ => h ((m : ℤ))) := hsum.comp_injective (i := fun m : ℕ => (m : ℤ)) Nat.cast_injective
  have hsum2 : Summable (fun m : ℕ => h (-((m : ℤ) + 1))) := by
    refine (hsum.comp_injective (i := fun m : ℕ => -((m : ℤ) + 1)) ?_)
    intro a c hac; simpa using hac
  have hz : (∑' n : ℤ, h n) = ∑' m : ℕ, h (m : ℤ) + ∑' m : ℕ, h (-((m : ℤ) + 1)) :=
    tsum_of_nat_of_neg_add_one hsum1 hsum2
  have hz2 : (∑' m : ℕ, h (m : ℤ)) = h 0 + ∑' m : ℕ, h ((m : ℤ) + 1) := by
    have := hsum1.tsum_eq_zero_add
    simpa using this
  have hz3 : ∀ m : ℕ, h (-((m : ℤ) + 1)) = h ((m : ℤ) + 1) := fun m => hneg _
  have hgh : ∀ m : ℕ, g m = 2 / L * h ((m : ℤ) + 1) := by
    intro m
    simp only [hg, hh, physicalFrequency]
    rw [abs_of_nonneg (by have := hξ m; dsimp [physicalFrequency] at this; exact this)]
    field_simp
    first | rfl | rw [hd]
  have hh0 : h 0 = (0 : ℝ) ^ d / evenSeries sc 0 := by
    simp only [hh]; simp [hd]
  have hsh : Summable (fun m : ℕ => h ((m : ℤ) + 1)) :=
    hsum.comp_injective (i := fun m : ℕ => (m : ℤ) + 1) (by intro a c hac; simpa using hac)
  rw [hz, hz2]
  simp_rw [hz3]
  rw [tsum_congr hgh, tsum_mul_left, hh0]
  field_simp
  ring

theorem covarianceMomentRealOf_congr {S : ℝ → ℝ} {L : ℝ} {d d' : ℕ} (h : d = d')
    (hf : covarianceMoment S L d < ⊤) (hf' : covarianceMoment S L d' < ⊤) :
    covarianceMomentRealOf hf = covarianceMomentRealOf hf' := by
  subst h; rfl

theorem absoluteContributions_nonneg (S : ℝ → ℝ) (L : ℝ) (N n k : ℕ) :
    0 ≤ GaussianWordDraft.absoluteContributions S L N n k := by
  unfold GaussianWordDraft.absoluteContributions
  exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg
    (fun _ _ => abs_nonneg _)))

set_option maxHeartbeats 1000000 in
theorem gaussian_nonlinear_expectation_summable (p b B_S η : ℝ) (hp : 2 < p) (hb : 0 < b)
    (hB : 0 < B_S) (hη : 0 < η) :
    ∃ C C₀ C₁ : ℝ, 0 < C ∧ 0 < C₀ ∧ 0 < C₁ ∧
      -- the displayed double majorant (j ≥ 0, k ≥ 1, written with k+1) has finite sum
      Summable (fun jk : ℕ × ℕ =>
        B_S * C₁ * (32 * C₀ * b ^ 2) ^ (jk.2 + 1) * (((jk.2 + 1 : ℕ) : ℝ) + 1) *
          (((jk.1 : ℝ) + 1) ^ (p / 2 - 1)) *
          ((jk.1.factorial : ℝ) / ((jk.1 + (jk.2 + 1)).factorial : ℝ)) ^ (p - 1)) ∧
      ∀ sc : ℕ → ℝ, (∀ j : ℕ, |sc j| ≤ B_S * factorialWeight p b j) →
        (∀ r : ℝ, η * factorialSymbol p b r ≤ evenSeries sc r) →
        ∀ L : ℝ, 1 ≤ L → ∀ N : ℕ,
          (∀ j : ℕ, ∃ hfin : covarianceMoment (evenSeries sc) L (2 * j) < ⊤,
            covarianceMomentRealOf hfin ≤
              C₁ * (b ^ (2 * j))⁻¹ * ((j.factorial : ℝ) ^ p) * (((j : ℝ) + 1) ^ (p / 2 - 1))) ∧
          (∀ n k : ℕ, 1 ≤ k → k ≤ n →
            ∃ hfin : covarianceMoment (evenSeries sc) L (2 * n - 2 * k) < ⊤,
              |wordSectorCoefficient (evenSeries sc) L N n k| ≤
                  (32 * C₀) ^ k * ((k + 1).factorial : ℝ) * (n.choose k : ℝ) *
                    covarianceMomentRealOf hfin ∧
              GaussianWordDraft.absoluteContributions (evenSeries sc) L N n k ≤
                  (32 * C₀) ^ k * ((k + 1).factorial : ℝ) * (n.choose k : ℝ) *
                    covarianceMomentRealOf hfin) ∧
          (Summable (fun n : ℕ => |sc (n + 1)| *
              ∑ k ∈ Finset.Icc 1 (n + 1), |wordSectorCoefficient (evenSeries sc) L N (n + 1) k|) ∧
            ∑' n : ℕ, |sc (n + 1)| *
              ∑ k ∈ Finset.Icc 1 (n + 1), |wordSectorCoefficient (evenSeries sc) L N (n + 1) k| ≤ C) ∧
          (Summable (fun n : ℕ => |sc (n + 1)| *
              ∑ k ∈ Finset.Icc 1 (n + 1), GaussianWordDraft.absoluteContributions (evenSeries sc) L N (n + 1) k) ∧
            ∑' n : ℕ, |sc (n + 1)| *
              ∑ k ∈ Finset.Icc 1 (n + 1), GaussianWordDraft.absoluteContributions (evenSeries sc) L N (n + 1) k ≤ C) ∧
          (∀ j k : ℕ, 1 ≤ k →
            |sc (j + k)| * GaussianWordDraft.absoluteContributions (evenSeries sc) L N (j + k) k ≤
              B_S * C₁ * (32 * C₀ * b ^ 2) ^ k * ((k : ℝ) + 1) * (((j : ℝ) + 1) ^ (p / 2 - 1)) *
                ((j.factorial : ℝ) / ((j + k).factorial : ℝ)) ^ (p - 1) ∧
            |sc (j + k)| * |wordSectorCoefficient (evenSeries sc) L N (j + k) k| ≤
              B_S * C₁ * (32 * C₀ * b ^ 2) ^ k * ((k : ℝ) + 1) * (((j : ℝ) + 1) ^ (p / 2 - 1)) *
                ((j.factorial : ℝ) / ((j + k).factorial : ℝ)) ^ (p - 1)) := by
  obtain ⟨C₀, hC₀, hFP16, hword⟩ := gaussian_word_bound p b B_S η hp hb hB hη
  obtain ⟨C₁, hC₁, hMO⟩ := NlsGge.InfiniteVolume.Moments.covariance_moments_same_radius p b η hp hb hη
  have hp1 : 0 < p - 1 := by linarith
  set a : ℝ := 32 * C₀ * b ^ 2 with ha
  have ha0 : 0 ≤ a := by positivity
  set U : ℕ → ℝ := fun j => (((j : ℝ) + 1) ^ (p / 2))⁻¹ with hU
  set V : ℕ → ℝ := fun k => a ^ k * ((k : ℝ) + 1) / ((k.factorial : ℝ) ^ (p - 1)) with hV
  have hU0 : ∀ j, 0 ≤ U j := fun j => by simp only [hU]; positivity
  have hV0 : ∀ k, 0 ≤ V k := fun k => by simp only [hV]; positivity
  have hUs : Summable U := NlsGge.Signed.NonlinearSummableAux.summable_shift_rpow_inv (s := p / 2) (by linarith)
  have hVs : Summable V := by
    have := NlsGge.Signed.NonlinearSummableAux.summable_geom_succ_div_factorial_rpow a (p - 1) hp1
    simpa [abs_of_nonneg ha0] using this
  -- (3) majorant by U V
  have hUV : ∀ j k : ℕ, 1 ≤ k →
      B_S * C₁ * a ^ k * ((k : ℝ) + 1) * (((j : ℝ) + 1) ^ (p / 2 - 1)) *
          ((j.factorial : ℝ) / ((j + k).factorial : ℝ)) ^ (p - 1) ≤ B_S * C₁ * (V k * U j) := by
    intro j k hk
    have h1 := NlsGge.Signed.NonlinearSummableAux.factorial_ratio_rpow_le j k hk hp1
    have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hexp : ((j : ℝ) + 1) ^ (p / 2 - 1) * ((((j : ℝ) + 1) ^ (p - 1))⁻¹) = U j := by
      simp only [hU]
      rw [← Real.rpow_neg hj1.le, ← Real.rpow_add hj1, ← Real.rpow_neg hj1.le]
      congr 1; ring
    calc B_S * C₁ * a ^ k * ((k : ℝ) + 1) * (((j : ℝ) + 1) ^ (p / 2 - 1)) *
          ((j.factorial : ℝ) / ((j + k).factorial : ℝ)) ^ (p - 1)
        ≤ B_S * C₁ * a ^ k * ((k : ℝ) + 1) * (((j : ℝ) + 1) ^ (p / 2 - 1)) *
          (((k.factorial : ℝ) ^ (p - 1))⁻¹ * ((((j : ℝ) + 1) ^ (p - 1))⁻¹)) := by gcongr
      _ = B_S * C₁ * (V k * U j) := by
        rw [← hexp]; simp only [hV]; field_simp
  refine ⟨B_S * C₁ * ((∑' k, V k) * (∑' j, U j)) + 1, C₀, C₁, by positivity, hC₀, hC₁, ?_, ?_⟩
  · have hVs1 : Summable (fun k : ℕ => V (k + 1)) := (summable_nat_add_iff 1).2 hVs
    have hprod : Summable (fun jk : ℕ × ℕ => U jk.1 * V (jk.2 + 1)) :=
      Summable.mul_of_nonneg hUs hVs1 (fun j => hU0 j) (fun k => hV0 _)
    refine Summable.of_nonneg_of_le (fun jk => ?_) (fun jk => ?_) (hprod.mul_left (B_S * C₁))
    · have hjk := hU0 jk.1
      have h1 : (0 : ℝ) ≤ (((jk.1 : ℝ) + 1) ^ (p / 2 - 1)) := by positivity
      have h2 : (0 : ℝ) ≤ ((jk.1.factorial : ℝ) / ((jk.1 + (jk.2 + 1)).factorial : ℝ)) ^ (p - 1) := by positivity
      positivity
    · have := hUV jk.1 (jk.2 + 1) (by omega)
      calc _ ≤ B_S * C₁ * (V (jk.2 + 1) * U jk.1) := by simpa using this
        _ = B_S * C₁ * (U jk.1 * V (jk.2 + 1)) := by ring
  intro sc hsc hS L hL N
  have hL0 : 0 < L := by linarith
  -- (1) moment bound
  have hmom : ∀ j : ℕ, ∃ hfin : covarianceMoment (evenSeries sc) L (2 * j) < ⊤,
      covarianceMomentRealOf hfin ≤
        C₁ * (b ^ (2 * j))⁻¹ * ((j.factorial : ℝ) ^ p) * (((j : ℝ) + 1) ^ (p / 2 - 1)) := by
    intro j
    have hfin := covarianceMoment_lt_top hp hb hη hL0 hS (2 * j)
    refine ⟨hfin, ?_⟩
    obtain ⟨hsum, hbd⟩ := (hMO sc B_S hsc hS j L hL).2
    rw [covarianceMomentReal_eq_lattice hp hb hη hL0 hS j hfin hsum]
    exact hbd
  -- (2) pointwise majorant, both versions
  have hmaj : ∀ j k : ℕ, 1 ≤ k →
      (|sc (j + k)| * GaussianWordDraft.absoluteContributions (evenSeries sc) L N (j + k) k ≤
        B_S * C₁ * a ^ k * ((k : ℝ) + 1) * (((j : ℝ) + 1) ^ (p / 2 - 1)) *
          ((j.factorial : ℝ) / ((j + k).factorial : ℝ)) ^ (p - 1)) ∧
      (|sc (j + k)| * |wordSectorCoefficient (evenSeries sc) L N (j + k) k| ≤
        B_S * C₁ * a ^ k * ((k : ℝ) + 1) * (((j : ℝ) + 1) ^ (p / 2 - 1)) *
          ((j.factorial : ℝ) / ((j + k).factorial : ℝ)) ^ (p - 1)) := by
    intro j k hk
    obtain ⟨hfin, hT, hA⟩ := hword sc hsc hS L hL N (j + k) k hk (by omega)
    obtain ⟨hfin', hM⟩ := hmom j
    have e : 2 * (j + k) - 2 * k = 2 * j := by omega
    have hMeq := covarianceMomentRealOf_congr (S := evenSeries sc) (L := L) e hfin hfin'
    rw [hMeq] at hT hA
    have hM0 : 0 ≤ covarianceMomentRealOf hfin' := ENNReal.toReal_nonneg
    have hs : |sc (j + k)| ≤ B_S * (b ^ (2 * (j + k)) / ((((j + k).factorial : ℕ) : ℝ) ^ p)) := hsc (j + k)
    refine ⟨?_, ?_⟩
    · have := NlsGge.Signed.NonlinearSummableAux.sector_majorant_algebra hp hb hB.le hC₀.le hC₁.le j k hk
        (sc (j + k)) (GaussianWordDraft.absoluteContributions (evenSeries sc) L N (j + k) k)
        (covarianceMomentRealOf hfin') hs
        (by rw [abs_of_nonneg (absoluteContributions_nonneg _ _ _ _ _)]; exact hA) hM0 hM
      rwa [abs_of_nonneg (absoluteContributions_nonneg _ _ _ _ _)] at this
    · exact NlsGge.Signed.NonlinearSummableAux.sector_majorant_algebra hp hb hB.le hC₀.le hC₁.le j k hk
        (sc (j + k)) (wordSectorCoefficient (evenSeries sc) L N (j + k) k)
        (covarianceMomentRealOf hfin') hs hT hM0 hM
  have hKnn : 0 ≤ B_S * C₁ := by positivity
  have key : ∀ F : ℕ → ℕ → ℝ, (∀ n k, 0 ≤ F n k) →
      (∀ j k : ℕ, 1 ≤ k → |sc (j + k)| * F (j + k) k ≤ B_S * C₁ * (V k * U j)) →
      Summable (fun n : ℕ => |sc (n + 1)| * ∑ k ∈ Finset.Icc 1 (n + 1), F (n + 1) k) ∧
        ∑' n : ℕ, |sc (n + 1)| * ∑ k ∈ Finset.Icc 1 (n + 1), F (n + 1) k ≤
          B_S * C₁ * ((∑' k, V k) * (∑' j, U j)) + 1 := by
    intro F hF0 hF
    have hWle : ∀ n : ℕ, |sc (n + 1)| * ∑ k ∈ Finset.Icc 1 (n + 1), F (n + 1) k ≤
        (B_S * C₁) * ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (n + 1), V x.1 * U x.2 := by
      intro n
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => V i * U j) (n + 1), Finset.mul_sum]
      calc ∑ k ∈ Finset.Icc 1 (n + 1), |sc (n + 1)| * F (n + 1) k
          ≤ ∑ k ∈ Finset.Icc 1 (n + 1), B_S * C₁ * (V k * U (n + 1 - k)) := by
            apply Finset.sum_le_sum
            intro k hk
            have hk1 := (Finset.mem_Icc.1 hk).1
            have hk2 := (Finset.mem_Icc.1 hk).2
            have e : (n + 1 - k) + k = n + 1 := by omega
            have := hF (n + 1 - k) k hk1
            rwa [e] at this
        _ ≤ ∑ k ∈ Finset.range (n + 1).succ, B_S * C₁ * (V k * U (n + 1 - k)) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro k hk
              have := Finset.mem_Icc.1 hk
              exact Finset.mem_range.2 (by omega)
            · intro k _ _
              exact mul_nonneg hKnn (mul_nonneg (hV0 k) (hU0 _))
        _ = _ := by rw [Finset.mul_sum] 
    have hW0 : ∀ n : ℕ, 0 ≤ |sc (n + 1)| * ∑ k ∈ Finset.Icc 1 (n + 1), F (n + 1) k := fun n =>
      mul_nonneg (abs_nonneg _) (Finset.sum_nonneg (fun k _ => hF0 _ _))
    obtain ⟨hs1, hs2⟩ := NlsGge.Signed.NonlinearSummableAux.summable_antidiagonal_majorant hV0 hU0 hVs hUs hW0 hKnn hWle
    exact ⟨hs1, hs2.trans (by linarith)⟩
  have hTnn : ∀ n k, 0 ≤ |wordSectorCoefficient (evenSeries sc) L N n k| := fun _ _ => abs_nonneg _
  refine ⟨hmom, fun n k hk hkn => ?_, ?_, ?_, ?_⟩
  · obtain ⟨hfin, hT, hA⟩ := hword sc hsc hS L hL N n k hk hkn
    exact ⟨hfin, hT, hA⟩
  · exact key (fun n k => |wordSectorCoefficient (evenSeries sc) L N n k|) hTnn
      (fun j k hk => (hmaj j k hk).2.trans (by
        have := hUV j k hk
        simpa [mul_assoc, mul_comm, mul_left_comm] using this))
  · exact key (fun n k => GaussianWordDraft.absoluteContributions (evenSeries sc) L N n k)
      (fun n k => absoluteContributions_nonneg _ _ _ _ _)
      (fun j k hk => (hmaj j k hk).1.trans (by
        have := hUV j k hk
        simpa [mul_assoc, mul_comm, mul_left_comm] using this))
  · intro j k hk
    have h1 := hmaj j k hk
    exact ⟨h1.1, h1.2⟩

end NlsGge.Signed.Periodic
