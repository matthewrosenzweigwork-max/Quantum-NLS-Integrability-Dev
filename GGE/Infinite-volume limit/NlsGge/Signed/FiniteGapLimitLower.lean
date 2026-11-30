import NlsGge.Signed.FiniteGapLimitExhaustion
import NlsGge.Signed.Retained.InverseSobolev

set_option autoImplicit false
noncomputable section

/-! ===== Round 95 (hard-chain), part E: the uniform positive lower bound over ALL finite active sets.
On the unit ball of `H` the remainder is uniformly bounded: `Φ_L⁻¹ y` has a uniform `H¹` bound (H ↪ h¹ and the
inverse Sobolev bound), so FP-03 clause (3') bounds each gap term by `C S(2πn/L) |y_n|² ⟨n⟩^{2/p−2}`, and since
`s < 1 − 1/p` (so `2/p − 2 < −2s`) one has `⟨n⟩^{2/p−2} ≤ ⟨n⟩^{−2s} ≤ K (1 + (2πn/L)²)^{−s}`, i.e. each term is at most
`C' · (CM weight)_n |y_n|²`, summing to `C' ‖y‖² ≤ C'`.  Projections do not increase the norm, and the Gaussian
gives the unit ball positive mass (`gaussian_support`): `Z^{fg}_{rel}(Λ) ≥ e^{−K} Γ(B₁) > 0`. -/

namespace NlsGge.Signed.Periodic.FP04HC
open NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Pilot NlsGge.InfiniteVolume NlsGge.Birkhoff
open NlsGge.GKDefinitionDesign NlsGge.Probability NlsGge.Signed.Periodic.FiniteGap
open NlsGge.Signed.Periodic.CP7PhysicalPeriodProbe NlsGge.SpectralFoundations NlsGge.Sobolev38 NlsGge.Atomic.Common
open MeasureTheory Filter Topology
open scoped ENNReal

section E
variable {p b : ℝ} {σ : ℕ → ℝ} [Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ)]

theorem one_le_jb (n : ℤ) : 1 ≤ japaneseBracket n := by
  unfold japaneseBracket
  have h := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + (n : ℝ) ^ 2 by nlinarith [sq_nonneg (n : ℝ)])
  rwa [Real.sqrt_one] at h

theorem jb_rpow_two (n : ℤ) : Real.rpow (japaneseBracket n) (2 * ((1 : ℕ) : ℝ)) = 1 + (n : ℝ) ^ 2 := by
  have h : (2 * ((1 : ℕ) : ℝ)) = ((2 : ℕ) : ℝ) := by norm_num
  rw [h]
  show japaneseBracket n ^ ((2 : ℕ) : ℝ) = _
  rw [Real.rpow_natCast]
  unfold japaneseBracket
  rw [Real.sq_sqrt (by positivity)]

/-- **the explicit `s < 1 − 1/p` comparison**: `⟨n⟩^{2/p−2} ≤ (1+n²)^{−s}` -/
theorem jb_rpow_le (hp : 2 < p) (s : ℝ) (hs2 : s < 1 - 1 / p) (n : ℤ) :
    Real.rpow (japaneseBracket n) (2 / p - 2) ≤ (1 + (n : ℝ) ^ 2) ^ (-s) := by
  have hexp : 2 / p - 2 ≤ -2 * s := by
    have : 1 / p = 2 / p / 2 := by ring
    linarith
  have h1 := Real.rpow_le_rpow_of_exponent_le (one_le_jb n) hexp
  refine h1.trans (le_of_eq ?_)
  unfold japaneseBracket
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
  congr 1
  ring

/-- `1 + n² ≤ M · CM-weight` (H ↪ h¹) -/
theorem h1_le_cm (hp : 2 < p) (hb : 0 < b) (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L) (s : ℝ)
    (hs : 0 ≤ s) : ∃ M : ℝ, 0 < M ∧ ∀ n : ℤ, 1 + (n : ℝ) ^ 2 ≤ M * cmPhysicalAmbientWeight (evenSeries σ) L s n := by
  obtain ⟨C, hC, hcmp⟩ := weight_comparison (σ := σ) (by linarith : (0 : ℝ) < p) hb hσ L s 1 zero_le_one
    (by linarith)
  set a : ℝ := 2 * Real.pi / L with ha
  have ha0 : 0 < a := by positivity
  set m : ℝ := max 1 (a ^ 2)⁻¹ with hm
  refine ⟨m * C, mul_pos (lt_max_of_lt_left one_pos) hC, fun n => ?_⟩
  have h1 : (1 : ℝ) ≤ m := le_max_left _ _
  have h2 : (a ^ 2)⁻¹ ≤ m := le_max_right _ _
  have hfreq : physicalFrequency L n = a * n := by
    show 2 * Real.pi * n / L = 2 * Real.pi / L * n
    ring
  have hc := hcmp n
  rw [Real.rpow_one, hfreq] at hc
  have hx : 1 + (n : ℝ) ^ 2 ≤ m * (1 + (a * n) ^ 2) := by
    have e : (n : ℝ) ^ 2 = (a ^ 2)⁻¹ * (a * n) ^ 2 := by field_simp
    rw [e]
    nlinarith [sq_nonneg (a * (n : ℝ)), inv_nonneg.mpr (sq_nonneg a)]
  calc 1 + (n : ℝ) ^ 2 ≤ m * (1 + (a * n) ^ 2) := hx
    _ ≤ m * (C * cmPhysicalAmbientWeight (evenSeries σ) L s n) :=
        mul_le_mul_of_nonneg_left hc (by linarith)
    _ = _ := by ring

/-- `⟨n⟩^{2/p−2} S(2πn/L) ≤ K · CM-weight` -/
theorem fp03_weight_le (hp : 2 < p) (L : ℝ) (hL : 0 < L) (s : ℝ) (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℤ, evenSeries σ (2 * Real.pi * n / L) * Real.rpow (japaneseBracket n) (2 / p - 2) ≤
      K * cmPhysicalAmbientWeight (evenSeries σ) L s n := by
  have ha0 : 0 < 2 * Real.pi / L := by positivity
  obtain ⟨K, hK, hKb⟩ := sobolev_cmp ha0 (by linarith : (0 : ℝ) ≤ s)
  refine ⟨K, hK, fun n => ?_⟩
  have hS : 0 < evenSeries σ (2 * Real.pi * n / L) := (Fact.out : ∀ ξ : ℝ, 0 < evenSeries σ ξ) _
  have h1 := jb_rpow_le hp s hs2 n
  have h2 := (hKb n).1
  have e : 2 * Real.pi / L * (n : ℝ) = 2 * Real.pi * n / L := by ring
  rw [e] at h2
  unfold cmPhysicalAmbientWeight cmPhysicalFrequency
  calc evenSeries σ (2 * Real.pi * n / L) * Real.rpow (japaneseBracket n) (2 / p - 2)
      ≤ evenSeries σ (2 * Real.pi * n / L) * (K * (1 + (2 * Real.pi * n / L) ^ 2) ^ (-s)) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) hS.le
    _ = _ := by ring

/-- uniform `H¹` bound for `Φ_L⁻¹ y`, `‖y‖ ≤ 1` -/
theorem h1_bound (hp : 2 < p) (hb : 0 < b) (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L) (s : ℝ)
    (hs : 0 ≤ s) (ℓ : GaussianHilbert (evenSeries σ) L s →L[ℝ] lp (fun _ : ℤ => ℂ) 2)
    (hℓ : ∀ x n, (ℓ x : ℤ → ℂ) n = cmPhysicalCoefficients (evenSeries σ) L s x n) :
    ∃ B : ℝ, ∀ y : GaussianHilbert (evenSeries σ) L s, ‖y‖ ≤ 1 →
      SobolevSquareSummable 1 (physicalFourier (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ y))) ∧
      ∑' n : ℤ, sobolevModeWeight 1 n *
        ‖physicalFourier (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ y)) n‖ ^ 2 ≤ B ^ 2 := by
  obtain ⟨M, hM, hMb⟩ := h1_le_cm hp hb hσ L hL s hs
  obtain ⟨C1, hC1, d, -, hinv⟩ := actual_inverse_sobolev_bound 1 le_rfl
  set inc := carrierIncl38 (r := ((1 : ℕ) : ℝ)) (s := ((1 : ℕ) : ℝ)) (by exact_mod_cast le_rfl)
  set R : ℝ := Real.sqrt (L * M) with hR
  refine ⟨C1 * (1 + R + ‖inc‖ * R) ^ d, fun y hy => ?_⟩
  set c := cmPhysicalCoefficients (evenSeries σ) L s y with hc
  have hcm := cm_hasSum (σ := σ) L s y
  -- the h¹ carrier of √L y
  have hmem : (fun n => (Real.sqrt L : ℂ) * c n) ∈ seqSobolev38 ((1 : ℕ) : ℝ) := by
    rw [mem_seqSobolev38_iff]
    unfold SobolevSquareSummable
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (Real.rpow_nonneg (by linarith [one_le_jb n]) _)
      (sq_nonneg _)) (fun n => ?_) (hcm.summable.mul_left (L * M))
    rw [jb_rpow_two, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg L), mul_pow,
      Real.sq_sqrt hL.le]
    have h := hMb n
    have hn := sq_nonneg ‖c n‖
    nlinarith [mul_le_mul_of_nonneg_right h (mul_nonneg hL.le hn)]
  set z : SobolevCarrier38 ((1 : ℕ) : ℝ) := carrierMk38 _ _ hmem with hz
  have hznorm : ‖z‖ ≤ R := by
    have h1 := carrier_hasSum_norm_sq38 ((1 : ℕ) : ℝ) z
    have h2 : ‖z‖ ^ 2 ≤ L * M * ‖y‖ ^ 2 := by
      refine hasSum_le (fun n => ?_) h1 (hcm.mul_left (L * M))
      rw [hz, carrierCoe38_mk]
      show sobolevModeWeight ((1 : ℕ) : ℝ) n * ‖(Real.sqrt L : ℂ) * c n‖ ^ 2 ≤ _
      unfold sobolevModeWeight
      rw [jb_rpow_two, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg L), mul_pow,
        Real.sq_sqrt hL.le]
      have h := hMb n
      have hn := sq_nonneg ‖c n‖
      nlinarith [mul_le_mul_of_nonneg_right h (mul_nonneg hL.le hn)]
    have h3 : ‖z‖ ^ 2 ≤ L * M := by
      have : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
      nlinarith [mul_pos hL hM]
    rw [hR]
    exact Real.le_sqrt_of_sq_le h3
  have hemb : sequenceSobolevEmbed 1 z = (Real.sqrt L : ℂ) • ℓ y := by
    apply lp.ext
    rw [sequenceSobolevEmbed_coe, hz, carrierCoe38_mk]
    funext n
    rw [lp.coeFn_smul, Pi.smul_apply, hℓ, smul_eq_mul]
  have hw : physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ y) =
      physicalSobolevEmbed 1 (inverseBirkhoffSobolev 1 z) := by
    rw [((birkhoffSobolev_inverse_compatible_all 1).2.2.2 z).2, hemb]
  set v := physicalSobolevFourierEquiv38 ((1 : ℕ) : ℝ) (inverseBirkhoffSobolev 1 z) with hv
  have hvc : ∀ n, carrierCoe38 _ v n = fourierSeq38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ y)) n := by
    intro n
    rw [hw, physicalSobolevEmbed_fourier]
  have hvn : ‖v‖ = ‖inverseBirkhoffSobolev 1 z‖ := (physicalSobolevFourierEquiv38 ((1 : ℕ) : ℝ)).norm_map _
  have hsumv := carrier_hasSum_norm_sq38 ((1 : ℕ) : ℝ) v
  -- reindex to physicalFourier
  have hpf : ∀ n, ‖physicalFourier (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ y)) n‖ =
      ‖carrierCoe38 _ v (-n)‖ := by
    intro n
    rw [hvc, fourierSeq38_neg_eq, norm_neg]
  have hjbneg : ∀ n : ℤ, japaneseBracket (-n) = japaneseBracket n := by
    intro n; unfold japaneseBracket; push_cast; ring_nf
  have hsum2 : HasSum (fun n : ℤ => sobolevModeWeight 1 n *
      ‖physicalFourier (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ y)) n‖ ^ 2) (‖v‖ ^ 2) := by
    have h := (Equiv.neg ℤ).hasSum_iff.mpr hsumv
    refine h.congr_fun fun n => ?_
    simp only [Function.comp_apply, Equiv.neg_apply, hpf]
    unfold sobolevModeWeight
    rw [hjbneg]
    norm_num
  refine ⟨?_, ?_⟩
  · unfold SobolevSquareSummable
    refine hsum2.summable.congr fun n => ?_
    unfold sobolevModeWeight
    rfl
  · rw [hsum2.tsum_eq, hvn]
    have hb1 := hinv z
    have hinc : ‖inc z‖ ≤ ‖inc‖ * R := (inc.le_opNorm z).trans
      (mul_le_mul_of_nonneg_left hznorm (norm_nonneg _))
    have hbase : 1 + ‖z‖ + ‖inc z‖ ≤ 1 + R + ‖inc‖ * R := by linarith
    have hpow : (1 + ‖z‖ + ‖inc z‖) ^ d ≤ (1 + R + ‖inc‖ * R) ^ d :=
      pow_le_pow_left₀ (by positivity) hbase d
    have h3 : ‖inverseBirkhoffSobolev 1 z‖ ≤ C1 * (1 + R + ‖inc‖ * R) ^ d :=
      hb1.trans (mul_le_mul_of_nonneg_left hpow hC1)
    exact pow_le_pow_left₀ (norm_nonneg _) h3 2

/-- the remainder is uniformly bounded on the unit ball of `H` -/
theorem remainder_ball_bound (hp : 2 < p) (hb : 0 < b) (hσ : IsConvexReference p b σ)
    (L : ℝ) (hL : 0 < L) (s : ℝ) (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p)
    (ℓ : GaussianHilbert (evenSeries σ) L s →L[ℝ] lp (fun _ : ℤ => ℂ) 2)
    (hℓ : ∀ x n, (ℓ x : ℤ → ℂ) n = cmPhysicalCoefficients (evenSeries σ) L s x n)
    (Ψ : GaussianHilbert (evenSeries σ) L s → GaussianHilbert (evenSeries σ) L s)
    (hΨ : ∀ z n, cmPhysicalCoefficients (evenSeries σ) L s (Ψ z) n =
      -((Real.sqrt L : ℂ)⁻¹ * fourierSeq38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) (-n))) :
    ∃ K : ℝ, ∀ y : GaussianHilbert (evenSeries σ) L s, ‖y‖ ≤ 1 →
      remainderLFP (evenSeries σ) L (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ y)) ≤ K := by
  have hFP := (CP7FP03Probe.spectral_remainder_bound hp hb hσ hs1 hs2).2 L hL
  obtain ⟨B, hB⟩ := h1_bound hp hb hσ L hL s (by linarith) ℓ hℓ
  obtain ⟨C, hC⟩ := hFP.2.2.2.1 B
  obtain ⟨K, hK, hKw⟩ := fp03_weight_le (σ := σ) hp L hL s hs1 hs2
  refine ⟨max C 0 * K, fun y hy => ?_⟩
  set w := physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ y) with hw
  have hsum : Summable (fun n : ℤ => (convexSobolevWeight (by linarith : (0 : ℝ) < p) hσ s).toFun (freq L n) *
      ‖CP7FP03Probe.physicalCoeffs L w n‖ ^ 2) := by
    have h := (cm_hasSum (σ := σ) L s (Ψ y)).summable
    refine h.congr fun n => ?_
    rw [hΨ]
    rfl
  obtain ⟨-, habs, -, -, hterm, -, -⟩ := hFP.1 w hsum
  obtain ⟨hsob, hbd⟩ := hB y hy
  have hphysB : ∀ n, ‖physicalBirkhoff w n‖ ^ 2 / L = ‖cmPhysicalCoefficients (evenSeries σ) L s y n‖ ^ 2 := by
    intro n
    rw [hw, NlsGge.GKDefinitionDesign.G6013.2.2.2.2.2 ((Real.sqrt L : ℂ) • ℓ y), lp.coeFn_smul, Pi.smul_apply, hℓ,
      smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg L), mul_pow,
      Real.sq_sqrt hL.le]
    field_simp
  have htermb : ∀ n, |remainderTermFP (evenSeries σ) L w n| ≤
      (max C 0 * K) * (cmPhysicalAmbientWeight (evenSeries σ) L s n *
        ‖cmPhysicalCoefficients (evenSeries σ) L s y n‖ ^ 2) := by
    intro n
    have h1 := hC w hsob hbd n
    rw [hterm n, hphysB n] at h1
    have hS : 0 < evenSeries σ (2 * Real.pi * n / L) := (Fact.out : ∀ ξ : ℝ, 0 < evenSeries σ ξ) _
    have hr : 0 ≤ Real.rpow (japaneseBracket n) (2 / p - 2) := Real.rpow_nonneg (by linarith [one_le_jb n]) _
    have hn := sq_nonneg ‖cmPhysicalCoefficients (evenSeries σ) L s y n‖
    have h2 : C * evenSeries σ (2 * Real.pi * n / L) * ‖cmPhysicalCoefficients (evenSeries σ) L s y n‖ ^ 2 *
          Real.rpow (japaneseBracket n) (2 / p - 2) ≤
        max C 0 * (evenSeries σ (2 * Real.pi * n / L) * Real.rpow (japaneseBracket n) (2 / p - 2)) *
          ‖cmPhysicalCoefficients (evenSeries σ) L s y n‖ ^ 2 := by
      have : C * evenSeries σ (2 * Real.pi * n / L) * ‖cmPhysicalCoefficients (evenSeries σ) L s y n‖ ^ 2 *
          Real.rpow (japaneseBracket n) (2 / p - 2) =
          C * (evenSeries σ (2 * Real.pi * n / L) * Real.rpow (japaneseBracket n) (2 / p - 2)) *
            ‖cmPhysicalCoefficients (evenSeries σ) L s y n‖ ^ 2 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (mul_nonneg hS.le hr)) hn
    have h3 : max C 0 * (evenSeries σ (2 * Real.pi * n / L) * Real.rpow (japaneseBracket n) (2 / p - 2)) *
          ‖cmPhysicalCoefficients (evenSeries σ) L s y n‖ ^ 2 ≤
        max C 0 * (K * cmPhysicalAmbientWeight (evenSeries σ) L s n) *
          ‖cmPhysicalCoefficients (evenSeries σ) L s y n‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hKw n) (le_max_right _ _)) hn
    calc _ ≤ _ := h1
      _ ≤ _ := h2
      _ ≤ _ := h3
      _ = _ := by ring
  have hcm := cm_hasSum (σ := σ) L s y
  have hle1 : remainderLFP (evenSeries σ) L w ≤ ∑' n, |remainderTermFP (evenSeries σ) L w n| :=
    Summable.tsum_le_tsum (fun n => le_abs_self _) habs.of_abs habs
  have hle2 : ∑' n, |remainderTermFP (evenSeries σ) L w n| ≤ (max C 0 * K) * ‖y‖ ^ 2 := by
    rw [← (hcm.mul_left (max C 0 * K)).tsum_eq]
    exact Summable.tsum_le_tsum htermb habs (hcm.mul_left _).summable
  have hy2 : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
  have hMK : 0 ≤ max C 0 * K := mul_nonneg (le_max_right _ _) hK.le
  nlinarith

/-- **the uniform positive lower bound** over all finite active sets -/
theorem relNorm_lower (hp : 2 < p) (hb : 0 < b) (hσ : IsConvexReference p b σ)
    (L : ℝ) (hL : 0 < L) (s : ℝ) (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p)
    (Γ : Measure (GaussianHilbert (evenSeries σ) L s)) [IsProbabilityMeasure Γ]
    (hΓm : Γ.map (cmPhysicalCoefficients (evenSeries σ) L s) = fourierCoordinateLaw (evenSeries σ) L)
    (hball : ∀ (x : GaussianHilbert (evenSeries σ) L s) (r : ℝ), 0 < r → 0 < Γ (Metric.ball x r))
    (ℓ : GaussianHilbert (evenSeries σ) L s →L[ℝ] lp (fun _ : ℤ => ℂ) 2)
    (hℓ : ∀ x n, (ℓ x : ℤ → ℂ) n = cmPhysicalCoefficients (evenSeries σ) L s x n)
    (Ψ : GaussianHilbert (evenSeries σ) L s → GaussianHilbert (evenSeries σ) L s)
    (hΨ : ∀ z n, cmPhysicalCoefficients (evenSeries σ) L s (Ψ z) n =
      -((Real.sqrt L : ℂ)⁻¹ * fourierSeq38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) (-n))) :
    ∃ c : ℝ, 0 < c ∧ ∀ (Λ : Finset ℤ) (hE : FiniteGapEnergySummable σ L hL Λ),
      c ≤ finiteGapRelNorm σ L hL Λ hE := by
  obtain ⟨K, hK⟩ := remainder_ball_bound hp hb hσ L hL s hs1 hs2 ℓ hℓ Ψ hΨ
  set U := Metric.ball (0 : GaussianHilbert (evenSeries σ) L s) 1 with hU
  have hUpos : 0 < Γ U := hball 0 1 one_pos
  have hUfin : Γ U < ⊤ := measure_lt_top Γ U
  refine ⟨Real.exp (-K) * (Γ U).toReal, mul_pos (Real.exp_pos _) (ENNReal.toReal_pos hUpos.ne' hUfin.ne),
    fun Λ hE => ?_⟩
  obtain ⟨-, hint, heq⟩ := finiteGap_relNorm_eq hp hb hσ L hL s Γ hΓm ℓ hℓ Λ hE
  rw [heq]
  have hRc := remainder_continuous hp hb hσ L hL s hs1 hs2 ℓ hℓ Ψ hΨ
  have hR0 : ∀ z, 0 ≤ remainderLFP (evenSeries σ) L (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) :=
    fun z => (remainder_props hp hb hσ L hL s hs1 hs2 ℓ Ψ hΨ z).2.2
  have hind : Integrable (U.indicator fun _ => Real.exp (-K)) Γ :=
    (integrable_const _).indicator Metric.isOpen_ball.measurableSet
  calc Real.exp (-K) * (Γ U).toReal = ∫ z, U.indicator (fun _ => Real.exp (-K)) z ∂Γ := by
        rw [integral_indicator_const _ Metric.isOpen_ball.measurableSet, smul_eq_mul, mul_comm]
        rfl
    _ ≤ _ := by
      refine integral_mono hind hint fun z => ?_
      by_cases hz : z ∈ U
      · rw [Set.indicator_of_mem hz]
        have hn : ‖weightedRealProjectionContinuous (cmPhysicalAmbientWeight (evenSeries σ) L s) Λ z‖ ≤ 1 := by
          have h1 := weightedRealProjection_norm_le (cmPhysicalAmbientWeight (evenSeries σ) L s) Λ z
          have h2 : ‖z‖ < 1 := by simpa [hU] using hz
          linarith
        exact Real.exp_le_exp.mpr (neg_le_neg (hK _ hn))
      · rw [Set.indicator_of_notMem hz]
        exact (Real.exp_pos _).le

end E

end NlsGge.Signed.Periodic.FP04HC
