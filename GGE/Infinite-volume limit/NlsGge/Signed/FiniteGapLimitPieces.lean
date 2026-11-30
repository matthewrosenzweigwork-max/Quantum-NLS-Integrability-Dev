import NlsGge.Signed.EnsembleTransportSpectral
import NlsGge.Signed.FiniteGapLimitAux
import NlsGge.Signed.GaussianSupport
import NlsGge.Signed.PeriodicGaussian
import NlsGge.Signed.FiniteGapChart

/-! CP7 FP-04 support: the unconditional pieces of `finite_gap_limit` that need no spectral remainder theory
(domain guard for the finite-gap partitions, the Gaussian probability lift to the weighted space, the coefficient-
preserving `ℓ : H →L ℓ²`, the Sobolev embeddings `ιm`, and the active-coordinate embeddings). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace NlsGge.Signed.Periodic
open NlsGge.Signed NlsGge.Pilot NlsGge.Signed.Periodic.FiniteGap NlsGge.Probability

/-- Polynomial domination of a convex reference: `(1+r²)^k ≤ C S(r)`. -/
theorem poly_le_convex {p b : ℝ} (hp : 0 < p) (hb : 0 < b) {σ : ℕ → ℝ} (hσ : IsConvexReference p b σ)
    (k : ℝ) (hk : 0 ≤ k) : ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, (1 + r ^ 2) ^ k ≤ C * evenSeries σ r := by
  obtain ⟨B, η, hW⟩ := hσ
  have hη := hW.2.1
  set j : ℕ := ⌈k⌉₊ with hj
  have hω : 0 < factorialWeight p b j := factorialWeight_pos hb j
  refine ⟨2 ^ j * (1 + 1 / factorialWeight p b j) / η, by positivity, fun r => ?_⟩
  have hF1 : 1 ≤ factorialSymbol p b r := by
    have := single_term_le_symbol (p := p) (b := b) hp 0 r
    simpa [factorialWeight_zero] using this
  have hFj := single_term_le_symbol (p := p) (b := b) hp j r
  have hS := hW.le_evenSeries hp r
  have h1 : (1 + r ^ 2) ^ k ≤ (1 + r ^ 2) ^ (j : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg r]) (Nat.le_ceil k)
  rw [Real.rpow_natCast] at h1
  have h2 : (1 + r ^ 2) ^ j ≤ 2 ^ j * (1 + r ^ (2 * j)) := by
    have hm : 1 + r ^ 2 ≤ 2 * max 1 (r ^ 2) := by
      rcases le_total 1 (r ^ 2) with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith
    calc (1 + r ^ 2) ^ j ≤ (2 * max 1 (r ^ 2)) ^ j := pow_le_pow_left₀ (by positivity) hm j
      _ = 2 ^ j * max 1 (r ^ 2) ^ j := mul_pow _ _ _
      _ ≤ 2 ^ j * (1 + r ^ (2 * j)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hp2 : 0 ≤ r ^ (2 * j) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg r) j
        rcases le_total 1 (r ^ 2) with h | h
        · rw [max_eq_right h, ← pow_mul]; linarith
        · rw [max_eq_left h, one_pow]; linarith
  have h3 : 1 + r ^ (2 * j) ≤ (1 + 1 / factorialWeight p b j) * factorialSymbol p b r := by
    have : r ^ (2 * j) ≤ (1 / factorialWeight p b j) * factorialSymbol p b r := by
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hω]; linarith
    nlinarith
  have hK : 0 < 2 ^ j * (1 + 1 / factorialWeight p b j) := by positivity
  calc (1 + r ^ 2) ^ k ≤ 2 ^ j * ((1 + 1 / factorialWeight p b j) * factorialSymbol p b r) :=
        h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
    _ = (2 ^ j * (1 + 1 / factorialWeight p b j)) * factorialSymbol p b r := by ring
    _ ≤ (2 ^ j * (1 + 1 / factorialWeight p b j)) * (evenSeries σ r / η) := by
        apply mul_le_mul_of_nonneg_left _ hK.le
        rw [le_div_iff₀ hη]; linarith
    _ = _ := by field_simp

section Weighted
variable {p b : ℝ} {σ : ℕ → ℝ} [Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ)]

theorem weight_comparison (hp : 0 < p) (hb : 0 < b) (hσ : IsConvexReference p b σ) (L s : ℝ) (k : ℝ)
    (hk : 0 ≤ k) (hks : 0 ≤ k + s) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℤ,
      (1 + physicalFrequency L n ^ 2) ^ k ≤ C * cmPhysicalAmbientWeight (evenSeries σ) L s n := by
  obtain ⟨C, hC, hCb⟩ := poly_le_convex hp hb hσ (k + s) hks
  refine ⟨C, hC, fun n => ?_⟩
  have hpos : 0 < 1 + physicalFrequency L n ^ 2 := by positivity
  have h := hCb (physicalFrequency L n)
  rw [Real.rpow_add hpos] at h
  unfold cmPhysicalAmbientWeight cmPhysicalFrequency
  have hq : 0 < (1 + (2 * Real.pi * n / L) ^ 2) ^ (-s) := Real.rpow_pos_of_pos (by positivity) _
  have e : (1 + physicalFrequency L n ^ 2) ^ k =
      (1 + physicalFrequency L n ^ 2) ^ k * (1 + physicalFrequency L n ^ 2) ^ s *
        (1 + physicalFrequency L n ^ 2) ^ (-s) := by
    rw [mul_assoc, ← Real.rpow_add hpos]; simp
  rw [e]
  have hf : physicalFrequency L n = 2 * Real.pi * n / L := rfl
  rw [hf] at h ⊢
  calc _ ≤ C * evenSeries σ (2 * Real.pi * n / L) * (1 + (2 * Real.pi * n / L) ^ 2) ^ (-s) :=
        mul_le_mul_of_nonneg_right h hq.le
    _ = _ := by ring

/-- The probability lift of the full Gaussian coordinate law to the weighted space `H` (support in `H`). -/
theorem gamma_exists (hp : 0 < p) (L : ℝ) (hL : 0 < L) (s : ℝ) (hs1 : 1 / 2 < s) :
    ∃ Γ : Measure (GaussianHilbert (evenSeries σ) L s), IsProbabilityMeasure Γ ∧
      Γ.map (cmPhysicalCoefficients (evenSeries σ) L s) = fourierCoordinateLaw (evenSeries σ) L := by
  obtain ⟨Γ, ⟨h1, h2⟩, -⟩ := physicalFourierGaussian_existsUnique_lift (evenSeries σ) L hL s hs1
  exact ⟨Γ, h1, h2⟩

/-- The coefficient-preserving continuous embedding `H →L ℓ²`. -/
theorem ell_exists (hp : 0 < p) (hb : 0 < b) (hσ : IsConvexReference p b σ) (L s : ℝ) (hs : 0 ≤ s) :
    ∃ ℓ : GaussianHilbert (evenSeries σ) L s →L[ℝ] lp (fun _ : ℤ => ℂ) 2,
      ∀ x n, (ℓ x : ℤ → ℂ) n = cmPhysicalCoefficients (evenSeries σ) L s x n := by
  obtain ⟨C, hC, hcmp⟩ := weight_comparison (σ := σ) hp hb hσ L s 0 le_rfl (by linarith)
  have : Fact (∀ n : ℤ, 0 < (fun _ : ℤ => (1 : ℝ)) n) := ⟨fun _ => one_pos⟩
  have hcmp' : ∀ n : ℤ, (fun _ : ℤ => (1 : ℝ)) n ≤ C * cmPhysicalAmbientWeight (evenSeries σ) L s n := by
    intro n; simpa using hcmp n
  let T := weightedComparisonContinuous (cmPhysicalAmbientWeight (evenSeries σ) L s)
    (fun _ : ℤ => (1 : ℝ)) C hC.le hcmp'
  refine ⟨((weightedIsometry (fun _ : ℤ => (1 : ℝ))).toContinuousLinearEquiv.toContinuousLinearMap.comp
    T).restrictScalars ℝ, fun x n => ?_⟩
  change (Real.sqrt ((fun _ : ℤ => (1 : ℝ)) n) : ℂ) * cmPhysicalCoefficients (evenSeries σ) L s x n = _
  simp

/-- The coefficient-preserving embeddings `H →L H^m`. -/
theorem iota_exists (hp : 0 < p) (hb : 0 < b) (hσ : IsConvexReference p b σ) (L s : ℝ) (hs : 0 ≤ s) (m : ℕ) :
    ∃ ιm : GaussianHilbert (evenSeries σ) L s →L[ℝ] PeriodicSobolev L m,
      ∀ x n, (show WeightedHilbert (physicalSobolevWeight L m) from ιm x) n =
        cmPhysicalCoefficients (evenSeries σ) L s x n := by
  obtain ⟨C, hC, hcmp⟩ := weight_comparison (σ := σ) hp hb hσ L s (m : ℝ) (Nat.cast_nonneg m)
    (by positivity)
  have hcmp' : ∀ n : ℤ, physicalSobolevWeight L m n ≤
      C * cmPhysicalAmbientWeight (evenSeries σ) L s n := by
    intro n
    have := hcmp n
    rwa [Real.rpow_natCast] at this
  exact ⟨(weightedComparisonContinuous (cmPhysicalAmbientWeight (evenSeries σ) L s)
    (physicalSobolevWeight L m) C hC.le hcmp').restrictScalars ℝ, fun x n => rfl⟩

/-- Active coordinates embed into `H` with the prescribed coefficients. -/
theorem embed_exists (L s : ℝ) (Λ : Finset ℤ) :
    ∃ e : (Λ → ℂ) → GaussianHilbert (evenSeries σ) L s,
      ∀ z n, cmPhysicalCoefficients (evenSeries σ) L s (e z) n = extZeroFun Λ z n := by
  have h : ∀ z : Λ → ℂ, ∃ x : GaussianHilbert (evenSeries σ) L s,
      cmPhysicalCoefficients (evenSeries σ) L s x = extZeroFun Λ z := by
    intro z
    have : extZeroFun Λ z ∈ Set.range (cmPhysicalCoefficients (evenSeries σ) L s) := by
      rw [cmPhysicalCoefficients_range]
      refine summable_of_ne_finset_zero (s := Λ) fun n hn => ?_
      simp [extZeroFun, hn]
    exact this
  choose e he using h
  exact ⟨e, fun z n => congrFun (he z) n⟩

end Weighted

/-- Domain guard for finite-gap partitions of the reference `S` itself (`P = 0` in FP-02). -/
theorem finiteGap_guard {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {σ : ℕ → ℝ} (hσ : IsConvexReference p b σ)
    (L : ℝ) (hL : 0 < L) (Λ : Finset ℤ) :
    ∃ hE : FiniteGapEnergySummable σ L hL Λ,
      0 < finiteGapPartition σ L hL Λ hE ∧ finiteGapPartition σ L hL Λ hE < ⊤ := by
  have h := finiteGap_partition_pos_finite hp hb σ hσ 0 L hL Λ
  have e : (fun j => σ j + (0 : ℕ →₀ ℝ) j) = σ := by funext j; simp
  rw [e] at h
  exact h

end NlsGge.Signed.Periodic
