import NlsGge.Signed.WeightedBirkhoff
import NlsGge.Signed.FiniteGapLimitPieces
import NlsGge.Signed.PhysicalPeriod
import NlsGge.Signed.EnsembleTransportSpectral

/-! CP7 FP-04 (M1): the coordinate map `Ψ : H → H`, `Ψ z = (physical Fourier coefficients of Φ_L⁻¹ z)`, obtained from
IN-WEIGHTED-BIRKHOFF at unit period for the scaled symbol `S_L(r) = L⁻¹ S(r/L)`, the exact comparison of the
weights `S(2πn/L)⟨2πn/L⟩^{-2s}` and `S_L(2πn)⟨n⟩^{-2s}`, and the coefficient reflection of the sign convention. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open NlsGge.Signed NlsGge.Pilot NlsGge.InfiniteVolume NlsGge.Birkhoff NlsGge.ThirdConsultation.PDE
open NlsGge.GKDefinitionDesign NlsGge.Probability

namespace NlsGge.Signed.Periodic
open CP7PhysicalPeriodProbe

theorem rpow_neg_cmp {u v m s : ℝ} (hu : 0 < u) (hv : 0 < v) (hm : 0 < m) (huv : u ≤ m * v) (hs : 0 ≤ s) :
    v ^ (-s) ≤ m ^ s * u ^ (-s) := by
  have h1 : (m * v) ^ (-s) ≤ u ^ (-s) := Real.rpow_le_rpow_of_nonpos hu huv (by linarith)
  rw [Real.mul_rpow hm.le hv.le] at h1
  have h2 : m ^ s * m ^ (-s) = 1 := by rw [← Real.rpow_add hm]; simp
  calc v ^ (-s) = (m ^ s * m ^ (-s)) * v ^ (-s) := by rw [h2, one_mul]
    _ = m ^ s * (m ^ (-s) * v ^ (-s)) := by ring
    _ ≤ m ^ s * u ^ (-s) := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hm.le _)

theorem sobolev_cmp {a : ℝ} (ha : 0 < a) {s : ℝ} (hs : 0 ≤ s) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, (1 + x ^ 2) ^ (-s) ≤ K * (1 + (a * x) ^ 2) ^ (-s) ∧
      (1 + (a * x) ^ 2) ^ (-s) ≤ K * (1 + x ^ 2) ^ (-s) := by
  set m : ℝ := max 1 (a ^ 2) with hm
  set m' : ℝ := max 1 ((a ^ 2)⁻¹) with hm'
  have hm0 : 0 < m := lt_max_of_lt_left one_pos
  have hm'0 : 0 < m' := lt_max_of_lt_left one_pos
  refine ⟨max (m ^ s) (m' ^ s), lt_max_of_lt_left (Real.rpow_pos_of_pos hm0 _), fun x => ⟨?_, ?_⟩⟩
  · have := rpow_neg_cmp (u := 1 + (a * x) ^ 2) (v := 1 + x ^ 2) (m := m) (s := s) (by positivity)
      (by positivity) hm0 (by
        rw [mul_pow]
        have h1 : 1 ≤ m := le_max_left _ _
        have h2 : a ^ 2 ≤ m := le_max_right _ _
        nlinarith [sq_nonneg x]) hs
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by positivity) _))
  · have := rpow_neg_cmp (u := 1 + x ^ 2) (v := 1 + (a * x) ^ 2) (m := m') (s := s) (by positivity)
      (by positivity) hm'0 (by
        rw [mul_pow]
        have h1 : 1 ≤ m' := le_max_left _ _
        have h2 : (a ^ 2)⁻¹ ≤ m' := le_max_right _ _
        have ha2 : 0 < a ^ 2 := by positivity
        have : 1 + x ^ 2 ≤ m' * (1 + a ^ 2 * x ^ 2) := by
          have e : (a ^ 2)⁻¹ * (a ^ 2 * x ^ 2) = x ^ 2 := by field_simp
          nlinarith [mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ a ^ 2 * x ^ 2), sq_nonneg x]
        exact this) hs
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by positivity) _))

section Transport
variable {p b : ℝ} {σ : ℕ → ℝ}

/-- The unit-period scaled reference `S_L(r) = L⁻¹ S(r/L)` is again a convex reference. -/
theorem scaled_convexReference (hp : 2 < p) (hb : 0 < b) (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L) :
    IsConvexReference p (b / L) (scaledCoefficients L σ) ∧
      ∀ r : ℝ, evenSeries (scaledCoefficients L σ) r = L⁻¹ * evenSeries σ (r / L) := by
  obtain ⟨B, η, hW⟩ := hσ
  have h := convexReference_physical_period L hL p b hp hb σ B η hW
  exact ⟨⟨_, _, h.2.1⟩, h.1⟩

/-- Exact weight comparison between `H` (period `L`) and `𝓔_s` (period one, scaled symbol), both directions. -/
theorem psi_weights (hp : 2 < p) (hb : 0 < b) (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L)
    (s : ℝ) (hs : 0 ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℤ,
      (convexEWeight (by linarith : 0 < p) (scaled_convexReference hp hb hσ L hL).1 s).toFun (freq 1 n) ≤
        C * cmPhysicalAmbientWeight (evenSeries σ) L s n ∧
      cmPhysicalAmbientWeight (evenSeries σ) L s n ≤
        C * (convexEWeight (by linarith : 0 < p) (scaled_convexReference hp hb hσ L hL).1 s).toFun (freq 1 n) := by
  have ha : 0 < 2 * Real.pi / L := by positivity
  obtain ⟨K, hK, hKb⟩ := sobolev_cmp ha hs
  have hSpos : ∀ r, 0 < evenSeries σ r := IsConvexReference.evenSeries_pos (by linarith : 0 < p) hσ
  refine ⟨max (L⁻¹ * K) (L * K), lt_max_of_lt_left (by positivity), fun n => ?_⟩
  have e1 : (convexEWeight (by linarith : 0 < p) (scaled_convexReference hp hb hσ L hL).1 s).toFun (freq 1 n) =
      L⁻¹ * (evenSeries σ (2 * Real.pi * n / L) * (1 + (n : ℝ) ^ 2) ^ (-s)) := by
    show evenSeries (scaledCoefficients L σ) (freq 1 n) * (1 + (freq 1 n / (2 * Real.pi)) ^ 2) ^ (-s) = _
    rw [(scaled_convexReference hp hb hσ L hL).2]
    have h1 : freq 1 n / L = 2 * Real.pi * n / L := by unfold freq; rw [div_one]
    have h2 : freq 1 n / (2 * Real.pi) = n := by
      unfold freq; rw [div_one]; field_simp
    rw [h1, h2]; ring
  have e2 : cmPhysicalAmbientWeight (evenSeries σ) L s n =
      evenSeries σ (2 * Real.pi * n / L) * (1 + ((2 * Real.pi / L) * n) ^ 2) ^ (-s) := by
    unfold cmPhysicalAmbientWeight cmPhysicalFrequency
    congr 3; ring
  rw [e1, e2]
  have hSn := hSpos (2 * Real.pi * n / L)
  obtain ⟨k1, k2⟩ := hKb (n : ℝ)
  refine ⟨?_, ?_⟩
  · calc L⁻¹ * (evenSeries σ (2 * Real.pi * n / L) * (1 + (n : ℝ) ^ 2) ^ (-s))
        ≤ L⁻¹ * (evenSeries σ (2 * Real.pi * n / L) * (K * (1 + ((2 * Real.pi / L) * n) ^ 2) ^ (-s))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left k1 hSn.le
      _ = (L⁻¹ * K) * (evenSeries σ (2 * Real.pi * n / L) * (1 + ((2 * Real.pi / L) * n) ^ 2) ^ (-s)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · calc evenSeries σ (2 * Real.pi * n / L) * (1 + ((2 * Real.pi / L) * n) ^ 2) ^ (-s)
        ≤ evenSeries σ (2 * Real.pi * n / L) * (K * (1 + (n : ℝ) ^ 2) ^ (-s)) :=
          mul_le_mul_of_nonneg_left k2 hSn.le
      _ = (L * K) * (L⁻¹ * (evenSeries σ (2 * Real.pi * n / L) * (1 + (n : ℝ) ^ 2) ^ (-s))) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

theorem continuous_coord {w : ℤ → ℝ} [Fact (∀ n : ℤ, 0 < w n)] (n : ℤ) :
    Continuous (fun x : WeightedHilbert w => (x : ℤ → ℂ) n) := by
  have : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
  have : (fun x : WeightedHilbert w => (x : ℤ → ℂ) n) =
      (fun x => (Real.sqrt (w n) : ℂ)⁻¹ * ((weightedIsometry w) x) n) := by
    funext x
    rw [weightedIsometry_apply]
    simp only [weightedCoordinates]
    rw [← mul_assoc, inv_mul_cancel₀ (weightSqrt_ne_zero w n), one_mul]
  rw [this]
  exact continuous_const.mul ((lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 n).continuous.comp
    (weightedIsometry w).continuous)

theorem measurable_of_coord (S : ℝ → ℝ) [Fact (∀ ξ : ℝ, 0 < S ξ)] (L s : ℝ) {X : Type*} [MeasurableSpace X]
    (Ψ : X → GaussianHilbert S L s)
    (h : ∀ n, Measurable (fun z => cmPhysicalCoefficients S L s (Ψ z) n)) : Measurable Ψ :=
  (measurableEmbedding_cmPhysicalCoefficients S L s).measurable_comp_iff.mp (measurable_pi_iff.mpr h)

theorem measurable_comp_coord {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {w : ℤ → ℝ} [Fact (∀ n : ℤ, 0 < w n)] (g : X → WeightedHilbert w) (hg : Continuous g) (n : ℤ) (c : ℂ) :
    Measurable (fun z => c * (g z : ℤ → ℂ) n) :=
  (continuous_const.mul ((continuous_coord n).comp hg)).measurable

theorem cmWeight_even (S : ℝ → ℝ) (hS : ∀ r, S (-r) = S r) (L s : ℝ) (n : ℤ) :
    cmPhysicalAmbientWeight S L s (-n) = cmPhysicalAmbientWeight S L s n := by
  unfold cmPhysicalAmbientWeight cmPhysicalFrequency
  have : 2 * Real.pi * ((-n : ℤ) : ℝ) / L = -(2 * Real.pi * n / L) := by push_cast; ring
  rw [this, hS, neg_sq]

/-- The unit-period weighted space `𝓔_s` for the scaled symbol. -/
abbrev PsiSpace (hp : 2 < p) (hb : 0 < b) (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L) (s : ℝ) : Type :=
  WeightedCircle (convexEWeight (by linarith : 0 < p) (scaled_convexReference hp hb hσ L hL).1 s) 1

theorem psi_forward (hp : 2 < p) (hb : 0 < b) (hσ : IsConvexReference p b σ)
    [Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ)] (L : ℝ) (hL : 0 < L) (s : ℝ) (hs : 0 ≤ s) :
    ∃ F : GaussianHilbert (evenSeries σ) L s → PsiSpace hp hb hσ L hL s, Continuous F ∧
      ∀ x n, ((F x : PsiSpace hp hb hσ L hL s) : ℤ → ℂ) n =
        (Real.sqrt L : ℂ) * cmPhysicalCoefficients (evenSeries σ) L s x n := by
  obtain ⟨C, hC, hCw⟩ := psi_weights hp hb hσ L hL s hs
  refine ⟨fun x => (Real.sqrt L : ℂ) • weightedComparisonContinuous
    (cmPhysicalAmbientWeight (evenSeries σ) L s) _ C hC.le (fun n => (hCw n).1)
    (show WeightedHilbert (cmPhysicalAmbientWeight (evenSeries σ) L s) from x), ?_, fun x n => rfl⟩
  exact (continuous_const_smul (Real.sqrt L : ℂ)).comp
    ((weightedComparisonContinuous (cmPhysicalAmbientWeight (evenSeries σ) L s) _ C hC.le
      (fun n => (hCw n).1)).continuous.comp continuous_id)

theorem psi_back_summable (hp : 2 < p) (hb : 0 < b) (hσ : IsConvexReference p b σ)
    [Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ)] (L : ℝ) (hL : 0 < L) (s : ℝ) (hs : 0 ≤ s)
    (y : PsiSpace hp hb hσ L hL s) :
    Summable (fun m : ℤ => cmPhysicalAmbientWeight (evenSeries σ) L s m * ‖(y : ℤ → ℂ) m‖ ^ 2) := by
  obtain ⟨C, hC, hCw⟩ := psi_weights hp hb hσ L hL s hs
  have h1 := (weightedHilbert_hasSum _ y).summable
  refine Summable.of_nonneg_of_le (fun m => mul_nonneg ((cmPhysicalAmbientWeight_pos _ L s).out m).le
    (sq_nonneg _)) (fun m => ?_) (h1.mul_left C)
  calc _ ≤ (C * _) * ‖(y : ℤ → ℂ) m‖ ^ 2 := mul_le_mul_of_nonneg_right (hCw m).2 (sq_nonneg _)
    _ = _ := by ring

/-- Generic step: a coordinatewise-continuous family `A x` of sequences, weighted-summable after the reflection,
yields the measurable map `Ψ` with `coeff (Ψ x) n = -(√L)⁻¹ A x (-n)`. -/
theorem psi_from_A (S : ℝ → ℝ) [Fact (∀ ξ : ℝ, 0 < S ξ)] (hSe : ∀ r, S (-r) = S r) (L : ℝ) (hL : 0 < L) (s : ℝ)
    (A : GaussianHilbert S L s → ℤ → ℂ)
    (hAs : ∀ x, Summable (fun m : ℤ => cmPhysicalAmbientWeight S L s m * ‖A x m‖ ^ 2))
    (hAc : ∀ n, Continuous (fun x => A x n)) :
    ∃ Ψ : GaussianHilbert S L s → GaussianHilbert S L s, Measurable Ψ ∧
      ∀ z n, cmPhysicalCoefficients S L s (Ψ z) n = -((Real.sqrt L : ℂ)⁻¹ * A z (-n)) := by
  have hsum : ∀ x, (fun n : ℤ => -((Real.sqrt L : ℂ)⁻¹ * A x (-n))) ∈
      Set.range (cmPhysicalCoefficients S L s) := by
    intro x
    rw [cmPhysicalCoefficients_range]
    have h3 := (Equiv.neg ℤ).summable_iff.mpr (hAs x)
    refine (h3.mul_left (L⁻¹)).congr fun n => ?_
    simp only [Function.comp_apply, Equiv.neg_apply, norm_neg, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg L), mul_pow, inv_pow, Real.sq_sqrt hL.le]
    rw [cmWeight_even S hSe L s n]
    ring
  choose Ψ hΨ using hsum
  refine ⟨Ψ, measurable_of_coord S L s Ψ fun n => ?_, fun z n => congrFun (hΨ z) n⟩
  have : (fun z => cmPhysicalCoefficients S L s (Ψ z) n) = fun z => -((Real.sqrt L : ℂ)⁻¹ * A z (-n)) :=
    funext fun z => congrFun (hΨ z) n
  rw [this]
  exact (continuous_const.mul (hAc (-n))).neg.measurable

theorem actualTinv38_lp (y : lp (fun _ : ℤ => ℂ) 2) :
    actualTinv38 (⇑y) = fourierSeq38 (physicalInverseBirkhoff y) := by
  have hmem : (⇑y : ℤ → ℂ) ∈ seqSobolev38 0 := (mem_seqSobolev38_zero_iff _).2 y.2
  unfold actualTinv38
  rw [dif_pos hmem]
  have : seqToLp38 (⇑y) hmem = y := Subtype.ext rfl
  rw [this]
  rfl

theorem psi_A (hp : 2 < p) (hb : 0 < b) (hσ : IsConvexReference p b σ) [Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ)]
    (L : ℝ) (hL : 0 < L) (s : ℝ) (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p)
    (ℓ : GaussianHilbert (evenSeries σ) L s →L[ℝ] lp (fun _ : ℤ => ℂ) 2)
    (hℓ : ∀ x n, (ℓ x : ℤ → ℂ) n = cmPhysicalCoefficients (evenSeries σ) L s x n) :
    ∃ A : GaussianHilbert (evenSeries σ) L s → ℤ → ℂ,
      (∀ x, Summable (fun m : ℤ => cmPhysicalAmbientWeight (evenSeries σ) L s m * ‖A x m‖ ^ 2)) ∧
      (∀ n, Continuous (fun x => A x n)) ∧
      ∀ x n, A x n = fourierSeq38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ x)) n := by
  have hs0 : 0 ≤ s := by linarith
  obtain ⟨⟨T, Tinv, -, hTinv, -, hATinv, -, -⟩, -⟩ :=
    weighted_birkhoff_smoothing hp (div_pos hb hL) (scaled_convexReference hp hb hσ L hL).1 hs1 hs2
  obtain ⟨F, hFc, hF⟩ := psi_forward hp hb hσ L hL s hs0
  have hAc : Continuous (fun x => Tinv (F x)) := (continuousOn_univ.mp hATinv.continuousOn).comp hFc
  refine ⟨fun x n => ((Tinv (F x) : PsiSpace hp hb hσ L hL s) : ℤ → ℂ) n,
    fun x => psi_back_summable hp hb hσ L hL s hs0 (Tinv (F x)),
    fun n => (continuous_coord n).comp hAc, fun x n => ?_⟩
  have hz : ((F x : PsiSpace hp hb hσ L hL s) : ℤ → ℂ) = ⇑((Real.sqrt L : ℂ) • ℓ x) := by
    funext m
    rw [hF, lp.coeFn_smul, Pi.smul_apply, hℓ, smul_eq_mul]
  show ((Tinv (F x) : PsiSpace hp hb hσ L hL s) : ℤ → ℂ) n = _
  rw [hTinv, hz, actualTinv38_lp]

/-- `Ψ`: physical Fourier coefficients of `Φ_L⁻¹ z`, as a measurable self-map of the weighted space `H`. -/
theorem psi_exists (hp : 2 < p) (hb : 0 < b) (hσ : IsConvexReference p b σ) [Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ)]
    (L : ℝ) (hL : 0 < L) (s : ℝ) (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p)
    (ℓ : GaussianHilbert (evenSeries σ) L s →L[ℝ] lp (fun _ : ℤ => ℂ) 2)
    (hℓ : ∀ x n, (ℓ x : ℤ → ℂ) n = cmPhysicalCoefficients (evenSeries σ) L s x n) :
    ∃ Ψ : GaussianHilbert (evenSeries σ) L s → GaussianHilbert (evenSeries σ) L s,
      Measurable Ψ ∧ ∀ z n, cmPhysicalCoefficients (evenSeries σ) L s (Ψ z) n =
        -((Real.sqrt L : ℂ)⁻¹ *
          fourierSeq38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) (-n)) := by
  obtain ⟨A, hAs, hAc, hA⟩ := psi_A hp hb hσ L hL s hs1 hs2 ℓ hℓ
  obtain ⟨Ψ, hΨm, hΨ⟩ := psi_from_A (evenSeries σ) (fun r => evenSeries_even σ r) L hL s A hAs hAc
  exact ⟨Ψ, hΨm, fun z n => by rw [hΨ, hA]⟩

theorem physicalFourier_unitL2 (L : ℝ) (hL : 0 < L) (u : SmoothPeriodic L) (n : ℤ) :
    physicalFourier (unitL2 L u) n = (Real.sqrt L : ℂ) * smoothFourierCoefficients L u n := by
  have h1 := smoothCircle_fourierCoeff 1 one_pos (periodUnitize L u) n
  rw [smoothFourierCoefficients_periodUnitize L hL u n] at h1
  have h2 : physicalFourier (unitL2 L u) n = fourierCoeff (smoothCircle 1 (periodUnitize L u)) n :=
    fourierCoeff_toLp (smoothCircle 1 (periodUnitize L u)) n
  rw [h2, h1]
  simp

theorem fourierSeq38_neg_eq (w : PhysicalL2) (n : ℤ) :
    fourierSeq38 w (-n) = -physicalFourier w n := by
  unfold fourierSeq38
  rw [reflectedFourierL2_apply]
  unfold reflectedFourier
  rw [neg_neg]

/-- `Ψ ∘ (active-coordinate embedding)` is the Fourier coefficient sequence of the actual finite-gap chart. -/
theorem psi_embed {p b : ℝ} {σ : ℕ → ℝ} [Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ)] (L : ℝ) (hL : 0 < L) (s : ℝ)
    (ℓ : GaussianHilbert (evenSeries σ) L s →L[ℝ] lp (fun _ : ℤ => ℂ) 2)
    (hℓ : ∀ x n, (ℓ x : ℤ → ℂ) n = cmPhysicalCoefficients (evenSeries σ) L s x n)
    (Ψ : GaussianHilbert (evenSeries σ) L s → GaussianHilbert (evenSeries σ) L s)
    (hΨ : ∀ z n, cmPhysicalCoefficients (evenSeries σ) L s (Ψ z) n =
      -((Real.sqrt L : ℂ)⁻¹ *
        fourierSeq38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) (-n)))
    (Λ : Finset ℤ) (e : (Λ → ℂ) → GaussianHilbert (evenSeries σ) L s)
    (he : ∀ z n, cmPhysicalCoefficients (evenSeries σ) L s (e z) n = NlsGge.Signed.Periodic.FiniteGap.extZeroFun Λ z n)
    (z : Λ → ℂ) (n : ℤ) :
    cmPhysicalCoefficients (evenSeries σ) L s (Ψ (e z)) n =
      smoothFourierCoefficients L (NlsGge.Signed.Periodic.FiniteGap.finiteGapChart L hL Λ z) n := by
  rw [hΨ]
  have hl : (Real.sqrt L : ℂ) • ℓ (e z) =
      physicalBirkhoff (NlsGge.Signed.Periodic.FiniteGap.unitChartL2 L Λ z) := by
    rw [NlsGge.Signed.Periodic.FiniteGap.physicalBirkhoff_unitChartL2]
    congr 1
    apply Subtype.ext
    funext m
    rw [hℓ, he]
    rfl
  rw [hl]
  have hinv := (NlsGge.GKDefinitionDesign.G6013.2.2.2.2.1)
    (NlsGge.Signed.Periodic.FiniteGap.unitChartL2 L Λ z)
  rw [hinv, fourierSeq38_neg_eq, ← chart_unitL2 L hL Λ z, physicalFourier_unitL2 L hL]
  have hs : (Real.sqrt L : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hL).ne'
  field_simp

end Transport

end NlsGge.Signed.Periodic
