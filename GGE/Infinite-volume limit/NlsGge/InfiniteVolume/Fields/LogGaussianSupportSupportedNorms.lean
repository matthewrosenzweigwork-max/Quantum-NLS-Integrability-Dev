import NlsGge.InfiniteVolume.Fields.LogGaussianSupportSupportedCell
import NlsGge.InfiniteVolume.Fields.LogGaussianSupportOperators

/-! The two-direction cutoff argument for logarithmic supported norms.
Constants are chosen before the field and infinite energies remain in ENNReal. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ContDiff Topology ENNReal
namespace NlsGge.Thermodynamic.LogGaussianLocalization
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.Analysis NlsGge.Signed

/-- A cutoff equal to one on the field support recovers the field from its cell
reconstruction. Its own support stays inside the original containing cell. -/
theorem localized_supported_reconstruction {p b : ℝ} (hp : 0 < p) (hb : 0 < b)
    {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc) (q : ℝ)
    {T a : ℝ} (hT : 0 < T) {f : ℝ → ℂ} (hf : Continuous f)
    (hs : tsupport f ⊆ Ioo a (a + T)) {χ : ℝ → ℝ}
    (hχs : tsupport χ ⊆ Ioo a (a + T))
    (hχ1 : ∀ x ∈ tsupport f, χ x = 1)
    (c : LogWeightedCircle (evenSeries sc) (hsc.evenSeries_pos hp) q T)
    (hc : (c : ℤ → ℂ) = cellFourierCoeff T f) :
    localizedField χ 0 (fourierSeriesTsum T (c : ℤ → ℂ)) = f := by
  have hprod (x : ℝ) : (χ x : ℂ) * f x = f x := by
    by_cases hx : f x = 0
    · rw [hx, mul_zero]
    · rw [hχ1 x (subset_tsupport f hx), Complex.ofReal_one, one_mul]
  funext x
  change (χ x : ℂ) * fourierSeriesTsum T (c : ℤ → ℂ) (x + 0) = f x
  rw [add_zero]
  by_cases hx : χ x = 0
  · simpa only [hx, Complex.ofReal_zero, zero_mul] using hprod x
  · rw [log_fourierSeriesTsum_supported_cell hp hb hsc q hT hf hs c hc x
      (hχs (subset_tsupport χ hx))]
    exact hprod x

/-- One fixed compact Gevrey cutoff gives a norm comparison for every smooth
field supported where it is one. This also treats an infinite source energy. -/
theorem log_supported_norm_le {p b σ : ℝ} (hp : 2 < p) (hb : 0 < b)
    {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc)
    (hσ : 0 < σ) (hσp : σ < p / 2) {χ : ℝ → ℝ}
    (hχ : IsGevrey σ χ) (hχc : HasCompactSupport χ)
    {T T' a : ℝ} (hT : 0 < T) (hT' : 0 < T')
    (hχs : tsupport χ ⊆ Ioo a (a + T)) (q : ℝ) :
    let hS := hsc.evenSeries_pos (lt_trans (by norm_num) hp)
    ∃ C : ℝ, 1 ≤ C ∧ ∀ f : SmoothLocal,
      tsupport f.toFun ⊆ Ioo a (a + T) →
      (∀ x ∈ tsupport f.toFun, χ x = 1) →
      cellWeightedNormSq (logSobolevWeight (evenSeries sc) hS q) T' f.toFun ≤
        ENNReal.ofReal (C ^ 2) *
          cellWeightedNormSq (logSobolevWeight (evenSeries sc) hS q) T f.toFun := by
  dsimp only
  let hp0 : 0 < p := lt_trans (by norm_num) hp
  let w := logSobolevWeight (evenSeries sc) (hsc.evenSeries_pos hp0) q
  obtain ⟨A, hsum, _⟩ := exists_log_multiplication hp hb hsc hσ hσp hχ hχc hT' hT q 0
  let C : ℝ := max 1 ‖A‖
  have hC : 1 ≤ C := le_max_left _ _
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  refine ⟨C, hC, fun f hs hχ1 => ?_⟩
  by_cases hfin : cellWeightedNormSq w T f.toFun = ⊤
  · change cellWeightedNormSq w T' f.toFun ≤ ENNReal.ofReal (C ^ 2) * _
    rw [hfin, ENNReal.mul_top (by positivity : ENNReal.ofReal (C ^ 2) ≠ 0)]
    exact le_top
  have hsumc := summable_of_coeffNormSq_lt_top w T (cellFourierCoeff T f.toFun)
    (lt_top_iff_ne_top.mpr hfin)
  have hmem : cellFourierCoeff T f.toFun ∈ NlsGge.Pilot.weightedSubmodule
      (fun n : ℤ => w.toFun (freq T n)) :=
    (NlsGge.Pilot.weightedCoordinates_mem_l2_iff _ (fun n => w.nonneg _) _).2 hsumc
  let c : WeightedCircle w T :=
    (⟨cellFourierCoeff T f.toFun, hmem⟩ : NlsGge.Pilot.weightedSubmodule _)
  have hc : (c : ℤ → ℂ) = cellFourierCoeff T f.toFun := rfl
  have hf : Continuous f.toFun :=
    (contDiffOn_univ.mp (show ContDiffOn ℝ ∞ f.toFun univ from f.contDiffOn)).continuous
  have hrecon := localized_supported_reconstruction hp0 hb hsc q hT hf hs hχs hχ1 c hc
  have hAc : (A c : ℤ → ℂ) = cellFourierCoeff T' f.toFun := by
    funext m
    have hmatrix := log_hasSum_localized_matrix hp0 hb hsc q χ hχ.1.continuous hχc T' T 0 hT c m
    rw [hrecon] at hmatrix
    exact (hsum c m).unique hmatrix
  have hEs : cellWeightedNormSq w T f.toFun = ENNReal.ofReal (‖c‖ ^ 2) :=
    (congrArg (coeffNormSq w T) hc.symm).trans (coeffNormSq_eq w T c)
  have hEt : cellWeightedNormSq w T' f.toFun = ENNReal.ofReal (‖A c‖ ^ 2) :=
    (congrArg (coeffNormSq w T') hAc.symm).trans (coeffNormSq_eq w T' (A c))
  change cellWeightedNormSq w T' f.toFun ≤ ENNReal.ofReal (C ^ 2) * _
  rw [hEs, hEt, ← ENNReal.ofReal_mul (sq_nonneg C)]
  apply ENNReal.ofReal_le_ofReal
  have hbound : ‖A c‖ ≤ C * ‖c‖ :=
    (A.le_opNorm c).trans (mul_le_mul_of_nonneg_right (le_max_right 1 ‖A‖) (norm_nonneg c))
  calc
    ‖A c‖ ^ 2 ≤ (C * ‖c‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hbound _
    _ = C ^ 2 * ‖c‖ ^ 2 := mul_pow _ _ _

/-- The exact supported-norm equivalence in ST-08, for every real q and the
same precision, with a single constant preceding all supported smooth fields. -/
theorem log_supported_norm_equiv {p b σ : ℝ} (hp : 2 < p) (hb : 0 < b)
    {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc)
    (hσ : 1 < σ) (hσp : σ < p / 2) (q : ℝ) (K : Set ℝ) (hK : IsCompact K)
    (T T' : ℝ) (hT : 0 < T) (hT' : 0 < T')
    (hKT : ∃ a : ℝ, K ⊆ Ioo a (a + T))
    (hKT' : ∃ a : ℝ, K ⊆ Ioo a (a + T')) :
    let hS := hsc.evenSeries_pos (lt_trans (by norm_num) hp)
    ∃ C : ℝ, 1 ≤ C ∧ ∀ f : SmoothLocal, tsupport f.toFun ⊆ K →
      cellWeightedNormSq (logSobolevWeight (evenSeries sc) hS q) T' f.toFun ≤
        ENNReal.ofReal (C ^ 2) *
          cellWeightedNormSq (logSobolevWeight (evenSeries sc) hS q) T f.toFun ∧
      cellWeightedNormSq (logSobolevWeight (evenSeries sc) hS q) T f.toFun ≤
        ENNReal.ofReal (C ^ 2) *
          cellWeightedNormSq (logSobolevWeight (evenSeries sc) hS q) T' f.toFun := by
  dsimp only
  obtain ⟨a, ha⟩ := hKT
  obtain ⟨a', ha'⟩ := hKT'
  let U := Ioo a (a + T) ∩ Ioo a' (a' + T')
  have hU : IsOpen U := isOpen_Ioo.inter isOpen_Ioo
  have hKU : closure K ⊆ interior U := by
    rw [hK.isClosed.closure_eq, hU.interior_eq]
    exact subset_inter ha ha'
  obtain ⟨χ, hχsmooth, hχc, hχs, _, hχ1, hχG⟩ :=
    (compact_gevrey_cutoffs.2 σ hσ).1 K U hK.isBounded hKU
  have hχ : IsGevrey σ χ := ⟨hχsmooth, hχG⟩
  have hχU : tsupport χ ⊆ U := hχs.trans interior_subset
  have hσ0 : 0 < σ := zero_lt_one.trans hσ
  obtain ⟨C₁, hC₁, hb₁⟩ := log_supported_norm_le hp hb hsc hσ0 hσp hχ hχc hT hT'
    (hχU.trans inter_subset_left) q
  obtain ⟨C₂, hC₂, hb₂⟩ := log_supported_norm_le hp hb hsc hσ0 hσp hχ hχc hT' hT
    (hχU.trans inter_subset_right) q
  let C := max C₁ C₂
  have hC : 1 ≤ C := hC₁.trans (le_max_left _ _)
  refine ⟨C, hC, fun f hf => ⟨?_, ?_⟩⟩
  · exact (hb₁ f (hf.trans ha) (fun x hx => hχ1 x (hf hx))).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (zero_le_one.trans hC₁) (le_max_left C₁ C₂) 2)) _)
  · exact (hb₂ f (hf.trans ha') (fun x hx => hχ1 x (hf hx))).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (zero_le_one.trans hC₂) (le_max_right C₁ C₂) 2)) _)

end NlsGge.Thermodynamic.LogGaussianLocalization
