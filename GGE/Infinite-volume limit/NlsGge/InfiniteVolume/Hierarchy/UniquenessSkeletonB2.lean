import NlsGge.InfiniteVolume.Hierarchy.UniquenessSkeletonB
import NlsGge.InfiniteVolume.Hierarchy.UniquenessPerTime

/-!
# HI-01 conditional skeleton, part B2 (hard-chain, round 58) — NOT a root

* `tendsto_zero_of_gronwall_pointwise`: alias of `sup_tendsto_zero_of_gronwall`. The convergence it gives is
  POINTWISE in `t ∈ J` (not uniform); this is all that `proof:HI-01` uses, since coercivity is applied at each
  fixed time (Terra r53 note).
* `localized_field`: `f = a_S χ(·/L)(U − V)` is smooth with compact support.
* `per_time_step` (named conditional on `HI15InterpolationStatement`, `HI15HalfRadiusStatement`): at one time,
  under the B1 cell hypotheses at the adaptive radius `h = r X^{−1/(2d)}`, `B ≤ K_B L`, `L ≤ X`,
  `log C_L ≤ A₁(1 + log X)`, and HI-14's comparisons and derivative bound,
  `|y'| ≤ C_L(1+C')[1 + √X/S((1+log X)^{2d} + H^{2d}) + L^{-1}e^{-(1−κ)H}](y + e^{−κH})`

-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ContDiff

namespace NlsGge.InfiniteVolume.Hierarchy.UniquenessGeneric

open NlsGge.InfiniteVolume.Hierarchy

/-- pointwise-in-time form of the Grönwall-to-limit step (alias; convergence is pointwise in `t`) -/
theorem tendsto_zero_of_gronwall_pointwise {a b tstar κ : ℝ} (hab : a < b) (hκ : 0 < κ)
    (hts : tstar ∈ Icc a b) (y lam : ℕ → ℝ → ℝ) (H : ℕ → ℝ)
    (hH : Tendsto H atTop atTop)
    (hy : ∀ L, ContDiffOn ℝ 1 (y L) (Icc a b)) (hy0 : ∀ L, ∀ t ∈ Icc a b, 0 ≤ y L t)
    (hys : ∀ L, y L tstar = 0)
    (hlam : ∀ L, IntegrableOn (lam L) (Icc a b))
    (hd : ∀ L, ∀ᵐ t ∂volume, t ∈ Icc a b →
      |derivWithin (y L) (Icc a b) t| ≤ lam L t * (y L t + Real.exp (-κ * H L)))
    (hint : Tendsto (fun L => (∫ t in Icc a b, lam L t) / H L) atTop (𝓝 0)) :
    ∀ t ∈ Icc a b, Tendsto (fun L => y L t) atTop (𝓝 0) :=
  sup_tendsto_zero_of_gronwall hab hκ hts y lam H hH hy hy0 hys hlam hd hint

theorem localized_field {χ : ℝ → ℝ} (hχ : NlsGge.InfiniteVolume.Analysis.IsGevrey (3 / 2) χ)
    (hχs : tsupport χ ⊆ Icc (-2) 2) (S L : ℝ) (hL : 0 < L) (U V : SmoothLocal) :
    ContDiff ℝ ∞ (fun x => ((weightS S x : ℝ) : ℂ) * ((χ (x / L) : ℝ) : ℂ) * (U.toFun x - V.toFun x)) ∧
      HasCompactSupport (fun x => ((weightS S x : ℝ) : ℂ) * ((χ (x / L) : ℝ) : ℂ) * (U.toFun x - V.toFun x)) := by
  have hw : ContDiff ℝ ∞ (fun x => ((weightS S x : ℝ) : ℂ)) := by
    have : (fun x => ((weightS S x : ℝ) : ℂ)) = fun x => Psi (S⁻¹ * x) := funext (weightS_eq_Psi S)
    rw [this]; exact contDiff_Psi.comp (contDiff_const.mul contDiff_id)
  have hg : ContDiff ℝ ∞ (fun x => ((weightS S x : ℝ) : ℂ) * ((χ (x / L) : ℝ) : ℂ)) :=
    hw.mul (Complex.ofRealCLM.contDiff.comp (hχ.1.comp (contDiff_id.div_const L)))
  refine ⟨hg.mul ((contDiff_smoothLocal U).sub (contDiff_smoothLocal V)), ?_⟩
  have hgc : HasCompactSupport (fun x => ((weightS S x : ℝ) : ℂ) * ((χ (x / L) : ℝ) : ℂ)) :=
    HasCompactSupport.intro' isCompact_Icc isClosed_Icc fun x hx => by
      by_contra h
      exact hx (tsupport_cutoff_subset hχs hL (subset_tsupport _ (Function.mem_support.mpr h)))
  exact hgc.mul_right

/-- the constant `A` of the logarithmic inputs -/
def logConst (j d : ℕ) (r K KQ KB A1 : ℝ) : ℝ :=
  (|Real.log K| + j * |-Real.log r| + |Real.log (KQ * KB)| + j + 1) + A1 + 2 ^ d * (r ^ d)⁻¹

theorem logConst_nonneg (j d : ℕ) {r K KQ KB A1 : ℝ} (hr : 0 < r) (hA1 : 0 ≤ A1) :
    0 ≤ logConst j d r K KQ KB A1 := by
  unfold logConst; positivity

theorem per_time_step (j : ℕ) (hj : 1 ≤ j) {aH : ℝ} (haH : 2 < aH) (cmin cmax : ℝ≥0) (hcmin : 0 < cmin)
    (hcmax : cmin ≤ cmax) {χ : ℝ → ℝ} (hχ : NlsGge.InfiniteVolume.Analysis.IsGevrey (3 / 2) χ)
    (hχs : tsupport χ ⊆ Icc (-2) 2) (hI15 : HI15InterpolationStatement)
    (hH15 : HI15HalfRadiusStatement) :
    ∃ A₀ : ℝ, 0 ≤ A₀ ∧ ∃ D₀ : ℕ, ∃ KQ : ℝ, 0 < KQ ∧ ∃ K : ℝ, 0 < K ∧ ∃ C15 : ℝ, 0 < C15 ∧
      ∀ (r KB A1 cj : ℝ), 0 < r → r ≤ 1 → 0 < KB → 0 ≤ A1 → 0 < cj →
      ∀ (c : ℕ → ℝ≥0), (∀ k, cmin ≤ c k ∧ c k ≤ cmax) →
      ∀ (U V : SmoothLocal) (X S H κ : ℝ) (L : ℕ) (M y yd CL : ℝ),
      1 ≤ X → 1 ≤ S → 1 ≤ L → (L : ℝ) ≤ X → 0 ≤ M →
      (∀ i < 4 * L, ∀ m < 2 * j - 1, ∀ x ∈ cell L i,
        ‖iteratedDeriv m U.toFun x‖ ≤ M ∧ ‖iteratedDeriv m V.toFun x‖ ≤ M) →
      (∀ i < 4 * L, ∫⁻ x in cell L i, positiveEnergy c aH r U.toFun x ≤ ENNReal.ofReal X ∧
        ∫⁻ x in cell L i, positiveEnergy c aH r V.toFun x ≤ ENNReal.ofReal X) →
      r * X ^ (-(1 / (2 * ((2 * j - 1 : ℕ) : ℝ)))) * (A₀ * (1 + M) ^ D₀ + 1) ≤ 1 →
      A₀ * (1 + M) ^ D₀ + 1 ≤ KB * L →
      (L : ℝ) / S = H → 0 ≤ κ → κ ≤ 1 → 0 ≤ H → 2 * ((2 * j - 1 : ℕ) : ℝ) ≤ κ * H →
      1 ≤ CL → Real.log CL ≤ A1 * (1 + Real.log X) →
      0 ≤ y →
      cj * hi14LineSobolevNormSq j
        (fun x => ((weightS S x : ℝ) : ℂ) * ((χ (x / (L : ℝ)) : ℝ) : ℂ) * (U.toFun x - V.toFun x)) ≤ y →
      y ≤ CL * hi14LineSobolevNormSq j
        (fun x => ((weightS S x : ℝ) : ℂ) * ((χ (x / (L : ℝ)) : ℝ) : ℂ) * (U.toFun x - V.toFun x)) →
      |yd| ≤ CL * y + CL / S * Real.sqrt y * Real.sqrt (hi14LineSobolevNormSq (3 * j - 1)
        (fun x => ((weightS S x : ℝ) : ℂ) * ((χ (x / (L : ℝ)) : ℝ) : ℂ) * (U.toFun x - V.toFun x))) +
        CL * (L : ℝ)⁻¹ * Real.exp (-((L : ℝ) / S)) →
      |yd| ≤ CL * (1 + C15 * logConst j (2 * j - 1) r K KQ KB A1 / Real.sqrt cj *
          ((1 + 2 * logConst j (2 * j - 1) r K KQ KB A1) ^ (2 * (2 * j - 1)) * 2 ^ (2 * (2 * j - 1)))) *
        (1 + Real.sqrt X / S * ((1 + Real.log X) ^ (2 * (2 * j - 1)) + H ^ (2 * (2 * j - 1))) +
          (L : ℝ)⁻¹ * Real.exp (-(1 - κ) * H)) * (y + Real.exp (-κ * H)) := by
  set d := 2 * j - 1 with hddef
  have hd : 1 ≤ d := by omega
  have hjd : j + d = 3 * j - 1 := by omega
  obtain ⟨A₀, hA₀, D₀, KQ, hKQ, hB1⟩ := adaptive_localized_bound d hd haH cmin cmax hcmin hcmax hχ hχs
  obtain ⟨K, hK, hhalf⟩ := shiftedFactorialNormSq_le_of_HI15 hH15 j aH haH
  obtain ⟨C15, hC15, hinterp⟩ := hI15 j d hd aH haH
  refine ⟨A₀, hA₀, D₀, KQ, hKQ, K, hK, C15, hC15, fun r KB A1 cj hr hr1 hKB hA1 hcj c hc U V X S H κ L M y yd CL
    hX hS hL hLX hM hjet hE hhB hBL hLS hκ0 hκ1 hH0 hκH hCL hCLX hy hylo hyhi hderiv => ?_⟩
  set A := logConst j d r K KQ KB A1 with hAdef
  have hA : 0 ≤ A := logConst_nonneg j d hr hA1
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hX0 : (0 : ℝ) < X := by linarith
  set h := r * X ^ (-(1 / (2 * (d : ℝ)))) with hhdef
  obtain ⟨hh0, hhr⟩ := adaptive_radius_pos_le hr hX d
  have hh1 : h ≤ 1 := hhr.trans hr1
  set f := fun x => ((weightS S x : ℝ) : ℂ) * ((χ (x / (L : ℝ)) : ℝ) : ℂ) * (U.toFun x - V.toFun x) with hfdef
  obtain ⟨hfs, hfc⟩ := localized_field hχ hχs S L hL0 U V
  -- the B1 bound, as a factorial norm on the line
  set B := A₀ * (1 + M) ^ D₀ + 1 with hB
  have hNf : factorialNormSq aH h Set.univ (SmoothField.ofContDiff f hfs) ≤ ENNReal.ofReal (KQ * L * B) := by
    have := hB1 c hc U V r X S L hr hr1 hX hS hL M hM hjet hE hhB
    rw [factorialNormSq_eq]
    simp only [Measure.restrict_univ]
    exact this
  -- weight shift
  have hshift := hhalf h hh0 hh1 f hfs hfc
  have hfin : shiftedFactorialNormSq j aH (h / 2) f hfs < ⊤ :=
    lt_of_le_of_lt (hshift.trans (mul_le_mul_of_nonneg_left hNf zero_le))
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  set Mn := finiteNormSqrt ⟨shiftedFactorialNormSq j aH (h / 2) f hfs, hfin⟩ with hMn
  have hB1' : 1 ≤ B := by have : 0 ≤ A₀ * (1 + M) ^ D₀ := by positivity
                          linarith
  have hQpos : 0 < KQ * L * B := by positivity
  have hQ : Real.log (KQ * L * B) ≤ Real.log (KQ * KB) + 2 * Real.log X := by
    have h1 : KQ * L * B ≤ (KQ * KB) * X ^ 2 := by
      have : KQ * L * B ≤ KQ * L * (KB * L) := mul_le_mul_of_nonneg_left hBL (by positivity)
      have h2 : (L : ℝ) * L ≤ X ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h2 (le_of_lt (mul_pos hKQ hKB))]
    have := Real.log_le_log hQpos h1
    rw [Real.log_mul (x := KQ * KB) (y := X ^ 2) (by positivity) (by positivity), Real.log_pow] at this
    push_cast at this; linarith
  have hlogh : -Real.log h ≤ -Real.log r + Real.log X / (2 * d) := by
    rw [hhdef, Real.log_mul hr.ne' (Real.rpow_pos_of_pos hX0 _).ne', Real.log_rpow hX0]
    have hd' : (0 : ℝ) < 2 * d := by have : (1 : ℝ) ≤ d := by exact_mod_cast hd
                                     positivity
    rw [show -(1 / (2 * (d : ℝ))) * Real.log X = -(Real.log X / (2 * d)) by ring]
    linarith
  have hMX : Real.log Mn ≤ A * (1 + Real.log X) := by
    have hl0 : 0 ≤ 1 + Real.log X := by linarith [Real.log_nonneg hX]
    have hbase : Real.log Mn ≤ (|Real.log K| + j * |-Real.log r| + |Real.log (KQ * KB)| + j + 1) *
        (1 + Real.log X) := by
      rcases (show 0 ≤ Mn from Real.sqrt_nonneg _).eq_or_lt with h0 | hpos
      · rw [← h0, Real.log_zero]; positivity
      · have hlm := log_finiteNormSqrt_le j hK hh0 hQpos hpos hshift hNf
        exact log_M_le_affine j d hd hX hlm hlogh hQ
    have : (|Real.log K| + j * |-Real.log r| + |Real.log (KQ * KB)| + j + 1) ≤ A := by
      rw [hAdef, logConst]; have : 0 ≤ 2 ^ d * (r ^ d)⁻¹ := by positivity
      linarith
    exact hbase.trans (mul_le_mul_of_nonneg_right this hl0)
  have hCLA : Real.log CL ≤ A * (1 + Real.log X) := by
    have hl0 : 0 ≤ 1 + Real.log X := by linarith [Real.log_nonneg hX]
    have : A1 ≤ A := by
      rw [hAdef, logConst]
      have : 0 ≤ 2 ^ d * (r ^ d)⁻¹ := by positivity
      have : 0 ≤ |Real.log K| + j * |-Real.log r| + |Real.log (KQ * KB)| + j + 1 := by positivity
      linarith
    exact hCLX.trans (mul_le_mul_of_nonneg_right this hl0)
  -- `ρ^{-d} ≤ A √X`
  have hrho0 : 0 < h / 2 := by linarith
  have hrhoX : (h / 2) ^ (-(d : ℤ)) ≤ A * Real.sqrt X := by
    rw [hhdef, rho_zpow_eq hr hX0 hd]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    rw [hAdef, logConst]
    have : 0 ≤ |Real.log K| + j * |-Real.log r| + |Real.log (KQ * KB)| + j + 1 := by positivity
    linarith
  -- HI-15 interpolation and the norm identifications
  have hbM : sobolevBaseline j f ≤ Mn := sobolevBaseline_le_finiteNormSqrt j aH (h / 2) f hfs hfc hfin
  have hb2 : sobolevBaseline j f ^ 2 = hi14LineSobolevNormSq j f := sobolevBaseline_sq j f
  have hN3 : sobolevBaseline (j + d) f = Real.sqrt (hi14LineSobolevNormSq (3 * j - 1) f) := by
    rw [sobolevBaseline_eq_sqrt, hjd]; rfl
  have hint := hinterp (h / 2) hrho0 (by linarith) f hfs hfc hfin
  have hint' : 0 < sobolevBaseline j f → sobolevBaseline j f ≤ Mn →
      Real.sqrt (hi14LineSobolevNormSq (3 * j - 1) f) ≤
        C15 * (h / 2) ^ (-(d : ℤ)) * sobolevBaseline j f * (1 + Real.log (Mn / sobolevBaseline j f)) ^ (2 * d) := by
    intro hb hbm; rw [← hN3]; exact hint hb hbm
  have hylo' : cj * sobolevBaseline j f ^ 2 ≤ y := by rw [hb2]; exact hylo
  have hyhi' : y ≤ CL * sobolevBaseline j f ^ 2 := by rw [hb2]; exact hyhi
  have hS0 : 0 < S := lt_of_lt_of_le one_pos hS
  have key := per_time_deriv_bound (d := d) (y := y) (yd := yd)
    (N3 := hi14LineSobolevNormSq (3 * j - 1) f) (b := sobolevBaseline j f) (M := Mn) (X := X) (CL := CL)
    (cj := cj) (S := S) (L := (L : ℝ)) (H := H) (κ := κ) (rho := h / 2) (A := A) (C := C15)
    hy hylo' hyhi' (Real.sqrt_nonneg _) hcj hCL hS0 hL0 hLS hderiv
    hint' hbM hC15.le hA hrho0 hX hrhoX hMX hCLA hκ0 hκ1 hH0 hκH
  exact key

end NlsGge.InfiniteVolume.Hierarchy.UniquenessGeneric
