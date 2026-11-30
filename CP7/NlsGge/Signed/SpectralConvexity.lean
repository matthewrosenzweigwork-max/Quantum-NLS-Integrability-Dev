import NlsGge.Spectral.ActualConvexMomentE02_38
import NlsGge.Signed.SpectralConvexityHelpers
import NlsGge.Signed.Retained.SpectralSourceIdentification
import NlsGge.ThirdConsultation.G6.BirkhoffBasic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter Set MeasureTheory
open scoped Topology

namespace NlsGge.Signed.Periodic

open NlsGge.Schur NlsGge.Pilot NlsGge.Analysis NlsGge.GKDefinitionDesign
open NlsGge.SpectralFoundations

private def smoothPhysical (u : PhysicalL2) : Prop :=
  ∀ m : ℕ, SobolevSquareSummable m (physicalFourier u)

private def openGapLabels (u : PhysicalL2) : Set ℤ :=
  {n | actualGapLowerAllE02_38 u n < actualGapUpperAllE02_38 u n}

theorem actualConvexMoment_C1_E02_38 (u : PhysicalL2)
    (hu : SobolevSquareSummable 1 (physicalFourier u))
    (hfin : {n : ℤ | actualGapLowerAllE02_38 u n < actualGapUpperAllE02_38 u n}.Finite)
    (W : ℝ → ℝ) (hW : ContDiff ℝ 1 W) (hconv : ConvexOn ℝ Set.univ W) :
    Integrable (fun l : ℝ => W (2*l) * actualGapHeightE02_38 u l) ∧
    Summable (fun n : ℤ => W (2*Real.pi*n) * actualGapActionAllE02_38 u n) ∧
    ∑' n : ℤ, W (2*Real.pi*n) * actualGapActionAllE02_38 u n ≤
      (2/Real.pi) * ∫ l : ℝ, W (2*l) * actualGapHeightE02_38 u l := by
  set v := actualGapHeightE02_38 u with hvdef
  set p := actualQuasimomentumRealPartE02_38 u with hpdef
  have hvc : Continuous v := continuous_actualGapHeightE02_38 u
  have hv0 : ∀ t, 0 ≤ v t := actualGapHeightE02_38_nonneg u
  have hpc : Continuous p := continuous_actualQuasimomentumRealPartE02_38 u
  have hpm : Monotone p := monotone_actualQuasimomentumRealPartE02_38 u
  obtain ⟨-, A0, hA0⟩ := actualGapHeight_support_finiteGap_E02_38 u hfin
  set A' := |A0|
  set A := A' + 1
  have hA'0 : 0 ≤ A' := abs_nonneg _
  have hzero : ∀ x, A' < |x| → v x = 0 := fun x hx => hA0 x (lt_of_le_of_lt (le_abs_self _) hx)
  have hsupp : ∀ t, t ∉ Icc (-A) A → v t = 0 := by
    intro t ht
    apply hzero
    simp only [mem_Icc, not_and_or, not_le] at ht
    rcases ht with ht | ht
    · exact lt_of_lt_of_le (by linarith) (neg_le_abs t)
    · exact lt_of_lt_of_le (by linarith) (le_abs_self t)
  have hsupp' : ∀ t, A < |t| → v t = 0 := fun t ht => hzero t (by linarith)
  obtain ⟨H0, hH0⟩ := actualGapHeight_holder_E02_38 u A
  set H := |H0|
  have hloc : ∀ s ∈ Icc (-A) A, ∀ t ∈ Icc (-A) A, |v s - v t| ≤ H * Real.sqrt |s - t| :=
    fun s hs t ht => (hH0 s hs t ht).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _))
  have hhol := holder_global_of_Icc_E02_38 v A A' H (abs_nonneg _) hA'0 (by linarith) hzero hloc
  have hA0' : 0 ≤ A := by linarith
  have hvcs : HasCompactSupport v := HasCompactSupport.intro isCompact_Icc (fun x hx => hsupp x hx)
  have hvi : Integrable v := hvc.integrable_of_hasCompactSupport hvcs
  -- the convex function f(x) = W(2x)
  let f : ℝ → ℝ := fun x => W (2*x)
  have hWd : Differentiable ℝ W := hW.differentiable (by norm_num)
  have hfd : Differentiable ℝ f := hWd.comp (differentiable_id.const_mul 2)
  have hfc : Continuous f := hfd.continuous
  have hfC1 : ContDiff ℝ 1 f := by
    dsimp [f]
    exact hW.comp (contDiff_const.mul contDiff_id)
  have hfconv : ConvexOn ℝ Set.univ f := by
    have := hconv.comp_linearMap ((2:ℝ) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ))
    simpa [f, Function.comp_def] using this
  have hfmono : Monotone (deriv f) := by
    have h := hfconv.monotoneOn_deriv (fun x _ => hfd x)
    exact fun x y hxy => h (Set.mem_univ x) (Set.mem_univ y) hxy
  have htan : ∀ x y : ℝ, f x + deriv f x * (y - x) ≤ f y := by
    intro x y
    simpa [f] using convex_tangent_le hfC1 hfconv x y
  let φ : ℝ → ℝ := fun l => deriv f (p l)
  have hφ : Monotone φ := hfmono.comp hpm
  -- integrability and the finite sum
  have hfv : Integrable (fun l => f l * v l) :=
    (hfc.mul hvc).integrable_of_hasCompactSupport (hvcs.mul_left)
  obtain ⟨hfpv, hsum⟩ := actualGapHeight_integral_eq_sum_E02_38 u hfin f hfc
  -- the Hilbert transform: bounds and identity
  obtain ⟨M, hM⟩ := truncatedHilbert_bound_E02_38 hvc (abs_nonneg H0) hA0' hsupp hhol
  have hpvb : ∀ l, |pvHilbert v l| ≤ M := by
    intro l
    have ht := tendsto_pvHilbert_E02_38 hvc (abs_nonneg H0) hA0' hsupp hhol l
    exact le_of_tendsto ht.abs (eventually_nhdsWithin_of_forall fun δ hδ => hM l δ hδ)
  have hid : ∀ l, l - p l = (1/Real.pi) * pvHilbert v l := fun l =>
    realPart_sub_eq_pvHilbert_E02_38 u hu H A (abs_nonneg _) hA0' hsupp hhol l
  set Φ := max |φ (-A)| |φ A|
  have hφb : ∀ l, v l ≠ 0 → |φ l| ≤ Φ := by
    intro l hl
    have hlI : l ∈ Icc (-A) A := by by_contra h; exact hl (hsupp l h)
    have h1 := hφ hlI.1; have h2 := hφ hlI.2
    rw [abs_le]; constructor
    · have := neg_abs_le (φ (-A)); have := le_max_left |φ (-A)| |φ A|; linarith
    · have := le_abs_self (φ A); have := le_max_right |φ (-A)| |φ A|; linarith
  have hPint : Integrable (fun l => φ l * v l * pvHilbert v l) := by
    refine (hvi.norm.const_mul (Φ * M)).mono' ?_ (Eventually.of_forall fun l => ?_)
    · have hpvm : AEStronglyMeasurable (fun l => pvHilbert v l) volume := by
        have : (fun l => pvHilbert v l) = fun l => Real.pi * (l - p l) := by
          funext l; rw [hid l]; field_simp
        rw [this]; exact (continuous_const.mul (continuous_id.sub hpc)).aestronglyMeasurable
      exact ((hφ.measurable.aestronglyMeasurable.mul hvc.aestronglyMeasurable).mul hpvm)
    · by_cases hl : v l = 0
      · simp [hl]
      · rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]
        have h1 := hφb l hl; have h2 := hpvb l
        have hΦ : 0 ≤ Φ := le_trans (abs_nonneg _) (le_max_left _ _)
        calc |φ l| * |v l| * |pvHilbert v l| ≤ Φ * |v l| * M := by
              apply mul_le_mul (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)) h2
                (abs_nonneg _) (by positivity)
          _ = Φ * M * |v l| := by ring
  -- dominated convergence for the truncations
  have hlimit : Tendsto (fun δ : ℝ => ∫ l, φ l * v l * ∫ t in {t | δ < |t - l|}, v t / (l - t))
      (𝓝[>] 0) (𝓝 (∫ l, φ l * v l * pvHilbert v l)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun l => Φ * M * |v l|)
    · exact Eventually.of_forall fun δ =>
        ((hφ.measurable.aestronglyMeasurable.mul hvc.aestronglyMeasurable).mul
          (stronglyMeasurable_truncHilbert_E02_38 v hvc δ).aestronglyMeasurable)
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact Eventually.of_forall fun l => by
        by_cases hl : v l = 0
        · simp [hl]
        · rw [Real.norm_eq_abs, abs_mul, abs_mul]
          have h1 := hφb l hl; have h2 := hM l δ hδ
          calc |φ l| * |v l| * |∫ t in {t | δ < |t - l|}, v t / (l - t)| ≤ Φ * |v l| * M := by
                apply mul_le_mul (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)) h2
                  (abs_nonneg _) (by positivity)
            _ = Φ * M * |v l| := by ring
    · exact hvi.norm.const_mul _
    · exact Eventually.of_forall fun l =>
        ((tendsto_pvHilbert_E02_38 hvc (abs_nonneg H0) hA0' hsupp hhol l).const_mul (φ l * v l))
  have hpos : 0 ≤ ∫ l, φ l * v l * pvHilbert v l := by
    apply ge_of_tendsto hlimit
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact truncatedHilbert_pairing_nonneg_E02_38 v φ hvc hv0 A hsupp' hφ δ hδ
  -- the main difference
  have hdiff : 0 ≤ ∫ l, (f l - f (p l)) * v l := by
    have hlow : ∫ l, φ l * (l - p l) * v l ≤ ∫ l, (f l - f (p l)) * v l := by
      apply integral_mono
      · have : (fun l => φ l * (l - p l) * v l) = fun l => (1/Real.pi) * (φ l * v l * pvHilbert v l) := by
          funext l; rw [hid l]; ring
        rw [this]; exact hPint.const_mul _
      · exact (hfv.sub hfpv).congr (Eventually.of_forall fun l => by simp only [Pi.sub_apply]; ring)
      · intro l
        have := htan (p l) l
        exact mul_le_mul_of_nonneg_right (by simp only [φ]; linarith) (hv0 l)
    have heq : ∫ l, φ l * (l - p l) * v l = (1/Real.pi) * ∫ l, φ l * v l * pvHilbert v l := by
      rw [← integral_const_mul]
      apply integral_congr_ae; filter_upwards with l; rw [hid l]; ring
    rw [heq] at hlow
    have : 0 ≤ (1/Real.pi) * ∫ l, φ l * v l * pvHilbert v l :=
      mul_nonneg (by positivity) hpos
    linarith
  -- finite support of the series
  have hzeroI : ∀ n : ℤ, n ∉ hfin.toFinset → actualGapActionAllE02_38 u n = 0 := by
    intro n hn
    rw [Set.Finite.mem_toFinset] at hn
    simp only [Set.mem_ofPred_eq, not_lt] at hn
    obtain ⟨hIcc, _hroots, _hchar, hle, _htrace⟩ :=
      NlsGge.Signed.Retained.doubledPeriodGapEndpoints u n
    have heq : actualGapLowerAllE02_38 u n = actualGapUpperAllE02_38 u n := le_antisymm hle hn
    simp [actualGapActionAllE02_38, heq]
  have hterm0 : ∀ n : ℤ, n ∉ hfin.toFinset → W (2*Real.pi*n) * actualGapActionAllE02_38 u n = 0 :=
    fun n hn => by rw [hzeroI n hn, mul_zero]
  have hsummable : Summable (fun n : ℤ => W (2*Real.pi*n) * actualGapActionAllE02_38 u n) :=
    summable_of_ne_finset_zero hterm0
  have htsum : ∑' n : ℤ, W (2*Real.pi*n) * actualGapActionAllE02_38 u n =
      (2/Real.pi) * ∫ l, f (p l) * v l := by
    rw [tsum_eq_sum hterm0, hsum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    simp only [actualGapActionAllE02_38, f]
    rw [show 2 * ((n:ℝ) * Real.pi) = 2 * Real.pi * n by ring]
    ring
  refine ⟨hfv, hsummable, ?_⟩
  rw [htsum]
  have hsplit : ∫ l, (f l - f (p l)) * v l = (∫ l, f l * v l) - ∫ l, f (p l) * v l := by
    rw [← integral_sub hfv hfpv]; apply integral_congr_ae; filter_upwards with l; ring
  rw [hsplit] at hdiff
  have : ∫ l, f (p l) * v l ≤ ∫ l, f l * v l := by linarith
  exact mul_le_mul_of_nonneg_left this (by positivity)

/-- Finite-gap C¹ inequality in the concrete spectral action coordinates. The separate
`IN-SPECTRAL-TRACE` bridge from these actions to the same physical Birkhoff map remains an
independent dependency gate. -/
theorem convex_symbol_spectral_action_inequality
    (u : PhysicalL2) (huSmooth : smoothPhysical u)
    (hfinite : (openGapLabels u).Finite)
    (H : ℝ → ℝ) (hH : ContDiff ℝ 1 H)
    (hconv : ConvexOn ℝ Set.univ H) :
    Integrable (fun l : ℝ => H l * actualGapHeightE02_38 u l) ∧
    Summable (fun n : ℤ => H ((n : ℝ) * Real.pi) * actualGapActionAllE02_38 u n) ∧
    (∑' n : ℤ, H ((n : ℝ) * Real.pi) * actualGapActionAllE02_38 u n) ≤
      (2 / Real.pi) * ∫ l : ℝ, H l * actualGapHeightE02_38 u l := by
  have hu : SobolevSquareSummable 1 (physicalFourier u) := by
    simpa using huSmooth (1 : ℕ)
  have hfin : {n : ℤ | actualGapLowerAllE02_38 u n < actualGapUpperAllE02_38 u n}.Finite := by
    simpa [openGapLabels] using hfinite
  let W : ℝ → ℝ := fun r => H (r / 2)
  have hW : ContDiff ℝ 1 W := by
    dsimp [W]
    exact hH.comp (contDiff_id.div_const 2)
  have hWconv : ConvexOn ℝ Set.univ W := by
    refine ⟨convex_univ, ?_⟩
    intro a ha b hb p q hp hq hpq
    change H ((p • a + q • b) / 2) ≤ p • H (a / 2) + q • H (b / 2)
    have harg : (p • a + q • b) / 2 = p • (a / 2) + q • (b / 2) := by
      simp only [smul_eq_mul]
      ring
    rw [harg]
    exact hconv.2 (Set.mem_univ _) (Set.mem_univ _) hp hq hpq
  have hWscale (x : ℝ) : W (2 * x) = H x := by
    dsimp [W]
    congr 1
    ring
  have hWfreq (n : ℤ) : W (2 * Real.pi * n) = H ((n : ℝ) * Real.pi) := by
    calc
      W (2 * Real.pi * n) = W (2 * ((n : ℝ) * Real.pi)) := by congr 1; ring
      _ = H ((n : ℝ) * Real.pi) := hWscale ((n : ℝ) * Real.pi)
  obtain ⟨hIntegralW, hActionW, hIneqW⟩ :=
    actualConvexMoment_C1_E02_38 u hu hfin W hW hWconv
  have hIntegral : Integrable (fun l : ℝ => H l * actualGapHeightE02_38 u l) := by
    simpa only [hWscale] using hIntegralW
  have hAction : Summable
      (fun n : ℤ => H ((n : ℝ) * Real.pi) * actualGapActionAllE02_38 u n) := by
    simpa only [hWfreq] using hActionW
  have htsumEq :
      (∑' n : ℤ, H ((n : ℝ) * Real.pi) * actualGapActionAllE02_38 u n) =
        ∑' n : ℤ, W (2 * Real.pi * n) * actualGapActionAllE02_38 u n := by
    apply tsum_congr
    intro n
    rw [← hWfreq n]
  have hIntegralEq :
      (∫ l : ℝ, W (2 * l) * actualGapHeightE02_38 u l) =
        ∫ l : ℝ, H l * actualGapHeightE02_38 u l := by
    apply integral_congr_ae
    filter_upwards with l
    rw [hWscale l]
  refine ⟨hIntegral, hAction, ?_⟩
  rw [htsumEq]
  calc
    (∑' n : ℤ, W (2 * Real.pi * n) * actualGapActionAllE02_38 u n) ≤
        (2 / Real.pi) * ∫ l : ℝ, W (2 * l) * actualGapHeightE02_38 u l := hIneqW
    _ = (2 / Real.pi) * ∫ l : ℝ, H l * actualGapHeightE02_38 u l := by rw [hIntegralEq]

#print axioms convex_symbol_spectral_action_inequality

/-- Source-facing finite-gap convexity adapter for the same concrete physical Birkhoff
map. The source's smooth representative is converted through the shared spectral/carrier
identification; the still-open selected-map action identity remains an explicit input. -/
theorem convex_symbol_spectral_inequality_for_physicalBirkhoff
    (hPhiAction : ∀ (u : PhysicalL2) (n : ℤ),
      ‖physicalBirkhoff u n‖ ^ 2 = actualGapActionAllE02_38 u n)
    (u : PhysicalL2) (huSmooth : NlsGge.ThirdConsultation.KO.SmoothPhysical u)
    (hfinite : (openGapLabels u).Finite)
    (H : ℝ → ℝ) (hH : ContDiff ℝ 1 H)
    (hconv : ConvexOn ℝ Set.univ H) :
    Integrable (fun l : ℝ => H l * actualGapHeightE02_38 u l) ∧
    Summable (fun n : ℤ => H ((n : ℝ) * Real.pi) * ‖physicalBirkhoff u n‖ ^ 2) ∧
    (∑' n : ℤ, H ((n : ℝ) * Real.pi) * ‖physicalBirkhoff u n‖ ^ 2) ≤
      (2 / Real.pi) * ∫ l : ℝ, H l * actualGapHeightE02_38 u l := by
  obtain ⟨hint, hsumAction, hineq⟩ :=
    convex_symbol_spectral_action_inequality u
      ((NlsGge.Signed.Retained.smoothFourier_iff_smoothRepresentative u).2 huSmooth)
      hfinite H hH hconv
  have hsumBirkhoff :
      Summable (fun n : ℤ => H ((n : ℝ) * Real.pi) * ‖physicalBirkhoff u n‖ ^ 2) := by
    exact hsumAction.congr (fun n => by rw [hPhiAction u n])
  have htsum :
      (∑' n : ℤ, H ((n : ℝ) * Real.pi) * ‖physicalBirkhoff u n‖ ^ 2) =
        ∑' n : ℤ, H ((n : ℝ) * Real.pi) * actualGapActionAllE02_38 u n := by
    apply tsum_congr
    intro n
    rw [hPhiAction u n]
  refine ⟨hint, hsumBirkhoff, ?_⟩
  rw [htsum]
  exact hineq

#print axioms convex_symbol_spectral_inequality_for_physicalBirkhoff

/-- Exact Fourier-smooth finite-gap C¹ statement, conditional only on the selected-map
action identity. The geometric inequality itself is proved unconditionally in
`convex_symbol_spectral_action_inequality`. -/
theorem convex_symbol_spectral_inequality_of_selected_action_identity
    (hPhiAction : ∀ (u : PhysicalL2) (n : ℤ),
      ‖physicalBirkhoff u n‖ ^ 2 = actualGapActionAllE02_38 u n)
    (u : PhysicalL2) (huSmooth : smoothPhysical u)
    (hfinite : (openGapLabels u).Finite)
    (H : ℝ → ℝ) (hH : ContDiff ℝ 1 H)
    (hconv : ConvexOn ℝ Set.univ H) :
    Integrable (fun l : ℝ => H l * actualGapHeightE02_38 u l) ∧
    Summable (fun n : ℤ => H ((n : ℝ) * Real.pi) * ‖physicalBirkhoff u n‖ ^ 2) ∧
    (∑' n : ℤ, H ((n : ℝ) * Real.pi) * ‖physicalBirkhoff u n‖ ^ 2) ≤
      (2 / Real.pi) * ∫ l : ℝ, H l * actualGapHeightE02_38 u l := by
  exact convex_symbol_spectral_inequality_for_physicalBirkhoff hPhiAction u
    ((NlsGge.Signed.Retained.smoothFourier_iff_smoothRepresentative u).1 huSmooth)
    hfinite H hH hconv

#print axioms convex_symbol_spectral_inequality_of_selected_action_identity

/-- The infinite-gap limit passage in the source's physical `L²` carrier. It uses the
finite-gap result for each approximant and passes the two explicitly stated side limits
through the closed order on `ℝ`. The selected-map action identity remains an explicit
conditional input, exactly as in the finite-gap adapter. -/
theorem convex_symbol_spectral_inequality_of_finite_gap_limit_of_selected_action_identity
    (hPhiAction : ∀ (w : PhysicalL2) (n : ℤ),
      ‖physicalBirkhoff w n‖ ^ 2 = actualGapActionAllE02_38 w n)
    (u : PhysicalL2)
    (H : ℝ → ℝ) (hH : ContDiff ℝ 1 H)
    (hconv : ConvexOn ℝ Set.univ H)
    (uApprox : ℕ → PhysicalL2)
    (_hInfinite : ¬ (openGapLabels u).Finite)
    (hApproxSmooth : ∀ k, smoothPhysical (uApprox k))
    (hApproxFinite : ∀ k, (openGapLabels (uApprox k)).Finite)
    (_hApproxTendsto : Tendsto uApprox atTop (nhds u))
    (_hIntegral : Integrable
      (fun l : ℝ => H l * actualGapHeightE02_38 u l))
    (_hActionSummable : Summable
      (fun n : ℤ => H ((n : ℝ) * Real.pi) * ‖physicalBirkhoff u n‖ ^ 2))
    (hIntegralTendsto : Tendsto
      (fun k => (2 / Real.pi) * ∫ l : ℝ,
        H l * actualGapHeightE02_38 (uApprox k) l)
      atTop
      (nhds ((2 / Real.pi) * ∫ l : ℝ,
        H l * actualGapHeightE02_38 u l)))
    (hActionTendsto : Tendsto
      (fun k => ∑' n : ℤ, H ((n : ℝ) * Real.pi) *
        ‖physicalBirkhoff (uApprox k) n‖ ^ 2)
      atTop
      (nhds (∑' n : ℤ, H ((n : ℝ) * Real.pi) *
        ‖physicalBirkhoff u n‖ ^ 2))) :
    (∑' n : ℤ, H ((n : ℝ) * Real.pi) *
        ‖physicalBirkhoff u n‖ ^ 2) ≤
      (2 / Real.pi) * ∫ l : ℝ,
        H l * actualGapHeightE02_38 u l := by
  have hle (k : ℕ) :
      (∑' n : ℤ, H ((n : ℝ) * Real.pi) *
        ‖physicalBirkhoff (uApprox k) n‖ ^ 2) ≤
      (2 / Real.pi) * ∫ l : ℝ,
        H l * actualGapHeightE02_38 (uApprox k) l := by
    exact (convex_symbol_spectral_inequality_of_selected_action_identity
      hPhiAction (uApprox k) (hApproxSmooth k) (hApproxFinite k) H hH hconv).2.2
  exact le_of_tendsto_of_tendsto hActionTendsto hIntegralTendsto
    (Eventually.of_forall hle)

#print axioms convex_symbol_spectral_inequality_of_finite_gap_limit_of_selected_action_identity

end NlsGge.Signed.Periodic
