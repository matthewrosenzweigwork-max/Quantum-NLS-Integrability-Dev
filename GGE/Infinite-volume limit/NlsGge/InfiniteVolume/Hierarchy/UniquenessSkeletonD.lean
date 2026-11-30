import NlsGge.InfiniteVolume.Hierarchy.UniquenessSkeletonB2
import NlsGge.InfiniteVolume.Hierarchy.UniquenessSkeletonC

/-!
# HI-01 conditional skeleton, part D (hard-chain, round 60) — NOT a root, NOT the production theorem

`hi01_of_HI14_HI15`: the exact approved statement of `thm:HI-01` (`HI01Statement`, verbatim), under the named
hypotheses `HI14Statement` (exact approved HI-14), `HI15InterpolationStatement` and `HI15HalfRadiusStatement`
(exact approved HI-15 assertions).  `hi01_interval_of_HI14_HI15` is the `j ≥ 1` interval core, assembled as in
proof:HI-01: HI-14 on `J`, radius reduction `r = min(r_H, 1)`, exponent `q' = max(q,1)`,
`γ = (2−q')/(8d)`, `κ = 1/2`, `S = L^{1−γ}`, `H = L^γ`, the adaptive radius at a.e. time (`per_time_step`), the
regularized Grönwall step (`tendsto_zero_of_gronwall_pointwise`, pointwise in time), the exponent arithmetic
(`lambda_integral_div_tendsto`) and coercivity (`eq_of_localized_energy_tendsto_zero`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace NlsGge.InfiniteVolume.Hierarchy.UniquenessSkeleton

open NlsGge.InfiniteVolume.Hierarchy UniquenessGeneric

theorem growth_interval {j : ℕ} {u v : ℝ → ℝ → ℂ}
    (hg : ∀ m : ℕ, m ≤ 5 * j - 3 → hi01SubpolynomialGrowth u m ∧ hi01SubpolynomialGrowth v m)
    (a b : ℝ) {d : ℕ} (hdj : d ≤ 5 * j - 2) {η : ℝ} (hη : 0 < η) :
    ∀ m < d, ∃ C : ℝ, ∀ t ∈ Set.Icc a b, ∀ x : ℝ,
      ‖iteratedDeriv m (u t) x‖ ≤ C * (1 + x ^ 2) ^ (η / 2) ∧
      ‖iteratedDeriv m (v t) x‖ ≤ C * (1 + x ^ 2) ^ (η / 2) := by
  intro m hm
  obtain ⟨Cu, hCu⟩ := (hg m (by omega)).1 (|a| + |b| + 1) (by positivity) η hη
  obtain ⟨Cv, hCv⟩ := (hg m (by omega)).2 (|a| + |b| + 1) (by positivity) η hη
  refine ⟨max Cu Cv, fun t ht x => ?_⟩
  have hT : |t| ≤ |a| + |b| + 1 := by
    rw [abs_le]; constructor <;> cases abs_cases a <;> cases abs_cases b <;> linarith [ht.1, ht.2]
  have hp : 0 ≤ (1 + x ^ 2) ^ (η / 2) := by positivity
  exact ⟨(hCu t x hT).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp),
    (hCv t x hT).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hp)⟩

theorem lineSobolev_zero_of_eq {χ : ℝ → ℝ} {L S : ℝ} {u v : ℝ → ℝ → ℂ} {t : ℝ} (h : u t = v t) (k : ℕ) :
    hi14LineSobolevNormSq k (hi14LocalizedDifference χ L S u v t) = 0 := by
  have hf : hi14LocalizedDifference χ L S u v t = fun _ => (0 : ℂ) := by
    funext x; simp [hi14LocalizedDifference, h]
  rw [hf, hi14LineSobolevNormSq]
  exact Finset.sum_eq_zero fun m _ => by simp

theorem hi01_interval_of_HI14_HI15 (hHI14 : HI14Statement) (hI15 : HI15InterpolationStatement)
    (hH15 : HI15HalfRadiusStatement) (j : ℕ) (hj : 1 ≤ j) : HI01IntervalStatement j := by
  intro c cminus cplus hcm hc aH haH u v hu hv hg hE a b t₀ hab ht₀ h₀ t ht
  set d := 2 * j - 1 with hddef
  have hd : 1 ≤ d := by omega
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  -- coefficient bounds
  set cmin : ℝ≥0 := Real.toNNReal cminus with hcmindef
  set cmax : ℝ≥0 := Real.toNNReal cplus with hcmaxdef
  have hcmin : 0 < cmin := Real.toNNReal_pos.mpr hcm
  have hcb : ∀ k, cmin ≤ c k ∧ c k ≤ cmax := fun k =>
    ⟨Real.toNNReal_le_iff_le_coe.mpr (hc k).1, by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (le_trans (le_trans hcm.le (hc k).1) (hc k).2)]
      exact (hc k).2⟩
  have hcmax : cmin ≤ cmax := (hcb 0).1.trans (hcb 0).2
  -- HI-14 on J
  obtain ⟨cj, hcj, χ, ϑ, hχsm, -, hχG, -, -, hχ1, hχs, -, -, CL, hCL1, hCLsub, hyex⟩ :=
    hi14_on_interval hHI14 j hj hu hv hg hab.le
  -- comparison energy
  obtain ⟨r, hr, hr1, q, hq1, hq2, hcomp⟩ := comparison_reduced hE
  obtain ⟨Cc, hCc, L₀, hCcb⟩ := hcomp a b hab.le
  -- per-time constants
  obtain ⟨A₀, hA₀, D₀, KQ, hKQ, K, hK, C15, hC15, hstep⟩ :=
    per_time_step j hj haH cmin cmax hcmin hcmax hχG hχs hI15 hH15
  -- jets
  set η : ℝ := 1 / (4 * d * ((D₀ : ℝ) + 1)) with hη
  have hη0 : 0 < η := by positivity
  have hηD : η * D₀ ≤ 1 / (4 * d) := by
    rw [hη, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  obtain ⟨Cm, hCm, hjet⟩ := cell_jet_bound (u := u) (v := v) (a := a) (b := b) d hη0
    (growth_interval hg a b (by omega) hη0)
  set KB : ℝ := A₀ * (1 + Cm * 10 ^ (η / 2)) ^ D₀ + 1 with hKBdef
  have hKB : 0 < KB := by positivity
  obtain ⟨KC, hKC⟩ := hCLsub 1 one_pos
  set A1 : ℝ := |Real.log KC| + 1 with hA1def
  have hA1 : 0 ≤ A1 := by positivity
  -- parameters
  set γ : ℝ := (2 - q) / (8 * d) with hγdef
  have hγ0 : 0 < γ := div_pos (by linarith) (by positivity)
  have hγ1 : γ < 1 := by
    rw [hγdef, div_lt_one (by positivity)]; nlinarith
  have hγq : γ < (2 - q) / (4 * d) := div_lt_div_of_pos_left (by linarith) (by positivity) (by linarith)
  set κ : ℝ := 1 / 2 with hκdef
  -- large `L`
  have hHt : Tendsto (fun L : ℕ => κ * (L : ℝ) ^ γ) atTop atTop :=
    ((tendsto_rpow_atTop hγ0).comp tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num)
  have hev : ∀ᶠ L : ℕ in atTop, 1 ≤ L ∧ L₀ ≤ L ∧
      (∀ X : ℝ, (L : ℝ) ≤ X → ∀ B : ℝ, 0 ≤ B → B ≤ KB * (L : ℝ) ^ (1 / (4 * (d : ℝ))) →
        r * X ^ (-(1 / (2 * (d : ℝ)))) * B ≤ 1) ∧ 2 * (d : ℝ) ≤ κ * (L : ℝ) ^ γ := by
    filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop L₀, hB_eventually hr hr1 hKB.le hd,
      hHt.eventually (eventually_ge_atTop (2 * (d : ℝ)))] with L h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.mp hev
  -- the energies
  set X : ℕ → ℝ → ℝ := fun L t => 1 + L + (energyL c aH r u v L t).toReal with hXdef
  have hEm : ∀ L, Measurable (energyL c aH r u v L) := fun L => measurable_energyL hu hv c aH r L
  have hX1 : ∀ L t, 1 ≤ X L t := fun L t => by
    simp only [hXdef]; have : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    linarith [ENNReal.toReal_nonneg (a := energyL c aH r u v L t)]
  have hEb : ∀ L, max L₀ 1 ≤ L → ∫⁻ t in Icc a b, energyL c aH r u v L t ≤ ENNReal.ofReal (Cc * (L : ℝ) ^ q) :=
    fun L hL => hCcb L (le_trans (le_max_left _ _) hL)
  have hXi : ∀ L, IntegrableOn (X L) (Icc a b) := by
    intro L
    by_cases hL : max L₀ 1 ≤ L
    · exact integrableOn_X (hEm L) (hEb L hL)
    · -- small `L`: still integrable since the bound is only used for large `L`; use `L' = max`
      have hb' := hCcb (max L₀ 1 + L) (by omega)
      -- the energy at `L` is dominated by the energy at the larger window
      have hc0 : (0 : ℝ) ≤ max (L₀ : ℝ) 1 := le_trans zero_le_one (le_max_right _ _)
      have hmono : ∀ t, energyL c aH r u v L t ≤ energyL c aH r u v (max L₀ 1 + L) t := fun t =>
        lintegral_mono_set (Icc_subset_Icc (by push_cast; linarith) (by push_cast; linarith))
      exact integrableOn_X (hEm L) ((lintegral_mono hmono).trans hb')
  set KX : ℝ := 2 * (b - a) + Cc + 1 with hKXdef
  have hKX : 0 < KX := by rw [hKXdef]; linarith
  have hXb : ∀ L, max L₀ 1 ≤ L → ∫ t in Icc a b, X L t ≤ KX * (L : ℝ) ^ q := by
    intro L hL
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast le_trans (le_max_right _ _) hL
    have h1 := integral_X_le (L := (L : ℝ)) (hEm L) hab.le (by positivity) (hEb L hL)
    have hLq : (L : ℝ) ≤ (L : ℝ) ^ q := Real.self_le_rpow_of_one_le hL1 hq1
    have hLq1 : (1 : ℝ) ≤ (L : ℝ) ^ q := Real.one_le_rpow hL1 (by linarith)
    have hba : 0 ≤ b - a := by linarith
    calc ∫ t in Icc a b, X L t ≤ (1 + L) * (b - a) + Cc * (L : ℝ) ^ q := h1
      _ ≤ KX * (L : ℝ) ^ q := by rw [hKXdef]; nlinarith
  -- the coefficient sequence
  set C' : ℝ := C15 * logConst j d r K KQ KB A1 / Real.sqrt cj *
    ((1 + 2 * logConst j d r K KQ KB A1) ^ (2 * d) * 2 ^ (2 * d)) with hC'def
  have hC' : 0 ≤ C' := by
    have := logConst_nonneg j d (K := K) (KQ := KQ) (KB := KB) hr hA1; positivity
  set Cf : ℕ → ℝ := fun L => CL L * (1 + C') with hCfdef
  have hCf0 : ∀ L, 0 ≤ Cf L := fun L => by simp only [hCfdef]; have := hCL1 L; positivity
  have hCfsub : ∀ ε : ℝ, 0 < ε → ∃ Kε : ℝ, ∀ L : ℕ, 1 ≤ L → Cf L ≤ Kε * (L : ℝ) ^ ε := by
    intro ε hε
    obtain ⟨Kε, hKε⟩ := hCLsub ε hε
    exact ⟨Kε * (1 + C'), fun L hL => by
      simp only [hCfdef]
      calc CL L * (1 + C') ≤ Kε * (L : ℝ) ^ ε * (1 + C') := mul_le_mul_of_nonneg_right (hKε L hL) (by positivity)
        _ = _ := by ring⟩
  have htend := lambda_integral_div_tendsto hq1 hq2 (d := d) hγ0 hγq (κ := κ) (by norm_num) hab hKX X
    (fun L t _ => hX1 L t) hXi (max L₀ 1) hXb Cf hCf0 hCfsub
  -- the shifted sequences
  have hLn : ∀ n : ℕ, 1 ≤ n + L₁ ∧ L₀ ≤ n + L₁ ∧
      (∀ X : ℝ, ((n + L₁ : ℕ) : ℝ) ≤ X → ∀ B : ℝ, 0 ≤ B → B ≤ KB * ((n + L₁ : ℕ) : ℝ) ^ (1 / (4 * (d : ℝ))) →
        r * X ^ (-(1 / (2 * (d : ℝ)))) * B ≤ 1) ∧ 2 * (d : ℝ) ≤ κ * ((n + L₁ : ℕ) : ℝ) ^ γ :=
    fun n => hL₁ (n + L₁) (by omega)
  have hpar : ∀ n : ℕ, 1 ≤ ((n + L₁ : ℕ) : ℝ) ^ (1 - γ) ∧ ((n + L₁ : ℕ) : ℝ) ^ (1 - γ) ≤ ((n + L₁ : ℕ) : ℝ) ∧
      ((n + L₁ : ℕ) : ℝ) / ((n + L₁ : ℕ) : ℝ) ^ (1 - γ) = ((n + L₁ : ℕ) : ℝ) ^ γ ∧
      0 ≤ ((n + L₁ : ℕ) : ℝ) ^ γ :=
    fun n => parameters hγ0 hγ1 (by exact_mod_cast (hLn n).1)
  have hY := fun n : ℕ => hyex (n + L₁) (hLn n).1 (((n + L₁ : ℕ) : ℝ) ^ (1 - γ)) (hpar n).1 (hpar n).2.1
  choose y hyC hyB using hY
  set lam : ℕ → ℝ → ℝ := fun n s => Cf (n + L₁) * (1 + Real.sqrt (X (n + L₁) s) /
      ((n + L₁ : ℕ) : ℝ) ^ (1 - γ) * ((1 + Real.log (X (n + L₁) s)) ^ (2 * d) +
        (((n + L₁ : ℕ) : ℝ) ^ γ) ^ (2 * d)) +
      ((n + L₁ : ℕ) : ℝ)⁻¹ * Real.exp (-(1 - κ) * ((n + L₁ : ℕ) : ℝ) ^ γ)) with hlamdef
  have hint : Tendsto (fun n => (∫ s in Icc a b, lam n s) / ((n + L₁ : ℕ) : ℝ) ^ γ) atTop (𝓝 0) :=
    htend.comp (tendsto_add_atTop_nat L₁)
  have hlam : ∀ n, IntegrableOn (lam n) (Icc a b) := fun n =>
    integrableOn_lambda (X := X (n + L₁)) (measurable_const.add (hEm _).ennreal_toReal)
      measure_Icc_lt_top.ne (hX1 _) (hXi _) d (hCf0 _) (by linarith [(hpar n).1]) (hpar n).2.2.2
      (by positivity)
  -- the per-time inequality, a.e. on `J`
  have hd : ∀ n, ∀ᵐ s ∂volume, s ∈ Icc a b →
      |derivWithin (y n) (Icc a b) s| ≤ lam n s * (y n s + Real.exp (-κ * ((n + L₁ : ℕ) : ℝ) ^ γ)) := by
    intro n
    set L := n + L₁ with hLdef
    have hL1 : 1 ≤ L := (hLn n).1
    have hL1' : (1 : ℝ) ≤ L := by exact_mod_cast hL1
    have hfin := (ae_restrict_iff' measurableSet_Icc).mp
      (ae_energyL_lt_top hu hv (hEb L (max_le (hLn n).2.1 hL1)))
    filter_upwards [hfin] with s hs hsJ
    have hfs := hs hsJ
    have hU : ContDiff ℝ ∞ (u s) := contDiff_slice (F := fun p : ℝ × ℝ => u p.1 p.2) hu.1 s
    have hV : ContDiff ℝ ∞ (v s) := contDiff_slice (F := fun p : ℝ × ℝ => v p.1 p.2) hv.1 s
    set M : ℝ := Cm * 10 ^ (η / 2) * (L : ℝ) ^ η with hMdef
    have hM : 0 ≤ M := by positivity
    have hLX : (L : ℝ) ≤ X L s := by
      simp only [hXdef]; linarith [ENNReal.toReal_nonneg (a := energyL c aH r u v L s)]
    have hBle := B_le hA₀ hCm hη0 D₀ hL1'
    have hpow1 : (L : ℝ) ^ (η * D₀) ≤ (L : ℝ) ^ (1 / (4 * (d : ℝ))) :=
      Real.rpow_le_rpow_of_exponent_le hL1' hηD
    have hpow2 : (L : ℝ) ^ (1 / (4 * (d : ℝ))) ≤ L := by
      calc (L : ℝ) ^ (1 / (4 * (d : ℝ))) ≤ (L : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hL1' (by rw [div_le_one (by positivity)]; linarith)
        _ = L := Real.rpow_one _
    have hB1 : A₀ * (1 + M) ^ D₀ + 1 ≤ KB * (L : ℝ) ^ (1 / (4 * (d : ℝ))) :=
      hBle.trans (mul_le_mul_of_nonneg_left hpow1 hKB.le)
    have hB2 : A₀ * (1 + M) ^ D₀ + 1 ≤ KB * L := hB1.trans (mul_le_mul_of_nonneg_left hpow2 hKB.le)
    have hhB := (hLn n).2.2.1 (X L s) hLX _ (by positivity) hB1
    have hCLX : Real.log (CL L) ≤ A1 * (1 + Real.log (X L s)) := by
      have := hKC L hL1
      rw [Real.rpow_one] at this
      exact log_CL_le (hCL1 L) this hL1' hLX
    obtain ⟨hy0, hylo, hyhi, hder⟩ := hyB n s hsJ
    have := hstep r KB A1 cj hr hr1 hKB hA1 hcj c hcb (SmoothField.ofContDiff (u s) hU)
      (SmoothField.ofContDiff (v s) hV) (X L s) (((L : ℕ) : ℝ) ^ (1 - γ)) (((L : ℕ) : ℝ) ^ γ) κ L M
      (y n s) (derivWithin (y n) (Icc a b) s) (CL L) (hX1 L s) (hpar n).1 hL1 hLX hM
      (fun i hi m hm x hx => hjet L hL1 s hsJ i hi m hm x hx)
      (fun i hi => cell_energy_le_X hfs i hi) hhB hB2 (hpar n).2.2.1 (by norm_num) (by norm_num)
      (hpar n).2.2.2 (hLn n).2.2.2 (hCL1 L) hCLX hy0 hylo hyhi hder
    exact this
  -- `y_n(t₀) = 0`
  have hys : ∀ n, y n t₀ = 0 := by
    intro n
    obtain ⟨hy0, -, hyhi, -⟩ := hyB n t₀ ht₀
    have h0 := lineSobolev_zero_of_eq (χ := χ) (L := ((n + L₁ : ℕ) : ℝ))
      (S := ((n + L₁ : ℕ) : ℝ) ^ (1 - γ)) (u := u) (v := v) h₀ j
    rw [h0, mul_zero] at hyhi
    linarith
  have hHn : Tendsto (fun n : ℕ => ((n + L₁ : ℕ) : ℝ) ^ γ) atTop atTop :=
    ((tendsto_rpow_atTop hγ0).comp tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat L₁)
  have hlim := tendsto_zero_of_gronwall_pointwise hab (by norm_num : (0 : ℝ) < κ) ht₀ y lam
    (fun n => ((n + L₁ : ℕ) : ℝ) ^ γ) hHn hyC (fun n s hs => (hyB n s hs).1) hys hlam hd hint t ht
  -- coercivity
  have hw : Continuous (fun x => u t x - v t x) :=
    ((contDiff_slice (F := fun p : ℝ × ℝ => u p.1 p.2) hu.1 t).continuous).sub
      ((contDiff_slice (F := fun p : ℝ × ℝ => v p.1 p.2) hv.1 t).continuous)
  have hw0 := eq_of_localized_energy_tendsto_zero hχsm.continuous hχ1 hχs hw hcj j
    (fun n => ((n + L₁ : ℕ) : ℝ)) (fun n => ((n + L₁ : ℕ) : ℝ) ^ (1 - γ))
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat L₁)) (fun n => (hpar n).1)
    (fun n => y n t) (fun n _ => (hyB n t ht).2.1) hlim
  funext x
  have := congrFun hw0 x
  simpa [sub_eq_zero] using this

/-- **HI-01 under the named HI-14 / HI-15 hypotheses** (conditional; not a root) -/
theorem hi01_of_HI14_HI15 (hHI14 : HI14Statement) (hI15 : HI15InterpolationStatement)
    (hH15 : HI15HalfRadiusStatement) : HI01Statement :=
  HI01Statement_of_interval fun j hj => hi01_interval_of_HI14_HI15 hHI14 hI15 hH15 j hj

end NlsGge.InfiniteVolume.Hierarchy.UniquenessSkeleton
