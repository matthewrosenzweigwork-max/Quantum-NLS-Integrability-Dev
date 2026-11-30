import NlsGge.Signed.FourierPartitionBoundSchurCov

/-! CP7 FP-13 item (2): transport of Lebesgue measure from the complex mode coordinates `(↥Icc(-N,N) → ℂ)` to the real
coordinates `ModeIdx N → ℝ` (real and imaginary parts), and Gaussian integrals over the low-box × high-plane region. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory NlsGge.Schur NlsGge.Pilot NlsGge.SpectralFoundations
open scoped ENNReal
namespace NlsGge.Signed.Periodic

/-- Real and imaginary parts of the complex mode coordinates. -/
def realCoords (N : ℕ) (z : ↥(Finset.Icc (-(N : ℤ)) (N : ℤ)) → ℂ) : ModeIdx N → ℝ :=
  fun i => schurComp i.2 (z i.1)

theorem measurable_realCoords (N : ℕ) : Measurable (realCoords N) := by
  refine measurable_pi_iff.mpr fun i => ?_
  unfold realCoords schurComp
  cases i.2
  · exact Complex.measurable_re.comp (measurable_pi_apply i.1)
  · exact Complex.measurable_im.comp (measurable_pi_apply i.1)

theorem measurePreserving_realCoords (N : ℕ) :
    MeasurePreserving (realCoords N) (volume : Measure (↥(Finset.Icc (-(N : ℤ)) (N : ℤ)) → ℂ))
      (volume : Measure (ModeIdx N → ℝ)) := by
  refine ⟨measurable_realCoords N, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (measurable_realCoords N) (MeasurableSet.univ_pi hs)]
  have hpre : realCoords N ⁻¹' (Set.univ.pi s) = Set.univ.pi (fun n : ↥(Finset.Icc (-(N : ℤ)) (N : ℤ)) =>
      (Complex.measurableEquivRealProd) ⁻¹' (s (n, false) ×ˢ s (n, true))) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod, realCoords]
    constructor
    · intro h n
      exact ⟨by simpa [schurComp] using h (n, false), by simpa [schurComp] using h (n, true)⟩
    · rintro h ⟨n, b⟩
      cases b
      · simpa [schurComp] using (h n).1
      · simpa [schurComp] using (h n).2
  rw [hpre, volume_pi, Measure.pi_pi]
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun n _ => ?_
  rw [Complex.volume_preserving_equiv_real_prod.measure_preimage
      ((hs (n, false)).prod (hs (n, true))).nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_prod,
    Fintype.prod_bool, mul_comm]

/-- For `|n| ≤ N`, membership in the tail set is `M < |n|`. -/
theorem mem_tailSet_iff (M N : ℕ) (n : ℤ) (hn : n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)) :
    n ∈ tailSet M N ↔ (M : ℝ) < |(n : ℝ)| := by
  constructor
  · exact tailSet_abs_gt M N n
  · intro h
    simp only [Finset.mem_Icc] at hn
    have h' : (M : ℤ) < |n| := by
      have : ((M : ℤ) : ℝ) < ((|n| : ℤ) : ℝ) := by push_cast; exact h
      exact_mod_cast this
    simp only [tailSet, Finset.mem_union, Finset.mem_image, Finset.mem_Ioc]
    rcases le_or_gt 0 n with h0 | h0
    · left
      refine ⟨n.toNat, ⟨?_, ?_⟩, by simp [h0]⟩
      · rw [abs_of_nonneg h0] at h'; omega
      · omega
    · right
      refine ⟨(-n).toNat, ⟨?_, ?_⟩, by simp [h0.le]⟩
      · rw [abs_of_neg h0] at h'; omega
      · omega

/-- The cube × high-plane region: low real coordinates in `(-R, R)`, tail coordinates free. -/
def cubeS (N : ℕ) (S : Finset ℤ) (R : ℝ) : Set (ModeIdx N → ℝ) :=
  {w | ∀ i : ModeIdx N, i.1.1 ∉ S → |w i| < R}

/-- The tail Gaussian exponent `∑_{n∈S} c_n (w_{n,0}² + w_{n,1}²)`. -/
def tailQ (N : ℕ) (S : Finset ℤ) (c : ℤ → ℝ) (w : ModeIdx N → ℝ) : ℝ :=
  ∑ i : ModeIdx N, if i.1.1 ∈ S then c i.1.1 * w i ^ 2 else 0

theorem lowBox_subset_cubeS (M N : ℕ) (R : ℝ) (hR : 0 < R) : lowBox N M R ⊆ cubeS N (tailSet M N) R := by
  intro w hw i hi
  have hn : |(i.1.1 : ℝ)| ≤ M := by
    by_contra h
    exact hi ((mem_tailSet_iff M N i.1.1 i.1.2).mpr (not_le.mp h))
  have h := hw i.1 hn
  have hsq : w i ^ 2 < R ^ 2 := by
    obtain ⟨n, b⟩ := i
    cases b
    · nlinarith [sq_nonneg (w (n, true))]
    · nlinarith [sq_nonneg (w (n, false))]
  exact abs_lt.mpr (abs_lt_of_sq_lt_sq' hsq hR.le)

theorem gauss_cubeS (N : ℕ) (S : Finset ℤ) (c : ℤ → ℝ) (hc : ∀ n ∈ S, 0 < c n) (R : ℝ) (hR : 0 < R) :
    ∫⁻ w in cubeS N S R, ENNReal.ofReal (Real.exp (-tailQ N S c w)) =
      ENNReal.ofReal (∏ i : ModeIdx N, if i.1.1 ∈ S then Real.sqrt (Real.pi / c i.1.1) else 2 * R) := by
  classical
  set f : ModeIdx N → ℝ → ℝ := fun i t =>
    if i.1.1 ∈ S then Real.exp (-(c i.1.1) * t ^ 2) else Set.indicator (Set.Ioo (-R) R) (fun _ => (1 : ℝ)) t with hf
  have hfint : ∀ i, Integrable (f i) := by
    intro i
    by_cases hi : i.1.1 ∈ S
    · simp only [hf, hi, if_true]
      exact integrable_exp_neg_mul_sq (hc _ hi)
    · simp only [hf, hi, if_false]
      exact (integrable_indicator_iff measurableSet_Ioo).mpr (by simp)
  have hint : ∀ i, ∫ t, f i t = if i.1.1 ∈ S then Real.sqrt (Real.pi / c i.1.1) else 2 * R := by
    intro i
    by_cases hi : i.1.1 ∈ S
    · simp only [hf, hi, if_true]
      exact integral_gaussian (c i.1.1)
    · simp only [hf, hi, if_false]
      rw [integral_indicator measurableSet_Ioo]
      simp [Real.volume_Ioo, hR.le, mul_comm]
      ring
  have hprod : ∀ w : ModeIdx N → ℝ,
      ∏ i, f i (w i) = Set.indicator (cubeS N S R) (fun w => Real.exp (-tailQ N S c w)) w := by
    intro w
    by_cases hw : w ∈ cubeS N S R
    · rw [Set.indicator_of_mem hw]
      have : ∀ i, f i (w i) = if i.1.1 ∈ S then Real.exp (-(c i.1.1) * w i ^ 2) else 1 := by
        intro i
        by_cases hi : i.1.1 ∈ S
        · simp [hf, hi]
        · have := hw i hi
          simp [hf, hi, Set.indicator_of_mem (show w i ∈ Set.Ioo (-R) R from abs_lt.mp this)]
      simp_rw [this]
      unfold tailQ
      have h2 : ∏ i : ModeIdx N, (if i.1.1 ∈ S then Real.exp (-(c i.1.1) * w i ^ 2) else 1) =
          ∏ i : ModeIdx N, Real.exp (if i.1.1 ∈ S then -(c i.1.1 * w i ^ 2) else 0) :=
        Finset.prod_congr rfl fun i _ => by by_cases hi : i.1.1 ∈ S <;> simp [hi]
      rw [h2, ← Real.exp_sum]
      congr 1
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i.1.1 ∈ S <;> simp [hi]
    · rw [Set.indicator_of_notMem hw]
      simp only [cubeS, Set.mem_setOf_eq, not_forall] at hw
      obtain ⟨i, hi, hlt⟩ := hw
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp only [hf, hi, if_false]
      exact Set.indicator_of_notMem (by simpa [abs_lt] using hlt) _
  have hmeasS : MeasurableSet (cubeS N S R) := by
    have : cubeS N S R = ⋂ i : ModeIdx N, {w : ModeIdx N → ℝ | i.1.1 ∉ S → |w i| < R} := by
      ext w; simp [cubeS]
    rw [this]
    refine MeasurableSet.iInter fun i => ?_
    by_cases hi : i.1.1 ∈ S
    · simp [hi]
    · simp only [hi, not_false_eq_true, true_implies]
      exact measurableSet_lt (measurable_pi_apply i).abs measurable_const
  have hfnn : ∀ i t, 0 ≤ f i t := by
    intro i t
    by_cases hi : i.1.1 ∈ S
    · simp only [hf, hi, if_true]; exact (Real.exp_pos _).le
    · simp only [hf, hi, if_false]; exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  rw [← lintegral_indicator hmeasS]
  have hind : ∀ w : ModeIdx N → ℝ,
      (cubeS N S R).indicator (fun w => ENNReal.ofReal (Real.exp (-tailQ N S c w))) w =
        ENNReal.ofReal (∏ i, f i (w i)) := by
    intro w
    rw [hprod w]
    by_cases hw : w ∈ cubeS N S R
    · simp [Set.indicator_of_mem hw]
    · simp [Set.indicator_of_notMem hw]
  simp_rw [hind]
  have hi1 : Integrable (fun x : ModeIdx N → ℝ => ∏ i, f i (x i)) (Measure.pi fun _ : ModeIdx N => (volume : Measure ℝ)) :=
    Integrable.fintype_prod hfint
  rw [show (volume : Measure (ModeIdx N → ℝ)) = Measure.pi fun _ : ModeIdx N => (volume : Measure ℝ) from rfl]
  rw [← ofReal_integral_eq_lintegral_ofReal hi1 (Filter.Eventually.of_forall fun w =>
    Finset.prod_nonneg fun i _ => hfnn i (w i))]
  congr 1
  have := integral_fintype_prod_eq_prod (𝕜 := ℝ) (μ := fun _ : ModeIdx N => (volume : Measure ℝ)) f
  rw [this]
  exact Finset.prod_congr rfl fun i _ => hint i

theorem prod_modeIdx_eq (N : ℕ) (S : Finset ℤ) (c : ℤ → ℝ) (hc : ∀ n ∈ S, 0 < c n) (R : ℝ) :
    ∏ i : ModeIdx N, (if i.1.1 ∈ S then Real.sqrt (Real.pi / c i.1.1) else 2 * R) =
      ∏ n : ↥(Finset.Icc (-(N : ℤ)) (N : ℤ)), (if n.1 ∈ S then Real.pi / c n.1 else (2 * R) ^ 2) := by
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun n _ => ?_
  simp only [Fintype.prod_bool]
  by_cases hn : n.1 ∈ S
  · simp only [hn, if_true]
    have h0 : 0 ≤ Real.pi / c n.1 := div_nonneg Real.pi_pos.le (hc _ hn).le
    rw [← sq, Real.sq_sqrt h0]
  · simp [hn, sq]

/-- **Ball bound core** (no `L`-scaling yet): if the energy dominates the tail Gaussian `Q(ψ(u))` on the `H¹`-ball, the
ball integral is at most twice the explicit product `∏_{low}(2R)² ∏_{tail} π/c_n` (real Fourier coordinates). -/
theorem ball_bound_core :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → ∀ M N : ℕ, 1 ≤ M → (176 * C ^ 2 + 9 * C) * R ^ 6 ≤ (M : ℝ) →
      ∀ (c : ℤ → ℝ), (∀ n ∈ tailSet M N, 0 < c n) → ∀ (E : (ModeIdx N → ℝ) → ℝ),
        (∀ y : ModeIdx N → ℝ, ‖embE N y‖ < R → tailQ N (tailSet M N) c (psiE N (tailSet M N) y) ≤ E y) →
        ∫⁻ y in {y : ModeIdx N → ℝ | ‖embE N y‖ < R}, ENNReal.ofReal (Real.exp (-E y)) ≤
          2 * ENNReal.ofReal (∏ n : ↥(Finset.Icc (-(N : ℤ)) (N : ℤ)),
            (if n.1 ∈ tailSet M N then Real.pi / c n.1 else (2 * R) ^ 2)) := by
  obtain ⟨C, hC, h⟩ := schur_ball_to_lowBox
  refine ⟨C, hC, fun R hR M N hM hMC c hc E hE => ?_⟩
  have hR0 : 0 < R := by linarith
  have h1 : ∫⁻ y in {y : ModeIdx N → ℝ | ‖embE N y‖ < R}, ENNReal.ofReal (Real.exp (-E y)) ≤
      ∫⁻ y in {y : ModeIdx N → ℝ | ‖embE N y‖ < R},
        ENNReal.ofReal (Real.exp (-tailQ N (tailSet M N) c (psiE N (tailSet M N) y))) := by
    refine setLIntegral_mono' (measurableSet_lt (continuous_norm.comp (embE N).continuous).measurable
      measurable_const) fun y hy => ?_
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg (hE y hy)))
  refine h1.trans ((h R hR M N hM hMC (fun w => ENNReal.ofReal (Real.exp (-tailQ N (tailSet M N) c w)))).trans ?_)
  gcongr
  refine (lintegral_mono_set (lowBox_subset_cubeS M N R hR0)).trans ?_
  rw [gauss_cubeS N (tailSet M N) c hc R hR0, prod_modeIdx_eq N _ c hc R]

/-- Count of low modes: `{n ∈ Icc(-N,N), n ∉ tailSet M N} ⊆ Icc(-M,M)`. -/
theorem card_low_le (M N : ℕ) :
    (Finset.univ.filter (fun n : ↥(Finset.Icc (-(N : ℤ)) (N : ℤ)) => n.1 ∉ tailSet M N)).card ≤ 2 * M + 1 := by
  have hsub : (Finset.univ.filter (fun n : ↥(Finset.Icc (-(N : ℤ)) (N : ℤ)) => n.1 ∉ tailSet M N)).map
      (Function.Embedding.subtype _) ⊆ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
    intro n hn
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.coe_subtype] at hn
    obtain ⟨m, hm, rfl⟩ := hn
    have : ¬ ((M : ℝ) < |(m.1 : ℝ)|) := fun h => hm ((mem_tailSet_iff M N m.1 m.2).mpr h)
    have h' : |m.1| ≤ (M : ℤ) := by
      have : |(m.1 : ℝ)| ≤ M := not_lt.mp this
      have : ((|m.1| : ℤ) : ℝ) ≤ ((M : ℤ) : ℝ) := by push_cast; exact this
      exact_mod_cast this
    simp only [Finset.mem_Icc]
    exact abs_le.mp h'
  have := Finset.card_le_card hsub
  rw [Finset.card_map] at this
  refine this.trans ?_
  simp
  omega

theorem prod_r_le (M N : ℕ) (hM : 1 ≤ M) (R : ℝ) (hR : 1 ≤ R) (C₀ C₁ ρ : ℝ) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (a : ℤ → ℝ) (ha : ∀ n, 0 < a n)
    (hlog : ∀ n : ℤ, Real.log (a n) ≤ C₀ + C₀ * |(n : ℝ)| ^ ρ) :
    ∏ n : ↥(Finset.Icc (-(N : ℤ)) (N : ℤ)),
        (if n.1 ∈ tailSet M N then Real.exp (C₁ * R ^ 4 / (n.1 : ℝ) ^ 2) else 4 * R ^ 2 * a n.1 / Real.pi) ≤
      Real.exp (2 * C₁ * R ^ 4 / (M : ℝ) + (2 * M + 1) * (4 * R ^ 2 + C₀ + C₀ * M)) := by
  classical
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hR0 : 0 < R := by linarith
  set B : ℝ := 4 * R ^ 2 + C₀ + C₀ * M with hB
  have hB0 : 0 ≤ B := by positivity
  set u : ℤ → ℝ := fun n => if n ∈ tailSet M N then C₁ * R ^ 4 / (n : ℝ) ^ 2 else B with hu
  have hterm : ∀ n : ↥(Finset.Icc (-(N : ℤ)) (N : ℤ)),
      (if n.1 ∈ tailSet M N then Real.exp (C₁ * R ^ 4 / (n.1 : ℝ) ^ 2) else 4 * R ^ 2 * a n.1 / Real.pi) ≤
        Real.exp (u n.1) := by
    intro n
    by_cases hn : n.1 ∈ tailSet M N
    · simp [hn, hu]
    · simp only [hn, if_false, hu]
      have hnM : |(n.1 : ℝ)| ≤ M := by
        by_contra h
        exact hn ((mem_tailSet_iff M N n.1 n.2).mpr (not_le.mp h))
      have hpow : |(n.1 : ℝ)| ^ ρ ≤ M := by
        calc |(n.1 : ℝ)| ^ ρ ≤ (M : ℝ) ^ ρ := Real.rpow_le_rpow (abs_nonneg _) hnM hρ0
          _ ≤ (M : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hMr hρ1
          _ = M := Real.rpow_one _
      have h1 : a n.1 ≤ Real.exp (C₀ + C₀ * M) := by
        rw [← Real.exp_log (ha n.1)]
        exact Real.exp_le_exp.mpr ((hlog n.1).trans (by nlinarith))
      have h2 : 4 * R ^ 2 ≤ Real.exp (4 * R ^ 2) := by linarith [Real.add_one_le_exp (4 * R ^ 2)]
      have hpi := Real.pi_gt_three
      calc 4 * R ^ 2 * a n.1 / Real.pi ≤ 4 * R ^ 2 * a n.1 := by
            rw [div_le_iff₀ Real.pi_pos]
            have : 0 ≤ 4 * R ^ 2 * a n.1 := by have := ha n.1; positivity
            nlinarith
        _ ≤ Real.exp (4 * R ^ 2) * Real.exp (C₀ + C₀ * M) :=
            mul_le_mul h2 h1 (ha n.1).le (Real.exp_pos _).le
        _ = Real.exp B := by rw [← Real.exp_add, hB]; ring_nf
  have hprod : ∏ n : ↥(Finset.Icc (-(N : ℤ)) (N : ℤ)),
        (if n.1 ∈ tailSet M N then Real.exp (C₁ * R ^ 4 / (n.1 : ℝ) ^ 2) else 4 * R ^ 2 * a n.1 / Real.pi) ≤
      ∏ n : ↥(Finset.Icc (-(N : ℤ)) (N : ℤ)), Real.exp (u n.1) := by
    refine Finset.prod_le_prod₀ (fun n _ => ?_) (fun n _ => hterm n)
    by_cases hn : n.1 ∈ tailSet M N
    · simp [hn]; positivity
    · simp only [hn, if_false]
      have := ha n.1
      positivity
  refine hprod.trans ?_
  rw [← Real.exp_sum]
  refine Real.exp_le_exp.mpr ?_
  have hsplit : ∑ n : ↥(Finset.Icc (-(N : ℤ)) (N : ℤ)), u n.1 =
      ∑ n : ↥(Finset.Icc (-(N : ℤ)) (N : ℤ)), ((if n.1 ∈ tailSet M N then C₁ * R ^ 4 / (n.1 : ℝ) ^ 2 else 0) +
        (if n.1 ∈ tailSet M N then 0 else B)) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hn : n.1 ∈ tailSet M N <;> simp [hu, hn]
  rw [hsplit, Finset.sum_add_distrib]
  have h1 : ∑ n : ↥(Finset.Icc (-(N : ℤ)) (N : ℤ)), (if n.1 ∈ tailSet M N then C₁ * R ^ 4 / (n.1 : ℝ) ^ 2 else 0) =
      C₁ * R ^ 4 * ∑ n ∈ tailSet M N, 1 / (n : ℝ) ^ 2 := by
    rw [Finset.sum_coe_sort (Finset.Icc (-(N : ℤ)) (N : ℤ)) (fun n => if n ∈ tailSet M N then C₁ * R ^ 4 / (n : ℝ) ^ 2 else 0),
      ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (tailSet_subset M N), Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by ring
  have h2 : ∑ n : ↥(Finset.Icc (-(N : ℤ)) (N : ℤ)), (if n.1 ∈ tailSet M N then (0 : ℝ) else B) =
      B * (Finset.univ.filter (fun n : ↥(Finset.Icc (-(N : ℤ)) (N : ℤ)) => n.1 ∉ tailSet M N)).card := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun n : ↥(Finset.Icc (-(N : ℤ)) (N : ℤ)) => n.1 ∈ tailSet M N)]
    have hz : ∑ n ∈ Finset.univ.filter (fun n : ↥(Finset.Icc (-(N : ℤ)) (N : ℤ)) => n.1 ∈ tailSet M N),
        (if n.1 ∈ tailSet M N then (0 : ℝ) else B) = 0 :=
      Finset.sum_eq_zero fun n hn => by simp [(Finset.mem_filter.mp hn).2]
    rw [hz, zero_add, Finset.sum_congr rfl (fun n hn => if_neg (Finset.mem_filter.mp hn).2), Finset.sum_const,
      nsmul_eq_mul, mul_comm]
  rw [h1, h2]
  have hT := tail_sum_inv_sq M N hM
  have hc := card_low_le M N
  have hMpos : (0 : ℝ) < M := by linarith
  have hcR : ((Finset.univ.filter (fun n : ↥(Finset.Icc (-(N : ℤ)) (N : ℤ)) => n.1 ∉ tailSet M N)).card : ℝ) ≤
      2 * M + 1 := by exact_mod_cast hc
  have e1 : C₁ * R ^ 4 * ∑ n ∈ tailSet M N, 1 / (n : ℝ) ^ 2 ≤ 2 * C₁ * R ^ 4 / M := by
    calc C₁ * R ^ 4 * ∑ n ∈ tailSet M N, 1 / (n : ℝ) ^ 2 ≤ C₁ * R ^ 4 * (2 / M) :=
          mul_le_mul_of_nonneg_left hT (by positivity)
      _ = 2 * C₁ * R ^ 4 / M := by ring
  have e2 : B * ((Finset.univ.filter (fun n : ↥(Finset.Icc (-(N : ℤ)) (N : ℤ)) => n.1 ∉ tailSet M N)).card : ℝ) ≤
      (2 * M + 1) * B := by nlinarith
  linarith

set_option maxHeartbeats 1000000 in
/-- **Relative unit-period ball bound** (conditional on the energy lower bound `hE`): with `M ≍ R⁶`,
`∫_{‖u‖<R} e^{-E} ≤ exp(C(1+R)^{12}) ∏_{|n|≤N} π/a_n`, `a_n = S(2πn)`, given `log a_n ≤ C₀ + C₀|n|^ρ` (`ρ ≤ 1`)
and `E(u) ≥ ∑_{M<|n|≤N} e^{-C₁R⁴/n²} a_n |q_n(u)|²` on the ball. -/
theorem ball_bound_relative (C₀ C₁ ρ : ℝ) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ∃ Cs : ℝ, 0 < Cs ∧ ∀ Kb : ℝ, 176 * Cs ^ 2 + 9 * Cs + 1 ≤ Kb → ∃ C : ℝ, 0 < C ∧
      ∀ R : ℝ, 1 ≤ R → ∀ M N : ℕ, 1 ≤ M →
      (176 * Cs ^ 2 + 9 * Cs) * R ^ 6 ≤ (M : ℝ) → (M : ℝ) ≤ Kb * R ^ 6 →
      ∀ (a : ℤ → ℝ), (∀ n, 0 < a n) → (∀ n : ℤ, Real.log (a n) ≤ C₀ + C₀ * |(n : ℝ)| ^ ρ) →
      ∀ E : (ModeIdx N → ℝ) → ℝ,
        (∀ y : ModeIdx N → ℝ, ‖embE N y‖ < R →
          tailQ N (tailSet M N) (fun n => Real.exp (-(C₁ * R ^ 4 / (n : ℝ) ^ 2)) * a n) (psiE N (tailSet M N) y) ≤ E y) →
        ∫⁻ y in {y : ModeIdx N → ℝ | ‖embE N y‖ < R}, ENNReal.ofReal (Real.exp (-E y)) ≤
          ENNReal.ofReal (Real.exp (C * (1 + R) ^ 12) *
            ∏ n : ↥(Finset.Icc (-(N : ℤ)) (N : ℤ)), Real.pi / a n.1) := by
  obtain ⟨Cs, hCs, hcore⟩ := ball_bound_core
  set C' : ℝ := 176 * Cs ^ 2 + 9 * Cs with hC'
  have hC'0 : 0 < C' := by positivity
  refine ⟨Cs, hCs, fun Kb hKb => ?_⟩
  set K : ℝ := Kb with hK
  have hK0 : 0 ≤ K := by rw [hK]; linarith
  set A : ℝ := (2 * K + 1) * (4 + C₀ + C₀ * K) with hA
  have hA0' : 0 ≤ A := by rw [hA]; positivity
  refine ⟨2 * C₁ / C' + A + 1, by positivity, fun R hR M N hM hMC hMK a ha hlog E hE => ?_⟩
  have hR0 : 0 < R := by linarith
  set c : ℤ → ℝ := fun n => Real.exp (-(C₁ * R ^ 4 / (n : ℝ) ^ 2)) * a n with hc
  have hcpos : ∀ n ∈ tailSet M N, 0 < c n := fun n _ => mul_pos (Real.exp_pos _) (ha n)
  refine (hcore R hR M N hM hMC c hcpos E hE).trans ?_
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hMpos : (0 : ℝ) < M := by linarith
  -- rewrite the product
  have hprodeq : ∏ n : ↥(Finset.Icc (-(N : ℤ)) (N : ℤ)),
        (if n.1 ∈ tailSet M N then Real.pi / c n.1 else (2 * R) ^ 2) =
      (∏ n : ↥(Finset.Icc (-(N : ℤ)) (N : ℤ)), Real.pi / a n.1) *
        ∏ n : ↥(Finset.Icc (-(N : ℤ)) (N : ℤ)),
          (if n.1 ∈ tailSet M N then Real.exp (C₁ * R ^ 4 / (n.1 : ℝ) ^ 2) else 4 * R ^ 2 * a n.1 / Real.pi) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun n _ => ?_
    have han := ha n.1
    by_cases hn : n.1 ∈ tailSet M N
    · simp only [hn, if_true, hc]
      rw [Real.exp_neg]
      field_simp
    · simp only [hn, if_false]
      field_simp
      ring
  rw [hprodeq]
  have hr := prod_r_le M N hM R hR C₀ C₁ ρ hC₀ hC₁ hρ0 hρ1 a ha hlog
  have hP : 0 ≤ ∏ n : ↥(Finset.Icc (-(N : ℤ)) (N : ℤ)), Real.pi / a n.1 :=
    Finset.prod_nonneg fun n _ => div_nonneg Real.pi_pos.le (ha n.1).le
  have hr0 : 0 ≤ ∏ n : ↥(Finset.Icc (-(N : ℤ)) (N : ℤ)),
      (if n.1 ∈ tailSet M N then Real.exp (C₁ * R ^ 4 / (n.1 : ℝ) ^ 2) else 4 * R ^ 2 * a n.1 / Real.pi) :=
    Finset.prod_nonneg fun n _ => by
      by_cases hn : n.1 ∈ tailSet M N
      · simp only [hn, if_true]; exact (Real.exp_pos _).le
      · simp only [hn, if_false]; have := ha n.1; positivity
  -- numerical bound of the exponent
  have hR6 : (1 : ℝ) ≤ R ^ 6 := one_le_pow₀ hR
  have hR26 : R ^ 2 ≤ R ^ 6 := pow_le_pow_right₀ hR (by norm_num)
  have hR12 : R ^ 12 ≤ (1 + R) ^ 12 := pow_le_pow_left₀ hR0.le (by linarith) 12
  have hone : (1 : ℝ) ≤ (1 + R) ^ 12 := one_le_pow₀ (by linarith)
  have hU1 : 2 * C₁ * R ^ 4 / (M : ℝ) ≤ 2 * C₁ / C' := by
    rw [div_le_div_iff₀ hMpos hC'0]
    have hR46 : R ^ 4 ≤ R ^ 6 := pow_le_pow_right₀ hR (by norm_num)
    nlinarith [mul_nonneg hC₁ (sub_nonneg.mpr hR46), mul_le_mul_of_nonneg_left hMC (by positivity : (0 : ℝ) ≤ 2 * C₁)]
  have hU2 : (2 * M + 1) * (4 * R ^ 2 + C₀ + C₀ * M) ≤ A * (1 + R) ^ 12 := by
    have h1 : (2 * (M : ℝ) + 1) ≤ (2 * K + 1) * R ^ 6 := by nlinarith
    have h2 : 4 * R ^ 2 + C₀ + C₀ * M ≤ (4 + C₀ + C₀ * K) * R ^ 6 := by nlinarith [mul_nonneg hC₀ (by linarith : (0 : ℝ) ≤ R ^ 6 - 1)]
    have hA0 : 0 ≤ A := hA0'
    have hB0 : 0 ≤ 4 * R ^ 2 + C₀ + C₀ * M := by positivity
    have hK1 : 0 ≤ (4 + C₀ + C₀ * K) * R ^ 6 := by positivity
    calc (2 * M + 1) * (4 * R ^ 2 + C₀ + C₀ * M) ≤ ((2 * K + 1) * R ^ 6) * ((4 + C₀ + C₀ * K) * R ^ 6) :=
          mul_le_mul h1 h2 hB0 (by positivity)
      _ = A * R ^ 12 := by rw [hA]; ring
      _ ≤ A * (1 + R) ^ 12 := mul_le_mul_of_nonneg_left hR12 hA0
  have hexp : Real.exp (2 * C₁ * R ^ 4 / (M : ℝ) + (2 * M + 1) * (4 * R ^ 2 + C₀ + C₀ * M)) ≤
      Real.exp ((2 * C₁ / C' + A) * (1 + R) ^ 12) := by
    refine Real.exp_le_exp.mpr ?_
    nlinarith [hU1, hU2, mul_le_mul_of_nonneg_left hone (by positivity : (0 : ℝ) ≤ 2 * C₁ / C')]
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc 2 * ((∏ n : ↥(Finset.Icc (-(N : ℤ)) (N : ℤ)), Real.pi / a n.1) * _)
      ≤ Real.exp 1 * ((∏ n : ↥(Finset.Icc (-(N : ℤ)) (N : ℤ)), Real.pi / a n.1) *
          Real.exp ((2 * C₁ / C' + A) * (1 + R) ^ 12)) := by
        refine mul_le_mul h2e (mul_le_mul_of_nonneg_left (hr.trans hexp) hP) (mul_nonneg hP hr0) (by positivity)
    _ ≤ Real.exp ((2 * C₁ / C' + A + 1) * (1 + R) ^ 12) *
          ∏ n : ↥(Finset.Icc (-(N : ℤ)) (N : ℤ)), Real.pi / a n.1 := by
        have : Real.exp 1 * ((∏ n : ↥(Finset.Icc (-(N : ℤ)) (N : ℤ)), Real.pi / a n.1) *
            Real.exp ((2 * C₁ / C' + A) * (1 + R) ^ 12)) =
            Real.exp (1 + (2 * C₁ / C' + A) * (1 + R) ^ 12) *
              ∏ n : ↥(Finset.Icc (-(N : ℤ)) (N : ℤ)), Real.pi / a n.1 := by
          rw [Real.exp_add]; ring
        rw [this]
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hP
        nlinarith [hone]

end NlsGge.Signed.Periodic
