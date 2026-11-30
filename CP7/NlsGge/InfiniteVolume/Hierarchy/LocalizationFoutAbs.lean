import NlsGge.InfiniteVolume.Hierarchy.LocalizationFoutBound

/-! CP7 HI-14 (static, r70): abstract `F_out` estimate.  (a) `DBu` bound for `YT`; (b) weighted Leibniz bound for `a_S · Z`;
(c) support vanishing of `YT` off the transition region; (d) the `H^j` tail estimate for `i·a_S·YT`. -/
set_option autoImplicit false
noncomputable section
open scoped ContDiff ComplexConjugate
namespace NlsGge.InfiniteVolume.Hierarchy
open CP7HI14Probe

theorem iteratedDeriv_smooth_real {m : ℝ → ℝ} (hm : ContDiff ℝ ∞ m) (n : ℕ) : ContDiff ℝ ∞ (iteratedDeriv n m) := by
  induction n with
  | zero => simpa using hm
  | succ n ih => rw [iteratedDeriv_succ]; exact (contDiff_infty_iff_deriv.mp ih).2

theorem leibTail_smooth (n : ℕ) {m : ℝ → ℝ} (hm : ContDiff ℝ ∞ m) {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (leibTail n m g) := by
  unfold leibTail
  refine ContDiff.sum fun i _ => ?_
  exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (iteratedDeriv_smooth_real hm (i + 1)))).mul
    (iteratedDeriv_smooth hg _)

theorem YT_smooth (j : ℕ) {Cf : ℕ → ℝ → ℂ →L[ℝ] ℂ} (hC : ∀ ν, ContDiff ℝ ∞ (Cf ν)) {m : ℝ → ℝ} (hm : ContDiff ℝ ∞ m)
    {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (YT j Cf m g) := by
  unfold YT
  refine (contDiff_const.mul (leibTail_smooth _ hm hg)).add (ContDiff.sum fun ν _ => ?_)
  exact (hC ν).clm_apply (leibTail_smooth _ hm hg)

theorem YT_DBu (j : ℕ) {Cf : ℕ → ℝ → ℂ →L[ℝ] ℂ} (hC : ∀ ν, ContDiff ℝ ∞ (Cf ν)) {K : ℝ}
    (hK : ∀ ν, ν < 2 * j - 1 → ∀ i, i ≤ j → ∀ x, ‖iteratedDeriv i (Cf ν) x‖ ≤ K)
    {m : ℝ → ℝ} (hm : ContDiff ℝ ∞ m) {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (bX bY : ℝ) (hbX : 0 ≤ bX) (hbY : 0 ≤ bY)
    (hX : ∀ s, 1 ≤ s → s ≤ 2 * j → DBu j bX (fun x => ((iteratedDeriv s m x : ℝ) : ℂ)))
    (hY : ∀ r, r < 2 * j → DBu j bY (iteratedDeriv r g)) :
    DBu j (4 ^ j * (2 ^ j * bX * bY) * (1 + (2 * j : ℕ) * (2 * 2 ^ j * |K|))) (YT j Cf m g) := by
  have hM : 0 ≤ 2 ^ j * bX * bY := by positivity
  have hK0 : ∀ ν, ν < 2 * j - 1 → ∀ i, i ≤ j → ∀ x, ‖iteratedDeriv i (Cf ν) x‖ ≤ |K| :=
    fun ν hν i hi x => (hK ν hν i hi x).trans (le_abs_self _)
  have hT : ∀ n, n ≤ 2 * j → DBu j (2 ^ n * (2 ^ j * bX * bY)) (leibTail n m g) := fun n hn =>
    DBu_leibTail n j hm hg bX bY hbX hbY (fun s h1 h2 => hX s h1 (h2.trans hn)) (fun r hr => hY r (by omega))
  have h4 : ∀ n, n ≤ 2 * j → (2:ℝ) ^ n ≤ 4 ^ j := fun n hn => by
    calc (2:ℝ) ^ n ≤ 2 ^ (2 * j) := pow_le_pow_right₀ (by norm_num) hn
      _ = 4 ^ j := by rw [pow_mul]; norm_num
  have h1 : DBu j (4 ^ j * (2 ^ j * bX * bY)) (fun x => (((-1 : ℝ) ^ j : ℝ) : ℂ) * leibTail (2 * j) m g x) := by
    have := DBu_const_mul (leibTail_smooth _ hm hg) (hT (2 * j) le_rfl) ((((-1 : ℝ) ^ j : ℝ) : ℂ))
    refine DBu_mono this ?_
    have hn : ‖((((-1 : ℝ) ^ j : ℝ)) : ℂ)‖ = 1 := by simp
    rw [hn, one_mul]
    exact mul_le_mul_of_nonneg_right (h4 _ le_rfl) hM
  have h2 : DBu j (∑ ν ∈ Finset.range (2 * j - 1), 2 * 2 ^ j * |K| * (2 ^ ν * (2 ^ j * bX * bY)))
      (fun x => ∑ ν ∈ Finset.range (2 * j - 1), Cf ν x (leibTail ν m g x)) := by
    refine DBu_sum (Finset.range (2 * j - 1)) _ (fun ν x => Cf ν x (leibTail ν m g x)) (fun ν _ =>
      (hC ν).clm_apply (leibTail_smooth _ hm hg)) (fun ν hν => ?_)
    have hν' := Finset.mem_range.mp hν
    exact DBu_clm (hC ν) (leibTail_smooth _ hm hg) (hK0 ν hν') (hT ν (by omega))
  have hadd := DBu_add (by exact (contDiff_const.mul (leibTail_smooth _ hm hg))) (ContDiff.sum fun ν _ =>
    (hC ν).clm_apply (leibTail_smooth ν hm hg)) h1 h2
  refine DBu_mono hadd ?_
  have hsum : ∑ ν ∈ Finset.range (2 * j - 1), 2 * 2 ^ j * |K| * (2 ^ ν * (2 ^ j * bX * bY)) ≤
      4 ^ j * (2 ^ j * bX * bY) * ((2 * j : ℕ) * (2 * 2 ^ j * |K|)) := by
    calc _ ≤ ∑ ν ∈ Finset.range (2 * j - 1), 2 * 2 ^ j * |K| * (4 ^ j * (2 ^ j * bX * bY)) := by
          refine Finset.sum_le_sum fun ν hν => ?_
          have hν' := Finset.mem_range.mp hν
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h4 ν (by omega)) hM) (by positivity)
      _ = ((2 * j - 1 : ℕ) : ℝ) * (2 * 2 ^ j * |K| * (4 ^ j * (2 ^ j * bX * bY))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ((2 * j : ℕ) : ℝ) * (2 * 2 ^ j * |K| * (4 ^ j * (2 ^ j * bX * bY))) := by
          refine mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le _ _) (by positivity)
      _ = _ := by ring
  nlinarith


theorem weightA_smooth (S : ℝ) : ContDiff ℝ ∞ (weightA S) := by
  have h : weightA S = fun x => Real.exp (bS S x) := rfl
  rw [h]; exact Real.contDiff_exp.comp (bS_smooth S)

theorem wmul_bound (j : ℕ) (S D : ℝ) (hD : ∀ i, i ≤ j → ∀ x, |iteratedDeriv i (weightA S) x| ≤ D * weightA S x)
    {Z : ℝ → ℂ} (hZ : ContDiff ℝ ∞ Z) {bZ : ℝ} (h : DBu j bZ Z) :
    ∀ k, k ≤ j → ∀ x, ‖iteratedDeriv k (fun y => ((weightA S y : ℝ) : ℂ) * Z y) x‖ ≤ 2 ^ j * D * bZ * weightA S x := by
  intro k hk x
  have hA : ContDiff ℝ ∞ (fun y => ((weightA S y : ℝ) : ℂ)) := Complex.ofRealCLM.contDiff.comp (weightA_smooth S)
  have hm := iteratedDeriv_mul (n := k) (x := x) (f := fun y => ((weightA S y : ℝ) : ℂ)) (g := Z)
    (hA.contDiffAt.of_le (by exact_mod_cast le_top)) (hZ.contDiffAt.of_le (by exact_mod_cast le_top))
  have hm' : iteratedDeriv k (fun y => ((weightA S y : ℝ) : ℂ) * Z y) x = ∑ i ∈ Finset.range (k + 1),
      (k.choose i : ℂ) * iteratedDeriv i (fun y => ((weightA S y : ℝ) : ℂ)) x * iteratedDeriv (k - i) Z x := hm
  rw [hm']
  have hb0 := DBu_nonneg h
  have ha0 : 0 < weightA S x := Real.exp_pos _
  have hD0 : 0 ≤ D := by
    have := (abs_nonneg _).trans (hD 0 (Nat.zero_le _) x)
    exact nonneg_of_mul_nonneg_left this ha0
  calc _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (D * weightA S x * bZ) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [norm_mul, norm_mul]
        have e0 : ‖(k.choose i : ℂ)‖ = (k.choose i : ℝ) := by simp
        rw [e0, iteratedDeriv_ofReal (weightA_smooth S) i]
        have e1 : ‖(((iteratedDeriv i (weightA S) x : ℝ)) : ℂ)‖ ≤ D * weightA S x := by
          rw [Complex.norm_real, Real.norm_eq_abs]; exact hD i (hik.trans hk) x
        have e2 := h (k - i) ((Nat.sub_le _ _).trans hk) x
        calc (k.choose i : ℝ) * ‖(((iteratedDeriv i (weightA S) x : ℝ)) : ℂ)‖ * ‖iteratedDeriv (k - i) Z x‖
            ≤ (k.choose i : ℝ) * (D * weightA S x) * bZ :=
              mul_le_mul (mul_le_mul_of_nonneg_left e1 (Nat.cast_nonneg _)) e2 (norm_nonneg _)
                (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hD0 ha0.le))
          _ = _ := by ring
    _ = 2 ^ k * (D * weightA S x * bZ) := by
        rw [← Finset.sum_mul]
        have : ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) = 2 ^ k := by exact_mod_cast Nat.sum_range_choose k
        rw [this]
    _ ≤ 2 ^ j * (D * weightA S x * bZ) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (by positivity)
    _ = _ := by ring

theorem leibTail_eq_zero {m : ℝ → ℝ} (n : ℕ) (g : ℝ → ℂ) {x : ℝ} (h : ∀ s, 1 ≤ s → iteratedDeriv s m x = 0) :
    leibTail n m g x = 0 := by
  unfold leibTail
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [h (i + 1) (by omega)]; simp

theorem YT_eq_zero (j : ℕ) (Cf : ℕ → ℝ → ℂ →L[ℝ] ℂ) {m : ℝ → ℝ} (g : ℝ → ℂ) {x : ℝ}
    (h : ∀ s, 1 ≤ s → iteratedDeriv s m x = 0) : YT j Cf m g x = 0 := by
  unfold YT
  simp [leibTail_eq_zero _ g h]

theorem Fout_abs (j : ℕ) {Cf : ℕ → ℝ → ℂ →L[ℝ] ℂ} (hC : ∀ ν, ContDiff ℝ ∞ (Cf ν)) {K : ℝ}
    (hK : ∀ ν, ν < 2 * j - 1 → ∀ i, i ≤ j → ∀ x, ‖iteratedDeriv i (Cf ν) x‖ ≤ K)
    {m : ℝ → ℝ} (hm : ContDiff ℝ ∞ m) {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (bX bY : ℝ) (hbX : 0 ≤ bX) (hbY : 0 ≤ bY)
    (hX : ∀ s, 1 ≤ s → s ≤ 2 * j → DBu j bX (fun x => ((iteratedDeriv s m x : ℝ) : ℂ)))
    (hY : ∀ r, r < 2 * j → DBu j bY (iteratedDeriv r g))
    (L S D : ℝ) (hL : 1 ≤ L) (hS : 0 < S)
    (hD : ∀ i, i ≤ j → ∀ x, |iteratedDeriv i (weightA S) x| ≤ D * weightA S x)
    (hin : ∀ x, |x| < L → ∀ s, 1 ≤ s → iteratedDeriv s m x = 0)
    (hout : ∀ x, 2 * L < |x| → ∀ s, 1 ≤ s → iteratedDeriv s m x = 0) :
    lineSobolevNormSq j (fun x => Complex.I * (((weightA S x : ℝ) : ℂ) * YT j Cf m g x)) ≤
      ((j + 1 : ℝ)) * ((2 ^ j * D * (4 ^ j * (2 ^ j * bX * bY) * (1 + (2 * j : ℕ) * (2 * 2 ^ j * |K|)))) ^ 2 *
        (2 * L) * Real.exp (-(L / S))) := by
  set bYT := 4 ^ j * (2 ^ j * bX * bY) * (1 + (2 * j : ℕ) * (2 * 2 ^ j * |K|)) with hbYT
  have hYT := YT_DBu j hC hK hm hg bX bY hbX hbY hX hY
  have hYTs : ContDiff ℝ ∞ (YT j Cf m g) := YT_smooth j hC hm hg
  have hA : ContDiff ℝ ∞ (fun y => ((weightA S y : ℝ) : ℂ)) := Complex.ofRealCLM.contDiff.comp (weightA_smooth S)
  have hGs : ContDiff ℝ ∞ (fun x => ((weightA S x : ℝ) : ℂ) * YT j Cf m g x) := hA.mul hYTs
  have hD0 : 0 ≤ D := by
    have := (abs_nonneg _).trans (hD 0 (Nat.zero_le _) 0)
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  have hbYT0 : 0 ≤ bYT := DBu_nonneg hYT
  refine lineSobolev_tail_le j _ (contDiff_const.mul hGs) S L _ hS hL (by positivity) ?_ ?_
  · intro k hk x hx
    have hx' : |x| < L ∨ 2 * L < |x| := by
      by_contra hc; push_neg at hc; exact hx ⟨hc.1, hc.2⟩
    have hev : (fun x => Complex.I * (((weightA S x : ℝ) : ℂ) * YT j Cf m g x)) =ᶠ[nhds x] fun _ => (0 : ℂ) := by
      rcases hx' with h1 | h1
      · have : ∀ᶠ y in nhds x, |y| < L := (continuous_abs.continuousAt.eventually (gt_mem_nhds h1))
        filter_upwards [this] with y hy
        simp [YT_eq_zero j Cf g (hin y hy)]
      · have : ∀ᶠ y in nhds x, 2 * L < |y| := (continuous_abs.continuousAt.eventually (lt_mem_nhds h1))
        filter_upwards [this] with y hy
        simp [YT_eq_zero j Cf g (hout y hy)]
    rw [hev.iteratedDeriv_eq]
    simp
  · intro k hk x
    rw [iteratedDeriv_const_mul (c := Complex.I) (n := k) (x := x) (hGs.contDiffAt.of_le (by exact_mod_cast le_top)), norm_mul,
      Complex.norm_I, one_mul]
    exact wmul_bound j S D hD hYTs hYT k hk x

#print axioms YT_DBu
#print axioms Fout_abs

end NlsGge.InfiniteVolume.Hierarchy

end
