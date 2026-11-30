import NlsGge.InfiniteVolume.PositiveEnergy.InverseNorms
import NlsGge.InfiniteVolume.Analysis.GevreyCutoffs
import NlsGge.Signed.SymbolEstimates

/-!


Export `NlsGge.InfiniteVolume.Nls.gevrey_cutoff_factorial_multiplier`.  The three definitions
`cutoffEnvelope`, `scaledCutoff`, `multiplyField` are the literal definitions of the approved statement


Route: pointwise-in-`x` normalized Leibniz bound, a weighted Cauchy-Schwarz convolution (Young)
inequality for the coefficient sequence `A^k/(k!)^{p/2-σ}`, and monotone exchange of sum and
integral; the cutoff part uses the certified `compact_gevrey_cutoffs` and a Cauchy estimate for
`exp(-√(1+z²)/2)`.  No `sorry`.
-/
set_option autoImplicit false

noncomputable section
open scoped ContDiff ENNReal NNReal
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.PositiveEnergy MeasureTheory

namespace NlsGge.InfiniteVolume.Nls

/-- Literal real exponential envelope, on the scale R. -/
def cutoffEnvelope (R x : ℝ) : ℝ :=
  Real.exp (-Real.sqrt (1 + (x / R) ^ 2) / 2)

/-- Literal compact cutoff, on the distinct scale R squared. -/
def scaledCutoff (χ : ℝ → ℝ) (R x : ℝ) : ℝ := χ (x / R ^ 2)

/-- Pointwise multiplication of a smooth complex field by a smooth real function. -/
def multiplyField (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (v : SmoothLocal) : SmoothLocal :=
  SmoothField.ofContDiff (fun x => (η x : ℂ) * v.toFun x)
    ((Complex.ofRealCLM.contDiff.comp hη).mul
      (contDiffOn_univ.mp (by simpa using v.contDiffOn)))

/-- iterated derivatives of a real function cast to `ℂ` -/
lemma iteratedDeriv_ofReal_comp (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (k : ℕ) :
    iteratedDeriv k (fun x => ((η x : ℝ) : ℂ)) = fun x => ((iteratedDeriv k η x : ℝ) : ℂ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    have hd : DifferentiableAt ℝ (iteratedDeriv k η) x :=
      (hη.differentiable_iteratedDeriv k (by exact_mod_cast WithTop.coe_lt_top _)) x
    have := hd.hasDerivAt.ofReal_comp
    rw [this.deriv, iteratedDeriv_succ]

/-- the normalized Leibniz formula, in norm form -/
lemma leibniz_norm_le (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (v : ℝ → ℂ) (hv : ContDiff ℝ ∞ v)
    (j : ℕ) (x : ℝ) :
    ‖iteratedDeriv j (fun y => ((η y : ℝ) : ℂ) * v y) x‖ ≤
      ∑ k ∈ Finset.range (j + 1),
        (j.choose k : ℝ) * |iteratedDeriv k η x| * ‖iteratedDeriv (j - k) v x‖ := by
  have hf : ContDiff ℝ ∞ (fun y => ((η y : ℝ) : ℂ)) := Complex.ofRealCLM.contDiff.comp hη
  have h := iteratedDeriv_fun_mul (n := j) (x := x) (f := fun y => ((η y : ℝ) : ℂ)) (g := v)
    (hf.contDiffAt.of_le (by exact_mod_cast le_top)) (hv.contDiffAt.of_le (by exact_mod_cast le_top))
  rw [h]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul, norm_mul, iteratedDeriv_ofReal_comp η hη k]
  simp [Complex.norm_real, Real.norm_eq_abs, Nat.abs_cast]

/-- weight square root `sw_m = ((m!)^{p/2} (m+1)^{a/2})⁻¹`. -/
def sw (p a : ℝ) (m : ℕ) : ℝ := (((m.factorial : ℝ) ^ (p / 2)) * (((m : ℝ) + 1) ^ (a / 2)))⁻¹

lemma sw_pos (p a : ℝ) (m : ℕ) : 0 < sw p a m := by
  unfold sw
  have : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  positivity

lemma kernel_ineq {p a : ℝ} (hp : 2 ≤ p) (ha : 0 ≤ a) {j k : ℕ} (hk : k ≤ j) :
    (j.choose k : ℝ) * sw p a j ≤ ((k.factorial : ℝ) ^ (p / 2))⁻¹ * sw p a (j - k) := by
  have hfk : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hfm : (0 : ℝ) < ((j - k).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (j - k)
  have hC1 : (1 : ℝ) ≤ (j.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have hCpos : (0 : ℝ) < (j.choose k : ℝ) := by linarith
  have hfj : (j.factorial : ℝ) = (j.choose k : ℝ) * (k.factorial : ℝ) * ((j - k).factorial : ℝ) := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hk).symm
  have hp2 : 1 ≤ p / 2 := by linarith
  unfold sw
  rw [hfj, Real.mul_rpow (by positivity) hfm.le, Real.mul_rpow hCpos.le hfk.le]
  have hCle : (j.choose k : ℝ) ≤ (j.choose k : ℝ) ^ (p / 2) := by
    calc (j.choose k : ℝ) = (j.choose k : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hC1 hp2
  have hjm : (((j - k : ℕ) : ℝ) + 1) ^ (a / 2) ≤ ((j : ℝ) + 1) ^ (a / 2) :=
    Real.rpow_le_rpow (by positivity)
      (by have : ((j - k : ℕ) : ℝ) ≤ j := by exact_mod_cast Nat.sub_le j k
          linarith) (by positivity)
  have hA : 0 < ((k.factorial : ℝ) ^ (p / 2)) := by positivity
  have hB : 0 < (((j - k).factorial : ℝ) ^ (p / 2)) := by positivity
  have hD : 0 < (((j - k : ℕ) : ℝ) + 1) ^ (a / 2) := by positivity
  have hE : 0 < ((j : ℝ) + 1) ^ (a / 2) := by positivity
  have hF : 0 < (j.choose k : ℝ) ^ (p / 2) := by positivity
  have key : (j.choose k : ℝ) * (((j - k : ℕ) : ℝ) + 1) ^ (a / 2) ≤
      (j.choose k : ℝ) ^ (p / 2) * ((j : ℝ) + 1) ^ (a / 2) := by
    calc (j.choose k : ℝ) * (((j - k : ℕ) : ℝ) + 1) ^ (a / 2) ≤
        (j.choose k : ℝ) ^ (p / 2) * (((j - k : ℕ) : ℝ) + 1) ^ (a / 2) :=
          mul_le_mul_of_nonneg_right hCle hD.le
      _ ≤ _ := mul_le_mul_of_nonneg_left hjm hF.le
  have hgoal : (j.choose k : ℝ) / ((j.choose k : ℝ) ^ (p / 2) * ((k.factorial : ℝ) ^ (p / 2)) *
      (((j - k).factorial : ℝ) ^ (p / 2)) * ((j : ℝ) + 1) ^ (a / 2)) ≤
      1 / (((k.factorial : ℝ) ^ (p / 2)) * ((((j - k).factorial : ℝ) ^ (p / 2)) *
        (((j - k : ℕ) : ℝ) + 1) ^ (a / 2))) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left key (mul_pos hA hB).le]
  calc _ = (j.choose k : ℝ) / ((j.choose k : ℝ) ^ (p / 2) * ((k.factorial : ℝ) ^ (p / 2)) *
      (((j - k).factorial : ℝ) ^ (p / 2)) * ((j : ℝ) + 1) ^ (a / 2)) :=
        (div_eq_mul_inv _ _).symm
    _ ≤ _ := hgoal
    _ = _ := by field_simp



/-! ### Pointwise convolution bound and Young inequality -/
lemma term_bound {p a σ Cη A : ℝ} (hp : 4 ≤ p) (ha : 0 ≤ a) (hA : 0 ≤ A) (hC : 0 ≤ Cη)
    (j k : ℕ) (hk : k ≤ j) (ηk : ℝ) (hηk : |ηk| ≤ Cη * A ^ k * (k.factorial : ℝ) ^ σ) (V : ℝ)
    (hV : 0 ≤ V) :
    sw p a j * ((j.choose k : ℝ) * |ηk| * V) ≤
      Cη * ((A ^ k / (k.factorial : ℝ) ^ (p / 2 - σ)) * (sw p a (j - k) * V)) := by
  have hk0 : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hker := kernel_ineq (by linarith : 2 ≤ p) ha hk
  have hsw := (sw_pos p a j).le
  have hid : ((k.factorial : ℝ) ^ σ) * (((k.factorial : ℝ) ^ (p / 2))⁻¹) =
      1 / (k.factorial : ℝ) ^ (p / 2 - σ) := by
    rw [Real.rpow_sub hk0]; field_simp
  have hpos : 0 ≤ ((k.factorial : ℝ) ^ (p / 2))⁻¹ := by positivity
  have h2 : 0 ≤ ((k.factorial : ℝ) ^ (p / 2))⁻¹ * sw p a (j - k) :=
    mul_nonneg hpos (sw_pos p a (j - k)).le
  calc sw p a j * ((j.choose k : ℝ) * |ηk| * V)
      = ((j.choose k : ℝ) * sw p a j) * |ηk| * V := by ring
    _ ≤ (((k.factorial : ℝ) ^ (p / 2))⁻¹ * sw p a (j - k)) * (Cη * A ^ k * (k.factorial : ℝ) ^ σ) * V := by
        gcongr
    _ = Cη * (A ^ k * (((k.factorial : ℝ) ^ σ) * (((k.factorial : ℝ) ^ (p / 2))⁻¹))) *
          (sw p a (j - k) * V) := by ring
    _ = _ := by rw [hid]; ring

lemma pointwise_bound {p a σ Cη A : ℝ} (hp : 4 ≤ p) (ha : 0 ≤ a) (hA : 0 ≤ A) (hC : 0 ≤ Cη)
    (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
    (hd : ∀ k x, |iteratedDeriv k η x| ≤ Cη * A ^ k * (k.factorial : ℝ) ^ σ)
    (v : ℝ → ℂ) (hv : ContDiff ℝ ∞ v) (x : ℝ) (j : ℕ) :
    sw p a j * ‖iteratedDeriv j (fun y => ((η y : ℝ) : ℂ) * v y) x‖ ≤
      Cη * ∑ k ∈ Finset.range (j + 1),
        (A ^ k / (k.factorial : ℝ) ^ (p / 2 - σ)) * (sw p a (j - k) * ‖iteratedDeriv (j - k) v x‖) := by
  have hl := leibniz_norm_le η hη v hv j x
  have hsw := (sw_pos p a j).le
  calc sw p a j * ‖iteratedDeriv j (fun y => ((η y : ℝ) : ℂ) * v y) x‖
      ≤ sw p a j * ∑ k ∈ Finset.range (j + 1),
        (j.choose k : ℝ) * |iteratedDeriv k η x| * ‖iteratedDeriv (j - k) v x‖ :=
        mul_le_mul_of_nonneg_left hl hsw
    _ = ∑ k ∈ Finset.range (j + 1),
        sw p a j * ((j.choose k : ℝ) * |iteratedDeriv k η x| * ‖iteratedDeriv (j - k) v x‖) :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ k ∈ Finset.range (j + 1), Cη * ((A ^ k / (k.factorial : ℝ) ^ (p / 2 - σ)) *
        (sw p a (j - k) * ‖iteratedDeriv (j - k) v x‖)) :=
        Finset.sum_le_sum fun k hk =>
          term_bound hp ha hA hC j k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
            _ (hd k x) _ (norm_nonneg _)
    _ = _ := by rw [← Finset.mul_sum]

/-- Cauchy product inequality in `ℝ≥0∞`. -/
lemma cauchy_prod_le (f g : ℕ → ℝ≥0∞) :
    ∑' j : ℕ, ∑ k ∈ Finset.range (j + 1), f k * g (j - k) ≤ (∑' k, f k) * (∑' m, g m) := by
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N => ?_
  have h1 : ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range (j + 1), f k * g (j - k) =
      ∑ k ∈ Finset.range N, f k * ∑ j ∈ Finset.Ico k N, g (j - k) := by
    rw [Finset.sum_comm' (t' := Finset.range N) (s' := fun k => Finset.Ico k N)]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
    · intro j k
      simp only [Finset.mem_range, Finset.mem_Ico]
      omega
  have h2 : ∀ k ∈ Finset.range N, ∑ j ∈ Finset.Ico k N, g (j - k) ≤ ∑' m, g m := by
    intro k _
    rw [Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel_left]
    exact ENNReal.sum_le_tsum _
  rw [h1]
  calc ∑ k ∈ Finset.range N, f k * ∑ j ∈ Finset.Ico k N, g (j - k)
      ≤ ∑ k ∈ Finset.range N, f k * ∑' m, g m :=
        Finset.sum_le_sum fun k hk => by gcongr; exact h2 k hk
    _ = (∑ k ∈ Finset.range N, f k) * ∑' m, g m := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := by gcongr; exact ENNReal.sum_le_tsum _

/-- weighted Cauchy-Schwarz + Cauchy product (Young for `ℓ¹ * ℓ²`), in `ℝ≥0∞`. -/
lemma young_ennreal (c u : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k) (hu : ∀ m, 0 ≤ u m) (hcs : Summable c) :
    ∑' j : ℕ, ENNReal.ofReal ((∑ k ∈ Finset.range (j + 1), c k * u (j - k)) ^ 2) ≤
      ENNReal.ofReal ((∑' k, c k) ^ 2) * ∑' m, ENNReal.ofReal (u m ^ 2) := by
  set S := ∑' k, c k with hS
  have hS0 : 0 ≤ S := tsum_nonneg hc
  have hcsq : ∀ j, (∑ k ∈ Finset.range (j + 1), c k * u (j - k)) ^ 2 ≤
      S * ∑ k ∈ Finset.range (j + 1), c k * u (j - k) ^ 2 := by
    intro j
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (j + 1))
      (fun k => Real.sqrt (c k)) (fun k => Real.sqrt (c k) * u (j - k))
    have e1 : ∀ k, Real.sqrt (c k) * (Real.sqrt (c k) * u (j - k)) = c k * u (j - k) := fun k => by
      rw [← mul_assoc, Real.mul_self_sqrt (hc k)]
    have e2 : ∀ k, Real.sqrt (c k) ^ 2 = c k := fun k => Real.sq_sqrt (hc k)
    have e3 : ∀ k, (Real.sqrt (c k) * u (j - k)) ^ 2 = c k * u (j - k) ^ 2 := fun k => by
      rw [mul_pow, e2]
    simp only [e1, e2, e3] at hCS
    have hle : ∑ k ∈ Finset.range (j + 1), c k ≤ S := hcs.sum_le_tsum _ (fun k _ => hc k)
    refine hCS.trans ?_
    exact mul_le_mul_of_nonneg_right hle (Finset.sum_nonneg fun k _ =>
      mul_nonneg (hc k) (sq_nonneg _))
  have hterm : ∀ j, ENNReal.ofReal ((∑ k ∈ Finset.range (j + 1), c k * u (j - k)) ^ 2) ≤
      ENNReal.ofReal S * ∑ k ∈ Finset.range (j + 1),
        ENNReal.ofReal (c k) * ENNReal.ofReal (u (j - k) ^ 2) := by
    intro j
    calc ENNReal.ofReal ((∑ k ∈ Finset.range (j + 1), c k * u (j - k)) ^ 2)
        ≤ ENNReal.ofReal (S * ∑ k ∈ Finset.range (j + 1), c k * u (j - k) ^ 2) :=
          ENNReal.ofReal_le_ofReal (hcsq j)
      _ = _ := by
          rw [ENNReal.ofReal_mul hS0, ENNReal.ofReal_sum_of_nonneg
            (fun k _ => mul_nonneg (hc k) (sq_nonneg _))]
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [ENNReal.ofReal_mul (hc k)]
  calc ∑' j : ℕ, ENNReal.ofReal ((∑ k ∈ Finset.range (j + 1), c k * u (j - k)) ^ 2)
      ≤ ∑' j : ℕ, ENNReal.ofReal S * ∑ k ∈ Finset.range (j + 1),
        ENNReal.ofReal (c k) * ENNReal.ofReal (u (j - k) ^ 2) := ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal S * ∑' j : ℕ, ∑ k ∈ Finset.range (j + 1),
        ENNReal.ofReal (c k) * ENNReal.ofReal (u (j - k) ^ 2) := by
          rw [ENNReal.tsum_mul_left]
    _ ≤ ENNReal.ofReal S * ((∑' k, ENNReal.ofReal (c k)) * ∑' m, ENNReal.ofReal (u m ^ 2)) := by
          gcongr
          exact cauchy_prod_le (fun k => ENNReal.ofReal (c k)) (fun m => ENNReal.ofReal (u m ^ 2))
    _ = _ := by
          rw [← ENNReal.ofReal_tsum_of_nonneg hc hcs, ← mul_assoc, ← ENNReal.ofReal_mul hS0,
            ← sq]


/-! ### Derivatives of η vanish off the interval I -/
/-- a smooth function vanishing on a closed upper half line has vanishing derivatives there -/
lemma iteratedDeriv_eq_zero_of_Ici {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {x : ℝ}
    (h0 : ∀ y ∈ Set.Ici x, f y = 0) (k : ℕ) : ∀ y ∈ Set.Ici x, iteratedDeriv k f y = 0 := by
  induction k with
  | zero => intro y hy; simpa using h0 y hy
  | succ k ih =>
    intro y hy
    have hd : DifferentiableAt ℝ (iteratedDeriv k f) y :=
      (hf.differentiable_iteratedDeriv k (by exact_mod_cast WithTop.coe_lt_top _)) y
    rw [iteratedDeriv_succ, ← hd.derivWithin (uniqueDiffOn_Ici x y hy)]
    have : derivWithin (iteratedDeriv k f) (Set.Ici x) y = derivWithin (fun _ => (0 : ℝ)) (Set.Ici x) y :=
      derivWithin_congr (fun z hz => ih z hz) (ih y hy)
    rw [this]; simp

lemma iteratedDeriv_eq_zero_of_Iic {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {x : ℝ}
    (h0 : ∀ y ∈ Set.Iic x, f y = 0) (k : ℕ) : ∀ y ∈ Set.Iic x, iteratedDeriv k f y = 0 := by
  induction k with
  | zero => intro y hy; simpa using h0 y hy
  | succ k ih =>
    intro y hy
    have hd : DifferentiableAt ℝ (iteratedDeriv k f) y :=
      (hf.differentiable_iteratedDeriv k (by exact_mod_cast WithTop.coe_lt_top _)) y
    rw [iteratedDeriv_succ, ← hd.derivWithin (uniqueDiffOn_Iic x y hy)]
    have : derivWithin (iteratedDeriv k f) (Set.Iic x) y = derivWithin (fun _ => (0 : ℝ)) (Set.Iic x) y :=
      derivWithin_congr (fun z hz => ih z hz) (ih y hy)
    rw [this]; simp

/-- derivatives of a smooth `η` supported in an interval `I` vanish off `I` -/
lemma iteratedDeriv_eq_zero_off {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) {I : Set ℝ}
    (hoc : I.OrdConnected) (hsupp : Function.support η ⊆ I) {x : ℝ} (hx : x ∉ I) (k : ℕ) :
    iteratedDeriv k η x = 0 := by
  by_cases h : ∃ i ∈ I, i < x
  · obtain ⟨i, hiI, hix⟩ := h
    refine iteratedDeriv_eq_zero_of_Ici hη (x := x) (fun y hy => ?_) k x (Set.mem_Ici.2 le_rfl)
    by_contra hne
    have hyI : y ∈ I := hsupp hne
    exact hx (hoc.out hiI hyI ⟨hix.le, hy⟩)
  · push_neg at h
    refine iteratedDeriv_eq_zero_of_Iic hη (x := x) (fun y hy => ?_) k x (Set.mem_Iic.2 le_rfl)
    by_contra hne
    have hyI : y ∈ I := hsupp hne
    have := h y hyI
    have hyx : y ≤ x := hy
    exact hx (by have : y = x := le_antisymm hyx this
                 rwa [this] at hyI)


/-! ### The extended norm-square inequality -/
lemma weight_eq_sw_sq (p a : ℝ) (j : ℕ) : weight p a 1 j = ENNReal.ofReal (sw p a j ^ 2) := by
  unfold weight sw
  congr 1
  have hf : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have e1 : ((j.factorial : ℝ) ^ (p / 2)) ^ 2 = (j.factorial : ℝ) ^ p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hf.le]; congr 1; push_cast; ring
  have e2 : (((j : ℝ) + 1) ^ (a / 2)) ^ 2 = ((j : ℝ) + 1) ^ a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hj.le]; congr 1; push_cast; ring
  rw [inv_pow, mul_pow, e1, e2, one_pow, one_div]

lemma measurable_ofReal_norm_sq {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (j : ℕ) :
    Measurable (fun x => ENNReal.ofReal (‖iteratedDeriv j f x‖ ^ 2)) :=
  ENNReal.measurable_ofReal.comp
    (((hf.continuous_iteratedDeriv j (by exact_mod_cast le_top)).norm.pow 2).measurable)

lemma smoothLocal_contDiff (v : SmoothLocal) : ContDiff ℝ ∞ v.toFun :=
  contDiffOn_univ.mp (by simpa using v.contDiffOn)

/-- the extended norm-square inequality for the multiplier -/
lemma norm_sq_mul_le {p a σ Cη A : ℝ} (hp : 4 ≤ p) (ha : 0 ≤ a) (hA : 0 ≤ A) (hC : 0 ≤ Cη)
    (hσ : σ < p / 2) (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
    (hd : ∀ k x, |iteratedDeriv k η x| ≤ Cη * A ^ k * (k.factorial : ℝ) ^ σ)
    (I : Set ℝ) (hI : MeasurableSet I) (hoc : I.OrdConnected) (hsupp : Function.support η ⊆ I)
    (v : SmoothLocal) :
    factorialDerivativeNormSq p a 1 Set.univ (multiplyField η hη v) ≤
      ENNReal.ofReal (Cη ^ 2 * (∑' k : ℕ, A ^ k / (k.factorial : ℝ) ^ (p / 2 - σ)) ^ 2) *
        factorialDerivativeNormSq p a 1 I v := by
  have hv := smoothLocal_contDiff v
  have hpos : 0 < p / 2 - σ := by linarith
  have hcs : Summable (fun k : ℕ => A ^ k / (k.factorial : ℝ) ^ (p / 2 - σ)) :=
    NlsGge.Signed.summable_pow_div_factorial_rpow hpos A
  set c : ℕ → ℝ := fun k => A ^ k / (k.factorial : ℝ) ^ (p / 2 - σ) with hc
  have hc0 : ∀ k, 0 ≤ c k := fun k => by
    have : (0 : ℝ) ≤ (k.factorial : ℝ) := Nat.cast_nonneg _
    simp only [hc]; positivity
  set S := ∑' k, c k with hS
  set F : ℝ → ℂ := fun y => ((η y : ℝ) : ℂ) * v.toFun y with hF
  have hFsm : ContDiff ℝ ∞ F := (Complex.ofRealCLM.contDiff.comp hη).mul hv
  have hmv : (multiplyField η hη v).toFun = F := rfl
  unfold factorialDerivativeNormSq
  rw [hmv]
  -- vanishing off I
  have hoff : ∀ j x, x ∉ I → ENNReal.ofReal (‖iteratedDeriv j F x‖ ^ 2) = 0 := by
    intro j x hx
    have hl := leibniz_norm_le η hη v.toFun hv j x
    have : ∀ k, iteratedDeriv k η x = 0 := fun k => iteratedDeriv_eq_zero_off hη hoc hsupp hx k
    simp only [this, abs_zero, mul_zero, zero_mul, Finset.sum_const_zero] at hl
    have h0 : ‖iteratedDeriv j F x‖ = 0 := le_antisymm hl (norm_nonneg _)
    simp [h0]
  have hUniv : ∀ j, ∫⁻ x in Set.univ, ENNReal.ofReal (‖iteratedDeriv j F x‖ ^ 2) =
      ∫⁻ x in I, ENNReal.ofReal (‖iteratedDeriv j F x‖ ^ 2) := by
    intro j
    rw [MeasureTheory.Measure.restrict_univ]
    exact (setLIntegral_eq_of_support_subset (fun x hx => by
      by_contra h; exact hx (hoff j x h))).symm
  simp_rw [hUniv, weight_eq_sw_sq]
  -- exchange sum and integral on both sides
  have hmF : ∀ j, Measurable (fun x => ENNReal.ofReal (‖iteratedDeriv j F x‖ ^ 2)) :=
    fun j => measurable_ofReal_norm_sq hFsm j
  have hmv' : ∀ j, Measurable (fun x => ENNReal.ofReal (‖iteratedDeriv j v.toFun x‖ ^ 2)) :=
    fun j => measurable_ofReal_norm_sq hv j
  have lhs : ∑' j : ℕ, ENNReal.ofReal (sw p a j ^ 2) *
      ∫⁻ x in I, ENNReal.ofReal (‖iteratedDeriv j F x‖ ^ 2) =
      ∫⁻ x in I, ∑' j : ℕ, ENNReal.ofReal (sw p a j ^ 2) *
        ENNReal.ofReal (‖iteratedDeriv j F x‖ ^ 2) := by
    rw [lintegral_tsum fun j => ((hmF j).const_mul _).aemeasurable]
    exact tsum_congr fun j => (lintegral_const_mul _ (hmF j)).symm
  have rhs : ∑' j : ℕ, ENNReal.ofReal (sw p a j ^ 2) *
      ∫⁻ x in I, ENNReal.ofReal (‖iteratedDeriv j v.toFun x‖ ^ 2) =
      ∫⁻ x in I, ∑' j : ℕ, ENNReal.ofReal (sw p a j ^ 2) *
        ENNReal.ofReal (‖iteratedDeriv j v.toFun x‖ ^ 2) := by
    rw [lintegral_tsum fun j => ((hmv' j).const_mul _).aemeasurable]
    exact tsum_congr fun j => (lintegral_const_mul _ (hmv' j)).symm
  rw [lhs, rhs, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  -- pointwise inequality
  set u : ℕ → ℝ := fun m => sw p a m * ‖iteratedDeriv m v.toFun x‖ with hu
  have hu0 : ∀ m, 0 ≤ u m := fun m => mul_nonneg (sw_pos p a m).le (norm_nonneg _)
  have hpb : ∀ j, sw p a j * ‖iteratedDeriv j F x‖ ≤
      Cη * ∑ k ∈ Finset.range (j + 1), c k * u (j - k) := fun j =>
    pointwise_bound hp ha hA hC η hη hd v.toFun hv x j
  have hy := young_ennreal c u hc0 hu0 hcs
  calc ∑' j : ℕ, ENNReal.ofReal (sw p a j ^ 2) * ENNReal.ofReal (‖iteratedDeriv j F x‖ ^ 2)
      ≤ ∑' j : ℕ, ENNReal.ofReal (Cη ^ 2) *
          ENNReal.ofReal ((∑ k ∈ Finset.range (j + 1), c k * u (j - k)) ^ 2) := by
        refine ENNReal.tsum_le_tsum fun j => ?_
        rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 := hpb j
        have h2 : 0 ≤ sw p a j * ‖iteratedDeriv j F x‖ := mul_nonneg (sw_pos p a j).le (norm_nonneg _)
        calc sw p a j ^ 2 * ‖iteratedDeriv j F x‖ ^ 2
            = (sw p a j * ‖iteratedDeriv j F x‖) ^ 2 := by ring
          _ ≤ (Cη * ∑ k ∈ Finset.range (j + 1), c k * u (j - k)) ^ 2 :=
              pow_le_pow_left₀ h2 h1 2
          _ = _ := by ring
    _ = ENNReal.ofReal (Cη ^ 2) * ∑' j : ℕ,
          ENNReal.ofReal ((∑ k ∈ Finset.range (j + 1), c k * u (j - k)) ^ 2) :=
        ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (Cη ^ 2) * (ENNReal.ofReal (S ^ 2) * ∑' m, ENNReal.ofReal (u m ^ 2)) := by
        gcongr
    _ = ENNReal.ofReal (Cη ^ 2 * S ^ 2) * ∑' m : ℕ, ENNReal.ofReal (sw p a m ^ 2) *
          ENNReal.ofReal (‖iteratedDeriv m v.toFun x‖ ^ 2) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _)]
        congr 1
        refine tsum_congr fun m => ?_
        rw [← ENNReal.ofReal_mul (sq_nonneg _)]
        congr 1
        simp only [hu]; ring


/-! ### NS-16 part 1: the multiplier inequality -/
/-- part 1 of NS-16 -/
lemma multiplier_part {p a : ℝ} (hp : 4 ≤ p) (ha : 0 ≤ a) (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
    (Cη A σ : ℝ) (hC : 0 ≤ Cη) (hA : 0 ≤ A) (hσ : σ < p / 2)
    (hd : ∀ k x, |iteratedDeriv k η x| ≤ Cη * A ^ k * (k.factorial : ℝ) ^ σ) :
    Summable (fun k : ℕ => A ^ k / (k.factorial : ℝ) ^ (p / 2 - σ)) ∧
      ∀ I : Set ℝ, MeasurableSet I → Set.OrdConnected I →
        Function.support η ⊆ I →
        ∀ v : FiniteDerivativeNorm p a 1 I,
          ∃ hfin : factorialDerivativeNormSq p a 1 Set.univ (multiplyField η hη v.val) < ⊤,
            factorialDerivativeNorm p a 1 Set.univ ⟨multiplyField η hη v.val, hfin⟩ ≤
              Cη * (∑' k : ℕ, A ^ k / (k.factorial : ℝ) ^ (p / 2 - σ)) *
                factorialDerivativeNorm p a 1 I v := by
  have hpos : 0 < p / 2 - σ := by linarith
  have hcs : Summable (fun k : ℕ => A ^ k / (k.factorial : ℝ) ^ (p / 2 - σ)) :=
    NlsGge.Signed.summable_pow_div_factorial_rpow hpos A
  refine ⟨hcs, fun I hI hoc hsupp v => ?_⟩
  set S := ∑' k : ℕ, A ^ k / (k.factorial : ℝ) ^ (p / 2 - σ) with hS
  have hS0 : 0 ≤ S := tsum_nonneg fun k => by
    have : (0 : ℝ) ≤ (k.factorial : ℝ) := Nat.cast_nonneg _
    positivity
  have hle := norm_sq_mul_le hp ha hA hC hσ η hη hd I hI hoc hsupp v.val
  have hfin : factorialDerivativeNormSq p a 1 Set.univ (multiplyField η hη v.val) < ⊤ :=
    lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top v.2)
  refine ⟨hfin, ?_⟩
  unfold factorialDerivativeNorm
  have h1 : (factorialDerivativeNormSq p a 1 Set.univ (multiplyField η hη v.val)).toReal ≤
      (Cη * S) ^ 2 * (factorialDerivativeNormSq p a 1 I v.val).toReal := by
    calc (factorialDerivativeNormSq p a 1 Set.univ (multiplyField η hη v.val)).toReal
        ≤ (ENNReal.ofReal (Cη ^ 2 * S ^ 2) * factorialDerivativeNormSq p a 1 I v.val).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top v.2.ne) hle
      _ = (Cη * S) ^ 2 * (factorialDerivativeNormSq p a 1 I v.val).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]; ring
  calc Real.sqrt (factorialDerivativeNormSq p a 1 Set.univ (multiplyField η hη v.val)).toReal
      ≤ Real.sqrt ((Cη * S) ^ 2 * (factorialDerivativeNormSq p a 1 I v.val).toReal) :=
        Real.sqrt_le_sqrt h1
    _ = Cη * S * Real.sqrt (factorialDerivativeNormSq p a 1 I v.val).toReal := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]


/-! ### Complex envelope profile -/
/-- the complex extension of the real envelope profile -/
def envC (z : ℂ) : ℂ := Complex.exp (-((1 + z ^ 2) ^ (1 / 2 : ℂ)) / 2)

lemma re_one_add_sq_pos {z : ℂ} (hz : |z.im| < 1 / 2) : 0 < (1 + z ^ 2).re := by
  have : (1 + z ^ 2).re = 1 + (z.re ^ 2 - z.im ^ 2) := by
    simp [sq, Complex.mul_re]
  rw [this]
  have h1 : z.im ^ 2 < 1 / 4 := by
    have := abs_lt.1 hz
    nlinarith
  nlinarith [sq_nonneg z.re]

lemma re_sqrt_nonneg {w : ℂ} (hw : w ∈ Complex.slitPlane) : 0 ≤ (w ^ (1 / 2 : ℂ)).re := by
  have hw0 : w ≠ 0 := Complex.slitPlane_ne_zero hw
  rw [Complex.cpow_def_of_ne_zero hw0, Complex.exp_re]
  refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩)
  · have := Complex.neg_pi_lt_arg w
    simp only [Complex.mul_im, Complex.log_im, Complex.log_re]
    norm_num
    linarith [Real.pi_pos]
  · have := Complex.arg_le_pi w
    simp only [Complex.mul_im, Complex.log_im]
    norm_num
    linarith [Real.pi_pos]

lemma norm_envC_le {z : ℂ} (hz : 0 < (1 + z ^ 2).re) : ‖envC z‖ ≤ 1 := by
  have hslit : (1 + z ^ 2) ∈ Complex.slitPlane := Or.inl hz
  have := re_sqrt_nonneg hslit
  unfold envC
  rw [Complex.norm_exp]
  apply Real.exp_le_one_iff.2
  have : (-((1 + z ^ 2) ^ (1 / 2 : ℂ)) / 2).re = -((1 + z ^ 2) ^ (1 / 2 : ℂ)).re / 2 := by
    simp [Complex.div_re]
  rw [this]; linarith

lemma differentiableAt_envC {z : ℂ} (hz : 0 < (1 + z ^ 2).re) : DifferentiableAt ℂ envC z := by
  have hslit : (1 + z ^ 2) ∈ Complex.slitPlane := Or.inl hz
  unfold envC
  fun_prop (disch := exact hslit)


/-! ### Gevrey/analytic bound for the envelope profile (Cauchy estimate) -/
/-- the fixed profile `a_1` of the envelope -/
def envProfile (y : ℝ) : ℝ := Real.exp (-Real.sqrt (1 + y ^ 2) / 2)

lemma cutoffEnvelope_eq (R : ℝ) : cutoffEnvelope R = fun x => envProfile (R⁻¹ * x) := by
  funext x
  simp only [cutoffEnvelope, envProfile, div_eq_inv_mul]

lemma envProfile_contDiff : ContDiff ℝ ∞ envProfile := by
  unfold envProfile
  have h1 : ContDiff ℝ ∞ (fun y : ℝ => 1 + y ^ 2) := contDiff_const.add (contDiff_id.pow 2)
  have h2 : ContDiff ℝ ∞ (fun y : ℝ => Real.sqrt (1 + y ^ 2)) :=
    h1.sqrt (fun y => by positivity)
  exact Real.contDiff_exp.comp ((h2.neg).div_const 2)

lemma envProfile_cast (y : ℝ) : ((envProfile y : ℝ) : ℂ) = envC (y : ℂ) := by
  unfold envProfile envC
  have h : (1 + (y : ℂ) ^ 2) ^ (1 / 2 : ℂ) = ((Real.sqrt (1 + y ^ 2) : ℝ) : ℂ) := by
    have h1 : ((1 + (y : ℂ) ^ 2)) = ((1 + y ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [h1, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (by positivity), Real.sqrt_eq_rpow]
  rw [h, Complex.ofReal_exp]
  congr 1
  push_cast; ring

lemma isOpen_strip : IsOpen {z : ℂ | 0 < (1 + z ^ 2).re} :=
  isOpen_lt continuous_const (by fun_prop)

lemma iteratedDeriv_envC_real (k : ℕ) :
    iteratedDeriv k (fun y : ℝ => envC (y : ℂ)) = fun y : ℝ => iteratedDeriv k envC (y : ℂ) := by
  have hdiff : DifferentiableOn ℂ envC {z : ℂ | 0 < (1 + z ^ 2).re} :=
    fun z hz => (differentiableAt_envC hz).differentiableWithinAt
  have han : AnalyticOnNhd ℂ envC {z : ℂ | 0 < (1 + z ^ 2).re} := hdiff.analyticOnNhd isOpen_strip
  have hG : ∀ n : ℕ, AnalyticOnNhd ℂ (iteratedDeriv n envC) {z : ℂ | 0 < (1 + z ^ 2).re} := by
    intro n
    rw [iteratedDeriv_eq_iterate]
    exact han.iterated_deriv n
  have hreal : ∀ y : ℝ, (y : ℂ) ∈ {z : ℂ | 0 < (1 + z ^ 2).re} := by
    intro y
    simp only [Set.mem_setOf_eq]
    have : (1 + (y : ℂ) ^ 2).re = 1 + y ^ 2 := by simp [sq, Complex.mul_re]
    rw [this]; positivity
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext y
    have hd : DifferentiableAt ℂ (iteratedDeriv k envC) (y : ℂ) := (hG k (y : ℂ) (hreal y)).differentiableAt
    have := hd.hasDerivAt.comp_ofReal
    rw [this.deriv, iteratedDeriv_succ]

lemma envProfile_deriv_bound (k : ℕ) (y : ℝ) :
    |iteratedDeriv k envProfile y| ≤ (k.factorial : ℝ) * 4 ^ k := by
  have hcast : ((iteratedDeriv k envProfile y : ℝ) : ℂ) = iteratedDeriv k envC (y : ℂ) := by
    have h1 := congrFun (iteratedDeriv_ofReal_comp envProfile envProfile_contDiff k) y
    have h2 : (fun x : ℝ => ((envProfile x : ℝ) : ℂ)) = fun x : ℝ => envC (x : ℂ) := by
      funext x; exact envProfile_cast x
    rw [h2, iteratedDeriv_envC_real] at h1
    exact h1.symm
  have hnorm : |iteratedDeriv k envProfile y| = ‖iteratedDeriv k envC (y : ℂ)‖ := by
    rw [← hcast, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm]
  have hball : ∀ z ∈ Metric.closedBall (y : ℂ) (1 / 4), 0 < (1 + z ^ 2).re := by
    intro z hz
    apply re_one_add_sq_pos
    have h1 : |z.im| ≤ ‖z - (y : ℂ)‖ := by
      have := Complex.abs_im_le_norm (z - (y : ℂ))
      simpa using this
    have h2 : ‖z - (y : ℂ)‖ ≤ 1 / 4 := by simpa [dist_eq_norm] using hz
    linarith
  have hdiff : DifferentiableOn ℂ envC (Metric.closedBall (y : ℂ) (1 / 4)) :=
    fun z hz => (differentiableAt_envC (hball z hz)).differentiableWithinAt
  have hcl : DiffContOnCl ℂ envC (Metric.ball (y : ℂ) (1 / 4)) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ (by norm_num)]
    exact hdiff
  have hC : ∀ z ∈ Metric.sphere (y : ℂ) (1 / 4), ‖envC z‖ ≤ 1 := fun z hz =>
    norm_envC_le (hball z (Metric.sphere_subset_closedBall hz))
  have := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k (by norm_num : (0 : ℝ) < 1 / 4) hcl hC
  refine this.trans (le_of_eq ?_)
  rw [div_pow, one_pow]
  field_simp


/-! ### Gevrey bounds for the three multipliers (pieces) -/
lemma factorial_le_rpow_three_halves (k : ℕ) : (k.factorial : ℝ) ≤ (k.factorial : ℝ) ^ (3 / 2 : ℝ) := by
  have h1 : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero k)
  calc (k.factorial : ℝ) = (k.factorial : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)

lemma envelope_bound {R : ℝ} (hR : 1 ≤ R) (k : ℕ) (x : ℝ) :
    |iteratedDeriv k (cutoffEnvelope R) x| ≤ (k.factorial : ℝ) * 4 ^ k := by
  rw [cutoffEnvelope_eq, iteratedDeriv_comp_const_mul
    (envProfile_contDiff.of_le (by exact_mod_cast le_top)) R⁻¹]
  have hR0 : 0 < R := by linarith
  have h1 : (R⁻¹) ^ k ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hR)
  calc |R⁻¹ ^ k * iteratedDeriv k envProfile (R⁻¹ * x)|
      = R⁻¹ ^ k * |iteratedDeriv k envProfile (R⁻¹ * x)| := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
    _ ≤ 1 * ((k.factorial : ℝ) * 4 ^ k) :=
        mul_le_mul h1 (envProfile_deriv_bound k _) (abs_nonneg _) zero_le_one
    _ = _ := one_mul _

lemma scaledCutoff_eq (χ : ℝ → ℝ) (R : ℝ) : scaledCutoff χ R = fun x => χ ((R ^ 2)⁻¹ * x) := by
  funext x; simp only [scaledCutoff, div_eq_inv_mul]

lemma scaledCutoff_bound {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {C0 : ℝ}
    (hG : NlsGge.InfiniteVolume.Analysis.GevreyBound (3 / 2) C0 χ) (hC0 : 0 ≤ C0)
    {R : ℝ} (hR : 1 ≤ R) (k : ℕ) (x : ℝ) :
    |iteratedDeriv k (scaledCutoff χ R) x| ≤ C0 ^ (k + 1) * (k.factorial : ℝ) ^ (3 / 2 : ℝ) := by
  rw [scaledCutoff_eq, iteratedDeriv_comp_const_mul (hχ.of_le (by exact_mod_cast le_top)) (R ^ 2)⁻¹]
  have hR0 : 0 < R := by linarith
  have h1 : ((R ^ 2)⁻¹) ^ k ≤ 1 :=
    pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hR))
  calc |((R ^ 2)⁻¹) ^ k * iteratedDeriv k χ ((R ^ 2)⁻¹ * x)|
      = ((R ^ 2)⁻¹) ^ k * |iteratedDeriv k χ ((R ^ 2)⁻¹ * x)| := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
    _ ≤ 1 * (C0 ^ (k + 1) * (k.factorial : ℝ) ^ (3 / 2 : ℝ)) :=
        mul_le_mul h1 (hG k _) (abs_nonneg _) zero_le_one
    _ = _ := one_mul _

lemma prod_term {k m : ℕ} (hm : m ≤ k) {C0 M : ℝ} (hC1 : 1 ≤ C0) (h4 : 4 ≤ M) (hCM : C0 ≤ M) :
    (k.choose m : ℝ) * ((m.factorial : ℝ) * 4 ^ m) *
        (C0 ^ (k - m + 1) * ((k - m).factorial : ℝ) ^ (3 / 2 : ℝ)) ≤
      C0 * M ^ k * (k.factorial : ℝ) ^ (3 / 2 : ℝ) := by
  have hkm : (0 : ℝ) < ((k - m).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hk : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hch : (k.choose m : ℝ) * (m.factorial : ℝ) * ((k - m).factorial : ℝ) = (k.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hm
  have e1 : ((k - m).factorial : ℝ) ^ (3 / 2 : ℝ) = ((k - m).factorial : ℝ) * ((k - m).factorial : ℝ) ^ (1 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hkm, Real.rpow_one]
  have e2 : (k.factorial : ℝ) ^ (3 / 2 : ℝ) = (k.factorial : ℝ) * (k.factorial : ℝ) ^ (1 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hk, Real.rpow_one]
  have hsq : ((k - m).factorial : ℝ) ^ (1 / 2 : ℝ) ≤ (k.factorial : ℝ) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow hkm.le (by exact_mod_cast Nat.factorial_le (Nat.sub_le k m)) (by norm_num)
  have hp : 4 ^ m * C0 ^ (k - m + 1) ≤ C0 * M ^ k := by
    have h1 : (4 : ℝ) ^ m ≤ M ^ m := pow_le_pow_left₀ (by norm_num) h4 m
    have h2 : C0 ^ (k - m) ≤ M ^ (k - m) := pow_le_pow_left₀ (by linarith) hCM _
    calc 4 ^ m * C0 ^ (k - m + 1) = 4 ^ m * (C0 ^ (k - m) * C0) := by rw [pow_succ]
      _ ≤ M ^ m * (M ^ (k - m) * C0) := by gcongr
      _ = C0 * M ^ k := by
          rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hm]; ring
  have hsqn : 0 ≤ ((k - m).factorial : ℝ) ^ (1 / 2 : ℝ) := by positivity
  calc (k.choose m : ℝ) * ((m.factorial : ℝ) * 4 ^ m) *
        (C0 ^ (k - m + 1) * ((k - m).factorial : ℝ) ^ (3 / 2 : ℝ))
      = ((k.choose m : ℝ) * (m.factorial : ℝ) * ((k - m).factorial : ℝ)) *
          ((k - m).factorial : ℝ) ^ (1 / 2 : ℝ) * (4 ^ m * C0 ^ (k - m + 1)) := by
        rw [e1]; ring
    _ = (k.factorial : ℝ) * ((k - m).factorial : ℝ) ^ (1 / 2 : ℝ) * (4 ^ m * C0 ^ (k - m + 1)) := by
        rw [hch]
    _ ≤ (k.factorial : ℝ) * (k.factorial : ℝ) ^ (1 / 2 : ℝ) * (C0 * M ^ k) := by
        gcongr
    _ = C0 * M ^ k * (k.factorial : ℝ) ^ (3 / 2 : ℝ) := by rw [e2]; ring


/-! ### Common Gevrey bound of the three multipliers -/
lemma cutoffEnvelope_contDiff (R : ℝ) : ContDiff ℝ ∞ (cutoffEnvelope R) := by
  rw [cutoffEnvelope_eq]
  exact envProfile_contDiff.comp (contDiff_const.mul contDiff_id)

lemma scaledCutoff_contDiff {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (R : ℝ) :
    ContDiff ℝ ∞ (scaledCutoff χ R) := by
  rw [scaledCutoff_eq]
  exact hχ.comp (contDiff_const.mul contDiff_id)

/-- the three multipliers share one Gevrey bound of order `3/2`, uniformly in `R ≥ 1` -/
lemma three_gevrey {χ : ℝ → ℝ} {C0 : ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hG : NlsGge.InfiniteVolume.Analysis.GevreyBound (3 / 2) C0 χ) (hC1 : 1 ≤ C0)
    {R : ℝ} (hR : 1 ≤ R) (k : ℕ) (x : ℝ) :
    |iteratedDeriv k (cutoffEnvelope R) x| ≤
        C0 * (2 * max 4 C0) ^ k * (k.factorial : ℝ) ^ (3 / 2 : ℝ) ∧
      |iteratedDeriv k (scaledCutoff χ R) x| ≤
        C0 * (2 * max 4 C0) ^ k * (k.factorial : ℝ) ^ (3 / 2 : ℝ) ∧
      |iteratedDeriv k (fun y => cutoffEnvelope R y * scaledCutoff χ R y) x| ≤
        C0 * (2 * max 4 C0) ^ k * (k.factorial : ℝ) ^ (3 / 2 : ℝ) := by
  set M : ℝ := max 4 C0 with hM
  have h4 : 4 ≤ M := le_max_left _ _
  have hCM : C0 ≤ M := le_max_right _ _
  have hM0 : 0 ≤ M := by linarith
  have hkf : (0 : ℝ) ≤ (k.factorial : ℝ) ^ (3 / 2 : ℝ) := by positivity
  have hA4 : (4 : ℝ) ^ k ≤ (2 * M) ^ k := pow_le_pow_left₀ (by norm_num) (by linarith) k
  have hAC : C0 ^ k ≤ (2 * M) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
  have ha := cutoffEnvelope_contDiff R
  have hc := scaledCutoff_contDiff hχ R
  have hbA : ∀ m x, |iteratedDeriv m (cutoffEnvelope R) x| ≤ (m.factorial : ℝ) * 4 ^ m :=
    fun m x => envelope_bound hR m x
  have hbC : ∀ m x, |iteratedDeriv m (scaledCutoff χ R) x| ≤
      C0 ^ (m + 1) * (m.factorial : ℝ) ^ (3 / 2 : ℝ) :=
    fun m x => scaledCutoff_bound hχ hG (by linarith) hR m x
  refine ⟨?_, ?_, ?_⟩
  · calc |iteratedDeriv k (cutoffEnvelope R) x| ≤ (k.factorial : ℝ) * 4 ^ k := hbA k x
      _ ≤ (k.factorial : ℝ) ^ (3 / 2 : ℝ) * (2 * M) ^ k :=
          mul_le_mul (factorial_le_rpow_three_halves k) hA4 (by positivity) hkf
      _ ≤ C0 * (2 * M) ^ k * (k.factorial : ℝ) ^ (3 / 2 : ℝ) := by
          have : 0 ≤ (2 * M) ^ k * (k.factorial : ℝ) ^ (3 / 2 : ℝ) := by positivity
          nlinarith
  · calc |iteratedDeriv k (scaledCutoff χ R) x| ≤ C0 ^ (k + 1) * (k.factorial : ℝ) ^ (3 / 2 : ℝ) :=
          hbC k x
      _ = C0 * C0 ^ k * (k.factorial : ℝ) ^ (3 / 2 : ℝ) := by rw [pow_succ]; ring
      _ ≤ C0 * (2 * M) ^ k * (k.factorial : ℝ) ^ (3 / 2 : ℝ) := by gcongr
  · have hl := iteratedDeriv_fun_mul (n := k) (x := x) (f := cutoffEnvelope R)
      (g := scaledCutoff χ R) (ha.contDiffAt.of_le (by exact_mod_cast le_top))
      (hc.contDiffAt.of_le (by exact_mod_cast le_top))
    rw [hl]
    calc |∑ m ∈ Finset.range (k + 1), (k.choose m : ℝ) * iteratedDeriv m (cutoffEnvelope R) x *
          iteratedDeriv (k - m) (scaledCutoff χ R) x|
        ≤ ∑ m ∈ Finset.range (k + 1), |(k.choose m : ℝ) * iteratedDeriv m (cutoffEnvelope R) x *
          iteratedDeriv (k - m) (scaledCutoff χ R) x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.range (k + 1), C0 * M ^ k * (k.factorial : ℝ) ^ (3 / 2 : ℝ) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hmk : m ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
          rw [abs_mul, abs_mul, Nat.abs_cast]
          calc (k.choose m : ℝ) * |iteratedDeriv m (cutoffEnvelope R) x| *
                |iteratedDeriv (k - m) (scaledCutoff χ R) x|
              ≤ (k.choose m : ℝ) * ((m.factorial : ℝ) * 4 ^ m) *
                (C0 ^ (k - m + 1) * ((k - m).factorial : ℝ) ^ (3 / 2 : ℝ)) := by
                gcongr
                · exact hbA m x
                · exact hbC (k - m) x
            _ ≤ _ := prod_term hmk hC1 h4 hCM
      _ = ((k : ℝ) + 1) * (C0 * M ^ k * (k.factorial : ℝ) ^ (3 / 2 : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range]; simp
      _ ≤ C0 * (2 * M) ^ k * (k.factorial : ℝ) ^ (3 / 2 : ℝ) := by
          have h2k : ((k : ℝ) + 1) ≤ 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self
          have hMk : 0 ≤ M ^ k := by positivity
          rw [mul_pow]
          have : ((k : ℝ) + 1) * M ^ k ≤ 2 ^ k * M ^ k := mul_le_mul_of_nonneg_right h2k hMk
          have hC0 : 0 ≤ C0 := by linarith
          calc ((k : ℝ) + 1) * (C0 * M ^ k * (k.factorial : ℝ) ^ (3 / 2 : ℝ))
              = C0 * (((k : ℝ) + 1) * M ^ k) * (k.factorial : ℝ) ^ (3 / 2 : ℝ) := by ring
            _ ≤ C0 * (2 ^ k * M ^ k) * (k.factorial : ℝ) ^ (3 / 2 : ℝ) := by gcongr


/-! ### Elementary cutoff properties -/
lemma log_deriv_bound {R : ℝ} (hR : 0 < R) (x : ℝ) :
    |deriv (cutoffEnvelope R) x / cutoffEnvelope R x| ≤ (2 * R)⁻¹ := by
  set t : ℝ := x / R with ht
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have hs : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.2 hpos
  have h1 : HasDerivAt (fun y : ℝ => 1 + (y / R) ^ 2) (2 * t * (1 / R)) x := by
    have := (((hasDerivAt_id x).div_const R).pow 2).const_add 1
    refine this.congr_deriv ?_
    simp only [id, Nat.cast_ofNat, ht]
    ring
  have h2 := h1.sqrt hpos.ne'
  have h3 := ((h2.neg).div_const 2).exp
  have hfun : cutoffEnvelope R = fun y => Real.exp (-Real.sqrt (1 + (y / R) ^ 2) / 2) := by
    funext y; rfl
  have hderiv : deriv (cutoffEnvelope R) x = Real.exp (-Real.sqrt (1 + t ^ 2) / 2) *
      (-(2 * t * (1 / R) / (2 * Real.sqrt (1 + t ^ 2))) / 2) := by
    rw [hfun]; exact h3.deriv
  have hEx : cutoffEnvelope R x = Real.exp (-Real.sqrt (1 + t ^ 2) / 2) := rfl
  have hEpos : 0 < Real.exp (-Real.sqrt (1 + t ^ 2) / 2) := Real.exp_pos _
  rw [hderiv, hEx, mul_div_cancel_left₀ _ hEpos.ne']
  have habs : |t| ≤ Real.sqrt (1 + t ^ 2) := Real.abs_le_sqrt (by nlinarith)
  have e : -(2 * t * (1 / R) / (2 * Real.sqrt (1 + t ^ 2))) / 2 =
      -(t / (2 * R * Real.sqrt (1 + t ^ 2))) := by field_simp
  rw [e, abs_neg, abs_div, abs_of_pos (by positivity : 0 < 2 * R * Real.sqrt (1 + t ^ 2))]
  rw [div_le_iff₀ (by positivity)]
  calc |t| ≤ Real.sqrt (1 + t ^ 2) := habs
    _ = (2 * R)⁻¹ * (2 * R * Real.sqrt (1 + t ^ 2)) := by field_simp

lemma deriv_scaledCutoff_eq {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (R x : ℝ) :
    deriv (scaledCutoff χ R) x = (R ^ 2)⁻¹ * deriv χ ((R ^ 2)⁻¹ * x) := by
  have h := congrFun (iteratedDeriv_comp_const_mul (hχ.of_le (by exact_mod_cast le_top) : ContDiff ℝ 1 χ)
    (R ^ 2)⁻¹) x
  rw [← scaledCutoff_eq, iteratedDeriv_one, iteratedDeriv_one] at h
  simpa using h

lemma deriv_scaledCutoff_bound {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {C0 : ℝ}
    (hG : NlsGge.InfiniteVolume.Analysis.GevreyBound (3 / 2) C0 χ) (hC0 : 0 ≤ C0)
    {R : ℝ} (hR : 0 < R) (x : ℝ) :
    |deriv (scaledCutoff χ R) x| ≤ C0 ^ 2 * (R ^ 2)⁻¹ := by
  rw [deriv_scaledCutoff_eq hχ, abs_mul, abs_of_nonneg (by positivity)]
  have := hG 1 ((R ^ 2)⁻¹ * x)
  rw [iteratedDeriv_one] at this
  simp only [Nat.factorial_one, Nat.cast_one, Real.one_rpow, mul_one, zero_add] at this
  calc (R ^ 2)⁻¹ * |deriv χ ((R ^ 2)⁻¹ * x)| ≤ (R ^ 2)⁻¹ * C0 ^ 2 :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := by ring

lemma deriv_scaledCutoff_support {χ : ℝ → ℝ} (hχ1 : ∀ x ∈ Set.Icc (-1 : ℝ) 1, χ x = 1)
    {R : ℝ} (hR : 0 < R) {x : ℝ} (hx : deriv (scaledCutoff χ R) x ≠ 0) : R ^ 2 ≤ |x| := by
  by_contra hlt
  rw [not_le] at hlt
  apply hx
  have hR2 : 0 < R ^ 2 := by positivity
  have hopen : IsOpen {y : ℝ | |y| < R ^ 2} := isOpen_lt continuous_abs continuous_const
  have hev : scaledCutoff χ R =ᶠ[nhds x] fun _ => (1 : ℝ) := by
    filter_upwards [hopen.mem_nhds hlt] with y hy
    simp only [scaledCutoff]
    apply hχ1
    constructor
    · have : |y / R ^ 2| < 1 := by
        rw [abs_div, abs_of_pos hR2, div_lt_one hR2]; exact hy
      linarith [(abs_lt.1 this).1]
    · have : |y / R ^ 2| < 1 := by
        rw [abs_div, abs_of_pos hR2, div_lt_one hR2]; exact hy
      linarith [(abs_lt.1 this).2]
  rw [hev.deriv_eq]; simp

lemma envelope_sq_le {R : ℝ} (hR : 0 < R) {x : ℝ} (hx : R ^ 2 ≤ |x|) :
    cutoffEnvelope R x ^ 2 ≤ Real.exp (-R) := by
  unfold cutoffEnvelope
  have h1 : R ≤ Real.sqrt (1 + (x / R) ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    have : R ^ 2 ≤ (x / R) ^ 2 := by
      have hxR : R ≤ |x / R| := by
        rw [abs_div, abs_of_pos hR, le_div_iff₀ hR]; nlinarith
      calc R ^ 2 ≤ |x / R| ^ 2 := pow_le_pow_left₀ hR.le hxR 2
        _ = (x / R) ^ 2 := sq_abs _
    linarith
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.2
  push_cast
  linarith


/-! ### NS-16 target theorem -/
lemma mult_of_gevrey {p a : ℝ} (hp : 4 ≤ p) (ha : 0 ≤ a) {C0 A C : ℝ} (hC0 : 0 ≤ C0) (hA : 0 ≤ A)
    (hC : C0 * (∑' k : ℕ, A ^ k / (k.factorial : ℝ) ^ (p / 2 - 3 / 2)) ≤ C)
    (μ : ℝ → ℝ) (hμ : ContDiff ℝ ∞ μ)
    (hd : ∀ k x, |iteratedDeriv k μ x| ≤ C0 * A ^ k * (k.factorial : ℝ) ^ (3 / 2 : ℝ)) :
    ∀ v : FiniteDerivativeNorm p a 1 Set.univ,
      ∃ hfin : factorialDerivativeNormSq p a 1 Set.univ (multiplyField μ hμ v.val) < ⊤,
        factorialDerivativeNorm p a 1 Set.univ ⟨multiplyField μ hμ v.val, hfin⟩ ≤
          C * factorialDerivativeNorm p a 1 Set.univ v := by
  intro v
  have h := (multiplier_part hp ha μ hμ C0 A (3 / 2) hC0 hA (by linarith) hd).2 Set.univ
    MeasurableSet.univ Set.ordConnected_univ (Set.subset_univ _) v
  obtain ⟨hfin, hle⟩ := h
  refine ⟨hfin, hle.trans ?_⟩
  exact mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _)

theorem gevrey_cutoff_factorial_multiplier :
    ∀ p a : ℝ, 4 ≤ p → 0 ≤ a →
    (∀ (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (Cη A σ : ℝ),
      0 ≤ Cη → 0 ≤ A → σ < p / 2 →
      (∀ k x, |iteratedDeriv k η x| ≤ Cη * A ^ k * (k.factorial : ℝ) ^ σ) →
      Summable (fun k : ℕ => A ^ k / (k.factorial : ℝ) ^ (p / 2 - σ)) ∧
      ∀ I : Set ℝ, MeasurableSet I → Set.OrdConnected I →
        Function.support η ⊆ I →
        ∀ v : FiniteDerivativeNorm p a 1 I,
          ∃ hfin : factorialDerivativeNormSq p a 1 Set.univ (multiplyField η hη v.val) < ⊤,
            factorialDerivativeNorm p a 1 Set.univ ⟨multiplyField η hη v.val, hfin⟩ ≤
              Cη * (∑' k : ℕ, A ^ k / (k.factorial : ℝ) ^ (p / 2 - σ)) *
                factorialDerivativeNorm p a 1 I v) ∧
    (∃ (χ : ℝ → ℝ) (C : ℝ),
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      Function.support χ ⊆ Set.Icc (-2) 2 ∧
      (∀ x ∈ Set.Icc (-1) 1, χ x = 1) ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ 0 ≤ C ∧
      ∀ R : ℝ, 1 ≤ R →
        (∀ μ : ℝ → ℝ,
          μ = cutoffEnvelope R ∨ μ = scaledCutoff χ R ∨
            μ = (fun x => cutoffEnvelope R x * scaledCutoff χ R x) →
          ∃ hμ : ContDiff ℝ ∞ μ,
            ∀ v : FiniteDerivativeNorm p a 1 Set.univ,
              ∃ hfin : factorialDerivativeNormSq p a 1 Set.univ
                  (multiplyField μ hμ v.val) < ⊤,
                factorialDerivativeNorm p a 1 Set.univ ⟨multiplyField μ hμ v.val, hfin⟩ ≤
                  C * factorialDerivativeNorm p a 1 Set.univ v) ∧
        (∀ x, |deriv (cutoffEnvelope R) x / cutoffEnvelope R x| ≤ (2 * R)⁻¹) ∧
        (∀ x ∈ Function.support (deriv (scaledCutoff χ R)),
          cutoffEnvelope R x ^ 2 ≤ Real.exp (-R)) ∧
        (∀ x, |deriv (scaledCutoff χ R) x| ≤ C * R ^ (-2 : ℤ))) := by
  intro p a hp ha
  refine ⟨fun η hη Cη A σ hC hA hσ hd => multiplier_part hp ha η hη Cη A σ hC hA hσ hd, ?_⟩
  -- the cutoff
  obtain ⟨χ, hχ, hcs, hts, hχ01, hχ1, C0, hC01, hG⟩ :=
    ((NlsGge.InfiniteVolume.Analysis.compact_gevrey_cutoffs.2 (3 / 2) (by norm_num)).1
      (Set.Icc (-1) 1) (Set.Ioo (-2) 2) (Metric.isBounded_Icc _ _)
      (by rw [closure_Icc, interior_Ioo]
          exact fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩))
  have hC0 : 0 ≤ C0 := by linarith
  set A : ℝ := 2 * max 4 C0 with hAdef
  have hA0 : 0 ≤ A := by
    have : (0 : ℝ) ≤ max 4 C0 := le_trans (by norm_num) (le_max_left _ _)
    rw [hAdef]; linarith
  set S : ℝ := ∑' k : ℕ, A ^ k / (k.factorial : ℝ) ^ (p / 2 - 3 / 2) with hS
  have hS0 : 0 ≤ S := tsum_nonneg fun k => by
    have : (0 : ℝ) ≤ (k.factorial : ℝ) := Nat.cast_nonneg _
    positivity
  set C : ℝ := max (C0 * S) (C0 ^ 2) with hCdef
  have hCS : C0 * S ≤ C := le_max_left _ _
  have hC2 : C0 ^ 2 ≤ C := le_max_right _ _
  have hC0' : 0 ≤ C := (by positivity : 0 ≤ C0 ^ 2).trans hC2
  refine ⟨χ, C, hχ, hcs, ?_, hχ1, hχ01, hC0', fun R hR => ⟨?_, ?_, ?_, ?_⟩⟩
  · intro x hx
    have h1 : x ∈ tsupport χ := subset_closure hx
    have h2 := hts h1
    rw [interior_Ioo] at h2
    exact ⟨h2.1.le, h2.2.le⟩
  · intro μ hμ
    have hR0 : 0 < R := by linarith
    have hg := three_gevrey hχ hG hC01 hR
    rcases hμ with rfl | rfl | rfl
    · exact ⟨cutoffEnvelope_contDiff R, mult_of_gevrey hp ha hC0 hA0 hCS _ (cutoffEnvelope_contDiff R)
        (fun k x => (hg k x).1)⟩
    · exact ⟨scaledCutoff_contDiff hχ R, mult_of_gevrey hp ha hC0 hA0 hCS _ (scaledCutoff_contDiff hχ R)
        (fun k x => (hg k x).2.1)⟩
    · have hprod : ContDiff ℝ ∞ (fun x => cutoffEnvelope R x * scaledCutoff χ R x) :=
        (cutoffEnvelope_contDiff R).mul (scaledCutoff_contDiff hχ R)
      exact ⟨hprod, mult_of_gevrey hp ha hC0 hA0 hCS _ hprod (fun k x => (hg k x).2.2)⟩
  · exact fun x => log_deriv_bound (by linarith) x
  · intro x hx
    exact envelope_sq_le (by linarith) (deriv_scaledCutoff_support hχ1 (by linarith) hx)
  · intro x
    have hR0 : 0 < R := by linarith
    have h1 := deriv_scaledCutoff_bound hχ hG hC0 hR0 x
    have h2 : R ^ (-2 : ℤ) = (R ^ 2)⁻¹ := by
      rw [zpow_neg]; norm_cast
    rw [h2]
    calc |deriv (scaledCutoff χ R) x| ≤ C0 ^ 2 * (R ^ 2)⁻¹ := h1
      _ ≤ C * (R ^ 2)⁻¹ := mul_le_mul_of_nonneg_right hC2 (by positivity)

end NlsGge.InfiniteVolume.Nls
